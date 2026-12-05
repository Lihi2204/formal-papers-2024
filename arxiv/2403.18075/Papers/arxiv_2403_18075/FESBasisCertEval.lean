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

public import Papers.arxiv_2403_18075.FESBasisCertRel

/-!
# Sparse Markowitz Certificate Structure and Coordinate/FMTV Evaluation

This module defines the balanced-tree Markowitz elimination certificate (`FESWeightCert`) together
with its soundness theorems:

- `FESWeightCert.eval_xTree` and `FESWeightCert.fesSubspace_le` proving
  $\mathsf{FES}_w \subseteq \mathrm{span}_{\mathbb{Q}}(\mathrm{fesGens}\,w)$ from pure-`ℤ`
  `(L, U)` and `A X = dAll · B` checks.
- `evalIntExprToVec` and `fmtvSignIntExpr` evaluating any `IntExpr` or positive composition into
  `fesGens w`-coordinates, plus a pure-`ℤ` span inclusion checker (`checkIntVecSpanSub`) for
  Theorem 3.13 (`\label{thm:FMTVbasis}`).
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

section IntegerCertificateEvaluation

/-- Checks bijective rank alignment and `xTree[j].length = K` at column `j`. -/
def checkRankIdx (rankTree pivTree : BinTree ℕ) (xTree : BinTree (List ℤ))
    (D H N K j : ℕ) : Bool :=
  let r := rankTree.get 0 D H j
  (r < N) && (pivTree.get N D H r == j) && ((xTree.get [] D H j).length == K)

/-- Checks the `step`-th `(L, U)` elimination row and pivot-ordering conditions. -/
def checkLUIdx (aTree uTree : BinTree IntRow) (rankTree pivTree : BinTree ℕ)
    (luTree : BinTree LUStep) (D H N step : ℕ) : Bool :=
  let s := luTree.get LUStep.default D H step
  let u := uTree.get [] D H step
  let lhs := sumBalanced 7 (sparseIntScale s.m0 (aTree.get [] D H s.baseR) ::
    s.uterms.map fun p ↦ sparseIntScale p.c (uTree.get [] D H p.i))
  !(s.di == 0) && (s.pv < N) && (s.baseR < N) && (pivTree.get N D H step == s.pv) &&
    (s.uterms.all fun p ↦ p.i < step) && (u.all fun p ↦ p.i < N) &&
    (lhs == sparseIntScale s.di u) &&
    match u.filter fun p ↦ p.i == s.pv with
    | [p] => !(p.c == 0) && u.all fun q ↦ (q.i == s.pv) || (step < rankTree.get 0 D H q.i)
    | _ => false

/-- Conjunction over `{0, ..., n - 1}` for modular batching of `by decide` checks. -/
def allUpTo (P : ℕ → Prop) : ℕ → Prop
  | 0 => True
  | n + 1 => allUpTo P n ∧ P n

lemma allUpTo_spec {P : ℕ → Prop} : ∀ {n : ℕ}, allUpTo P n → ∀ i < n, P i
  | 0, _, _, hi => by omega
  | m + 1, ⟨hp, hlast⟩, i, hi =>
      if hieq : i = m then hieq ▸ hlast else allUpTo_spec hp i (by omega)

/-- Bounded chunk check verifying `f r = true` for every `r ∈ [lo, lo + chunk)` with `r < N`. -/
def checkRangeChunk (N chunk : ℕ) (f : ℕ → Bool) (lo : ℕ) : Bool :=
  (List.range chunk).all fun k ↦ !(lo + k < N) || f (lo + k)

lemma forall_lt_of_chunks {N B m : ℕ} {f : ℕ → Bool} (hNm : N ≤ m * B)
    (hall : allUpTo (fun j ↦ checkRangeChunk N B f (j * B) = true) m) :
    ∀ r < N, f r = true := by
  intro r hr
  have hB : 0 < B := by
    by_contra h0
    have hB0 : B = 0 := by omega
    rw [hB0, Nat.mul_zero] at hNm; omega
  have hq : r / B < m :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_le hr (by simpa [Nat.mul_comm] using hNm))
  have hchk := allUpTo_spec hall (r / B) hq
  dsimp only [checkRangeChunk] at hchk
  rw [List.all_eq_true] at hchk
  have hmem := hchk (r % B) (List.mem_range.mpr (Nat.mod_lt r hB))
  rw [show r / B * B + r % B = r from Nat.div_add_mod' r B] at hmem
  simpa [hr] using hmem

/-- Verifies that `s` appears in `sTree` (`< N`) using untrusted binary-search tree `cTree`. -/
def checkSignedInTree (sTree : BinTree (List SignedIndex)) (cTree : BinTree (ℕ × ℕ))
    (D H N : ℕ) (s : List SignedIndex) : Bool :=
  match bsearchAux cTree (encodeSignedList s) D H D H 0 with
  | some idx => (idx < N) && (sTree.get [] D H idx == s)
  | none => false

lemma checkSignedInTree_sound {sTree : BinTree (List SignedIndex)} {cTree : BinTree (ℕ × ℕ)}
    {D H N : ℕ} {s : List SignedIndex}
    (h : checkSignedInTree sTree cTree D H N s = true) :
    ∃ j < N, sTree.get [] D H j = s := by
  dsimp only [checkSignedInTree] at h
  cases hb : bsearchAux cTree (encodeSignedList s) D H D H 0 with
  | none => simp [hb] at h
  | some idx =>
    simp only [hb, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨idx, h.1, h.2⟩

/-- Structural-recursion variant of `allSignedLists` for kernel reduction in `by decide`. -/
def allSignedListsFuel : ℕ → ℕ → List (List SignedIndex)
  | 0, _ => [[]]
  | _ + 1, 0 => [[]]
  | fuel + 1, w + 1 =>
      (List.range (w + 1)).flatMap fun i ↦
        let a : ℕ+ := Nat.succPNat i
        let rest := allSignedListsFuel fuel (w - i)
        rest.map (.pos a :: ·) ++ rest.map (.neg a :: ·)

private lemma allSignedListsFuel_eq :
    ∀ (n w : ℕ), w ≤ n → allSignedListsFuel n w = allSignedLists w
  | 0, 0, _ => by rw [allSignedLists_def]; rfl
  | 0, _ + 1, h => by omega
  | _ + 1, 0, _ => by rw [allSignedLists_def]; rfl
  | n + 1, w + 1, h => by
      dsimp only [allSignedListsFuel]
      rw [allSignedLists_def]
      dsimp only
      rw [List.flatMap_def, List.flatMap_def]
      congr 1
      refine List.map_congr_left fun i hi ↦ ?_
      have hiw : w - i ≤ n := by rw [List.mem_range] at hi; omega
      rw [allSignedListsFuel_eq n (w - i) hiw]

/-- Checks `checkSignedInTree` for all `pref ++ r` with `r ∈ allSignedLists m`. -/
def checkPrefixAll (sTree : BinTree (List SignedIndex)) (cTree : BinTree (ℕ × ℕ))
    (D H N : ℕ) (pref : List SignedIndex) (m : ℕ) : Bool :=
  (allSignedListsFuel m m).all fun r ↦ checkSignedInTree sTree cTree D H N (pref ++ r)

lemma checkPrefixAll_sound {sTree : BinTree (List SignedIndex)} {cTree : BinTree (ℕ × ℕ)}
    {D H N : ℕ} {pref : List SignedIndex} {m : ℕ}
    (h : checkPrefixAll sTree cTree D H N pref m = true) :
    ∀ r ∈ allSignedLists m, ∃ j < N, sTree.get [] D H j = pref ++ r := by
  dsimp only [checkPrefixAll] at h
  rw [allSignedListsFuel_eq m m le_rfl, List.all_eq_true] at h
  intro r hr; exact checkSignedInTree_sound (h r hr)

lemma forall_mem_allSignedLists_succ {m : ℕ} (Q : List SignedIndex → Prop)
    (hpos : ∀ i < m + 1, ∀ r ∈ allSignedLists (m - i), Q (.pos (Nat.succPNat i) :: r))
    (hneg : ∀ i < m + 1, ∀ r ∈ allSignedLists (m - i), Q (.neg (Nat.succPNat i) :: r)) :
    ∀ s ∈ allSignedLists (m + 1), Q s := by
  intro s hs
  rw [allSignedLists_def] at hs
  simp only [List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map] at hs
  rcases hs with ⟨i, hi, ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩⟩
  · exact hpos i hi r hr
  · exact hneg i hi r hr

private lemma genRowEval_eq_zero_of_forall {E : ℕ → KanekoZagierRing} {u : IntRow}
    (hu : ∀ r ∈ u, E r.i = 0) : genRowEval E u = 0 := by
  induction u with
  | nil => exact genRowEval_nil E
  | cons r rs ih =>
    rw [genRowEval_cons, hu r List.mem_cons_self, smul_zero, zero_add]
    exact ih fun q hq ↦ hu q (List.mem_cons_of_mem _ hq)

private lemma genRowEval_eq_single_of_filter (E : ℕ → KanekoZagierRing) (pv : ℕ)
    {u : IntRow} {p₀ : P} (hfilt : (u.filter fun p ↦ p.i == pv) = [p₀])
    (hzero : ∀ q ∈ u, q.i ≠ pv → E q.i = 0) :
    genRowEval E u = (p₀.c : ℚ) • E p₀.i := by
  induction u generalizing p₀ with
  | nil => simp at hfilt
  | cons q qs ih =>
    rw [List.filter_cons] at hfilt
    split_ifs at hfilt with hq
    · cases hrest : qs.filter (fun p ↦ p.i == pv) with
      | nil =>
        simp only [hrest, List.cons.injEq, and_true] at hfilt; subst hfilt
        have hqs0 : genRowEval E qs = 0 := by
          refine genRowEval_eq_zero_of_forall fun r hr ↦ ?_
          apply hzero r (List.mem_cons_of_mem _ hr)
          intro heq
          have hmem : r ∈ qs.filter (fun p ↦ p.i == pv) :=
            List.mem_filter.mpr ⟨hr, beq_iff_eq.mpr heq⟩
          rw [hrest] at hmem; simp at hmem
        rw [genRowEval_cons, hqs0, add_zero]
      | cons _ _ => simp [hrest] at hfilt
    · rw [genRowEval_cons, ih hfilt (fun r hr hne ↦ hzero r (List.mem_cons_of_mem _ hr) hne),
        hzero q List.mem_cons_self (by simpa using hq), smul_zero, zero_add]

/-- Certificate bundle verifying that all weight-$w$ finite Euler sums are integer-linear
combinations (divided by `dAll`) of `fesGens w`. -/
structure FESWeightCert (w D H N K : ℕ) (dAll : ℤ) where
  /-- Column-index tree mapping `j < N` to a weight-$w$ signed composition. -/
  sTree : BinTree (List SignedIndex)
  /-- Sorted `(encodeSignedList s, idx)` lookup tree. -/
  cTree : BinTree (ℕ × ℕ)
  /-- Equation matrix `A` rows `0 .. N - 1`. -/
  aTree : BinTree IntRow
  /-- Upper-triangular Markowitz elimination rows `0 .. N - 1`. -/
  uTree : BinTree IntRow
  /-- Scaled integer coordinate vectors `X[j]` for column `j < N`. -/
  xTree : BinTree (List ℤ)
  /-- Inverse pivot ordering `rankTree[col] = step`. -/
  rankTree : BinTree ℕ
  /-- Pivot column map `pivTree[step] = pv`. -/
  pivTree : BinTree ℕ
  /-- Equation descriptor tree for rows `0 .. N - 1`. -/
  eqTree : BinTree EqDesc
  /-- Elimination step records `0 .. N - 1`. -/
  luTree : BinTree LUStep
  /-- Nonzero common denominator `dAll`. -/
  hdAll : dAll ≠ 0
  /-- Exact generator list length matching `fesGens w`. -/
  hK : (fesGens w).length = K
  /-- Every weight-$w$ signed composition appears in `sTree` at an index `< N`. -/
  hcov : ∀ s ∈ allSignedLists w, ∃ j < N, sTree.get [] D H j = s
  /-- Every row `r < N` of `aTree` comes from a valid generator or homogeneous relation. -/
  heq : ∀ r < N, checkEqIdx sTree cTree aTree eqTree D H N w K r = true
  /-- Every row `r < N` satisfies `A[r] · X = dAll · b_r`. -/
  hax : ∀ r < N, checkAXIdx aTree xTree D H w K r dAll = true
  /-- Rank bijection and `X[j].length = K` hold for all columns `j < N`. -/
  hrk : ∀ j < N, checkRankIdx rankTree pivTree xTree D H N K j = true
  /-- `(L, U)` elimination identity and pivot ordering hold for all steps `< N`. -/
  hlu : ∀ step < N, checkLUIdx aTree uTree rankTree pivTree luTree D H N step = true

lemma FESWeightCert.eval_xTree {w D H N K : ℕ} {dAll : ℤ} (C : FESWeightCert w D H N K dAll) :
    ∀ j < N, (dAll : ℚ) • finiteEulerSum (C.sTree.get [] D H j) =
      intVecEval (fesGens w) (C.xTree.get [] D H j) ∧ (C.xTree.get [] D H j).length = K := by
  let E : ℕ → KanekoZagierRing := fun j ↦
    (dAll : ℚ) • finiteEulerSum (C.sTree.get [] D H j) -
      intVecEval (fesGens w) (C.xTree.get [] D H j)
  have hxlen : ∀ j < N, (C.xTree.get [] D H j).length = K := fun j hj ↦ by
    have hr := C.hrk j hj
    simp only [checkRankIdx, Bool.and_eq_true, beq_iff_eq] at hr
    exact hr.2
  have ha_zero : ∀ r < N, genRowEval E (C.aTree.get [] D H r) = 0 := by
    intro r hr
    obtain ⟨hlt, hev⟩ := checkEqIdx_sound C.sTree C.cTree C.aTree C.eqTree D H N w K r C.hK
      (C.heq r hr)
    have hax := C.hax r hr
    rw [checkAXIdx_def, beq_iff_eq] at hax
    have hsplit : genRowEval E (C.aTree.get [] D H r) =
        (dAll : ℚ) • intRowEval C.sTree D H (C.aTree.get [] D H r) -
          genRowEval (fun j ↦ intVecEval (fesGens w) (C.xTree.get [] D H j))
            (C.aTree.get [] D H r) := by
      clear hev hax hlt hr
      induction (C.aTree.get [] D H r) with
      | nil => simp [genRowEval_nil, intRowEval_def]
      | cons p ps ih =>
        simp only [genRowEval_cons, intRowEval_def] at ih ⊢
        rw [ih]; dsimp only [E]; module
    have hdot := intVecEval_dotRowX (fesGens w) C.xTree D H N K C.hK hxlen
      (C.aTree.get [] D H r) hlt
    rw [hsplit, ← hdot, hax, intVecEval_map_mul, hev, sub_self]
  have hu_zero : ∀ step < N, genRowEval E (C.uTree.get [] D H step) = 0 := by
    intro step
    induction step using Nat.strong_induction_on with
    | ind step ih =>
      intro hstep
      have hlu := C.hlu step hstep
      dsimp only [checkLUIdx] at hlu
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
        decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hlu
      rcases hlu with ⟨⟨⟨⟨⟨⟨⟨hdi, _⟩, hbaseR⟩, _⟩, huterms⟩, _⟩, heq⟩, _⟩
      set s := C.luTree.get LUStep.default D H step
      set u := C.uTree.get [] D H step
      have heval_eq : genRowEval E (sparseIntScale s.di u) =
          genRowEval E (sumBalanced 7 (sparseIntScale s.m0 (C.aTree.get [] D H s.baseR) ::
            s.uterms.map fun p ↦ sparseIntScale p.c (C.uTree.get [] D H p.i))) :=
        congrArg (genRowEval E) heq.symm
      rw [genRowEval_sparseIntScale, genRowEval_sumBalanced, List.map_cons, List.sum_cons,
        genRowEval_sparseIntScale, ha_zero s.baseR hbaseR, smul_zero, zero_add] at heval_eq
      have htail0 : ((s.uterms.map fun p ↦
          sparseIntScale p.c (C.uTree.get [] D H p.i)).map (genRowEval E)).sum = 0 := by
        rw [List.map_map]
        refine List.sum_eq_zero fun x hx ↦ ?_
        rw [List.mem_map] at hx
        rcases hx with ⟨p, hp, rfl⟩
        have hpi : p.i < step := huterms p hp
        dsimp only [Function.comp_apply]
        rw [genRowEval_sparseIntScale, ih p.i hpi (lt_trans hpi hstep), smul_zero]
      rw [htail0] at heval_eq
      have hdiq : (s.di : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdi
      have hmul := congrArg ((s.di : ℚ)⁻¹ • ·) heval_eq
      rwa [smul_smul, inv_mul_cancel₀ hdiq, one_smul, smul_zero] at hmul
  have hback : ∀ k : ℕ, ∀ j < N, N - k ≤ C.rankTree.get 0 D H j → E j = 0 := by
    intro k; induction k with
    | zero =>
      intro j hj hge
      have hr := C.hrk j hj
      simp only [checkRankIdx, Bool.and_eq_true, decide_eq_true_eq] at hr
      omega
    | succ k ih =>
      intro j hj hge
      by_cases hgt : N - k ≤ C.rankTree.get 0 D H j
      · exact ih j hj hgt
      · have hkN : k < N := by by_contra hle; simp at hle; omega
        set step := N - (k + 1)
        have hstepN : step < N := by omega
        have hrank_eq : C.rankTree.get 0 D H j = step := by omega
        have hrkj := C.hrk j hj
        simp only [checkRankIdx, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrkj
        have hlu := C.hlu step hstepN
        dsimp only [checkLUIdx] at hlu
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
          decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hlu
        rcases hlu with ⟨⟨⟨⟨⟨⟨⟨_, hpv⟩, _⟩, hpiv_eq⟩, _⟩, hu_lt⟩, _⟩, hmatch⟩
        set s := C.luTree.get LUStep.default D H step
        set u := C.uTree.get [] D H step
        have hj_pv : j = s.pv := by
          have := hrkj.1.2
          rw [hrank_eq, hpiv_eq] at this
          exact this.symm
        subst hj_pv
        cases hfilt : u.filter fun p ↦ p.i == s.pv with
        | nil => simp [hfilt] at hmatch
        | cons p₀ rest =>
          cases rest with
          | cons _ _ => simp [hfilt] at hmatch
          | nil =>
            simp only [hfilt, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
              ne_eq, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hmatch
            have hp₀_pv : p₀.i = s.pv := by
              have hmem := List.mem_filter.mp (hfilt ▸ List.mem_cons_self)
              exact beq_iff_eq.mp hmem.2
            have hu_eval := genRowEval_eq_single_of_filter E s.pv hfilt fun q hq hqne ↦ by
              have hqlt : q.i < N := hu_lt q hq
              have hqr : step < C.rankTree.get 0 D H q.i := (hmatch.2 q hq).resolve_left hqne
              exact ih q.i hqlt (by omega)
            rw [hu_zero step hstepN] at hu_eval
            have hc0 : (p₀.c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hmatch.1
            have hmul := congrArg ((p₀.c : ℚ)⁻¹ • ·) hu_eval.symm
            rw [smul_zero, smul_smul, inv_mul_cancel₀ hc0, one_smul, hp₀_pv] at hmul
            exact hmul
  intro j hj
  have he0 := hback N j hj (by simp)
  exact ⟨sub_eq_zero.mp he0, hxlen j hj⟩

lemma FESWeightCert.mem_fesGens_span {w D H N K : ℕ} {dAll : ℤ}
    (C : FESWeightCert w D H N K dAll) {s : List SignedIndex} (hs : SignedIndex.weight s = w) :
    finiteEulerSum s ∈ Submodule.span ℚ ({x | x ∈ fesGens w} : Set KanekoZagierRing) := by
  obtain ⟨j, hjN, hjs⟩ := C.hcov s (mem_allSignedLists_of_weight hs)
  have hev := (C.eval_xTree j hjN).1
  rw [hjs] at hev
  have hd : (dAll : ℚ) ≠ 0 := Int.cast_ne_zero.mpr C.hdAll
  have hmul := congrArg ((dAll : ℚ)⁻¹ • ·) hev
  rw [smul_smul, inv_mul_cancel₀ hd, one_smul] at hmul
  rw [hmul]
  exact Submodule.smul_mem _ _ (intVecEval_mem_span (fesGens w) _)

lemma FESWeightCert.fesSubspace_le {w D H N K : ℕ} {dAll : ℤ}
    (C : FESWeightCert w D H N K dAll) :
    fesSubspace w ≤ Submodule.span ℚ ({x | x ∈ fesGens w} : Set KanekoZagierRing) := by
  refine Submodule.span_le.mpr fun x ⟨s, hs, hx⟩ ↦ ?_
  rw [← hx]; exact C.mem_fesGens_span hs

/-- Evaluates an `IntExpr` into a scaled `dAll • vec` coordinate vector using `xTree`. -/
def evalIntExprTerms (sTree : BinTree (List SignedIndex)) (cTree : BinTree (ℕ × ℕ))
    (xTree : BinTree (List ℤ)) (D H N : ℕ) : IntExpr → List ℤ → Option (List ℤ)
  | [], acc => some acc
  | (c, s) :: rest, acc =>
      match bsearchAux cTree (encodeSignedList s) D H D H 0 with
      | some idx =>
          if idx < N && sTree.get [] D H idx == s then
            let v := (xTree.get [] D H idx).map (c * ·)
            evalIntExprTerms sTree cTree xTree D H N rest (List.zipWith (· + ·) acc v)
          else none
      | none => none

/-- Evaluates an `IntExpr` into `xTree`-coordinates of length `K`. -/
def evalIntExprToVec (sTree : BinTree (List SignedIndex)) (cTree : BinTree (ℕ × ℕ))
    (xTree : BinTree (List ℤ)) (D H N K : ℕ) (e : IntExpr) : Option (List ℤ) :=
  evalIntExprTerms sTree cTree xTree D H N e (List.replicate K 0)

private lemma evalIntExprTerms_sound {w D H N K : ℕ} {dAll : ℤ}
    (C : FESWeightCert w D H N K dAll) :
    ∀ (e : IntExpr) (acc res : List ℤ),
      evalIntExprTerms C.sTree C.cTree C.xTree D H N e acc = some res →
      acc.length = K →
      res.length = K ∧
        intVecEval (fesGens w) res =
          intVecEval (fesGens w) acc + (dAll : ℚ) • intExprEval e
  | [], acc, res, h, hacc => by
      dsimp only [evalIntExprTerms] at h; cases h
      exact ⟨hacc, by simp [intExprEval]⟩
  | (c, s) :: rest, acc, res, h, hacc => by
      dsimp only [evalIntExprTerms] at h
      cases hb : bsearchAux C.cTree (encodeSignedList s) D H D H 0 with
      | none => simp [hb] at h
      | some idx =>
        simp only [hb] at h
        split_ifs at h with hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        obtain ⟨hev_j, hxlen_j⟩ := C.eval_xTree idx hchk.1
        rw [hchk.2] at hev_j
        have hlen_v : ((C.xTree.get [] D H idx).map (c * ·)).length = K := by
          simpa using hxlen_j
        have hlen_add : (List.zipWith (· + ·) acc
            ((C.xTree.get [] D H idx).map (c * ·))).length = K := by
          rw [List.length_zipWith, hacc, hlen_v, min_self]
        obtain ⟨hres_len, hres_ev⟩ :=
          evalIntExprTerms_sound C rest _ res h hlen_add
        refine ⟨hres_len, ?_⟩
        rw [hres_ev, intVecEval_add (fesGens w) (by rw [hacc, hlen_v]),
          intVecEval_map_mul_left, ← hev_j, intExprEval_cons]
        module

lemma evalIntExprToVec_sound {w D H N K : ℕ} {dAll : ℤ} (C : FESWeightCert w D H N K dAll)
    (e : IntExpr) {v : List ℤ}
    (hv : evalIntExprToVec C.sTree C.cTree C.xTree D H N K e = some v) :
    v.length = K ∧ (dAll : ℚ) • intExprEval e = intVecEval (fesGens w) v := by
  obtain ⟨hvlen, hev⟩ := evalIntExprTerms_sound C e _ v hv (by simp)
  refine ⟨hvlen, ?_⟩
  rw [hev, ← C.hK, intVecEval_zeroVec, zero_add]

/-- Lists all boolean sign patterns of length `d`. -/
def allBoolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | d + 1 => (allBoolLists d).map (false :: ·) ++ (allBoolLists d).map (true :: ·)

/-- Integer parity-sign coefficient in the FMTV sign-sum expansion. -/
def tSignIntWeight (d : ℕ) (bs : List Bool) : ℤ :=
  (bs.zipIdx.map fun (b, j) ↦
    if (d - 1 - j) % 2 = 0 then (if b then (-1 : ℤ) else 1) else 1).prod

/-- Applies a boolean sign pattern to a positive composition. -/
def signedListOfBoolListCert : List ℕ+ → List Bool → List SignedIndex
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (if b then .neg a else .pos a) :: signedListOfBoolListCert as bs

/-- Scaled pure-`ℤ` sign-sum expansion satisfying
`intExprEval (fmtvSignIntExpr s) = (2 ^ s.length : ℚ) • finiteMultipleT (s.map PNat.val)`. -/
def fmtvSignIntExpr (s : List ℕ+) : IntExpr :=
  (allBoolLists s.length).map fun bs ↦
    (tSignIntWeight s.length bs, signedListOfBoolListCert s bs)

private lemma tSignIntWeight_ofFn {d : ℕ} (σ : Fin d → Bool) :
    (tSignIntWeight d (List.ofFn σ) : ℚ) = tSignWeight σ := by
  rw [tSignWeight_def]; dsimp only [tSignIntWeight]
  have haux : ∀ (n k : ℕ) (f : Fin n → Bool),
      ((List.ofFn f).zipIdx k).map (fun (b, j) ↦
        if (d - 1 - j) % 2 = 0 then (if b then (-1 : ℤ) else 1) else 1) =
      List.ofFn fun i : Fin n ↦
        if (d - 1 - (k + i.1)) % 2 = 0 then (if f i then (-1 : ℤ) else 1) else 1 := by
    intro n; induction n with
    | zero => intro k f; simp
    | succ n ih =>
      intro k f
      rw [List.ofFn_succ, List.zipIdx_cons, List.map_cons, List.ofFn_succ]
      congr 1
      rw [ih (k + 1) (fun i ↦ f i.succ)]
      apply congrArg List.ofFn
      funext i
      have hi : k + 1 + i.1 = k + i.succ.1 := by simp only [Fin.val_succ]; omega
      rw [hi]
  rw [haux d 0 σ, List.prod_ofFn, Int.cast_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hpar : (d - 1 - j.1) % 2 = 0 <;> cases σ j <;> simp [hpar]

private lemma signedListOfBoolListCert_ofFn (s : List ℕ+) (σ : Fin s.length → Bool) :
    signedListOfBoolListCert s (List.ofFn σ) = signedListOfSigns s σ := by
  rw [signedListOfSigns_def]
  induction s with
  | nil => simp [signedListOfBoolListCert]
  | cons a as ih =>
    rw [List.ofFn_succ, signedListOfBoolListCert, List.ofFn_succ]
    congr 1
    exact ih (fun j ↦ σ j.succ)

lemma intExprEval_fmtvSignIntExpr (s : List ℕ+) :
    intExprEval (fmtvSignIntExpr s) =
      ((2 : ℚ) ^ s.length) • finiteMultipleT (s.map PNat.val) := by
  rw [finiteMultipleT_eq_sum_signs, smul_smul]
  have hpow : (2 : ℚ) ^ s.length * (1 / (2 : ℚ) ^ s.length) = 1 := by
    field_simp
  rw [hpow, one_smul]
  dsimp only [fmtvSignIntExpr]
  rw [intExprEval_def, List.map_map]
  have hsum : ∀ (d : ℕ) (g : List Bool → KanekoZagierRing),
      ((allBoolLists d).map g).sum = ∑ σ : Fin d → Bool, g (List.ofFn σ) := by
    intro d; induction d with
    | zero =>
      intro g
      simp only [allBoolLists, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have huniq : (∑ σ : Fin 0 → Bool, g (List.ofFn σ)) = g (List.ofFn default) :=
        Finset.sum_eq_single default (fun σ _ hne ↦ absurd (Subsingleton.elim σ default) hne)
          (fun h ↦ absurd (Finset.mem_univ _) h)
      rw [huniq]; rfl
    | succ d ih =>
      intro g
      simp only [allBoolLists, List.map_append, List.map_map, Function.comp_def, List.sum_append]
      rw [ih (fun bs ↦ g (false :: bs)), ih (fun bs ↦ g (true :: bs))]
      have heq : (∑ σ : Fin (d + 1) → Bool, g (List.ofFn σ)) =
          ∑ p : Bool × (Fin d → Bool), g (p.1 :: List.ofFn p.2) := by
        refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) ↦ Bool)).symm _ _ fun σ ↦ ?_
        rw [List.ofFn_succ]; rfl
      rw [heq, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rw [hsum s.length]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [tSignIntWeight_ofFn, signedListOfBoolListCert_ofFn]

/-- Integer matrix-vector multiplication helper `∑_k coeff[k] • rows[k]` starting from zero. -/
def intVecLinComb (K : ℕ) (coeffs : List ℤ) (rows : List (List ℤ)) : List ℤ :=
  (List.zipWith (fun c r ↦ r.map (c * ·)) coeffs rows).foldl
    (List.zipWith (· + ·)) (List.replicate K 0)

private lemma foldl_zipWith_add_mem_span {gens : List KanekoZagierRing} {K : ℕ}
    {S : Submodule ℚ KanekoZagierRing} :
    ∀ (vs : List (List ℤ)) (acc : List ℤ),
      (∀ v ∈ vs, v.length = K ∧ intVecEval gens v ∈ S) →
      acc.length = K → intVecEval gens acc ∈ S →
      intVecEval gens (vs.foldl (List.zipWith (· + ·)) acc) ∈ S
  | [], acc, _, _, hmem => hmem
  | v :: vs, acc, hvs, hlen, hmem => by
      obtain ⟨hv_len, hv_mem⟩ := hvs v List.mem_cons_self
      have hlen_add : (List.zipWith (· + ·) acc v).length = K := by
        rw [List.length_zipWith, hlen, hv_len, min_self]
      have hmem_add : intVecEval gens (List.zipWith (· + ·) acc v) ∈ S := by
        rw [intVecEval_add gens (hlen.trans hv_len.symm)]
        exact S.add_mem hmem hv_mem
      exact foldl_zipWith_add_mem_span vs _ (fun w hw ↦ hvs w (List.mem_cons_of_mem _ hw))
        hlen_add hmem_add

lemma intVecEval_intVecLinComb_mem_span (gens : List KanekoZagierRing) (K : ℕ)
    (hK : gens.length = K) (rows : List (List ℤ)) (hrows : ∀ r ∈ rows, r.length = K)
    (coeffs : List ℤ) :
    intVecEval gens (intVecLinComb K coeffs rows) ∈
      Submodule.span ℚ ({x | x ∈ rows.map (intVecEval gens)} : Set KanekoZagierRing) := by
  dsimp only [intVecLinComb]
  refine foldl_zipWith_add_mem_span (K := K) _ _ ?_ (List.length_replicate ..) (by
    rw [← hK, intVecEval_zeroVec]; exact Submodule.zero_mem _)
  intro v hv
  have hmem : ∀ (cs : List ℤ) (rs : List (List ℤ)),
      (∀ r ∈ rs, r.length = K) →
      (∀ r ∈ rs, intVecEval gens r ∈
        Submodule.span ℚ ({x | x ∈ rows.map (intVecEval gens)} : Set KanekoZagierRing)) →
      ∀ w ∈ List.zipWith (fun c r ↦ r.map (c * ·)) cs rs,
        w.length = K ∧ intVecEval gens w ∈
          Submodule.span ℚ ({x | x ∈ rows.map (intVecEval gens)} : Set KanekoZagierRing) := by
    intro cs; induction cs with
    | nil => intro rs _ _ w hw; simp at hw
    | cons c cs ih =>
      intro rs hrs_len hrs_mem w hw
      cases rs with
      | nil => simp at hw
      | cons r rs =>
        simp only [List.zipWith_cons_cons, List.mem_cons] at hw
        rcases hw with rfl | htail
        · refine ⟨by simpa using hrs_len r List.mem_cons_self, ?_⟩
          rw [intVecEval_map_mul_left]
          exact Submodule.smul_mem _ _ (hrs_mem r List.mem_cons_self)
        · exact ih rs (fun q hq ↦ hrs_len q (List.mem_cons_of_mem _ hq))
            (fun q hq ↦ hrs_mem q (List.mem_cons_of_mem _ hq)) w htail
  refine hmem coeffs rows hrows (fun r hr ↦ Submodule.subset_span ?_) v hv
  exact List.mem_map.mpr ⟨r, hr, rfl⟩

/-- Checks that each vector in `targets` is an integer linear combination of `basis` rows
up to a nonzero scaling denominator recorded in `witnesses`. -/
def checkIntVecSpanSub (K : ℕ) (targets basis : List (List ℤ))
    (witnesses : List (ℤ × List ℤ)) : Bool :=
  (targets.length == witnesses.length) &&
    ((targets.zip witnesses).all fun (t, d, coeffs) ↦
      !(d == 0) && (t.map (d * ·) == intVecLinComb K coeffs basis))

lemma span_le_of_checkIntVecSpanSub (gens : List KanekoZagierRing) (K : ℕ) (hK : gens.length = K)
    {targets basis : List (List ℤ)} (hbasis : ∀ b ∈ basis, b.length = K)
    {witnesses : List (ℤ × List ℤ)}
    (hchk : checkIntVecSpanSub K targets basis witnesses = true) :
    Submodule.span ℚ ({x | x ∈ targets.map (intVecEval gens)} : Set KanekoZagierRing) ≤
      Submodule.span ℚ ({x | x ∈ basis.map (intVecEval gens)} : Set KanekoZagierRing) := by
  dsimp only [checkIntVecSpanSub] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne,
    List.all_eq_true] at hchk
  rcases hchk with ⟨hlen, hall⟩
  refine Submodule.span_le.mpr fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, List.mem_map] at hx
  rcases hx with ⟨t, ht, rfl⟩
  rw [List.mem_iff_getElem] at ht
  obtain ⟨idx, hidx, rfl⟩ := ht
  have hidx_w : idx < witnesses.length := hlen ▸ hidx
  have hmem_zip : (targets[idx], witnesses[idx]) ∈ targets.zip witnesses := by
    rw [List.mem_iff_getElem]
    refine ⟨idx, by simp [hidx, hidx_w], ?_⟩
    simp [List.getElem_zip]
  obtain ⟨hd0, heq⟩ := hall _ hmem_zip
  have hmem_comb := intVecEval_intVecLinComb_mem_span gens K hK basis hbasis (witnesses[idx]).2
  rw [← heq, intVecEval_map_mul_left] at hmem_comb
  have hdq : ((witnesses[idx]).1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd0
  have hres := Submodule.smul_mem _ ((witnesses[idx]).1 : ℚ)⁻¹ hmem_comb
  rwa [smul_smul, inv_mul_cancel₀ hdq, one_smul] at hres

end IntegerCertificateEvaluation

end Papers.arxiv_2403_18075
