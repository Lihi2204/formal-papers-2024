module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Agarwala, Guy Even, "A Space Lower
   Bound for Approximate Membership with Duplicate Insertions or Deletions of Nonelements",
   arXiv:2412.19249, https://arxiv.org/abs/2412.19249. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19249.OperationReductions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Witness-Based Filters, Sticky False Positives, and Reduction `σ(F)`

This module formalizes the remaining definitions and lemmas of Sections 4.1–4.2
(`main.tex:549-626`) of Agarwala and Even (`arXiv:2412.19249`):

- **Definition `def:witness-based` & Claim `claim:witness-based`** (`main.tex:549-566`):
  - Literal insertion-only witness definition (`IsInsertWitnessBased`) and transform
    (`toInsertWitnessBased`), plus a counterexample (`insertWitnessTransform_not_valid`)
    showing that the literal insertion-only transform fails completeness on an exact zero-error
    dynamic filter for all `u ≥ 2, n ≥ 1`.
  - Sharp repair (`IsReachWitnessBased`, `toReachWitnessBased`): defining witnesses via reachable
    valid operation sequences preserves completeness, soundness
    (`Y(F*, r, some m) ⊆ Y(F, r, some m)`), failure probability, and space.
- **Lemma `lemma:false positives`** (`main.tex:576-588`): Sticky False-Positives Lemma, proved both
  for literal `IsInsertWitnessBased` filters and for repaired `IsReachWitnessBased` filters.
- **Definition `def:reduction` & Lemma `lemma:reduction`** (`main.tex:590-626`): construction of
  the N-static filter `toNStaticFilter` (`σ(F)`) with `pFail' = 2 * n * pFail`, `epsNeg = epsPos`,
  and `space = 2 * F.space`.

## Main definitions

* `Papers.arxiv_2412_19249.DynamicFilter.IsInsertWitnessBased`,
  `Papers.arxiv_2412_19249.DynamicFilter.toInsertWitnessBased`: literal Definition
  `def:witness-based` and Claim `claim:witness-based` transform.
* `Papers.arxiv_2412_19249.DynamicFilter.IsReachWitnessBased`,
  `Papers.arxiv_2412_19249.DynamicFilter.toReachWitnessBased`: repaired reachability-witness
  definition and transform.
* `Papers.arxiv_2412_19249.DynamicFilter.toNStaticFilter`: Definition `def:reduction` (`σ(F)`).

## Main results

* `Papers.arxiv_2412_19249.insertWitnessTransform_not_valid`: counterexample to literal Claim
  `claim:witness-based`.
* `Papers.arxiv_2412_19249.DynamicFilter.toReachWitnessBased_isValidOnSeqClass`: repaired Claim
  `claim:witness-based`.
* `Papers.arxiv_2412_19249.sticky_false_positives`,
  `Papers.arxiv_2412_19249.sticky_false_positives_of_insertWitnessBased`: Lemma
  `lemma:false positives`.
* `Papers.arxiv_2412_19249.toNStaticFilter_isNStatic`: Lemma `lemma:reduction`.
-/

public section

namespace Papers.arxiv_2412_19249

open Cslib

/-! ### Definition `def:witness-based` & Claim `claim:witness-based` (`main.tex:549-566`) -/

/-- Literal Definition `def:witness-based` (`main.tex:549-557`): `x ∈ Y(F, r, M)` iff there
exists a dataset `S ⊆ [u]` of cardinality `n` with `x ∈ S` and `M(F, r, +S) = M`. -/
def DynamicFilter.IsInsertWitnessBased {u : ℕ} (F : DynamicFilter u) (n : ℕ) : Prop :=
  ∀ (r : BitString F.randLen) (M : Option (BitString F.space)) (x : Fin u),
    x ∈ F.yesSet r M ↔
      ∃ S : Finset (Fin u), S.card = n ∧ x ∈ S ∧ F.stateInsert r S = M

/-- Literal query-replacement transform described in the proof of Claim `claim:witness-based`
(`main.tex:562-565`). -/
@[expose] noncomputable def DynamicFilter.toInsertWitnessBased {u : ℕ} (F : DynamicFilter u)
    (n : ℕ) : DynamicFilter u where
  randLen := F.randLen
  space := F.space
  init := F.init
  ins := F.ins
  del := F.del
  query r M x :=
    ((F.query r M x).1,
      @decide (∃ S : Finset (Fin u), S.card = n ∧ x ∈ S ∧ F.stateInsert r S = M)
        (Classical.propDecidable _))

/-- Counterexample to literal Claim `claim:witness-based` (`main.tex:559-565`) under literal
Definition `def:witness-based`: for every `u ≥ 2` and `n ≥ 1`, there exists an exact zero-error
dynamic filter `F ∈ F_dynamic(u, n, 0, 0)` whose literal insertion-only witness transform
`F.toInsertWitnessBased n` violates completeness (hence is not in `F_dynamic(u, n, pFail, epsPos)`
for any `pFail, epsPos`). -/
theorem insertWitnessTransform_not_valid {u n : ℕ} (hu : 2 ≤ u) (hn : 1 ≤ n) :
    ∃ F : DynamicFilter u,
      F.IsDynamicFilter n 0 0 ∧
      ∀ pFail epsPos : ℝ, ¬(F.toInsertWitnessBased n).IsDynamicFilter n pFail epsPos := by
  let F : DynamicFilter u :=
    { randLen := 0
      space := u + 1
      init := fun _ ↦ some (fun _ ↦ false)
      ins := fun _ M x ↦ M.map fun m i ↦ if i.1 = x.1 then true else m i
      del := fun _ M x ↦
        M.map fun m i ↦ if i.1 = x.1 then false else if i.1 = u then true else m i
      query := fun _ M x ↦
        match M with
        | none => (none, true)
        | some m => (some m, m ⟨x.1, by omega⟩) }
  have hinv : ∀ (r : BitString 0) (ops : List (Op u)), ops.head? = some .init →
      ∃ m : BitString (u + 1), F.stateAfter r ops = some m ∧
        ∀ x : Fin u, m ⟨x.1, by omega⟩ = decide (x ∈ datasetAfter ops) := by
    intro r ops hhead
    cases ops with
    | nil => simp at hhead
    | cons o rest =>
      have ho : o = .init := Option.some.inj hhead
      subst ho
      suffices h : ∀ (S : Finset (Fin u)) (m : BitString (u + 1)),
          (∀ x : Fin u, m ⟨x.1, by omega⟩ = decide (x ∈ S)) →
          ∀ l : List (Op u), ∃ m' : BitString (u + 1),
            F.stateAfterFrom r (some m) l = some m' ∧
            ∀ x : Fin u, m' ⟨x.1, by omega⟩ = decide (x ∈ datasetAfterFrom S l) by
        exact h ∅ (fun _ ↦ false) (fun x ↦ by simp) rest
      intro S m hm l
      induction l generalizing S m with
      | nil => exact ⟨m, rfl, hm⟩
      | cons op xs ih =>
        cases op with
        | init => exact ih ∅ (fun _ ↦ false) (fun x ↦ by simp)
        | insert y =>
          refine ih (insert y S) (fun i ↦ if i.1 = y.1 then true else m i) (fun x ↦ ?_)
          by_cases hxy : x = y
          · subst hxy; simp
          · have hne : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
            simp [hne, hxy, hm x]
        | delete y =>
          refine ih (S.erase y)
            (fun i ↦ if i.1 = y.1 then false else if i.1 = u then true else m i) (fun x ↦ ?_)
          have hxu : x.1 ≠ u := by omega
          by_cases hxy : x = y
          · subst hxy; simp
          · have hne : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
            simp [hne, hxu, hxy, hm x]
        | query y => exact ih S m hm
  have hvalid : F.IsDynamicFilter n 0 0 := by
    rw [DynamicFilter.isDynamicFilter_iff]
    refine ⟨le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ops _ t hop r
      rw [F.stateAt_eq_stepState r hop, DynamicFilter.stepState_init]
      simp [F]
    · intro ops _ t op hop hne r hprev
      rw [F.stateAt_eq_stepState r hop, hprev]
      cases op with
      | init => exact absurd rfl hne
      | insert _ => rfl
      | delete _ => rfl
      | query _ => rfl
    · intro ops hops t x _
      refine (condProb_le_iff _ _ _).mpr ?_
      have hzero : unifProb (fun r ↦ F.stateAt r ops t = none ∧ F.stateBefore r ops t ≠ none) =
          0 := by
        rw [unifProb_eq_zero_iff]
        intro r ⟨hfin, _⟩
        obtain ⟨m, hm, _⟩ := hinv r (ops.take (t + 1)) (hops.take_succ t).head_init
        exact absurd (hm.symm.trans hfin) (by simp)
      rw [hzero, zero_mul]
    · intro ops hops t x _
      refine (condProb_le_iff _ _ _).mpr ?_
      have hzero : unifProb (fun r ↦ F.stateAt r ops t = none ∧ F.stateBefore r ops t ≠ none) =
          0 := by
        rw [unifProb_eq_zero_iff]
        intro r ⟨hfin, _⟩
        obtain ⟨m, hm, _⟩ := hinv r (ops.take (t + 1)) (hops.take_succ t).head_init
        exact absurd (hm.symm.trans hfin) (by simp)
      rw [hzero, zero_mul]
    · intro ops hops t x _ r _
      obtain ⟨m, hm, _⟩ := hinv r (ops.take (t + 1)) (hops.take_succ t).head_init
      rw [DynamicFilter.stateAt_eq_stateAfter_take, hm]; simp
    · intro ops hops t x hop r hcond
      cases t with
      | zero =>
        have h0 := hops.getElem?_zero
        rw [h0] at hop
        exact nomatch hop
      | succ t' =>
        obtain ⟨m, hm, hmem⟩ := hinv r (ops.take (t' + 1)) (hops.take_succ t').head_init
        have hds : datasetAt ops (t' + 1) = datasetBefore ops (t' + 1) := by
          rw [datasetAt_eq_stepDataset hop, stepDataset_query]
        rw [DynamicFilter.queryAnsAt_eq, DynamicFilter.stateBefore_eq_stateAfter_take, hm]
        rcases hcond with hx | hnone
        · rw [hds, datasetBefore_eq_datasetAfter_take] at hx
          change m ⟨x.1, by omega⟩ = true
          rw [hmem x, decide_eq_true hx]
        · rw [DynamicFilter.stateBefore_eq_stateAfter_take, hm] at hnone
          exact nomatch hnone
    · intro ops hops t x hop hx
      refine (condProb_le_iff _ _ _).mpr ?_
      cases t with
      | zero =>
        have h0 := hops.getElem?_zero
        rw [h0] at hop
        exact nomatch hop
      | succ t' =>
        have hzero : unifProb (fun r ↦ F.queryAnsAt r ops (t' + 1) x = true ∧
            F.stateBefore r ops (t' + 1) ≠ none) = 0 := by
          rw [unifProb_eq_zero_iff]
          intro r ⟨hq, _⟩
          obtain ⟨m, hm, hmem⟩ := hinv r (ops.take (t' + 1)) (hops.take_succ t').head_init
          have hds : datasetAt ops (t' + 1) = datasetBefore ops (t' + 1) := by
            rw [datasetAt_eq_stepDataset hop, stepDataset_query]
          rw [DynamicFilter.queryAnsAt_eq, DynamicFilter.stateBefore_eq_stateAfter_take, hm] at hq
          change m ⟨x.1, by omega⟩ = true at hq
          rw [hmem x, decide_eq_true_iff] at hq
          exact hx (hds ▸ hq)
        rw [hzero, zero_mul]
  refine ⟨F, hvalid, ?_⟩
  intro pFail epsPos hFstar
  rw [DynamicFilter.isDynamicFilter_iff] at hFstar
  have hins_flag : ∀ (r : BitString 0) (S : Finset (Fin u)),
      ∃ m : BitString (u + 1), F.stateInsert r S = some m ∧ m ⟨u, Nat.lt_succ_self u⟩ = false := by
    intro r S
    suffices h : ∀ (m : BitString (u + 1)), m ⟨u, Nat.lt_succ_self u⟩ = false →
        ∀ l : List (Fin u), ∃ m' : BitString (u + 1),
          F.stateAfterFrom r (some m) (l.map Op.insert) = some m' ∧
          m' ⟨u, Nat.lt_succ_self u⟩ = false by
      exact h (fun _ ↦ false) rfl (S.sort (· ≤ ·))
    intro m hm l
    induction l generalizing m with
    | nil => exact ⟨m, rfl, hm⟩
    | cons y ys ih =>
      refine ih (fun i ↦ if i.1 = y.1 then true else m i) ?_
      have hyu : u ≠ y.1 := by omega
      simp [hyu, hm]
  let x0 : Fin u := ⟨0, by omega⟩
  let x1 : Fin u := ⟨1, by omega⟩
  have hne01 : x0 ≠ x1 := by
    intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let ops : List (Op u) := [.init, .insert x0, .delete x1, .query x0]
  have hds2 : datasetAfter (ops.take 2) = {x0} := by simp [ops]
  have hds3 : datasetAfter (ops.take 3) = {x0} := by
    simp [ops, Finset.erase_eq_of_notMem (by simp [hne01.symm] : x1 ∉ ({x0} : Finset (Fin u)))]
  have hds4 : datasetAfter (ops.take 4) = {x0} := by
    simp [ops, Finset.erase_eq_of_notMem (by simp [hne01.symm] : x1 ∉ ({x0} : Finset (Fin u)))]
  have hops : IsUNSeq u n ops := by
    refine ⟨rfl, fun t ↦ ?_⟩
    rcases t with _ | _ | _ | _ | t
    · simp [ops]
    · simp [ops]
    · rw [hds2]; simpa using hn
    · rw [hds3]; simpa using hn
    · have htake : ops.take (t + 4) = ops.take 4 := by simp [ops]
      rw [htake, hds4]; simpa using hn
  let r0 : BitString 0 := fun i ↦ Fin.elim0 i
  have hcomp := hFstar.completeness ops hops 3 x0 rfl r0
  have hx0_mem : x0 ∈ datasetAt ops 3 := by
    rw [datasetAt_eq_datasetAfter_take, hds4]; simp
  have htrue : (F.toInsertWitnessBased n).queryAnsAt r0 ops 3 x0 = true :=
    hcomp (Or.inl hx0_mem)
  have hst3 : (F.toInsertWitnessBased n).stateBefore r0 ops 3 =
      some (fun i : Fin (u + 1) ↦
        if i.1 = x1.1 then false
        else if i.1 = u then true
        else if i.1 = x0.1 then true
        else false) :=
    rfl
  change ((F.toInsertWitnessBased n).query r0
      ((F.toInsertWitnessBased n).stateBefore r0 ops 3) x0).2 = true at htrue
  rw [hst3] at htrue
  dsimp only [DynamicFilter.toInsertWitnessBased] at htrue
  have htrue' := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp htrue
  rcases htrue' with ⟨S, _, _, hEq⟩
  obtain ⟨m, hm, hflag⟩ := hins_flag r0 S
  rw [hm] at hEq
  have hm_eq := Option.some.inj hEq
  have hbit := congrFun hm_eq ⟨u, Nat.lt_succ_self u⟩
  have hux1 : u ≠ x1.1 := by omega
  simp [hux1, hflag] at hbit

/-- Repaired Definition `def:witness-based` (reachability-witness-based filter):
for every `r`, state `M`, and `x ∈ [u]`, `x ∈ Y(F, r, M)` iff `M = fail` or there exists a valid
operation sequence `ops` (in `SeqClass`) terminating in state `M` with `x ∈ datasetAfter ops`. -/
def DynamicFilter.IsReachWitnessBased {u : ℕ} (F : DynamicFilter u)
    (SeqClass : List (Op u) → Prop) : Prop :=
  ∀ (r : BitString F.randLen) (M : Option (BitString F.space)) (x : Fin u),
    x ∈ F.yesSet r M ↔
      M = none ∨ ∃ ops : List (Op u), SeqClass ops ∧ F.stateAfter r ops = M ∧ x ∈ datasetAfter ops

/-- Repaired Claim `claim:witness-based` transformation: preserves `randLen`, `space`, `init`,
`ins`, `del`, and the next state of `query`, while replacing the query answer bit by the
reachability-witness predicate. -/
@[expose] noncomputable def DynamicFilter.toReachWitnessBased {u : ℕ} (F : DynamicFilter u)
    (SeqClass : List (Op u) → Prop) : DynamicFilter u where
  randLen := F.randLen
  space := F.space
  init := F.init
  ins := F.ins
  del := F.del
  query r M x :=
    ((F.query r M x).1,
      @decide (M = none ∨
        ∃ ops : List (Op u), SeqClass ops ∧ F.stateAfter r ops = M ∧ x ∈ datasetAfter ops)
        (Classical.propDecidable _))

/-- `toReachWitnessBased` preserves filter space. -/
@[simp] theorem DynamicFilter.toReachWitnessBased_space {u : ℕ} (F : DynamicFilter u)
    (SeqClass : List (Op u) → Prop) :
    (F.toReachWitnessBased SeqClass).space = F.space := by
  unfold toReachWitnessBased; rfl

/-- `toReachWitnessBased` produces the exact same state sequence as `F` on every input. -/
theorem DynamicFilter.stateAfterFrom_toReachWitnessBased {u : ℕ} (F : DynamicFilter u)
    (SeqClass : List (Op u) → Prop) (r : BitString F.randLen)
    (M : Option (BitString F.space)) (ops : List (Op u)) :
    (F.toReachWitnessBased SeqClass).stateAfterFrom r M ops = F.stateAfterFrom r M ops := by
  induction ops generalizing M with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> exact ih _

/-- `toReachWitnessBased` has identical `stateAfter` to `F`. -/
theorem DynamicFilter.stateAfter_toReachWitnessBased {u : ℕ} (F : DynamicFilter u)
    (SeqClass : List (Op u) → Prop) (r : BitString F.randLen) (ops : List (Op u)) :
    (F.toReachWitnessBased SeqClass).stateAfter r ops = F.stateAfter r ops :=
  F.stateAfterFrom_toReachWitnessBased SeqClass r none ops

/-- `F.toReachWitnessBased SeqClass` satisfies `IsReachWitnessBased SeqClass`. -/
theorem DynamicFilter.toReachWitnessBased_isReachWitnessBased {u : ℕ} (F : DynamicFilter u)
    (SeqClass : List (Op u) → Prop) :
    (F.toReachWitnessBased SeqClass).IsReachWitnessBased SeqClass := by
  classical
  intro r M x
  rw [mem_yesSet_iff]
  change @decide (M = none ∨
      ∃ ops, SeqClass ops ∧ F.stateAfter r ops = M ∧ x ∈ datasetAfter ops)
      (Classical.propDecidable _) = true ↔ _
  rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
  constructor
  · rintro (hnone | ⟨ops, hops, hst, hxds⟩)
    · exact Or.inl hnone
    · exact Or.inr ⟨ops, hops, (F.stateAfter_toReachWitnessBased SeqClass r ops).trans hst, hxds⟩
  · rintro (hnone | ⟨ops, hops, hst, hxds⟩)
    · exact Or.inl hnone
    · exact Or.inr ⟨ops, hops, (F.stateAfter_toReachWitnessBased SeqClass r ops).symm.trans hst,
        hxds⟩

/-- Inclusion `Y(F*, r, some m) ⊆ Y(F, r, some m)` (`main.tex:566`) for every non-fail state. -/
theorem DynamicFilter.yesSet_toReachWitnessBased_subset {u : ℕ} {F : DynamicFilter u}
    {SeqClass : List (Op u) → Prop} {pFail epsPos : ℝ}
    (hF : F.IsValidOnSeqClass SeqClass pFail epsPos)
    (hQueryClosed : ∀ ops x, SeqClass ops → SeqClass (ops ++ [.query x]))
    (r : BitString F.randLen) (m : BitString F.space) :
    (F.toReachWitnessBased SeqClass).yesSet r (some m) ⊆ F.yesSet r (some m) := by
  intro x hx
  have hx' := (F.toReachWitnessBased_isReachWitnessBased SeqClass r (some m) x).mp hx
  rcases hx' with hnone | ⟨ops, hops, hst, hxds⟩
  · exact nomatch hnone
  · have hst' : F.stateAfter r ops = some m :=
      (F.stateAfter_toReachWitnessBased SeqClass r ops).symm.trans hst
    have hqops : SeqClass (ops ++ [.query x]) := hQueryClosed ops x hops
    have hget : (ops ++ [.query x])[ops.length]? = some (.query x) := by simp
    have hds : datasetAt (ops ++ [.query x]) ops.length = datasetAfter ops := by
      rw [datasetAt_eq_stepDataset hget, stepDataset_query, datasetBefore_eq_datasetAfter_take,
        List.take_left]
    have hsb : F.stateBefore r (ops ++ [.query x]) ops.length = some m := by
      rw [stateBefore_eq_stateAfter_take, List.take_left, hst']
    have hcomp := hF.completeness (ops ++ [.query x]) hqops ops.length x hget r
      (Or.inl (hds ▸ hxds))
    rw [queryAnsAt_eq, hsb] at hcomp
    exact hcomp

/-- Repaired Claim `claim:witness-based` (`main.tex:559-565`): if `SeqClass` is closed under
nonempty prefixes and appending a query, then `F.toReachWitnessBased SeqClass` preserves
`IsValidOnSeqClass SeqClass pFail epsPos` and space. -/
theorem DynamicFilter.toReachWitnessBased_isValidOnSeqClass {u : ℕ} {F : DynamicFilter u}
    {SeqClass : List (Op u) → Prop} {pFail epsPos : ℝ}
    (hF : F.IsValidOnSeqClass SeqClass pFail epsPos)
    (hHeadInit : ∀ ops, SeqClass ops → ops[0]? = some .init)
    (hPrefix : ∀ ops k, SeqClass ops → SeqClass (ops.take (k + 1)))
    (hQueryClosed : ∀ ops x, SeqClass ops → SeqClass (ops ++ [.query x])) :
    (F.toReachWitnessBased SeqClass).IsValidOnSeqClass SeqClass pFail epsPos := by
  have hst : ∀ (r : BitString (F.toReachWitnessBased SeqClass).randLen) (ops : List (Op u)),
      (F.toReachWitnessBased SeqClass).stateAfter r ops = F.stateAfter r ops :=
    fun r ops ↦ F.stateAfter_toReachWitnessBased SeqClass r ops
  refine ⟨hF.pFail_nonneg, hF.epsPos_nonneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ops hops t hop r
    rw [stateAt_eq_stateAfter_take, hst]; exact hF.init_ne_fail ops hops t hop r
  · intro ops hops t op hop hne r hprev
    rw [stateBefore_eq_stateAfter_take, hst] at hprev
    rw [stateAt_eq_stateAfter_take, hst]
    exact hF.fail_sink ops hops t op hop hne r hprev
  · intro ops hops t x hop
    refine (condProb_le_iff _ _ _).mpr ?_
    have h1 := (condProb_le_iff _ _ _).mp (hF.insert_fail_le ops hops t x hop)
    have hL : unifProb (fun r ↦ (F.toReachWitnessBased SeqClass).stateAt r ops t = none ∧
          (F.toReachWitnessBased SeqClass).stateBefore r ops t ≠ none) =
        unifProb (fun r ↦ F.stateAt r ops t = none ∧ F.stateBefore r ops t ≠ none) :=
      unifProb_congr fun r ↦ by
        rw [stateAt_eq_stateAfter_take, stateBefore_eq_stateAfter_take, hst, hst]; rfl
    have hR : unifProb (fun r ↦ (F.toReachWitnessBased SeqClass).stateBefore r ops t ≠ none) =
        unifProb (fun r ↦ F.stateBefore r ops t ≠ none) :=
      unifProb_congr fun r ↦ by rw [stateBefore_eq_stateAfter_take, hst]; rfl
    rw [hL, hR]
    exact h1
  · intro ops hops t x hop
    refine (condProb_le_iff _ _ _).mpr ?_
    have h1 := (condProb_le_iff _ _ _).mp (hF.delete_fail_le ops hops t x hop)
    have hL : unifProb (fun r ↦ (F.toReachWitnessBased SeqClass).stateAt r ops t = none ∧
          (F.toReachWitnessBased SeqClass).stateBefore r ops t ≠ none) =
        unifProb (fun r ↦ F.stateAt r ops t = none ∧ F.stateBefore r ops t ≠ none) :=
      unifProb_congr fun r ↦ by
        rw [stateAt_eq_stateAfter_take, stateBefore_eq_stateAfter_take, hst, hst]; rfl
    have hR : unifProb (fun r ↦ (F.toReachWitnessBased SeqClass).stateBefore r ops t ≠ none) =
        unifProb (fun r ↦ F.stateBefore r ops t ≠ none) :=
      unifProb_congr fun r ↦ by rw [stateBefore_eq_stateAfter_take, hst]; rfl
    rw [hL, hR]
    exact h1
  · intro ops hops t x hop r hprev
    rw [stateBefore_eq_stateAfter_take, hst] at hprev
    rw [stateAt_eq_stateAfter_take, hst]
    exact hF.query_no_fail ops hops t x hop r hprev
  · -- completeness
    intro ops hops t x hop r hcond
    change x ∈ (F.toReachWitnessBased SeqClass).yesSet r
      ((F.toReachWitnessBased SeqClass).stateBefore r ops t)
    rw [F.toReachWitnessBased_isReachWitnessBased SeqClass]
    rcases hcond with hx | hnone
    · right
      cases t with
      | zero =>
        have h0 := hHeadInit ops hops
        rw [h0] at hop
        exact nomatch hop
      | succ t' =>
        have hds : datasetAt ops (t' + 1) = datasetAfter (ops.take (t' + 1)) := by
          rw [datasetAt_eq_stepDataset hop, stepDataset_query]; rfl
        exact ⟨ops.take (t' + 1), hPrefix ops t' hops, rfl, hds ▸ hx⟩
    · exact Or.inl hnone
  · -- soundness
    intro ops hops t x hop hx
    refine (condProb_le_iff _ _ _).mpr ?_
    have hsnd := (condProb_le_iff _ _ _).mp (hF.soundness ops hops t x hop hx)
    have hsub : unifProb (fun r ↦ (F.toReachWitnessBased SeqClass).queryAnsAt r ops t x = true ∧
          (F.toReachWitnessBased SeqClass).stateBefore r ops t ≠ none) ≤
        unifProb (fun r ↦ F.queryAnsAt r ops t x = true ∧ F.stateBefore r ops t ≠ none) := by
      refine unifProb_mono fun r ⟨hq, hne⟩ ↦ ?_
      rw [stateBefore_eq_stateAfter_take, hst] at hne
      cases hm : F.stateBefore r ops t with
      | none => exact absurd hm hne
      | some m =>
        refine ⟨?_, by simp⟩
        have hxY : x ∈ (F.toReachWitnessBased SeqClass).yesSet r (some m) := by
          change ((F.toReachWitnessBased SeqClass).query r
              ((F.toReachWitnessBased SeqClass).stateBefore r ops t) x).2 = true at hq
          rw [stateBefore_eq_stateAfter_take, hst] at hq
          change ((F.toReachWitnessBased SeqClass).query r (F.stateBefore r ops t) x).2 = true at hq
          rwa [hm] at hq
        have hxF := F.yesSet_toReachWitnessBased_subset hF hQueryClosed r m hxY
        change (F.query r (F.stateBefore r ops t) x).2 = true
        rw [hm]
        exact hxF
    have hR : unifProb (fun r ↦ (F.toReachWitnessBased SeqClass).stateBefore r ops t ≠ none) =
        unifProb (fun r ↦ F.stateBefore r ops t ≠ none) :=
      unifProb_congr fun r ↦ by rw [stateBefore_eq_stateAfter_take, hst]; rfl
    rw [hR]
    exact hsub.trans hsnd

/-! ### Lemma `lemma:false positives`: Sticky False-Positives Lemma (`main.tex:576-588`) -/

/-- Lemma `lemma:false positives` (`main.tex:576-588`, literal insertion-witness version):
for every literal `IsInsertWitnessBased` dynamic filter valid on `IsNoDupUNSeq u n`,
every dataset `S ⊆ [u]` and every `r`, `Y(M(+S)) \ S ⊆ Y(M(+S, -S))`. -/
theorem sticky_false_positives_of_insertWitnessBased {u n : ℕ} {F : DynamicFilter u}
    {pFail epsPos : ℝ} (hF : F.IsValidOnSeqClass (IsNoDupUNSeq u n) pFail epsPos)
    (hw : F.IsInsertWitnessBased n) (S : Finset (Fin u)) (r : BitString F.randLen) :
    F.yesSet r (F.stateInsert r S) \ (S : Set (Fin u)) ⊆
      F.yesSet r (F.stateInsertDelete r S S) := by
  intro x ⟨hxY, hxS⟩
  rw [hw r (F.stateInsert r S) x] at hxY
  rcases hxY with ⟨T, hTcard, hxT, hMeq⟩
  have hdel_eq : F.stateInsertDelete r T S = F.stateInsertDelete r S S := by
    rw [DynamicFilter.stateInsertDelete_eq_stateAfterFrom,
      DynamicFilter.stateInsertDelete_eq_stateAfterFrom, hMeq]
  have hops : IsNoDupUNSeq u n (seqInsertDelete T S ++ [.query x]) :=
    isNoDupUNSeq_append_query (isNoDupUNSeq_seqInsertDelete hTcard.le) x
  have hget : (seqInsertDelete T S ++ [.query x])[(seqInsertDelete T S).length]? =
      some (.query x) := by simp
  have hds : datasetAt (seqInsertDelete T S ++ [.query x]) (seqInsertDelete T S).length =
      T \ S := by
    rw [datasetAt_eq_stepDataset hget, stepDataset_query, datasetBefore_eq_datasetAfter_take,
      List.take_left, datasetAfter_seqInsertDelete]
  have hxTS : x ∈ T \ S := Finset.mem_sdiff.mpr ⟨hxT, hxS⟩
  have hcomp := hF.completeness _ hops (seqInsertDelete T S).length x hget r (Or.inl (hds ▸ hxTS))
  rw [DynamicFilter.queryAnsAt_eq, DynamicFilter.stateBefore_eq_stateAfter_take,
    List.take_left] at hcomp
  change x ∈ F.yesSet r (F.stateInsertDelete r T S) at hcomp
  rwa [hdel_eq] at hcomp

/-- Lemma `lemma:false positives` (`main.tex:576-588`, repaired reachability-witness version on
`IsNoDupUNSeq u n`): for every reachability-witness-based dynamic filter valid on
`IsNoDupUNSeq u n`, every dataset `S ⊆ [u]` with `#S ≤ n`, and every `r`,
`Y(M(+S)) \ S ⊆ Y(M(+S, -S))`. -/
theorem sticky_false_positives {u n : ℕ} {F : DynamicFilter u}
    {pFail epsPos : ℝ} (hF : F.IsValidOnSeqClass (IsNoDupUNSeq u n) pFail epsPos)
    (hw : F.IsReachWitnessBased (IsNoDupUNSeq u n))
    {S : Finset (Fin u)} (hS : S.card ≤ n) (r : BitString F.randLen) :
    F.yesSet r (F.stateInsert r S) \ (S : Set (Fin u)) ⊆
      F.yesSet r (F.stateInsertDelete r S S) := by
  intro x ⟨hxY, hxS⟩
  rw [hw r (F.stateInsert r S) x] at hxY
  rcases hxY with hnone | ⟨ops, hops, hst, hxds⟩
  · have hnone2 := F.stateInsertDelete_eq_none_of_stateInsert_eq_none hF S hS r hnone
    rw [hw r (F.stateInsertDelete r S S) x]
    exact Or.inl hnone2
  · have hdel_ops : IsNoDupUNSeq u n (ops ++ deleteOps S) :=
      isNoDupUNSeq_append_deleteOps hops S
    have hdel_st : F.stateAfter r (ops ++ deleteOps S) = F.stateInsertDelete r S S := by
      rw [DynamicFilter.stateAfter_append, hst,
        ← DynamicFilter.stateInsertDelete_eq_stateAfterFrom]
    have hdel_ds : datasetAfter (ops ++ deleteOps S) = datasetAfter ops \ S := by
      rw [datasetAfter_append, datasetAfterFrom_deleteOps]
    have hx_diff : x ∈ datasetAfter (ops ++ deleteOps S) := by
      rw [hdel_ds]; exact Finset.mem_sdiff.mpr ⟨hxds, hxS⟩
    rw [hw r (F.stateInsertDelete r S S) x]
    exact Or.inr ⟨ops ++ deleteOps S, hdel_ops, hdel_st, hx_diff⟩

/-- Sticky False-Positives Lemma (`lemma:false positives`, `main.tex:576-588`) for
reachability-witness-based dynamic filters in `F_dynamic(u, n, pFail, epsPos)`. -/
theorem sticky_false_positives_of_isDynamicFilter {u n : ℕ} {F : DynamicFilter u}
    {pFail epsPos : ℝ} (hF : F.IsDynamicFilter n pFail epsPos)
    (hw : F.IsReachWitnessBased (IsUNSeq u n))
    {S : Finset (Fin u)} (hS : S.card ≤ n) (r : BitString F.randLen) :
    F.yesSet r (F.stateInsert r S) \ (S : Set (Fin u)) ⊆
      F.yesSet r (F.stateInsertDelete r S S) := by
  intro x ⟨hxY, hxS⟩
  rw [hw r (F.stateInsert r S) x] at hxY
  rcases hxY with hnone | ⟨ops, hops, hst, hxds⟩
  · have hnone2 := F.stateInsertDelete_eq_none_of_stateInsert_eq_none hF.toNoDup S hS r hnone
    rw [hw r (F.stateInsertDelete r S S) x]
    exact Or.inl hnone2
  · have hdel_ops : IsUNSeq u n (ops ++ deleteOps S) := isUNSeq_append_deleteOps hops S
    have hdel_st : F.stateAfter r (ops ++ deleteOps S) = F.stateInsertDelete r S S := by
      rw [DynamicFilter.stateAfter_append, hst,
        ← DynamicFilter.stateInsertDelete_eq_stateAfterFrom]
    have hdel_ds : datasetAfter (ops ++ deleteOps S) = datasetAfter ops \ S := by
      rw [datasetAfter_append, datasetAfterFrom_deleteOps]
    have hx_diff : x ∈ datasetAfter (ops ++ deleteOps S) := by
      rw [hdel_ds]; exact Finset.mem_sdiff.mpr ⟨hxds, hxS⟩
    rw [hw r (F.stateInsertDelete r S S) x]
    exact Or.inr ⟨ops ++ deleteOps S, hdel_ops, hdel_st, hx_diff⟩

/-! ### Definition `def:reduction` & Lemma `lemma:reduction`: `σ(F)` (`main.tex:590-626`) -/

/-- Definition `def:reduction` (`main.tex:590-604`): given a dynamic filter `F`, construct the
N-static filter `σ(F)` storing the pair `(M(F, r, +S), M(F, r, +S, -S))` in `2 * F.space` bits
(or `none` if either component fails) and answering `b₁ ∧ ¬b₂`. -/
@[expose] def DynamicFilter.toNStaticFilter {u : ℕ} (F : DynamicFilter u) : StaticFilter u where
  randLen := F.randLen
  space := F.space + F.space
  init r S :=
    match F.stateInsert r S, F.stateInsertDelete r S S with
    | some m₁, some m₂ => some (Fin.append m₁ m₂)
    | _, _ => none
  query r M x :=
    match M with
    | none => false
    | some m =>
      (F.query r (some (BitString.fstBits m)) x).2 &&
        !(F.query r (some (BitString.sndBits m)) x).2

/-- Space of `σ(F)` is `2 * F.space` (`lemma:reduction` item 3, `main.tex:613`). -/
@[simp]
theorem DynamicFilter.toNStaticFilter_space {u : ℕ} (F : DynamicFilter u) :
    F.toNStaticFilter.space = 2 * F.space := by
  unfold toNStaticFilter
  exact (two_mul F.space).symm

/-- Helper: initialization of `σ(F)` fails iff `M(F, r, +S, -S) = fail`. -/
private theorem toNStaticFilter_init_eq_none_iff {u n : ℕ} {F : DynamicFilter u}
    {pFail epsPos : ℝ} (hF : F.IsValidOnSeqClass (IsNoDupUNSeq u n) pFail epsPos)
    {S : Finset (Fin u)} (hS : S.card ≤ n) (r : BitString F.randLen) :
    F.toNStaticFilter.init r S = none ↔ F.stateInsertDelete r S S = none := by
  dsimp only [DynamicFilter.toNStaticFilter]
  cases h1 : F.stateInsert r S with
  | none =>
    have h2 := F.stateInsertDelete_eq_none_of_stateInsert_eq_none hF S hS r h1
    simp [h2]
  | some m₁ =>
    cases h2 : F.stateInsertDelete r S S with
    | none => simp
    | some m₂ => simp

/-- Core reduction correctness lemma: if `F` is valid on `IsNoDupUNSeq u n` and satisfies the
sticky false-positives property for all `#S ≤ n`, then
`σ(F) ∈ F_static(u, n, 2 * n * pFail, epsPos)` (`lemma:reduction`, `main.tex:607-626`). -/
theorem toNStaticFilter_isNStatic_of_sticky {u n : ℕ} {F : DynamicFilter u}
    {pFail epsPos : ℝ} (hF : F.IsValidOnSeqClass (IsNoDupUNSeq u n) pFail epsPos)
    (hsticky : ∀ S : Finset (Fin u), S.card ≤ n → ∀ r : BitString F.randLen,
      F.yesSet r (F.stateInsert r S) \ (S : Set (Fin u)) ⊆
        F.yesSet r (F.stateInsertDelete r S S)) :
    F.toNStaticFilter.IsNStatic n (2 * (n : ℝ) * pFail) epsPos := by
  have hp_nn : 0 ≤ pFail := hF.pFail_nonneg
  refine ⟨by positivity, hF.epsPos_nonneg, ?_, ?_, ?_⟩
  · -- 1. Initialization failure probability ≤ 2 * n * pFail
    intro S hS
    have hcongr : unifProb (fun r ↦ F.toNStaticFilter.init r S = none) =
        unifProb (fun r ↦ F.stateInsertDelete r S S = none) :=
      unifProb_congr fun r ↦ toNStaticFilter_init_eq_none_iff hF hS r
    rw [hcongr]
    have hle := F.unifProb_stateInsertDelete_eq_none_le hF (T := S) hS
    have hcard : ((S.card + S.card : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have : (S.card : ℝ) ≤ n := by exact_mod_cast hS
      push_cast; linarith
    calc unifProb (fun r ↦ F.stateInsertDelete r S S = none)
        ≤ ((S.card + S.card : ℕ) : ℝ) * pFail := hle
      _ ≤ 2 * (n : ℝ) * pFail := by gcongr
  · -- 2. Soundness: false-negative probability ≤ epsPos
    intro S hS x hx
    refine (condProb_le_iff _ _ _).mpr ?_
    have hops : IsNoDupUNSeq u n (seqInsertDelete S S ++ [.query x]) :=
      isNoDupUNSeq_append_query (isNoDupUNSeq_seqInsertDelete hS) x
    have hget : (seqInsertDelete S S ++ [.query x])[(seqInsertDelete S S).length]? =
        some (.query x) := by simp
    have hds : datasetAt (seqInsertDelete S S ++ [.query x]) (seqInsertDelete S S).length = ∅ := by
      rw [datasetAt_eq_stepDataset hget, stepDataset_query, datasetBefore_eq_datasetAfter_take,
        List.take_left, datasetAfter_seqInsertDelete, Finset.sdiff_self]
    have hx_not_mem : x ∉ datasetAt (seqInsertDelete S S ++ [.query x])
        (seqInsertDelete S S).length := by rw [hds]; simp
    have hsnd := (condProb_le_iff _ _ _).mp
      (hF.soundness _ hops (seqInsertDelete S S).length x hget hx_not_mem)
    have hst_del : ∀ r, F.stateBefore r (seqInsertDelete S S ++ [.query x])
        (seqInsertDelete S S).length = F.stateInsertDelete r S S := fun r ↦ by
      rw [DynamicFilter.stateBefore_eq_stateAfter_take, List.take_left]; rfl
    have hR : unifProb (fun r ↦ F.toNStaticFilter.init r S ≠ none) =
        unifProb (fun r ↦ F.stateBefore r (seqInsertDelete S S ++ [.query x])
          (seqInsertDelete S S).length ≠ none) := by
      refine unifProb_congr fun r ↦ ?_
      rw [hst_del r, not_iff_not]
      exact toNStaticFilter_init_eq_none_iff hF hS r
    have hL : unifProb (fun r : BitString F.randLen ↦
          F.toNStaticFilter.query r (F.toNStaticFilter.init r S) x = false ∧
          F.toNStaticFilter.init r S ≠ none) =
        unifProb (fun r : BitString F.randLen ↦
          F.queryAnsAt r (seqInsertDelete S S ++ [.query x])
            (seqInsertDelete S S).length x = true ∧
          F.stateBefore r (seqInsertDelete S S ++ [.query x])
            (seqInsertDelete S S).length ≠ none) := by
      refine unifProb_congr fun r ↦ ?_
      have hne_iff : F.toNStaticFilter.init r S ≠ none ↔ F.stateInsertDelete r S S ≠ none :=
        not_iff_not.mpr (toNStaticFilter_init_eq_none_iff hF hS r)
      have hb1 : (F.query r (F.stateInsert r S) x).2 = true := by
        have hopsS : IsNoDupUNSeq u n (seqInsert S ++ [.query x]) :=
          isNoDupUNSeq_append_query (isNoDupUNSeq_seqInsert hS) x
        have hgetS : (seqInsert S ++ [.query x])[(seqInsert S).length]? = some (.query x) := by
          simp
        have hdsS : datasetAt (seqInsert S ++ [.query x]) (seqInsert S).length = S := by
          rw [datasetAt_eq_stepDataset hgetS, stepDataset_query, datasetBefore_eq_datasetAfter_take,
            List.take_left, datasetAfter_seqInsert]
        have hx_ds : x ∈ datasetAt (seqInsert S ++ [.query x]) (seqInsert S).length := by
          rwa [hdsS]
        have hcomp := hF.completeness _ hopsS (seqInsert S).length x hgetS r (Or.inl hx_ds)
        rw [DynamicFilter.queryAnsAt_eq, DynamicFilter.stateBefore_eq_stateAfter_take,
          List.take_left] at hcomp
        exact hcomp
      constructor
      · rintro ⟨hq, hne⟩
        have hne2 : F.stateInsertDelete r S S ≠ none := hne_iff.mp hne
        refine ⟨?_, by rwa [hst_del r]⟩
        dsimp only [DynamicFilter.toNStaticFilter] at hq hne
        cases h1 : F.stateInsert r S with
        | none =>
          rw [h1] at hne; exact absurd rfl hne
        | some m₁ =>
          cases h2 : F.stateInsertDelete r S S with
          | none => exact absurd h2 hne2
          | some m₂ =>
            rw [h1, h2] at hq
            simp only [BitString.fstBits_append, BitString.sndBits_append] at hq
            rw [h1] at hb1
            rw [hb1, Bool.true_and, Bool.not_eq_false'] at hq
            rw [DynamicFilter.queryAnsAt_eq, hst_del r, h2]
            exact hq
      · rintro ⟨hq, hne2⟩
        rw [hst_del r] at hne2
        have hne : F.toNStaticFilter.init r S ≠ none := hne_iff.mpr hne2
        refine ⟨?_, hne⟩
        dsimp only [DynamicFilter.toNStaticFilter] at hne ⊢
        cases h1 : F.stateInsert r S with
        | none => simp [h1] at hne
        | some m₁ =>
          cases h2 : F.stateInsertDelete r S S with
          | none => exact absurd h2 hne2
          | some m₂ =>
            simp only [BitString.fstBits_append, BitString.sndBits_append]
            rw [h1] at hb1
            rw [DynamicFilter.queryAnsAt_eq, hst_del r, h2] at hq
            simp [hb1, hq]
    exact hL.le.trans (hsnd.trans_eq (congrArg (epsPos * ·) hR.symm))
  · -- 3. Completeness: zero false positives, and none returns false
    intro S hS r x hcond
    rcases hcond with hx | hnone
    · dsimp only [DynamicFilter.toNStaticFilter]
      cases h1 : F.stateInsert r S with
      | none => rfl
      | some m₁ =>
        cases h2 : F.stateInsertDelete r S S with
        | none => rfl
        | some m₂ =>
          simp only [BitString.fstBits_append, BitString.sndBits_append]
          cases hb1 : (F.query r (some m₁) x).2 with
          | false => simp
          | true =>
            have hxY1 : x ∈ F.yesSet r (F.stateInsert r S) := by
              rw [h1]; exact hb1
            have hxY2 : x ∈ F.yesSet r (F.stateInsertDelete r S S) :=
              hsticky S hS r ⟨hxY1, hx⟩
            rw [h2] at hxY2
            have hb2 : (F.query r (some m₂) x).2 = true := hxY2
            simp [hb2]
    · rw [hnone]; rfl

/-- Lemma `lemma:reduction` (`main.tex:607-626`) for reachability-witness-based dynamic filters
valid on `IsNoDupUNSeq u n`: `σ(F) ∈ F_static(u, n, 2 * n * pFail, epsPos)` and
`σ(F).space = 2 * F.space`. -/
theorem toNStaticFilter_isNStatic {u n : ℕ} {F : DynamicFilter u}
    {pFail epsPos : ℝ} (hF : F.IsValidOnSeqClass (IsNoDupUNSeq u n) pFail epsPos)
    (hw : F.IsReachWitnessBased (IsNoDupUNSeq u n)) :
    F.toNStaticFilter.IsNStatic n (2 * (n : ℝ) * pFail) epsPos :=
  toNStaticFilter_isNStatic_of_sticky hF fun _ hS r ↦ sticky_false_positives hF hw hS r

/-- Lemma `lemma:reduction` (`main.tex:607-626`) for reachability-witness-based dynamic filters in
`F_dynamic(u, n, pFail, epsPos)`. -/
theorem toNStaticFilter_isNStatic_of_isDynamicFilter {u n : ℕ} {F : DynamicFilter u}
    {pFail epsPos : ℝ} (hF : F.IsDynamicFilter n pFail epsPos)
    (hw : F.IsReachWitnessBased (IsUNSeq u n)) :
    F.toNStaticFilter.IsNStatic n (2 * (n : ℝ) * pFail) epsPos :=
  toNStaticFilter_isNStatic_of_sticky hF.toNoDup fun _ hS r ↦
    sticky_false_positives_of_isDynamicFilter hF hw hS r

/-- Lemma `lemma:reduction` (`main.tex:607-626`) also holds for literal `IsInsertWitnessBased`
dynamic filters valid on `IsNoDupUNSeq u n`. -/
theorem toNStaticFilter_isNStatic_of_insertWitnessBased {u n : ℕ} {F : DynamicFilter u}
    {pFail epsPos : ℝ} (hF : F.IsValidOnSeqClass (IsNoDupUNSeq u n) pFail epsPos)
    (hw : F.IsInsertWitnessBased n) :
    F.toNStaticFilter.IsNStatic n (2 * (n : ℝ) * pFail) epsPos :=
  toNStaticFilter_isNStatic_of_sticky hF fun S _ r ↦
    sticky_false_positives_of_insertWitnessBased hF hw S r

end Papers.arxiv_2412_19249
