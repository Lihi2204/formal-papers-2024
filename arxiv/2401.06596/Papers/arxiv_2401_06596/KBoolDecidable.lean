module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Wolfgang Thomas, "On the
   Boolean Closure of Deterministic Top-Down Tree Automata", arXiv:2401.06596,
   https://arxiv.org/abs/2401.06596, DOI: https://doi.org/10.1142/S0129054123480015. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06596.SetAcceptance
public import Papers.arxiv_2401_06596.TreeMSOEncoding
public import Papers.arxiv_2401_06596.Counterexamples
import Mathlib.Data.Fintype.EquivFin

/-!
# Decidability of `k-Bool(T(DTDA))` via MSO over the Infinite `Γ`-Tree

Formalizes the remainder of Section 4 (`main.tex:662-678`) of Christof Löding and Wolfgang Thomas,
*On the Boolean Closure of Deterministic Top-Down Tree Automata* (`arXiv:2401.06596`), proving
**Theorem 9**: given a regular tree language `T` (presented as a finite
bottom-up tree automaton `A : DBUTA rank Q`) and `k : ℕ`, it is decidable whether
`T ∈ k-Bool(T(DTDA))`.

## Main definitions

- `phiDBUTA`, `phiNotDBUTA`: MSO formulas `φ_T(X)` and `φ_{¬T}(X)` characterizing encodings of
  finite ranked trees accepted or rejected by a finite `DBUTA` (`main.tex:662`).
- `phiKBoolBody`, `phiKBoolSentence`: the MSO formula and closed sentence from `main.tex:669`
  expressing Lemma 7's path-separation condition for `k-Bool(T(DTDA))`.
- `decideKBool`, `decideKBoolDefault`, `instDecidableMemKBoolClosure`: computable decision
  procedure for membership in `k-Bool(T(DTDA))` (**Theorem 9**).

## Main results

- `phiDBUTA_realize_iff`, `phiNotDBUTA_realize_iff`: correctness of `phiDBUTA` and `phiNotDBUTA`.
- `phiKBoolBody_satisfiable_iff`, `phiKBoolSentence_realize_iff`: equivalence between MSO
  satisfiability and membership in `KBoolClosure k (dtdaTreeLangs rank)`.
- `decideKBool_eq_true_iff`, `decideKBoolDefault_eq_true_iff`: **Theorem 9**.
- `decideKBool_nonvacuity_witnesses`: concrete positive and negative non-vacuity witnesses.
-/

namespace Papers.arxiv_2401_06596

public section

/-! ### `phiDBUTA` and `phiNotDBUTA`: MSO encoding of bottom-up runs (`main.tex:662`) -/

/-- Computable list enumerating all functions `Fin d → Fin m`. -/
private def allFunList : (d m : ℕ) → List (Fin d → Fin m)
  | 0, _ => [Fin.elim0]
  | d + 1, m =>
      (List.finRange m).flatMap fun q =>
        (allFunList d m).map fun f => Fin.cons q f

private theorem mem_allFunList : ∀ {d m : ℕ} (f : Fin d → Fin m), f ∈ allFunList d m
  | 0, _, f => by
      have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
      simp [allFunList, hf]
  | d + 1, m, f => by
      dsimp only [allFunList]
      rw [List.mem_flatMap]
      refine ⟨f 0, List.mem_finRange _, List.mem_map.mpr ⟨Fin.tail f, mem_allFunList _, ?_⟩⟩
      exact Fin.cons_self_tail f

private theorem fin_cons_two' {α : Type*} {n : ℕ} (a b c : α) (f : Fin n → α) :
    @Fin.cons (n + 2) (fun _ => α) a
      (@Fin.cons (n + 1) (fun _ => α) b (@Fin.cons n (fun _ => α) c f))
      (2 : Fin (n + 3)) = c :=
  rfl

/-- MSO formula `φ_T(X)` (`main.tex:662`) expressing that `X` encodes a finite ranked tree accepted
by `A : DBUTA rank (Fin m)` whose accepting states are given by `acc : Fin m → Bool`. -/
def phiDBUTA {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r) (αList : List α)
    {m : ℕ} (A : DBUTA rank (Fin m)) (acc : Fin m → Bool) :
    MSOFormula (PathSym α r) 0 1 :=
  let idxX' : Fin (2 + m) := soOuterIdx m 0
  let idxZ (q : Fin m) : Fin (2 + m) := soStateIdx 2 q
  let isSymNode (i : Fin 1) : MSOFormula (PathSym α r) 1 (2 + m) :=
    (MSOFormula.mem i idxX').and (MSOFormula.bigOr (αList.map fun a => endsWith (Sum.inl a) i))
  let cPartition : MSOFormula (PathSym α r) 0 (2 + m) :=
    MSOFormula.allFO <|
      (isSymNode 0).imp <|
        (MSOFormula.finOr fun q : Fin m => MSOFormula.mem 0 (idxZ q)).and <|
        MSOFormula.finAnd fun q₁ : Fin m =>
          MSOFormula.finAnd fun q₂ : Fin m =>
            if q₁ = q₂ then MSOFormula.top
            else ((MSOFormula.mem 0 (idxZ q₁)).and (MSOFormula.mem 0 (idxZ q₂))).not
  let cTrans : MSOFormula (PathSym α r) 0 (2 + m) :=
    MSOFormula.allFO <|
      (MSOFormula.mem 0 idxX').imp <|
        MSOFormula.bigAnd (αList.map fun a =>
          (endsWith (Sum.inl a) 0).imp <|
            MSOFormula.bigAnd ((allFunList (rank a) m).map fun f =>
              (MSOFormula.finAnd fun i : Fin (rank a) =>
                let d : Fin r := ⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩
                MSOFormula.exFO <|
                  (MSOFormula.mem 0 idxX').and <|
                  (MSOFormula.exFO <|
                    (MSOFormula.succ (Sum.inr d) 2 0).and
                      (MSOFormula.bigOr (αList.map fun b => MSOFormula.succ (Sum.inl b) 0 1))).and
                  (MSOFormula.mem 0 (idxZ (f i)))).imp
              (MSOFormula.mem 0 (idxZ (A.delta a f)))))
  let cAccept : MSOFormula (PathSym α r) 0 (2 + m) :=
    MSOFormula.allFO <|
      ((MSOFormula.mem 0 idxX').and
        (MSOFormula.bigOr (αList.map fun a => isSingletonWord αList (Sum.inl a) 0))).imp <|
      MSOFormula.bigOr (((List.finRange m).filter acc).map fun q => MSOFormula.mem 0 (idxZ q))
  (phiTree (r := r) rank αList).and <|
    MSOFormula.exSO <|
      (phiPrefClosureDef αList r).and <|
      exSOIter m (cPartition.and (cTrans.and cAccept))

/-- MSO formula `φ_{¬T}(X)` (`main.tex:662`) expressing that `X` encodes a finite ranked tree not
accepted by `A`. -/
def phiNotDBUTA {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r) (αList : List α)
    {m : ℕ} (A : DBUTA rank (Fin m)) (acc : Fin m → Bool) :
    MSOFormula (PathSym α r) 0 1 :=
  (phiTree (r := r) rank αList).and (phiDBUTA hr αList A acc).not

/-- Canonical bottom-up run state assignment `Z_q` on the symbol-ending prefixes of `t.paths hr`. -/
private def dbutaNodeSet {α : Type*} {rank : α → ℕ} {r m : ℕ} (hr : ∀ a, rank a ≤ r)
    (A : DBUTA rank (Fin m)) (q : Fin m) : RankedTree rank → Set (List (PathSym α r))
  | .node a ch =>
      (if A.eval (.node a ch) = q then {[Sum.inl a]} else ∅) ∪
      ⋃ i : Fin (rank a),
        (fun w => Sum.inl a :: Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩ :: w) ''
          dbutaNodeSet hr A q (ch i)

private theorem dbutaNodeSet_spec {α : Type*} {rank : α → ℕ} {r m : ℕ} (hr : ∀ a, rank a ≤ r)
    (A : DBUTA rank (Fin m)) (t : RankedTree rank) :
    let X' : Set (List (PathSym α r)) := {u | ∃ w ∈ t.paths hr, u <+: w}
    let Z (q : Fin m) := dbutaNodeSet hr A q t
    (∀ u ∈ X', (∃ a p, u = p ++ [Sum.inl a]) → ∃! q : Fin m, u ∈ Z q) ∧
    (∀ u ∈ X', ∀ a, (∃ p, u = p ++ [Sum.inl a]) → ∀ f : Fin (rank a) → Fin m,
      (∀ i : Fin (rank a), ∃ v ∈ X',
        (∃ b, v = u ++ [Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩, Sum.inl b]) ∧
        v ∈ Z (f i)) →
      u ∈ Z (A.delta a f)) ∧
    [Sum.inl t.rootLabel] ∈ Z (A.eval t) := by
  induction t with
  | node a₀ ch ih =>
    intro X' Z
    have hroot_mem : ∀ q, [Sum.inl a₀] ∈ Z q ↔ A.eval (.node a₀ ch) = q := by
      intro q
      dsimp only [Z, dbutaNodeSet]
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro (hL | ⟨i, w, _, hEq⟩)
        · split_ifs at hL with heq
          · exact heq
          · exact hL.elim
        · have hl := congrArg List.length hEq; simp at hl
      · intro heq
        exact Or.inl (by simp [heq])
    have hchild_mem : ∀ (i : Fin (rank a₀)) (q : Fin m) (w : List (PathSym α r)),
        Sum.inl a₀ :: Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt (hr a₀)⟩ :: w ∈ Z q ↔
          w ∈ dbutaNodeSet hr A q (ch i) := by
      intro i q w
      dsimp only [Z, dbutaNodeSet]
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro (hL | ⟨j, w', hw', hEq⟩)
        · split_ifs at hL
          · have hl := congrArg List.length (Set.mem_singleton_iff.mp hL); simp at hl
          · exact hL.elim
        · injection hEq with _ htl
          injection htl with hd hrest
          have hj : j = i := Fin.ext (congrArg (Fin.val (n := r)) (Sum.inr.inj hd))
          subst hj; subst hrest
          exact hw'
      · intro hw
        exact Or.inr ⟨i, w, hw, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u hu ⟨a, p, hp⟩
      rcases hu with ⟨w, hw, hpre⟩
      by_cases ha₀ : rank a₀ = 0
      · rw [RankedTree.paths_node_zero hr a₀ ha₀] at hw
        rw [Set.mem_singleton_iff.mp hw] at hpre
        have hu_eq : u = [Sum.inl a₀] := by
          rcases hpre with ⟨rest, hrest⟩
          rw [hp] at hrest
          cases p with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hrest
            rw [hp, List.nil_append, hrest.1]
          | cons _ _ => have hl := congrArg List.length hrest; simp at hl
        subst hu_eq
        exact ⟨A.eval (.node a₀ ch), (hroot_mem _).mpr rfl,
          fun q hq => ((hroot_mem q).mp hq).symm⟩
      · rw [RankedTree.paths_node_ne_zero hr a₀ ha₀] at hw
        rcases Set.mem_iUnion.mp hw with ⟨i, π, hπ, rfl⟩
        cases p with
        | nil =>
          rw [hp] at hpre
          rcases hpre with ⟨rest, hrest⟩
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hrest
          have hu_eq : u = [Sum.inl a₀] := by rw [hp, List.nil_append, hrest.1]
          subst hu_eq
          exact ⟨A.eval (.node a₀ ch), (hroot_mem _).mpr rfl,
          fun q hq => ((hroot_mem q).mp hq).symm⟩
        | cons x₁ p₁ =>
          cases p₁ with
          | nil =>
            rw [hp] at hpre
            rcases hpre with ⟨rest, hrest⟩
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrest
            exact (Sum.inl_ne_inr hrest.2.1).elim
          | cons x₂ p₂ =>
            rw [hp] at hpre
            rcases hpre with ⟨rest, hrest⟩
            simp only [List.cons_append, List.cons.injEq] at hrest
            rcases hrest with ⟨rfl, rfl, hrest'⟩
            have hu' : p₂ ++ [Sum.inl a] ∈ {u | ∃ w ∈ (ch i).paths hr, u <+: w} :=
              ⟨π, hπ, ⟨rest, hrest'⟩⟩
            rcases (ih i).1 (p₂ ++ [Sum.inl a]) hu' ⟨a, p₂, rfl⟩ with ⟨q₀, hq₀, huniq⟩
            refine ⟨q₀, ?_, fun q hq => huniq q ?_⟩
            · rw [hp]; exact (hchild_mem i q₀ _).mpr hq₀
            · rw [hp] at hq; exact (hchild_mem i q _).mp hq
    · intro u hu a ⟨p, hp⟩ f hf
      rcases hu with ⟨w, hw, hpre⟩
      by_cases ha₀ : rank a₀ = 0
      · rw [RankedTree.paths_node_zero hr a₀ ha₀] at hw
        rw [Set.mem_singleton_iff.mp hw] at hpre
        have hu_eq : u = [Sum.inl a₀] ∧ a = a₀ := by
          rcases hpre with ⟨rest, hrest⟩
          rw [hp] at hrest
          cases p with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq, Sum.inl.injEq] at hrest
            exact ⟨by rw [hp, List.nil_append, hrest.1], hrest.1⟩
          | cons _ _ => have hl := congrArg List.length hrest; simp at hl
        rcases hu_eq with ⟨rfl, rfl⟩
        rw [hroot_mem, DBUTA.eval_node]
        congr 1; funext i; exact Fin.elim0 (ha₀ ▸ i)
      · rw [RankedTree.paths_node_ne_zero hr a₀ ha₀] at hw
        rcases Set.mem_iUnion.mp hw with ⟨i₀, π₀, hπ₀, rfl⟩
        cases p with
        | nil =>
          rw [hp] at hpre
          rcases hpre with ⟨rest, hrest⟩
          simp only [List.nil_append, List.cons_append, List.cons.injEq, Sum.inl.injEq] at hrest
          have ha_eq : a = a₀ := hrest.1
          subst ha_eq
          have hu_eq : u = [Sum.inl a] := hp
          subst hu_eq
          rw [hroot_mem, DBUTA.eval_node]
          congr 1; funext i
          rcases hf i with ⟨v, hvX', ⟨b, rfl⟩, hvZ⟩
          have hb_eq : b = (ch i).rootLabel := by
            rcases hvX' with ⟨w', hw', hpre'⟩
            rw [RankedTree.paths_node_ne_zero hr a ha₀] at hw'
            rcases Set.mem_iUnion.mp hw' with ⟨j, π', hπ', rfl⟩
            rcases (ch j).head_eq_of_mem_paths hr hπ' with ⟨tl, htl⟩
            rw [htl] at hpre'
            rcases hpre' with ⟨t', ht'⟩
            simp only [List.cons_append, List.nil_append, List.cons.injEq, Sum.inr.injEq,
              Sum.inl.injEq] at ht'
            have hj : j = i := Fin.ext (congrArg Fin.val ht'.2.1).symm
            subst hj
            exact ht'.2.2.1
          subst hb_eq
          have hvZ' : [Sum.inl (ch i).rootLabel] ∈ dbutaNodeSet hr A (f i) (ch i) :=
            (hchild_mem i (f i) [Sum.inl (ch i).rootLabel]).mp hvZ
          have hch_root : [Sum.inl (ch i).rootLabel] ∈ {u | ∃ w ∈ (ch i).paths hr, u <+: w} := by
            rcases (ch i).paths_nonempty hr with ⟨π', hπ'⟩
            rcases (ch i).head_eq_of_mem_paths hr hπ' with ⟨tl, htl⟩
            exact ⟨π', hπ', ⟨tl, by simpa using htl.symm⟩⟩
          rcases (ih i).1 [Sum.inl (ch i).rootLabel] hch_root ⟨(ch i).rootLabel, [], rfl⟩ with
            ⟨q₁, _, huniq₁⟩
          have h1 := huniq₁ (A.eval (ch i)) (ih i).2.2
          have h2 := huniq₁ (f i) hvZ'
          exact h1.trans h2.symm
        | cons x₁ p₁ =>
          cases p₁ with
          | nil =>
            rw [hp] at hpre
            rcases hpre with ⟨rest, hrest⟩
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrest
            exact (Sum.inl_ne_inr hrest.2.1).elim
          | cons x₂ p₂ =>
            rw [hp] at hpre
            rcases hpre with ⟨rest, hrest⟩
            simp only [List.cons_append, List.cons.injEq] at hrest
            rcases hrest with ⟨rfl, rfl, hrest'⟩
            have hu' : p₂ ++ [Sum.inl a] ∈ {u | ∃ w ∈ (ch i₀).paths hr, u <+: w} :=
              ⟨π₀, hπ₀, ⟨rest, hrest'⟩⟩
            have hres := (ih i₀).2.1 (p₂ ++ [Sum.inl a]) hu' a ⟨p₂, rfl⟩ f fun i => by
              rcases hf i with ⟨v, hvX', ⟨b, rfl⟩, hvZ⟩
              have hv' : (p₂ ++ [Sum.inl a]) ++
                  [Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩, Sum.inl b] ∈
                  {u | ∃ w ∈ (ch i₀).paths hr, u <+: w} := by
                rcases hvX' with ⟨w', hw', hpre'⟩
                rw [RankedTree.paths_node_ne_zero hr a₀ ha₀] at hw'
                rcases Set.mem_iUnion.mp hw' with ⟨j, π', hπ', rfl⟩
                rw [hp] at hpre'
                rcases hpre' with ⟨t', ht'⟩
                simp only [List.cons_append, List.cons.injEq, Sum.inr.injEq] at ht'
                have hj : j = i₀ := Fin.ext (congrArg Fin.val ht'.2.1).symm
                subst hj
                exact ⟨π', hπ', ⟨t', by simpa using ht'.2.2⟩⟩
              refine ⟨_, hv', ⟨b, rfl⟩, ?_⟩
              rw [hp] at hvZ
              exact (hchild_mem i₀ (f i) _).mp (by simpa using hvZ)
            rw [hp]; exact (hchild_mem i₀ (A.delta a f) _).mpr hres
    · rw [RankedTree.rootLabel_node]
      exact (hroot_mem _).mpr rfl

private theorem dbuta_run_sound {α : Type*} {rank : α → ℕ} {r m : ℕ} (hr : ∀ a, rank a ≤ r)
    (A : DBUTA rank (Fin m)) (t : RankedTree rank) (Z : Fin m → Set (List (PathSym α r)))
    (hTrans : ∀ u ∈ {u | ∃ w ∈ t.paths hr, u <+: w}, ∀ a, (∃ p, u = p ++ [Sum.inl a]) →
      ∀ f : Fin (rank a) → Fin m,
        (∀ i : Fin (rank a), ∃ v ∈ {u | ∃ w ∈ t.paths hr, u <+: w},
          (∃ b, v = u ++ [Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩, Sum.inl b]) ∧
          v ∈ Z (f i)) →
        u ∈ Z (A.delta a f)) :
    [Sum.inl t.rootLabel] ∈ Z (A.eval t) := by
  induction t generalizing Z with
  | node a ch ih =>
    rw [RankedTree.rootLabel_node, DBUTA.eval_node]
    have hroot_in : [Sum.inl a] ∈ {u | ∃ w ∈ (RankedTree.node a ch).paths hr, u <+: w} := by
      rcases (RankedTree.node a ch).paths_nonempty hr with ⟨w, hw⟩
      rcases (RankedTree.node a ch).head_eq_of_mem_paths hr hw with ⟨tl, htl⟩
      rw [RankedTree.rootLabel_node] at htl
      exact ⟨w, hw, ⟨tl, by simpa using htl.symm⟩⟩
    refine hTrans [Sum.inl a] hroot_in a ⟨[], rfl⟩ (fun i => A.eval (ch i)) fun i => ?_
    have ha : rank a ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    let d : Fin r := ⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩
    let Z' : Fin m → Set (List (PathSym α r)) := fun q =>
      {w | Sum.inl a :: Sum.inr d :: w ∈ Z q}
    have hTrans' : ∀ u ∈ {u | ∃ w ∈ (ch i).paths hr, u <+: w}, ∀ a',
        (∃ p, u = p ++ [Sum.inl a']) → ∀ f : Fin (rank a') → Fin m,
          (∀ j : Fin (rank a'), ∃ v ∈ {u | ∃ w ∈ (ch i).paths hr, u <+: w},
            (∃ b, v = u ++ [Sum.inr ⟨j.val, lt_of_lt_of_le j.isLt (hr a')⟩, Sum.inl b]) ∧
            v ∈ Z' (f j)) →
          u ∈ Z' (A.delta a' f) := by
      intro u hu a' ⟨p, hp⟩ f hf
      have hu_big : Sum.inl a :: Sum.inr d :: u ∈
          {u | ∃ w ∈ (RankedTree.node a ch).paths hr, u <+: w} := by
        rcases hu with ⟨w, hw, ⟨t', ht'⟩⟩
        refine ⟨Sum.inl a :: Sum.inr d :: w, ?_, ⟨t', by simpa using ht'⟩⟩
        rw [RankedTree.paths_node_ne_zero hr a ha]
        exact Set.mem_iUnion.mpr ⟨i, w, hw, rfl⟩
      refine hTrans (Sum.inl a :: Sum.inr d :: u) hu_big a'
        ⟨Sum.inl a :: Sum.inr d :: p, by simp [hp]⟩ f fun j => ?_
      rcases hf j with ⟨v, ⟨w, hw, ⟨t', ht'⟩⟩, ⟨b, rfl⟩, hvZ'⟩
      refine ⟨Sum.inl a :: Sum.inr d :: (u ++ [Sum.inr ⟨j.val, lt_of_lt_of_le j.isLt (hr a')⟩,
        Sum.inl b]), ?_, ⟨b, rfl⟩, hvZ'⟩
      refine ⟨Sum.inl a :: Sum.inr d :: w, ?_, ⟨t', by simpa using ht'⟩⟩
      rw [RankedTree.paths_node_ne_zero hr a ha]
      exact Set.mem_iUnion.mpr ⟨i, w, hw, rfl⟩
    have hchild := ih i Z' hTrans'
    refine ⟨[Sum.inl a, Sum.inr d, Sum.inl (ch i).rootLabel], ?_, ⟨(ch i).rootLabel, rfl⟩, hchild⟩
    rcases (ch i).paths_nonempty hr with ⟨w, hw⟩
    rcases (ch i).head_eq_of_mem_paths hr hw with ⟨tl, htl⟩
    refine ⟨Sum.inl a :: Sum.inr d :: w, ?_, ⟨tl, by rw [htl]; simp⟩⟩
    rw [RankedTree.paths_node_ne_zero hr a ha]
    exact Set.mem_iUnion.mpr ⟨i, w, hw, rfl⟩

/-- Correctness of `phiDBUTA` (`main.tex:662`): when `αList` enumerates `α` and `acc` decides
`A.accept`, `phiDBUTA` holds on `X` iff `X = t.paths hr` for some tree `t ∈ A.language`. -/
theorem phiDBUTA_realize_iff {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r)
    {αList : List α} (hα : ∀ a : α, a ∈ αList) {m : ℕ} (A : DBUTA rank (Fin m))
    (acc : Fin m → Bool) (hacc : ∀ q : Fin m, acc q = true ↔ q ∈ A.accept)
    (X : Set (List (PathSym α r))) :
    (phiDBUTA hr αList A acc).Realize Fin.elim0 (Fin.cons X Fin.elim0) ↔
      ∃ t : RankedTree rank, X = t.paths hr ∧ t ∈ A.language := by
  dsimp only [phiDBUTA]
  simp only [MSOFormula.realize_and, phiTree_realize_iff hr hα, MSOFormula.realize_exSO,
    realize_phiPrefClosureDef hα, realize_exSOIter]
  constructor
  · rintro ⟨⟨t, rfl⟩, X', hPref, Zs, hPart, hTrans, hAcc⟩
    have hX'_eq : X' = {u | ∃ w ∈ t.paths hr, u <+: w} := Set.ext hPref
    subst hX'_eq
    simp only [MSOFormula.realize_allFO, MSOFormula.realize_imp, MSOFormula.realize_and,
      MSOFormula.realize_mem, MSOFormula.realize_bigOr_map, MSOFormula.realize_bigAnd_map,
      MSOFormula.realize_finOr, MSOFormula.realize_finAnd, MSOFormula.realize_exFO,
      MSOFormula.realize_succ, realize_endsWith, realize_isSingletonWord hα,
      List.mem_filter, List.mem_finRange, true_and, Fin.cons_zero, Fin.cons_one,
      fin_cons_two', appendSets_outerIdx, appendSets_stateIdx] at hPart hTrans hAcc
    have heval_mem : [Sum.inl t.rootLabel] ∈ Zs (A.eval t) := by
      refine dbuta_run_sound hr A t Zs fun u hu a ha f hf => ?_
      refine hTrans u hu a (hα a) ha f (mem_allFunList f) fun i => ?_
      rcases hf i with ⟨v, hvX', ⟨b, rfl⟩, hvZ⟩
      refine ⟨_, hvX', ⟨u ++ [Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩], rfl,
        ⟨b, hα b, by simp⟩⟩, hvZ⟩
    have hroot_in : [Sum.inl t.rootLabel] ∈ {u | ∃ w ∈ t.paths hr, u <+: w} := by
      rcases t.paths_nonempty hr with ⟨w, hw⟩
      rcases t.head_eq_of_mem_paths hr hw with ⟨tl, htl⟩
      exact ⟨w, hw, ⟨tl, by simpa using htl.symm⟩⟩
    rcases hAcc [Sum.inl t.rootLabel] ⟨hroot_in, t.rootLabel, hα _, rfl⟩ with ⟨q, hq_acc, hq_mem⟩
    have hq_eq : q = A.eval t := by
      by_contra hne
      have hdisj := (hPart [Sum.inl t.rootLabel]
        ⟨hroot_in, t.rootLabel, hα _, ⟨[], rfl⟩⟩).2 q (A.eval t)
      simp only [hne, ↓reduceIte, MSOFormula.realize_not, MSOFormula.realize_and,
        MSOFormula.realize_mem, Fin.cons_zero, appendSets_stateIdx] at hdisj
      exact hdisj ⟨hq_mem, heval_mem⟩
    refine ⟨t, rfl, ?_⟩
    rw [DBUTA.mem_language, ← hq_eq]
    exact (hacc q).mp hq_acc
  · rintro ⟨t, rfl, ht⟩
    let X' : Set (List (PathSym α r)) := {u | ∃ w ∈ t.paths hr, u <+: w}
    have hspec := dbutaNodeSet_spec hr A t
    refine ⟨⟨t, rfl⟩, X', fun _ => Iff.rfl, fun q => dbutaNodeSet hr A q t, ?_, ?_, ?_⟩
    · simp only [MSOFormula.realize_allFO, MSOFormula.realize_imp, MSOFormula.realize_and,
        MSOFormula.realize_mem, MSOFormula.realize_bigOr_map, MSOFormula.realize_finOr,
        MSOFormula.realize_finAnd, realize_endsWith, Fin.cons_zero,
        appendSets_outerIdx, appendSets_stateIdx]
      rintro u ⟨huX', a, _, p, hp⟩
      rcases hspec.1 u huX' ⟨a, p, hp⟩ with ⟨q₀, hq₀, huniq⟩
      refine ⟨⟨q₀, hq₀⟩, fun q₁ q₂ => ?_⟩
      by_cases heq : q₁ = q₂
      · simp [heq]
      · simp only [heq, ↓reduceIte, MSOFormula.realize_not, MSOFormula.realize_and,
          MSOFormula.realize_mem, Fin.cons_zero, appendSets_stateIdx]
        rintro ⟨h1, h2⟩
        exact heq ((huniq q₁ h1).trans (huniq q₂ h2).symm)
    · simp only [MSOFormula.realize_allFO, MSOFormula.realize_imp, MSOFormula.realize_mem,
        MSOFormula.realize_bigAnd_map, MSOFormula.realize_finAnd, MSOFormula.realize_exFO,
        MSOFormula.realize_and, MSOFormula.realize_bigOr_map, MSOFormula.realize_succ,
        realize_endsWith, Fin.cons_zero, Fin.cons_one, fin_cons_two',
        appendSets_outerIdx, appendSets_stateIdx]
      intro u huX' a _ ha f _ hf
      refine hspec.2.1 u huX' a ha f fun i => ?_
      rcases hf i with ⟨v, hvX', ⟨w, rfl, ⟨b, _, rfl⟩⟩, hvZ⟩
      exact ⟨_, hvX', ⟨b, by simp⟩, hvZ⟩
    · simp only [MSOFormula.realize_allFO, MSOFormula.realize_imp, MSOFormula.realize_and,
        MSOFormula.realize_mem, MSOFormula.realize_bigOr_map, realize_isSingletonWord hα,
        List.mem_filter, List.mem_finRange, true_and, Fin.cons_zero,
        appendSets_outerIdx, appendSets_stateIdx]
      rintro u ⟨huX', a, _, rfl⟩
      rcases huX' with ⟨w, hw, ⟨tl, htl⟩⟩
      rcases t.head_eq_of_mem_paths hr hw with ⟨tl', htl'⟩
      rw [htl'] at htl
      have ha_eq : a = t.rootLabel := Sum.inl.inj (List.cons.inj htl).1
      subst ha_eq
      exact ⟨A.eval t, (hacc (A.eval t)).mpr ((DBUTA.mem_language A t).mp ht), hspec.2.2⟩

/-- Correctness of `phiNotDBUTA` (`main.tex:662`): `phiNotDBUTA` holds on `X` iff
`X = t.paths hr` for some tree `t ∉ A.language`. -/
theorem phiNotDBUTA_realize_iff {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r)
    {αList : List α} (hα : ∀ a : α, a ∈ αList) {m : ℕ} (A : DBUTA rank (Fin m))
    (acc : Fin m → Bool) (hacc : ∀ q : Fin m, acc q = true ↔ q ∈ A.accept)
    (X : Set (List (PathSym α r))) :
    (phiNotDBUTA hr αList A acc).Realize Fin.elim0 (Fin.cons X Fin.elim0) ↔
      ∃ t : RankedTree rank, X = t.paths hr ∧ t ∉ A.language := by
  dsimp only [phiNotDBUTA]
  rw [MSOFormula.realize_and, MSOFormula.realize_not, phiTree_realize_iff hr hα,
    phiDBUTA_realize_iff hr hα A acc hacc]
  constructor
  · rintro ⟨⟨t, rfl⟩, hnot⟩
    exact ⟨t, rfl, fun ht => hnot ⟨t, rfl, ht⟩⟩
  · rintro ⟨t, rfl, hnt⟩
    refine ⟨⟨t, rfl⟩, ?_⟩
    rintro ⟨t', heq, ht'⟩
    have hteq : t = t' := RankedTree.paths_injective hr heq
    exact hnt (hteq ▸ ht')

/-! ### `phiKBoolBody` and Theorem 9 (`\label{boundk}`, `main.tex:669-678`) -/

/-- The MSO formula from `main.tex:669` (with `k` free second-order variables `X₁, ..., Xₖ`):
`∀ Y, ∀ Y', (φ_T(Y) ∧ φ_{¬T}(Y')) → ⋁_{i=1}^k (Y ⊆ X_i ↔ Y' ⊈ X_i)`. -/
def phiKBoolBody {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r) (αList : List α)
    {m : ℕ} (A : DBUTA rank (Fin m)) (acc : Fin m → Bool) (k : ℕ) :
    MSOFormula (PathSym α r) 0 k :=
  MSOFormula.allSO <| MSOFormula.allSO <|
    MSOFormula.imp
      (((phiDBUTA hr αList A acc).mapVars Fin.elim0 (fun _ => (1 : Fin (k + 2)))).and
        ((phiNotDBUTA hr αList A acc).mapVars Fin.elim0 (fun _ => (0 : Fin (k + 2)))))
      (MSOFormula.finOr fun i : Fin k =>
        (MSOFormula.subsetSO (1 : Fin (k + 2)) i.succ.succ).iff
          (MSOFormula.subsetSO (0 : Fin (k + 2)) i.succ.succ).not)

/-- The closed MSO sentence `∃ X₁, ..., Xₖ, phiKBoolBody` from `main.tex:669`. -/
def phiKBoolSentence {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r) (αList : List α)
    {m : ℕ} (A : DBUTA rank (Fin m)) (acc : Fin m → Bool) (k : ℕ) :
    MSOFormula (PathSym α r) 0 0 :=
  exSOIter k ((phiKBoolBody hr αList A acc k).mapVars id (soStateIdx 0))

/-- **Key Reduction (`main.tex:671-673`)**: combining Lemma 7 (`SetAcceptance.lean`) and Theorem 8
(`TreeMSO.lean`), `phiKBoolBody` is satisfiable iff `A.language ∈ KBoolClosure k (dtdaTreeLangs)`.
-/
theorem phiKBoolBody_satisfiable_iff {α : Type*} [Finite α] {rank : α → ℕ} {r : ℕ}
    (hr : ∀ a, rank a ≤ r) {αList : List α} (hα : ∀ a : α, a ∈ αList)
    {m : ℕ} (A : DBUTA rank (Fin m)) (acc : Fin m → Bool)
    (hacc : ∀ q : Fin m, acc q = true ↔ q ∈ A.accept) (k : ℕ) :
    (∃ Ps : Fin k → Set (List (PathSym α r)),
        (phiKBoolBody hr αList A acc k).Realize Fin.elim0 Ps) ↔
      A.language ∈ KBoolClosure k (dtdaTreeLangs rank) := by
  have hreal : ∀ Ps : Fin k → Set (List (PathSym α r)),
      (phiKBoolBody hr αList A acc k).Realize Fin.elim0 Ps ↔
        ∀ t t' : RankedTree rank, t ∈ A.language → t' ∉ A.language →
          ∃ i : Fin k, (t.paths hr ⊆ Ps i ↔ ¬ t'.paths hr ⊆ Ps i) := by
    intro Ps
    dsimp only [phiKBoolBody]
    simp only [MSOFormula.realize_allSO, MSOFormula.realize_imp, MSOFormula.realize_and,
      MSOFormula.mapVars_realize, MSOFormula.realize_finOr, MSOFormula.realize_iff,
      MSOFormula.realize_subsetSO, MSOFormula.realize_not, Fin.cons_zero, Fin.cons_one,
      Fin.cons_succ]
    have h1 : ∀ Y Y' : Set (List (PathSym α r)),
        ((phiDBUTA hr αList A acc).Realize (Fin.elim0 ∘ Fin.elim0)
          ((Fin.cons Y' (Fin.cons Y Ps)) ∘ fun _ => (1 : Fin (k + 2)))) ↔
          ∃ t : RankedTree rank, Y = t.paths hr ∧ t ∈ A.language := by
      intro Y Y'
      have hf1 : Fin.elim0 ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → List (PathSym α r)) :=
        funext fun i => Fin.elim0 i
      have hf2 : ((Fin.cons Y' (Fin.cons Y Ps)) ∘ fun _ : Fin 1 => (1 : Fin (k + 2))) =
          Fin.cons Y Fin.elim0 := by
        funext j; fin_cases j; rfl
      rw [hf1, hf2, phiDBUTA_realize_iff hr hα A acc hacc]
    have h2 : ∀ Y Y' : Set (List (PathSym α r)),
        ((phiNotDBUTA hr αList A acc).Realize (Fin.elim0 ∘ Fin.elim0)
          ((Fin.cons Y' (Fin.cons Y Ps)) ∘ fun _ => (0 : Fin (k + 2)))) ↔
          ∃ t' : RankedTree rank, Y' = t'.paths hr ∧ t' ∉ A.language := by
      intro Y Y'
      have hf1 : Fin.elim0 ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → List (PathSym α r)) :=
        funext fun i => Fin.elim0 i
      have hf2 : ((Fin.cons Y' (Fin.cons Y Ps)) ∘ fun _ : Fin 1 => (0 : Fin (k + 2))) =
          Fin.cons Y' Fin.elim0 := by
        funext j; fin_cases j; rfl
      rw [hf1, hf2, phiNotDBUTA_realize_iff hr hα A acc hacc]
    constructor
    · intro h t t' ht ht'
      exact h (t.paths hr) (t'.paths hr)
        ⟨(h1 _ _).mpr ⟨t, rfl, ht⟩, (h2 _ _).mpr ⟨t', rfl, ht'⟩⟩
    · intro h Y Y' ⟨hY, hY'⟩
      rcases (h1 Y Y').mp hY with ⟨t, rfl, ht⟩
      rcases (h2 (t.paths hr) Y').mp hY' with ⟨t', rfl, ht'⟩
      exact h t t' ht ht'
  rw [mem_kBoolClosure_dtda_iff_exists_regular_separating_paths hr k A.language]
  constructor
  · intro hsat
    rcases exists_regular_model_of_satisfiable (phiKBoolBody hr αList A acc k) hsat with
      ⟨Ps, hPreg, hPreal⟩
    exact ⟨Ps, hPreg, (hreal (fun i => (Ps i : Set _))).mp hPreal⟩
  · rintro ⟨Ps, _, hsep⟩
    exact ⟨fun i => (Ps i : Set _), (hreal (fun i => (Ps i : Set _))).mpr hsep⟩

/-- Equivalence for the closed MSO sentence `phiKBoolSentence` from `main.tex:669`. -/
theorem phiKBoolSentence_realize_iff {α : Type*} [Finite α] {rank : α → ℕ} {r : ℕ}
    (hr : ∀ a, rank a ≤ r) {αList : List α} (hα : ∀ a : α, a ∈ αList)
    {m : ℕ} (A : DBUTA rank (Fin m)) (acc : Fin m → Bool)
    (hacc : ∀ q : Fin m, acc q = true ↔ q ∈ A.accept) (k : ℕ) :
    (phiKBoolSentence hr αList A acc k).Realize Fin.elim0 Fin.elim0 ↔
      A.language ∈ KBoolClosure k (dtdaTreeLangs rank) := by
  dsimp only [phiKBoolSentence]
  rw [realize_exSOIter, ← phiKBoolBody_satisfiable_iff hr hα A acc hacc k]
  refine exists_congr fun Ps => ?_
  rw [MSOFormula.mapVars_realize]
  have hf1 : Fin.elim0 ∘ id = (Fin.elim0 : Fin 0 → List (PathSym α r)) := rfl
  have hf2 : (appendSets Ps Fin.elim0) ∘ (soStateIdx 0) = Ps := by
    funext i
    exact appendSets_stateIdx Ps Fin.elim0 i
  rw [hf1, hf2]

/-- Inline reindexing of `DBUTA` with transparent `accept` field. -/
private def reindexDBUTA {α Q : Type*} {rank : α → ℕ} {m : ℕ} (eQ : Q ≃ Fin m)
    (A : DBUTA rank Q) : DBUTA rank (Fin m) where
  delta a f := eQ (A.delta a (fun i => eQ.symm (f i)))
  accept := {q | eQ.symm q ∈ A.accept}

private theorem reindexDBUTA_language {α Q : Type*} {rank : α → ℕ} {m : ℕ} (eQ : Q ≃ Fin m)
    (A : DBUTA rank Q) : (reindexDBUTA eQ A).language = A.language := by
  have heval : ∀ t : RankedTree rank, (reindexDBUTA eQ A).eval t = eQ (A.eval t) := by
    intro t
    induction t with
    | node a ch ih =>
      rw [DBUTA.eval_node, DBUTA.eval_node]
      simp_rw [ih]
      simp [reindexDBUTA]
  ext t
  rw [DBUTA.mem_language, DBUTA.mem_language, heval]
  simp [reindexDBUTA]

/-- Helper computing the decision bit given explicit finite enumerations `eα` and `eQ`. -/
private def decideKBoolWithEquiv {α Q : Type*} [Fintype α] [DecidableEq α]
    {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r)
    (A : DBUTA rank Q) [DecidablePred (· ∈ A.accept)] (k : ℕ)
    {n m : ℕ} (eα : α ≃ Fin n) (eQ : Q ≃ Fin m) : Bool :=
  let αList := (List.finRange n).map eα.symm
  let A' := reindexDBUTA eQ A
  let acc' : Fin m → Bool := fun q => decide (eQ.symm q ∈ A.accept)
  decideMSOSat (phiKBoolBody hr αList A' acc' k)

private theorem decideKBoolWithEquiv_eq_true_iff {α Q : Type*} [Fintype α] [DecidableEq α]
    {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r)
    (A : DBUTA rank Q) [DecidablePred (· ∈ A.accept)] (k : ℕ)
    {n m : ℕ} (eα : α ≃ Fin n) (eQ : Q ≃ Fin m) :
    decideKBoolWithEquiv hr A k eα eQ = true ↔
      A.language ∈ KBoolClosure k (dtdaTreeLangs rank) := by
  dsimp only [decideKBoolWithEquiv]
  rw [decideMSOSat_eq_true_iff]
  have hα : ∀ a : α, a ∈ (List.finRange n).map eα.symm := fun a =>
    List.mem_map.mpr ⟨eα a, List.mem_finRange _, eα.symm_apply_apply a⟩
  have hacc : ∀ q : Fin m, decide (eQ.symm q ∈ A.accept) = true ↔ q ∈ (reindexDBUTA eQ A).accept :=
    fun _ => decide_eq_true_iff
  rw [phiKBoolBody_satisfiable_iff hr hα (reindexDBUTA eQ A) _ hacc k, reindexDBUTA_language eQ A]

/-- **Theorem 9, Decision Procedure**: computably decides whether the regular
tree language `A.language` recognized by a finite `DBUTA` belongs to `k-Bool(T(DTDA))`. -/
def decideKBool {α Q : Type*} [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q]
    {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r)
    (A : DBUTA rank Q) [DecidablePred (· ∈ A.accept)] (k : ℕ) : Bool :=
  (Fintype.truncEquivFin α).lift
    (fun eα =>
      (Fintype.truncEquivFin Q).lift
        (fun eQ => decideKBoolWithEquiv hr A k eα eQ)
        (fun eQ₁ eQ₂ => Bool.eq_iff_iff.mpr <|
          (decideKBoolWithEquiv_eq_true_iff hr A k eα eQ₁).trans
            (decideKBoolWithEquiv_eq_true_iff hr A k eα eQ₂).symm))
    (fun eα₁ eα₂ => by
      refine Trunc.induction_on (Fintype.truncEquivFin Q) fun eQ => ?_
      exact Bool.eq_iff_iff.mpr <|
        (decideKBoolWithEquiv_eq_true_iff hr A k eα₁ eQ).trans
          (decideKBoolWithEquiv_eq_true_iff hr A k eα₂ eQ).symm)

/-- **Theorem 9**: `decideKBool hr A k = true` iff `A.language` is a Boolean
combination of at most `k` DTDA-recognizable tree languages. -/
theorem decideKBool_eq_true_iff {α Q : Type*} [Fintype α] [DecidableEq α]
    [Fintype Q] [DecidableEq Q] {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r)
    (A : DBUTA rank Q) [DecidablePred (· ∈ A.accept)] (k : ℕ) :
    decideKBool hr A k = true ↔ A.language ∈ KBoolClosure k (dtdaTreeLangs rank) := by
  dsimp only [decideKBool]
  refine Trunc.induction_on (Fintype.truncEquivFin α) fun eα => ?_
  rw [Trunc.lift_mk]
  refine Trunc.induction_on (Fintype.truncEquivFin Q) fun eQ => ?_
  rw [Trunc.lift_mk]
  exact decideKBoolWithEquiv_eq_true_iff hr A k eα eQ

/-- Convenience wrapper for `decideKBool` using `r := maxRank rank`. -/
def decideKBoolDefault {α Q : Type*} [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q]
    {rank : α → ℕ} (A : DBUTA rank Q) [DecidablePred (· ∈ A.accept)] (k : ℕ) : Bool :=
  decideKBool (le_maxRank rank) A k

/-- **Theorem 9** with default direction bound `maxRank rank`. -/
theorem decideKBoolDefault_eq_true_iff {α Q : Type*} [Fintype α] [DecidableEq α]
    [Fintype Q] [DecidableEq Q] {rank : α → ℕ}
    (A : DBUTA rank Q) [DecidablePred (· ∈ A.accept)] (k : ℕ) :
    decideKBoolDefault A k = true ↔ A.language ∈ KBoolClosure k (dtdaTreeLangs rank) :=
  decideKBool_eq_true_iff (le_maxRank rank) A k

/-- Computable `Decidable` instance for membership of `A.language` in `k-Bool(T(DTDA))`
(**Theorem 9**). -/
@[instance_reducible]
def instDecidableMemKBoolClosure {α Q : Type*} [Fintype α] [DecidableEq α]
    [Fintype Q] [DecidableEq Q] {rank : α → ℕ}
    (A : DBUTA rank Q) [DecidablePred (· ∈ A.accept)] (k : ℕ) :
    Decidable (A.language ∈ KBoolClosure k (dtdaTreeLangs rank)) :=
  decidable_of_iff (decideKBoolDefault A k = true) (decideKBoolDefault_eq_true_iff A k)

/-! ### Non-vacuity witnesses on concrete intended-domain tree languages -/

/-- Non-vacuity witness for **Theorem 9**: the universal bottom-up automaton on `SimpleBinSym` is
accepted by `decideKBoolDefault` for `k = 1`, while the regular tree language `T₁` from
Proposition 6 is rejected by `decideKBoolDefault` for every `k : ℕ`. -/
theorem decideKBool_nonvacuity_witnesses :
    (∃ (_ : Fintype SimpleBinSym) (A : DBUTA simpleBinRank Unit)
        (_ : DecidablePred (· ∈ A.accept)),
        A.language = Set.univ ∧ decideKBoolDefault A 1 = true) ∧
    (∃ (_ : Fintype ExampleSym) (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q)
        (A : DBUTA exampleRank Q) (_ : DecidablePred (· ∈ A.accept)),
        A.language = exampleLangT1 ∧ ∀ k : ℕ, decideKBoolDefault A k = false) := by
  constructor
  · let instFin : Fintype SimpleBinSym := ⟨{.f, .a, .b}, fun x => by cases x <;> simp⟩
    let A_univ : DBUTA simpleBinRank Unit := ⟨fun _ _ => (), Set.univ⟩
    have hlang : A_univ.language = Set.univ := by ext t; simp [A_univ]
    refine ⟨instFin, A_univ, inferInstance, hlang, ?_⟩
    rw [decideKBoolDefault_eq_true_iff, hlang, mem_kBoolClosure_iff]
    exact ⟨fun _ => Set.univ,
      fun _ => mem_dtdaTreeLangs.mpr (isDTDARecognizable_univ simpleBinRank),
      .base ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩⟩
  · let instFinEx : Fintype ExampleSym := ⟨{.a, .c, .d, .e}, fun x => by cases x <;> simp⟩
    rcases isRegularTreeLang_iff.mp isRegularTreeLang_exampleLangT1 with ⟨Q, hfin, A, hlang⟩
    classical
    refine ⟨instFinEx, Q, hfin, inferInstance, A, inferInstance, hlang, fun k => ?_⟩
    rw [Bool.eq_false_iff]
    intro htrue
    rw [decideKBoolDefault_eq_true_iff, hlang] at htrue
    exact not_boolClosure_exampleLangT1 (KBoolClosure.subset_boolClosure htrue)

end

end Papers.arxiv_2401_06596
