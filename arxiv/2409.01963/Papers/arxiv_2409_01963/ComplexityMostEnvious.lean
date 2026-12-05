module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Nidhi Rathi, "Achieving
   Maximin Share and EFX/EF1 Guarantees Simultaneously", arXiv:2409.01963,
   https://arxiv.org/abs/2409.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01963.ComplexityMatching
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sublists

/-!
# Polynomial-Time Most-Envious-Agent Subroutine (Observation `obs`)

This module implements and certifies the polynomial-time most-envious-agent subroutine
(Observation `obs`, `main.tex:309-316`) for Hannaneh Akrami and Nidhi Rathi,
*Achieving Maximin Share and EFX/EF1 Guarantees Simultaneously* (`arXiv:2409.01963`).

Parameterized by integers `(p, q : ℕ)` (taking `p = q = 1` for exact `EFX` and `p = q - 1` for
`(1 - 1/q)`-`EFX`), `findMostEnviousRaw p q V pa allocAgents B` sorts `B` in descending order of
each agent's valuation and finds the smallest `t < B.length` for which some allocated agent `a`
satisfies `q * v_a(X_a) < p * v_a(Z)` where `Z` is the length-`t` highest-value prefix of `B` for
agent `a`. By minimality of `t`, no allocated agent `(p/q)`-strongly envies `Z`.

## Main definitions

* `Papers.arxiv_2409_01963.insertDesc`, `Papers.arxiv_2409_01963.sortDesc`: descending
  insertion sort of a good-index list by an agent's valuation row.
* `Papers.arxiv_2409_01963.findMostEnviousRaw`: polynomial-time most-envious-agent search
  returning `some (a*, Z)` or `none` if no allocated agent `(p/q)`-strongly envies `B`.

## Main results

* `Papers.arxiv_2409_01963.findMostEnviousRaw_spec`: correctness of `findMostEnviousRaw` (strict
  subset, strict `(p/q)`-envy by `a*`, and absence of `(p/q)`-strong envy toward `Z`, or toward `B`
  when returning `none`).
* `Papers.arxiv_2409_01963.computableInPolyTime_findMostEnviousRaw`: polynomial-time
  certificate in `ComputableInPolyTime`.
-/

public section

namespace Papers.arxiv_2409_01963

open Turing.MultiTapeTM ComputableInPolyTime

section MostEnviousPolyTime

/-- Insert good index `x` into a descendingly sorted list `l` according to `row.getD · 0`. -/
@[expose] def insertDesc (row : List ℕ) (x : ℕ) (l : List ℕ) : List ℕ :=
  (l.filter fun y => decide (row.getD x 0 ≤ row.getD y 0)) ++ [x] ++
    (l.filter fun y => decide (row.getD y 0 < row.getD x 0))

/-- Sort a list of good indices `B` in descending order of `row.getD · 0`. -/
@[expose] def sortDesc (row : List ℕ) (B : List ℕ) : List ℕ :=
  B.foldl (fun acc x => insertDesc row x acc) []

/-- Polynomial-time most-envious-agent search for Observation `obs` with rational threshold `p / q`:
searches `t ∈ {0, ..., B.length - 1}` for the smallest prefix size `t` for which some agent
`a ∈ allocAgents` satisfies `q * v_a(X_a) < p * v_a((sortDesc V[a] B).take t)`. -/
@[expose] def findMostEnviousRaw (p q : ℕ) (V : RawInstance) (pa : List (Option ℕ))
    (allocAgents : List ℕ) (B : List ℕ) : Option (ℕ × List ℕ) :=
  match (List.range B.length).find? fun t =>
    allocAgents.any fun a =>
      let row := V.getD a []
      decide (q * rawAllocVal row pa a < p * rawBundleVal row ((sortDesc row B).take t))
  with
  | none => none
  | some t =>
    match allocAgents.find? fun a =>
      let row := V.getD a []
      decide (q * rawAllocVal row pa a < p * rawBundleVal row ((sortDesc row B).take t))
    with
    | none => none
    | some a => some (a, (sortDesc (V.getD a []) B).take t)

theorem findMostEnviousRaw_mem_allocAgents {p q : ℕ} {V : RawInstance} {pa : List (Option ℕ)}
    {allocAgents B : List ℕ} {aStar : ℕ} {Z : List ℕ}
    (h : findMostEnviousRaw p q V pa allocAgents B = some (aStar, Z)) :
    aStar ∈ allocAgents := by
  unfold findMostEnviousRaw at h
  cases ht : (List.range B.length).find? _ with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; dsimp only at h
    cases ha : allocAgents.find? _ with
    | none => rw [ha] at h; cases h
    | some a =>
      rw [ha] at h
      injection h with hpair
      have ha_eq : a = aStar := congrArg Prod.fst hpair
      exact ha_eq ▸ List.mem_of_find?_eq_some ha

private theorem insertDesc_perm (row : List ℕ) (x : ℕ) (l : List ℕ) :
    (insertDesc row x l).Perm (x :: l) := by
  unfold insertDesc
  have hnot : (l.filter fun y => decide (row.getD y 0 < row.getD x 0)) =
      (l.filter fun y => !(decide (row.getD x 0 ≤ row.getD y 0))) := by
    congr 1; funext y
    by_cases h : row.getD x 0 ≤ row.getD y 0
    · have h' : ¬ row.getD y 0 < row.getD x 0 := by omega
      simp only [h, h', decide_true, decide_false, Bool.not_true]
    · have h' : row.getD y 0 < row.getD x 0 := by omega
      simp only [h, h', decide_true, decide_false, Bool.not_false]
  have haux : ∀ (P : ℕ → Bool) (xs : List ℕ),
      (xs.filter (fun y => !P y) ++ xs.filter P).Perm xs := by
    intro P xs; induction xs with
    | nil => exact List.Perm.nil
    | cons y ys ih =>
      simp only [List.filter_cons]
      cases P y
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.cons_append]
        exact ih.cons y
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        exact List.perm_middle.trans (ih.cons y)
  have hpart : ((l.filter fun y => decide (row.getD x 0 ≤ row.getD y 0)) ++
      (l.filter fun y => decide (row.getD y 0 < row.getD x 0))).Perm l := by
    rw [hnot]
    exact List.perm_append_comm.trans (haux (fun y => decide (row.getD x 0 ≤ row.getD y 0)) l)
  rw [List.append_assoc, List.singleton_append]
  exact List.perm_middle.trans (hpart.cons x)

private theorem insertDesc_sorted (row : List ℕ) (x : ℕ) {l : List ℕ}
    (hl : l.Pairwise fun a b => row.getD b 0 ≤ row.getD a 0) :
    (insertDesc row x l).Pairwise fun a b => row.getD b 0 ≤ row.getD a 0 := by
  unfold insertDesc
  rw [List.append_assoc, List.pairwise_append]
  refine ⟨hl.filter _, ?_, ?_⟩
  · rw [List.singleton_append, List.pairwise_cons]
    refine ⟨fun b hb => ?_, hl.filter _⟩
    have hlt := of_decide_eq_true (List.mem_filter.1 hb).2
    omega
  · intro a ha b hb
    have hge := of_decide_eq_true (List.mem_filter.1 ha).2
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact hge
    · have hlt := of_decide_eq_true (List.mem_filter.1 hb').2
      omega

/-- `sortDesc row B` is a permutation of `B`. -/
theorem sortDesc_perm (row B : List ℕ) : (sortDesc row B).Perm B := by
  have hgen : ∀ (xs acc : List ℕ),
      (xs.foldl (fun a x => insertDesc row x a) acc).Perm (xs ++ acc) := by
    intro xs; induction xs with
    | nil => intro acc; exact List.Perm.refl _
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.cons_append]
      exact (ih (insertDesc row x acc)).trans
        ((List.Perm.append_left xs (insertDesc_perm row x acc)).trans List.perm_middle)
  simpa [sortDesc] using hgen B []

/-- `sortDesc row B` is sorted in descending order of `row.getD · 0`. -/
theorem sortDesc_sorted (row B : List ℕ) :
    (sortDesc row B).Pairwise fun a b => row.getD b 0 ≤ row.getD a 0 := by
  have hgen : ∀ (xs acc : List ℕ),
      (acc.Pairwise fun a b => row.getD b 0 ≤ row.getD a 0) →
      (xs.foldl (fun a x => insertDesc row x a) acc).Pairwise
        fun a b => row.getD b 0 ≤ row.getD a 0 := by
    intro xs; induction xs with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc h
      exact ih _ (insertDesc_sorted row x h)
  exact hgen B [] List.Pairwise.nil

private theorem rawBundleVal_le_take_of_sublist (row : List ℕ) {l s : List ℕ}
    (hl : l.Pairwise fun a b => row.getD b 0 ≤ row.getD a 0) (hsl : List.Sublist s l) :
    rawBundleVal row s ≤ rawBundleVal row (l.take s.length) := by
  induction l generalizing s with
  | nil =>
    cases hsl
    simp [rawBundleVal_nil]
  | cons a l ih =>
    obtain ⟨ha_ge, hl'⟩ := List.pairwise_cons.1 hl
    cases hsl with
    | cons _ hsl' =>
      cases s with
      | nil => simp [rawBundleVal_nil]
      | cons y s' =>
        have hs'_sub : List.Sublist s' l := (List.sublist_cons_self y s').trans hsl'
        have hy_mem : y ∈ l := hsl'.subset (List.mem_cons_self ..)
        have hya : row.getD y 0 ≤ row.getD a 0 := ha_ge y hy_mem
        have ih' := ih hl' hs'_sub
        simp only [List.length_cons, List.take_succ_cons, rawBundleVal_cons]
        omega
    | cons_cons _ hsl' =>
      have ih' := ih hl' hsl'
      simp only [List.length_cons, List.take_succ_cons, rawBundleVal_cons]
      omega

/-- Prefix maximality of `sortDesc`: for any nodup subset `Z` of a nodup bundle `B`, the value of
`Z` under `row` is at most the value of the top `Z.length` goods of `B` under `row`. -/
theorem rawBundleVal_le_sortDesc_take (row : List ℕ) {B Z : List ℕ} (hB : B.Nodup)
    (hZ : Z.Nodup) (hsub : ∀ g ∈ Z, g ∈ B) :
    rawBundleVal row Z ≤ rawBundleVal row ((sortDesc row B).take Z.length) := by
  set S := sortDesc row B
  have hpermS : S.Perm B := sortDesc_perm row B
  have hSnd : S.Nodup := hpermS.nodup_iff.2 hB
  let F := S.filter fun x => Z.any fun y => y == x
  have hFnd : F.Nodup := hSnd.filter _
  have hFperm : F.Perm Z := by
    rw [List.perm_ext_iff_of_nodup hFnd hZ]
    intro x
    simp only [F, List.mem_filter, List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨_, y, hyZ, rfl⟩; exact hyZ
    · intro hxZ; exact ⟨hpermS.mem_iff.2 (hsub x hxZ), x, hxZ, rfl⟩
  have hval_eq : rawBundleVal row Z = rawBundleVal row F :=
    rawBundleVal_perm row hFperm.symm
  rw [hval_eq, ← hFperm.length_eq]
  exact rawBundleVal_le_take_of_sublist row (sortDesc_sorted row B) (List.filter_sublist)

/-- **Correctness of `findMostEnviousRaw`** (Observation `obs`):
* If it returns `none`, then no `a ∈ allocAgents` `(p/q)`-strongly envies `B`.
* If it returns `some (a*, Z)`, then `a* ∈ allocAgents`, `Z` is a non-empty strict nodup subset of
  `B`, `a*` strictly `(p/q)`-envies `Z`, and no `a ∈ allocAgents` `(p/q)`-strongly envies `Z`. -/
theorem findMostEnviousRaw_spec (p q : ℕ) (V : RawInstance) (pa : List (Option ℕ))
    (allocAgents : List ℕ) {B : List ℕ} (hB : B.Nodup) :
    match findMostEnviousRaw p q V pa allocAgents B with
    | none =>
      ∀ a ∈ allocAgents, ∀ g ∈ B,
        p * rawBundleVal (V.getD a []) (B.erase g) ≤ q * rawAllocVal (V.getD a []) pa a
    | some (aStar, Z) =>
      aStar ∈ allocAgents ∧ Z.Nodup ∧ (∀ g ∈ Z, g ∈ B) ∧ 0 < Z.length ∧ Z.length < B.length ∧
        q * rawAllocVal (V.getD aStar []) pa aStar < p * rawBundleVal (V.getD aStar []) Z ∧
        (∀ a ∈ allocAgents, ∀ g ∈ Z,
          p * rawBundleVal (V.getD a []) (Z.erase g) ≤ q * rawAllocVal (V.getD a []) pa a) := by
  let predT : ℕ → Bool := fun t =>
    allocAgents.any fun a =>
      let row := V.getD a []
      decide (q * rawAllocVal row pa a < p * rawBundleVal row ((sortDesc row B).take t))
  unfold findMostEnviousRaw
  cases hfindT : (List.range B.length).find? predT with
  | none =>
    dsimp only
    intro a ha g hg
    have hnone := List.find?_eq_none.1 hfindT
    have hlt : B.length - 1 < B.length := by
      have hpos : 0 < B.length := List.length_pos_of_mem hg
      omega
    have hfalse : predT (B.length - 1) = false := by
      cases hb : predT (B.length - 1) with
      | false => rfl
      | true => exact absurd hb (hnone (B.length - 1) (List.mem_range.2 hlt))
    have hall := List.any_eq_false.1 hfalse a ha
    have hle : p * rawBundleVal (V.getD a []) ((sortDesc (V.getD a []) B).take (B.length - 1)) ≤
        q * rawAllocVal (V.getD a []) pa a := by
      by_contra hgt
      have hgt' : q * rawAllocVal (V.getD a []) pa a <
          p * rawBundleVal (V.getD a []) ((sortDesc (V.getD a []) B).take (B.length - 1)) := by
        omega
      have htrue : decide (q * rawAllocVal (V.getD a []) pa a <
          p * rawBundleVal (V.getD a []) ((sortDesc (V.getD a []) B).take (B.length - 1))) = true :=
        decide_eq_true hgt'
      exact hall htrue
    have herase_len : (B.erase g).length = B.length - 1 := List.length_erase_of_mem hg
    have hval := rawBundleVal_le_sortDesc_take (V.getD a []) hB (hB.erase g)
      (fun x hx => List.mem_of_mem_erase hx)
    rw [herase_len] at hval
    have hmul : p * rawBundleVal (V.getD a []) (B.erase g) ≤
        p * rawBundleVal (V.getD a []) ((sortDesc (V.getD a []) B).take (B.length - 1)) :=
      Nat.mul_le_mul_left p hval
    omega
  | some t =>
    dsimp only
    have ht_mem : t ∈ List.range B.length := List.mem_of_find?_eq_some hfindT
    have ht_lt : t < B.length := List.mem_range.1 ht_mem
    have ht_pred : predT t = true := List.find?_some hfindT
    have ht_min : ∀ s < t, predT s = false := by
      intro s hs
      have hnot := List.find?_eq_some_iff_append.1 hfindT
      obtain ⟨_, l1, l2, hrange, hnot1⟩ := hnot
      have hs_lt : s < B.length := by omega
      have hs_in_l1 : s ∈ l1 := by
        have hlen1 : l1.length = t := by
          have hget : (List.range B.length)[l1.length]'(by
              rw [hrange]; simp) = t := by
            simp [hrange]
          simpa using hget
        have hget_s : (List.range B.length)[s]'(by simpa using hs_lt) = s :=
          List.getElem_range (by simpa using hs_lt)
        have h1 : (l1 ++ t :: l2)[s]'(by rw [← hrange]; simp [hs_lt]) = s := by
          simpa [hrange] using hget_s
        rw [List.getElem_append_left (by omega)] at h1
        rw [← h1]
        exact List.getElem_mem (by omega)
      have hnot_s := hnot1 s hs_in_l1
      cases hb : predT s with
      | false => rfl
      | true => rw [hb] at hnot_s; exact Bool.noConfusion hnot_s
    let predA : ℕ → Bool := fun a =>
      let row := V.getD a []
      decide (q * rawAllocVal row pa a < p * rawBundleVal row ((sortDesc row B).take t))
    cases hfindA : allocAgents.find? predA with
    | none =>
      exfalso
      obtain ⟨a, ha, hpa⟩ := List.any_eq_true.1 ht_pred
      exact List.find?_eq_none.1 hfindA a ha hpa
    | some aStar =>
      dsimp only
      have haStar_mem : aStar ∈ allocAgents := List.mem_of_find?_eq_some hfindA
      have haStar_lt : q * rawAllocVal (V.getD aStar []) pa aStar <
          p * rawBundleVal (V.getD aStar []) ((sortDesc (V.getD aStar []) B).take t) := by
        have h := List.find?_some hfindA
        dsimp only [predA] at h
        exact of_decide_eq_true h
      set Z := (sortDesc (V.getD aStar []) B).take t
      have hpermS := sortDesc_perm (V.getD aStar []) B
      have hSlen : (sortDesc (V.getD aStar []) B).length = B.length := hpermS.length_eq
      have hZlen : Z.length = t := by
        simp only [Z, List.length_take, hSlen]
        exact Nat.min_eq_left (le_of_lt ht_lt)
      have hZnd : Z.Nodup := (hpermS.nodup_iff.2 hB).sublist (List.take_sublist t _)
      have hZsub : ∀ g ∈ Z, g ∈ B := fun g hg =>
        hpermS.mem_iff.1 (List.mem_of_mem_take hg)
      have ht_pos : 0 < t := by
        by_contra h0
        have ht0 : t = 0 := by omega
        dsimp only [Z] at haStar_lt
        rw [ht0, List.take_zero, rawBundleVal_nil] at haStar_lt
        simp at haStar_lt
      refine ⟨haStar_mem, hZnd, hZsub, by omega, by omega, haStar_lt, ?_⟩
      intro a ha g hg
      have herase_len : (Z.erase g).length = t - 1 := by
        rw [List.length_erase_of_mem hg, hZlen]
      have hlt_t : t - 1 < t := by omega
      have hfalse := ht_min (t - 1) hlt_t
      have hall := List.any_eq_false.1 hfalse a ha
      have hle : p * rawBundleVal (V.getD a []) ((sortDesc (V.getD a []) B).take (t - 1)) ≤
          q * rawAllocVal (V.getD a []) pa a := by
        by_contra hgt
        have hgt' : q * rawAllocVal (V.getD a []) pa a <
            p * rawBundleVal (V.getD a []) ((sortDesc (V.getD a []) B).take (t - 1)) := by
          omega
        exact hall (decide_eq_true hgt')
      have hval := rawBundleVal_le_sortDesc_take (V.getD a []) hB (hZnd.erase g)
        (fun x hx => hZsub x (List.mem_of_mem_erase hx))
      rw [herase_len] at hval
      have hmul : p * rawBundleVal (V.getD a []) (Z.erase g) ≤
          p * rawBundleVal (V.getD a []) ((sortDesc (V.getD a []) B).take (t - 1)) :=
        Nat.mul_le_mul_left p hval
      omega

private abbrev encInsIn : List ℕ × (List ℕ × ℕ) ↪ List Bool :=
  encPair (encList encNat) (encPair (encList encUnary) encUnary)

private abbrev encInsElem : (List ℕ × (List ℕ × ℕ)) × ℕ ↪ List Bool :=
  encPair encInsIn encUnary

private theorem computableInPolyTime_insertDesc :
    ComputableInPolyTime (fun p : List ℕ × (List ℕ × ℕ) => insertDesc p.1 p.2.2 p.2.1)
      encInsIn (encList encUnary) := by
  have hrow := fst (encList encNat) (encPair (encList encUnary) encUnary)
  have hl := (snd (encList encNat) (encPair (encList encUnary) encUnary)).fst'
  have hx := (snd (encList encNat) (encPair (encList encUnary) encUnary)).snd'
  have hwx : ComputableInPolyTime
      (fun q : (List ℕ × (List ℕ × ℕ)) × ℕ => q.1.1.getD q.1.2.2 0) encInsElem encNat :=
    listGetDWithInput (hrow.comp (fst encInsIn encUnary)) (hx.comp (fst encInsIn encUnary)) 0
  have hwy : ComputableInPolyTime
      (fun q : (List ℕ × (List ℕ × ℕ)) × ℕ => q.1.1.getD q.2 0) encInsElem encNat :=
    listGetDWithInput (hrow.comp (fst encInsIn encUnary)) (snd encInsIn encUnary) 0
  have hleft := filterWithInput
    (list := fun p : List ℕ × (List ℕ × ℕ) => p.2.1)
    (test := fun p y => decide (p.1.getD p.2.2 0 ≤ p.1.getD y 0))
    hl (binary_le' hwx hwy)
  have hright := filterWithInput
    (list := fun p : List ℕ × (List ℕ × ℕ) => p.2.1)
    (test := fun p y => decide (p.1.getD y 0 < p.1.getD p.2.2 0))
    hl (binary_lt' hwy hwx)
  have hsing := (cons encUnary).comp (hx.prod (const (encOut := encList encUnary) []))
  exact (listAppend encUnary).comp (((listAppend encUnary).comp (hleft.prod hsing)).prod hright)

/-- **Polynomial-time certificate for `sortDesc`**. -/
theorem computableInPolyTime_sortDesc :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => sortDesc p.1 p.2)
      (encPair (encList encNat) (encList encUnary)) (encList encUnary) := by
  unfold sortDesc
  have hrow := fst (encList encNat) (encList encUnary)
  have hB := snd (encList encNat) (encList encUnary)
  let sz : List ℕ × List ℕ → ℕ := fun p => (encPair (encList encNat) (encList encUnary) p).length
  have hself : PolyBounded sz sz := PolyBounded.self
  have hBnd : PolyBounded sz (fun p => sz p * (2 * sz p + 1)) :=
    hself.mul (((PolyBounded.const 2).mul hself).add (.const 1))
  have hstep : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ℕ => insertDesc q.1.1 q.2 q.1.2)
      (encPair (encPair (encList encNat) (encList encUnary)) encUnary) (encList encUnary) :=
    computableInPolyTime_insertDesc.comp
      (((fst (encPair (encList encNat) (encList encUnary)) encUnary).fst').prod
        (((fst (encPair (encList encNat) (encList encUnary)) encUnary).snd').prod
          (snd (encPair (encList encNat) (encList encUnary)) encUnary)))
  refine foldlWith (encP := encList encNat) (encA := encUnary) (encL := encList encUnary)
    (encB := encList encUnary)
    (par := fun p : List ℕ × List ℕ => p.1) (list := fun p => p.2) (init := fun _ => [])
    (step := fun row acc x => insertDesc row x acc)
    hrow hB (const []) hstep hBnd fun p i _ => ?_
  have hperm : ((p.2.take i).foldl (fun acc x => insertDesc p.1 x acc) []).Perm (p.2.take i) := by
    simpa [sortDesc] using sortDesc_perm p.1 (p.2.take i)
  have hlen_encList : ∀ l : List ℕ, l.length ≤ (encList encUnary l).length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih =>
      simp only [encList_cons, List.length_cons, List.length_append, length_frame]
      omega
  have hlen_le : ((p.2.take i).foldl (fun acc x => insertDesc p.1 x acc) []).length ≤
      (encList encUnary p.2).length := by
    rw [hperm.length_eq]
    exact (List.length_take_le' i p.2).trans (hlen_encList p.2)
  have hlist_bd : (encList encUnary
      ((p.2.take i).foldl (fun acc x => insertDesc p.1 x acc) [])).length ≤
      ((p.2.take i).foldl (fun acc x => insertDesc p.1 x acc) []).length *
        (2 * (encList encUnary p.2).length + 1) := by
    refine length_encList_le encUnary _ fun x hx => ?_
    have hx2 : x ∈ p.2 := List.mem_of_mem_take (hperm.mem_iff.1 hx)
    exact length_le_encList_of_mem encUnary hx2
  have hB_le : (encList encUnary p.2).length ≤ sz p := by
    dsimp only [sz]
    rw [length_encPair]
    omega
  calc
    (encList encUnary ((p.2.take i).foldl (fun acc x => insertDesc p.1 x acc) [])).length
      ≤ ((p.2.take i).foldl (fun acc x => insertDesc p.1 x acc) []).length *
          (2 * (encList encUnary p.2).length + 1) := hlist_bd
    _ ≤ (encList encUnary p.2).length * (2 * (encList encUnary p.2).length + 1) :=
        Nat.mul_le_mul_right _ hlen_le
    _ ≤ sz p * (2 * sz p + 1) :=
        Nat.mul_le_mul hB_le (by omega)

/-- Input encoding for `findMostEnviousRaw`: `(((V, pa), allocAgents), B)`. -/
abbrev encMostEnviousIn :
    ((RawInstance × List (Option ℕ)) × List ℕ) × List ℕ ↪ List Bool :=
  encPair (encPair (encPair encInstanceBin encPartialAllocU) (encList encUnary))
    (encList encUnary)

private abbrev encME_L : (RawInstance × List (Option ℕ)) × List ℕ ↪ List Bool :=
  encPair (encPair encInstanceBin encPartialAllocU) (encList encUnary)

private abbrev encME_T :
    (((RawInstance × List (Option ℕ)) × List ℕ) × List ℕ) × ℕ ↪ List Bool :=
  encPair encMostEnviousIn encUnary

private abbrev encME_TA :
    ((((RawInstance × List (Option ℕ)) × List ℕ) × List ℕ) × ℕ) × ℕ ↪ List Bool :=
  encPair encME_T encUnary

private def meCondA (p q : ℕ)
    (r : ((((RawInstance × List (Option ℕ)) × List ℕ) × List ℕ) × ℕ) × ℕ) : Bool :=
  let row := r.1.1.1.1.1.getD r.2 []
  decide (q * rawAllocVal row r.1.1.1.1.2 r.2 <
    p * rawBundleVal row ((sortDesc row r.1.1.2).take r.1.2))

private def mePredT (p q : ℕ)
    (s : (((RawInstance × List (Option ℕ)) × List ℕ) × List ℕ) × ℕ) : Bool :=
  s.1.1.2.any fun a => meCondA p q (s, a)

private def meBodyT (p q : ℕ)
    (s : (((RawInstance × List (Option ℕ)) × List ℕ) × List ℕ) × ℕ) : Option (ℕ × List ℕ) :=
  match s.1.1.2.find? fun a => meCondA p q (s, a) with
  | none => none
  | some a => some (a, (sortDesc (s.1.1.1.1.getD a []) s.1.2).take s.2)

private theorem computableInPolyTime_meCondA (p q : ℕ) :
    ComputableInPolyTime (meCondA p q) encME_TA encBool := by
  have h1 := fst encME_T encUnary
  have h2 := (fst encMostEnviousIn encUnary).comp h1
  have h3 := (fst encME_L (encList encUnary)).comp h2
  have h4 := (fst (encPair encInstanceBin encPartialAllocU) (encList encUnary)).comp h3
  have hV := (fst encInstanceBin encPartialAllocU).comp h4
  have hpa := (snd encInstanceBin encPartialAllocU).comp h4
  have hB := (snd encME_L (encList encUnary)).comp h2
  have ht := (snd encMostEnviousIn encUnary).comp h1
  have ha := snd encME_T encUnary
  have hrow := listGetDWithInput hV ha []
  have hprefix := listTakeWithInput (computableInPolyTime_sortDesc.comp (hrow.prod hB)) ht
  have haval := computableInPolyTime_rawAllocVal.comp ((hrow.prod hpa).prod ha)
  have hbval := computableInPolyTime_rawBundleVal.comp (hrow.prod hprefix)
  exact (binary_lt' (binary_mul' (const q) haval) (binary_mul' (const p) hbval)).of_enc_eq
    fun _ => congrArg encBool (by unfold meCondA; rfl)

private theorem computableInPolyTime_mePredT (p q : ℕ) :
    ComputableInPolyTime (mePredT p q) encME_T encBool := by
  have halloc := (snd (encPair encInstanceBin encPartialAllocU) (encList encUnary)).comp
    ((fst encME_L (encList encUnary)).comp (fst encMostEnviousIn encUnary))
  exact (anyWithInput (list := fun s => s.1.1.2) (test := fun s a => meCondA p q (s, a))
    halloc (computableInPolyTime_meCondA p q)).of_enc_eq
    fun _ => congrArg encBool (by unfold mePredT; rfl)

private theorem computableInPolyTime_meBodyT (p q : ℕ) :
    ComputableInPolyTime (meBodyT p q) encME_T
      (encOption (encPair encUnary (encList encUnary))) := by
  have halloc := (snd (encPair encInstanceBin encPartialAllocU) (encList encUnary)).comp
    ((fst encME_L (encList encUnary)).comp (fst encMostEnviousIn encUnary))
  have hfindA := findWithInput (list := fun s => s.1.1.2) (test := fun s a => meCondA p q (s, a))
    halloc (computableInPolyTime_meCondA p q)
  have h1 := fst encME_T encUnary
  have h2 := (fst encMostEnviousIn encUnary).comp h1
  have h3 := (fst encME_L (encList encUnary)).comp h2
  have h4 := (fst (encPair encInstanceBin encPartialAllocU) (encList encUnary)).comp h3
  have hV := (fst encInstanceBin encPartialAllocU).comp h4
  have hB := (snd encME_L (encList encUnary)).comp h2
  have ht := (snd encMostEnviousIn encUnary).comp h1
  have ha := snd encME_T encUnary
  have hrow := listGetDWithInput hV ha []
  have hprefix := listTakeWithInput (computableInPolyTime_sortDesc.comp (hrow.prod hB)) ht
  have helim := optionElimWithInput
    (value := fun s => s.1.1.2.find? fun a => meCondA p q (s, a))
    (fallback := fun _ => (none : Option (ℕ × List ℕ)))
    (body := fun s a => some (a, (sortDesc (s.1.1.1.1.getD a []) s.1.2).take s.2))
    hfindA (const none) ((optionSome (encPair encUnary (encList encUnary))).comp (ha.prod hprefix))
  exact helim.of_enc_eq fun s => congrArg (encOption (encPair encUnary (encList encUnary))) (by
    unfold meBodyT
    cases s.1.1.2.find? (fun a => meCondA p q (s, a)) <;> rfl)

/-- **Polynomial-time certificate for `findMostEnviousRaw p q`** (Observation `obs`). -/
theorem computableInPolyTime_findMostEnviousRaw (p q : ℕ) :
    ComputableInPolyTime
      (fun x : ((RawInstance × List (Option ℕ)) × List ℕ) × List ℕ =>
        findMostEnviousRaw p q x.1.1.1 x.1.1.2 x.1.2 x.2)
      encMostEnviousIn (encOption (encPair encUnary (encList encUnary))) := by
  have hB := snd encME_L (encList encUnary)
  have hfindT := findWithInput
    (list := fun x : ((RawInstance × List (Option ℕ)) × List ℕ) × List ℕ =>
      List.range x.2.length)
    (test := fun x t => mePredT p q (x, t))
    (range.comp ((length_list encUnary).comp hB))
    (computableInPolyTime_mePredT p q)
  have hfinal := optionElimWithInput
    (value := fun x : ((RawInstance × List (Option ℕ)) × List ℕ) × List ℕ =>
      (List.range x.2.length).find? fun t => mePredT p q (x, t))
    (fallback := fun _ => (none : Option (ℕ × List ℕ)))
    (body := fun x t => meBodyT p q (x, t))
    hfindT (const none) (computableInPolyTime_meBodyT p q)
  exact hfinal.of_enc_eq fun x => congrArg (encOption (encPair encUnary (encList encUnary))) (by
    unfold findMostEnviousRaw meBodyT mePredT meCondA
    cases (List.range x.2.length).find? _ <;> rfl)

end MostEnviousPolyTime

end Papers.arxiv_2409_01963
