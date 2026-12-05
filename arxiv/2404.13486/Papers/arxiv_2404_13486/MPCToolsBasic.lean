module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.MPCTreeScan

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Deterministic MPC Primitives: Inversion, Prefix Scans, and Parallel Replication

This module formalizes the deterministic constant-round MPC primitives of Section 2.2
(`main.tex:320-335`) of Jaehyun Koo, *An Optimal MPC Algorithm for Subunit-Monge Matrix
Multiplication, with Applications to LIS* (`arXiv:2404.13486`), together with deterministic
constant-round segmented fill / parallel replication (used in our Case-1 repair of subgrid
point population).

## Main definitions

- `sortByKey`: deterministic merge sort on `(ℕ × V)` pairs by ascending key.
- `mpcInvPermProto`: 2-round deterministic MPC protocol computing the inverse of a distributed
  permutation (`\label{lem:tools_inv}`, `main.tex:323-329`).
- `mpcPrefixScanExclProto`, `mpcPrefixScanInclProto`: `(2 * L + 2)`-round deterministic array
  prefix-scan protocols over any associative monoid `(M, op, e)` (`\label{lem:tools_prefix}`,
  `main.tex:332-335`).
- `lastSomeOp`: "last-`some`-wins" associative monoid on `Option X` powering congestion-free
  parallel replication and broadcast.

## Main results

- `sortByKey_eq_of_perm_pairwise`: `sortByKey` recovers any strictly key-sorted target list.
- `mpcInvPermProto_correct`, `mpcInvPermProto_respectsSpace`: exactness and space bound for
  distributed permutation inversion.
- `treePrefixProto_correct`, `treePrefixProto_respectsSpace`: exactness and `(L + 1) * B + 1`
  space bound for `B`-ary tree prefix scans over any monoid `(M, op, e)`.
- `mpcPrefixScanExclProto_correct`, `mpcPrefixScanExclProto_respectsSpace`,
  `mpcPrefixScanInclProto_correct`, `mpcPrefixScanInclProto_respectsSpace`: distributed array
  prefix-scan correctness and space bounds.
- `mpcSegmentedFill_correct`, `mpcSegmentedFill_respectsSpace`,
  `scanListIncl_lastSome_replicate`: congestion-free segmented fill and parallel replication.
-/

public section

namespace Papers.arxiv_2404_13486

section InversePermutation

/-- Sort a list of `(key, val)` pairs by ascending `key` via deterministic merge sort. -/
def sortByKey {V : Type*} (l : List (ℕ × V)) : List (ℕ × V) :=
  l.mergeSort (fun a b ↦ decide (a.1 ≤ b.1))

/-- Length preservation for `sortByKey`. -/
theorem sortByKey_length {V : Type*} (l : List (ℕ × V)) : (sortByKey l).length = l.length :=
  List.length_mergeSort l

/-- Permutation preservation for `sortByKey`. -/
theorem sortByKey_perm {V : Type*} (l : List (ℕ × V)) : (sortByKey l).Perm l :=
  List.mergeSort_perm l _

/-- 2-round deterministic MPC protocol computing `σ⁻¹` from `σ` distributed as `(i, σ i)` pairs
with block size `b` (`\label{lem:tools_inv}`, `main.tex:323-329`):
- Round 0: each machine routes every `(i, j)` to machine `j / b` as `(j, i)`.
- Round 1: each machine sorts its received `≤ b` pairs by ascending `j`. -/
def mpcInvPermProto (m b : ℕ) (hm : 0 < m) : MPCProtocol m (ℕ × ℕ) :=
  (MPCProtocol.route fun _ mem ↦
    mem.map fun p ↦ (⟨min (p.2 / b) (m - 1), by omega⟩, (p.2, p.1))).seq 1
  (MPCProtocol.localStep fun _ mem ↦ sortByKey mem)

/-- `sortByKey` of any permutation of a strictly key-sorted list recovers that exact list. -/
theorem sortByKey_eq_of_perm_pairwise {V : Type*} {l target : List (ℕ × V)}
    (hperm : l.Perm target) (hpair : target.Pairwise (fun a b ↦ a.1 < b.1)) :
    sortByKey l = target := by
  unfold sortByKey
  have hsorted : (l.mergeSort (fun a b ↦ decide (a.1 ≤ b.1))).Pairwise
      (fun a b ↦ decide (a.1 ≤ b.1) = true) := by
    apply List.pairwise_mergeSort
    · intro a b c hab hbc
      simp only [decide_eq_true_eq] at hab hbc ⊢; omega
    · intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have hperm2 : (l.mergeSort (fun a b ↦ decide (a.1 ≤ b.1))).Perm target :=
    (List.mergeSort_perm l _).trans hperm
  have hsorted_le : (l.mergeSort (fun a b ↦ decide (a.1 ≤ b.1))).Pairwise (fun a b ↦ a.1 ≤ b.1) :=
    List.Pairwise.imp (fun h ↦ of_decide_eq_true h) hsorted
  have hkeys_nd : (target.map Prod.fst).Nodup :=
    List.Pairwise.imp ne_of_lt (List.pairwise_map.mpr hpair)
  have hsorted_lt :
      (l.mergeSort (fun a b ↦ decide (a.1 ≤ b.1))).Pairwise (fun a b ↦ a.1 < b.1) := by
    have hnd_keys : ((l.mergeSort (fun a b ↦ decide (a.1 ≤ b.1))).map Prod.fst).Nodup :=
      (hperm2.map Prod.fst).nodup_iff.mpr hkeys_nd
    have hnd_pw : (l.mergeSort (fun a b ↦ decide (a.1 ≤ b.1))).Pairwise (fun a b ↦ a.1 ≠ b.1) :=
      List.pairwise_map.mp hnd_keys
    exact List.Pairwise.imp₂ (fun _ _ hab hne ↦ lt_of_le_of_ne hab hne) hsorted_le hnd_pw
  have huniq : ∀ (xs ys : List (ℕ × V)), xs.Perm ys →
      xs.Pairwise (fun a b ↦ a.1 < b.1) → ys.Pairwise (fun a b ↦ a.1 < b.1) → xs = ys := by
    intro xs
    induction xs with
    | nil => intro ys hp _ _; exact hp.nil_eq
    | cons x xt ih =>
      intro ys hp hx hy
      cases ys with
      | nil => exact absurd hp.symm.nil_eq (by simp)
      | cons y yt =>
        rw [List.pairwise_cons] at hx hy
        have hxmem : x ∈ y :: yt := hp.subset List.mem_cons_self
        have hymem : y ∈ x :: xt := hp.symm.subset List.mem_cons_self
        have hxy : x = y := by
          rcases List.mem_cons.mp hxmem with rfl | hxt
          · rfl
          · rcases List.mem_cons.mp hymem with rfl | hyt
            · rfl
            · have h1 := hy.1 x hxt
              have h2 := hx.1 y hyt
              omega
        subst hxy
        exact congrArg (x :: ·) (ih yt hp.cons_inv hx.2 hy.2)
  exact huniq _ _ hperm2 hsorted_lt hpair

/-- **Correctness of `mpcInvPermProto`** (`\label{lem:tools_inv}`, `main.tex:323-329`):
given `σ : Equiv.Perm (Fin n)` distributed as `(i, σ i)` across `m` machines (`n ≤ m * b`),
2 rounds produce `σ.symm` distributed as `(j, σ.symm j)`. -/
theorem mpcInvPermProto_correct {m n b : ℕ} (hm : 0 < m) (hb : 0 < b) (hnm : n ≤ m * b)
    (σ : Equiv.Perm (Fin n)) (v : Fin m) :
    (mpcInvPermProto m b hm).run
      (distArray b (fun i : Fin n ↦ (i.val, (σ i).val))) 2 v =
      distArray b (fun j : Fin n ↦ (j.val, (σ.symm j).val)) v := by
  have h2 : (2 : ℕ) = 1 + 1 := rfl
  rw [h2, mpcInvPermProto, MPCProtocol.run_seq, MPCProtocol.run_localStep, MPCProtocol.run_route]
  let recL := deliver (fun u : Fin m ↦
    (distArray b (fun i : Fin n ↦ (i.val, (σ i).val)) u).map
      fun p ↦ (⟨min (p.2 / b) (m - 1), by omega⟩, (p.2, p.1))) v
  let tgt := distArray b (fun j : Fin n ↦ (j.val, (σ.symm j).val)) v
  change sortByKey recL = tgt
  have hflat : recL =
      ((List.finRange n).map fun i : Fin n ↦ (i.val, (σ i).val)).filterMap fun p ↦
        if (⟨min (p.2 / b) (m - 1), by omega⟩ : Fin m) = v then some (p.2, p.1) else none := by
    dsimp only [recL]
    rw [deliver_eq_flatMap]
    have hstep : ∀ u : Fin m,
        (((distArray b (fun i : Fin n ↦ (i.val, (σ i).val)) u).map
          fun p ↦ ((⟨min (p.2 / b) (m - 1), by omega⟩ : Fin m), (p.2, p.1))).filterMap
          fun q ↦ if q.1 = v then some q.2 else none) =
        (distArray b (fun i : Fin n ↦ (i.val, (σ i).val)) u).filterMap
          fun p ↦ if (⟨min (p.2 / b) (m - 1), by omega⟩ : Fin m) = v then some (p.2, p.1)
            else none := by
      intro u; rw [List.filterMap_map]; rfl
    simp_rw [hstep, ← List.filterMap_flatMap]
    rw [distArray_flatMap_eq hb hnm, List.ofFn_eq_map]
  have hrec_eq : recL =
      ((List.finRange n).filter fun i : Fin n ↦ decide ((σ i).val / b = v.val)).map
        fun i ↦ ((σ i).val, i.val) := by
    rw [hflat, List.filterMap_map]
    have haux : ∀ l : List (Fin n),
        (l.filterMap fun i : Fin n ↦
          if (⟨min ((σ i).val / b) (m - 1), by omega⟩ : Fin m) = v then
            some ((σ i).val, i.val)
          else none) =
        (l.filter fun i : Fin n ↦ decide ((σ i).val / b = v.val)).map
          fun i ↦ ((σ i).val, i.val) := by
      intro l
      induction l with
      | nil => rfl
      | cons i t ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        have hlt : (σ i).val / b < m :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_le (σ i).isLt (mul_comm m b ▸ hnm))
        have hiff : (⟨min ((σ i).val / b) (m - 1), by omega⟩ : Fin m) = v ↔
            (σ i).val / b = v.val := by
          constructor
          · intro h; have := congrArg Fin.val h; dsimp only at this; omega
          · intro h; apply Fin.ext; dsimp only; omega
        by_cases hcond : (σ i).val / b = v.val
        · have h1 := hiff.mpr hcond
          rw [h1]
          simp only [hcond, decide_true, ↓reduceIte, List.map_cons, ih]
        · have h1 : (⟨min ((σ i).val / b) (m - 1), by omega⟩ : Fin m) ≠ v :=
            fun h ↦ hcond (hiff.mp h)
          simp only [h1, hcond, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
    exact haux (List.finRange n)
  have htgt_eq : tgt =
      ((List.finRange n).filter fun j : Fin n ↦ decide (j.val / b = v.val)).map
        fun j ↦ (j.val, (σ.symm j).val) := by
    dsimp only [tgt]
    rw [distArray_eq_filterMap]
    have haux : ∀ l : List (Fin n),
        (l.filterMap fun j : Fin n ↦ if j.val / b = v.val then some (j.val, (σ.symm j).val)
          else none) =
        (l.filter fun j : Fin n ↦ decide (j.val / b = v.val)).map
          fun j ↦ (j.val, (σ.symm j).val) := by
      intro l
      induction l with
      | nil => rfl
      | cons j t ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        by_cases h : j.val / b = v.val
        · simp only [h, decide_true, ↓reduceIte, List.map_cons, ih]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
    exact haux (List.finRange n)
  have hperm : recL.Perm tgt := by
    rw [hrec_eq, htgt_eq]
    have hperm_fin : ((List.finRange n).map σ).Perm (List.finRange n) := by
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective)
        (List.nodup_finRange n)]
      intro j
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨σ.symm j, Equiv.apply_symm_apply σ j⟩
    have hfilt := hperm_fin.filter (fun j : Fin n ↦ decide (j.val / b = v.val))
    rw [List.filter_map] at hfilt
    have hmap := hfilt.map (fun j : Fin n ↦ (j.val, (σ.symm j).val))
    rw [List.map_map] at hmap
    have hfn : (fun j : Fin n ↦ (j.val, (σ.symm j).val)) ∘ σ =
        fun i : Fin n ↦ ((σ i).val, i.val) := by
      funext i; simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [hfn] at hmap
    exact hmap
  have hpair : tgt.Pairwise (fun a b ↦ a.1 < b.1) := by
    rw [htgt_eq, List.pairwise_map]
    exact (List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
      simp only [List.getElem_finRange]; exact hab).filter _
  exact sortByKey_eq_of_perm_pairwise hperm hpair

/-- Space bound for `mpcInvPermProto`: every machine sends and receives at most `b` pairs in each
of its 2 rounds. -/
theorem mpcInvPermProto_respectsSpace {m n b : ℕ} (hm : 0 < m) (hb : 0 < b) (hnm : n ≤ m * b)
    (σ : Equiv.Perm (Fin n)) :
    (mpcInvPermProto m b hm).RespectsSpace
      (distArray b (fun i : Fin n ↦ (i.val, (σ i).val))) 2 b := by
  have h2 : (2 : ℕ) = 1 + 1 := rfl
  rw [h2, mpcInvPermProto]
  have hlen_rec : ∀ v : Fin m,
      ((MPCProtocol.route fun _ mem ↦
        mem.map fun p : ℕ × ℕ ↦ (⟨min (p.2 / b) (m - 1), by omega⟩, (p.2, p.1))).run
          (distArray b fun i : Fin n ↦ (i.val, (σ i).val)) 1 v).length ≤ b := by
    intro v
    have hc := mpcInvPermProto_correct hm hb hnm σ v
    rw [h2, mpcInvPermProto, MPCProtocol.run_seq, MPCProtocol.run_localStep] at hc
    have hlen : (sortByKey _).length =
        (distArray b (fun j : Fin n ↦ (j.val, (σ.symm j).val)) v).length :=
      congrArg List.length hc
    rw [sortByKey_length] at hlen
    rw [hlen]
    exact distArray_length_le hb _ v
  refine MPCProtocol.respectsSpace_seq
    (MPCProtocol.respectsSpace_route _ _ _ (fun u ↦ distArray_length_le hb _ u)
      (fun u ↦ by simp only [List.length_map]; exact distArray_length_le hb _ u)
      (fun v ↦ by simpa [MPCProtocol.run_route] using hlen_rec v))
    (MPCProtocol.respectsSpace_localStep _ _ _ hlen_rec
      (fun v ↦ by rw [sortByKey_length]; exact hlen_rec v))

end InversePermutation

section TreeDownsweepAndScans

variable {M : Type*}

/-- Helper: `flatMap` of a single-index indicator over `List.finRange m`. -/
private lemma finRange_flatMap_ite {m : ℕ} {α : Type*} (p₀ : Fin m) (x : List α) :
    ((List.finRange m).flatMap fun w : Fin m ↦ if w = p₀ then x else []) = x := by
  have haux : ∀ (l : List (Fin m)), l.Nodup → p₀ ∈ l →
      (l.flatMap fun w ↦ if w = p₀ then x else []) = x := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons]
      by_cases ha : a = p₀
      · subst ha; simp only [↓reduceIte]
        have hnil : (t.flatMap fun w ↦ if w = a then x else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro w hw; simp [show w ≠ a from fun h ↦ hnd.1 (h ▸ hw)]
        rw [hnil, List.append_nil]
      · simp only [ha, ↓reduceIte, List.nil_append]
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact absurd rfl ha
        · exact ih hnd.2 ht
  exact haux (List.finRange m) (List.nodup_finRange m) (List.mem_finRange p₀)

/-- Helper: when every machine `w` sends `((leftItems (st w)).map fun x ↦ (w, Sum.inl x)) ++ g w`
where `g w` contains only `Sum.inr` messages, `deliver` preserves `leftItems (st u)` and puts the
filtered `g` messages into `rightItems`. -/
private lemma deliver_keepInl_append_inr {m : ℕ} {A B : Type*}
    (st : Fin m → List (A ⊕ B)) (g : Fin m → List (Fin m × (A ⊕ B)))
    (hg : ∀ w p, p ∈ g w → ∀ a, p.2 ≠ Sum.inl a) (u : Fin m) :
    leftItems (deliver (fun w ↦ (leftItems (st w)).map (fun x ↦ (w, Sum.inl x)) ++ g w) u) =
      leftItems (st u) ∧
    rightItems (deliver (fun w ↦ (leftItems (st w)).map (fun x ↦ (w, Sum.inl x)) ++ g w) u) =
      (List.finRange m).flatMap fun w ↦
        rightItems ((g w).filterMap fun p ↦ if p.1 = u then some p.2 else none) := by
  constructor
  · rw [deliver_eq_flatMap, leftItems_flatMap]
    have hpiece : ∀ w : Fin m,
        leftItems ((((leftItems (st w)).map fun x ↦ (w, (Sum.inl x : A ⊕ B))) ++ g w).filterMap
          fun p ↦ if p.1 = u then some p.2 else none) =
        if w = u then leftItems (st u) else [] := by
      intro w
      rw [List.filterMap_append, leftItems_append]
      have h2nil : leftItems ((g w).filterMap fun p ↦ if p.1 = u then some p.2 else none) = [] := by
        rw [leftItems_eq_nil_iff]
        intro x hx a
        rcases List.mem_filterMap.mp hx with ⟨p, hp, hpeq⟩
        split_ifs at hpeq with hp1
        simp only [Option.some.injEq] at hpeq
        subst hpeq
        exact hg w p hp a
      rw [h2nil, List.append_nil]
      by_cases hwu : w = u
      · subst hwu; simp only [↓reduceIte]
        generalize leftItems (st w) = xs
        induction xs with | nil => simp | cons a t _ => simp
      · simp only [hwu, ↓reduceIte]
        generalize leftItems (st w) = xs
        induction xs with | nil => simp | cons a t _ => simp [hwu]
    simp_rw [hpiece]
    exact finRange_flatMap_ite u (leftItems (st u))
  · rw [deliver_eq_flatMap, rightItems_flatMap]
    refine List.flatMap_congr fun w _ ↦ ?_
    rw [List.filterMap_append, rightItems_append]
    have h1nil : rightItems (((leftItems (st w)).map fun x ↦ (w, (Sum.inl x : A ⊕ B))).filterMap
        fun p ↦ if p.1 = u then some p.2 else none) = [] := by
      rw [rightItems_eq_nil_iff]
      intro x hx b
      rcases List.mem_filterMap.mp hx with ⟨p, hp, hpeq⟩
      split_ifs at hpeq with hp1
      simp only [Option.some.injEq] at hpeq
      subst hpeq
      rcases List.mem_map.mp hp with ⟨y, _, hy⟩
      cases hy; intro h; cases h
    rw [h1nil, List.nil_append]

/-- Downsweep state invariant for `treePrefixProto` at round `L + j` (`1 ≤ j ≤ L`). -/
private lemma treePrefixProto_downsweep (op : M → M → M) (e : M)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a)
    {m B L : ℕ} (hB : 0 < B) (hmL : m ≤ B ^ L) (v : Fin m → M) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ L) :
    ∀ u : Fin m,
      leftItems ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) (L + j) u) =
        leftItems ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) L u) ∧
      rightItems ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) (L + j) u) =
        if u.val % B ^ (L - j) = 0 then [(L - j, rangeProd op e v 0 u.val)] else [] := by
  have hmain : ∀ k : ℕ, k < L → ∀ u : Fin m,
      leftItems ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) (L + (k + 1)) u) =
        leftItems ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) L u) ∧
      rightItems ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) (L + (k + 1)) u) =
        if u.val % B ^ (L - 1 - k) = 0 then [(L - 1 - k, rangeProd op e v 0 u.val)] else [] := by
    intro k
    induction k with
    | zero =>
      intro hk u
      let st := (treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) L
      have hup := treePrefixProto_upsweep op e hassoc hleft hright hB v (r := L) le_rfl
      have hlt2L : L < 2 * L := by omega
      have hd : 2 * L - 1 - L = L - 1 := by omega
      have hd1 : L - 1 + 1 = L := by omega
      let g : Fin m → List (Fin m × TreeMsg M) := fun w ↦
        if w.val = 0 then
          (List.range B).filterMap fun c ↦
            if hlt : c * B ^ (L - 1) < m then
              some (⟨c * B ^ (L - 1), hlt⟩,
                Sum.inr (L - 1, rangeProd op e v 0 (c * B ^ (L - 1))))
            else none
        else []
      have hstep_eq : ∀ w : Fin m,
          (treePrefixProto m B L op e).step L w (st w) =
          (leftItems (st w)).map (fun x ↦ (w, (Sum.inl x : TreeMsg M))) ++ g w := by
        intro w
        rw [treePrefixProto_step_downsweep op e le_rfl hlt2L w (st w)]
        dsimp only [g]
        simp only [hd, hd1, ↓reduceIte]
        have hdiv_iff : w.val % B ^ L = 0 ↔ w.val = 0 := by
          have hwlt : w.val < B ^ L := lt_of_lt_of_le w.isLt hmL
          rw [Nat.mod_eq_of_lt hwlt]
        by_cases hw0 : w.val = 0
        · have hdiv : w.val % B ^ L = 0 := hdiv_iff.mpr hw0
          simp only [hw0, ↓reduceIte]
          have hch := (hup w).1 (L - 1)
          have hltL : L - 1 < L := by omega
          simp only [hltL, ↓reduceIte] at hch
          change _ ++ ((scanChildren op e (getLevelChildren (L - 1) (st w))).filterMap _) = _
          rw [hch]
          have he0 : rangeProd op e v 0 w.val = e := by
            rw [hw0]; exact rangeProd_empty op e v le_rfl
          have hsc := scanChildren_expectedChildren op e hassoc hleft hright v (L - 1) w
            (by rw [hd1]; exact hdiv)
          rw [he0] at hsc
          rw [hsc]
          congr 1
          simp only [hw0, zero_add]
          generalize List.range B = Lr
          induction Lr with
          | nil => rfl
          | cons c t iht =>
            simp only [List.filterMap_cons]
            by_cases hlt : c * B ^ (L - 1) < m
            · simp only [hlt, ↓reduceIte, ↓reduceDIte, List.filterMap_cons, iht]
            · simp only [hlt, ↓reduceIte, ↓reduceDIte, iht]
        · have hndiv : ¬ (w.val % B ^ L = 0) := fun h ↦ hw0 (hdiv_iff.mp h)
          simp only [hw0, hndiv, ↓reduceIte]
      have hdel : (treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) (L + 1) u =
          deliver (fun w ↦ (treePrefixProto m B L op e).step L w (st w)) u := by
        rw [MPCProtocol.run_succ, MPCProtocol.stepRound_apply]
      rw [hdel]
      simp_rw [hstep_eq]
      have hg_inr : ∀ w p, p ∈ g w → ∀ a, p.2 ≠ Sum.inl a := by
        intro w p hp a
        dsimp only [g] at hp
        split_ifs at hp with hw0
        · rcases List.mem_filterMap.mp hp with ⟨c, _, hcEq⟩
          split_ifs at hcEq with hlt
          simp only [Option.some.injEq] at hcEq
          rw [← hcEq]; intro h; cases h
        · cases hp
      have hsp := deliver_keepInl_append_inr st g hg_inr u
      refine ⟨hsp.1, ?_⟩
      rw [hsp.2]
      have hpiece : ∀ w : Fin m,
          rightItems ((g w).filterMap fun p ↦ if p.1 = u then some p.2 else none) =
          if w.val = 0 then
            if u.val % B ^ (L - 1) = 0 then [(L - 1, rangeProd op e v 0 u.val)] else []
          else [] := by
        intro w
        dsimp only [g]
        by_cases hw0 : w.val = 0
        · simp only [hw0, ↓reduceIte]
          have hpow_pos : 0 < B ^ (L - 1) := pow_pos hB _
          have hfilt_c : ∀ l : List ℕ, l.Nodup →
              rightItems ((l.filterMap fun c ↦
                if hlt : c * B ^ (L - 1) < m then
                  some ((⟨c * B ^ (L - 1), hlt⟩ : Fin m),
                    (Sum.inr (L - 1, rangeProd op e v 0 (c * B ^ (L - 1))) : TreeMsg M))
                else none).filterMap fun p ↦ if p.1 = u then some p.2 else none) =
              if u.val % B ^ (L - 1) = 0 ∧ u.val / B ^ (L - 1) ∈ l then
                [(L - 1, rangeProd op e v 0 u.val)]
              else [] := by
            intro l hnd
            induction l with
            | nil => simp
            | cons c t iht =>
              rw [List.nodup_cons] at hnd
              simp only [List.filterMap_cons]
              by_cases hlt : c * B ^ (L - 1) < m
              · simp only [hlt, ↓reduceDIte, List.filterMap_cons]
                by_cases heq : (⟨c * B ^ (L - 1), hlt⟩ : Fin m) = u
                · have hval : c * B ^ (L - 1) = u.val := congrArg Fin.val heq
                  have hmod : u.val % B ^ (L - 1) = 0 := by rw [← hval, Nat.mul_mod_left]
                  have hdiv : u.val / B ^ (L - 1) = c := by
                    rw [← hval, Nat.mul_div_cancel _ hpow_pos]
                  have hnotmem : u.val / B ^ (L - 1) ∉ t := by rw [hdiv]; exact hnd.1
                  have hmem : u.val / B ^ (L - 1) ∈ c :: t := by
                    rw [hdiv]; exact List.mem_cons_self
                  simp only [heq, ↓reduceIte, rightItems_cons_inr]
                  have htail := iht hnd.2
                  rw [htail, hval]
                  simp [hmod, hnotmem, hmem]
                · have hne : ¬ (u.val % B ^ (L - 1) = 0 ∧ u.val / B ^ (L - 1) = c) := by
                    rintro ⟨hmod, hdiv⟩
                    apply heq; apply Fin.ext
                    have hdm := Nat.div_add_mod u.val (B ^ (L - 1))
                    rw [hdiv, hmod, add_zero, mul_comm] at hdm
                    exact hdm
                  simp only [heq, ↓reduceIte]
                  rw [iht hnd.2]
                  have hiff : (u.val % B ^ (L - 1) = 0 ∧ u.val / B ^ (L - 1) ∈ t) ↔
                      (u.val % B ^ (L - 1) = 0 ∧ u.val / B ^ (L - 1) ∈ c :: t) := by
                    simp only [List.mem_cons]
                    constructor
                    · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
                    · rintro ⟨h1, rfl | h2⟩
                      · exact absurd ⟨h1, rfl⟩ hne
                      · exact ⟨h1, h2⟩
                  simp only [hiff]
              · simp only [hlt, ↓reduceDIte]
                rw [iht hnd.2]
                have hne : ¬ (u.val % B ^ (L - 1) = 0 ∧ u.val / B ^ (L - 1) = c) := by
                  rintro ⟨hmod, hdiv⟩
                  have hdm := Nat.div_add_mod u.val (B ^ (L - 1))
                  rw [hdiv, hmod, add_zero, mul_comm] at hdm
                  exact hlt (hdm.symm ▸ u.isLt)
                have hiff : (u.val % B ^ (L - 1) = 0 ∧ u.val / B ^ (L - 1) ∈ t) ↔
                    (u.val % B ^ (L - 1) = 0 ∧ u.val / B ^ (L - 1) ∈ c :: t) := by
                  simp only [List.mem_cons]
                  constructor
                  · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
                  · rintro ⟨h1, rfl | h2⟩
                    · exact absurd ⟨h1, rfl⟩ hne
                    · exact ⟨h1, h2⟩
                simp only [hiff]
          rw [hfilt_c (List.range B) List.nodup_range]
          have hltB : u.val / B ^ (L - 1) < B := by
            have h1 : u.val < B ^ (L - 1) * B := by
              rw [← pow_succ, hd1]; exact lt_of_lt_of_le u.isLt hmL
            exact Nat.div_lt_of_lt_mul (mul_comm B (B ^ (L - 1)) ▸ h1)
          simp [List.mem_range, hltB]
        · simp [hw0]
      simp_rw [hpiece]
      have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ u)
      let w₀ : Fin m := ⟨0, hm0⟩
      have hw0_iff : ∀ w : Fin m, w.val = 0 ↔ w = w₀ := fun w ↦
        ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
      simp_rw [hw0_iff]
      simpa using finRange_flatMap_ite w₀
        (if u.val % B ^ (L - 1) = 0 then [(L - 1, rangeProd op e v 0 u.val)] else [])
    | succ k ih =>
      intro hk u
      have ihk := ih (by omega)
      have hup := treePrefixProto_upsweep op e hassoc hleft hright hB v (r := L) le_rfl
      let r := L + (k + 1)
      let st := (treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) r
      have hr1 : L ≤ r := by omega
      have hlt2L : r < 2 * L := by omega
      have hneL : r ≠ L := by omega
      let d := L - 1 - (k + 1)
      have hd : 2 * L - 1 - r = d := by omega
      have hd1 : d + 1 = L - 1 - k := by omega
      have hglc_eq : ∀ w : Fin m, getLevelChildren d (st w) = expectedChildren op e B v d w := by
        intro w
        rw [getLevelChildren_eq_leftItems, (ihk w).1, ← getLevelChildren_eq_leftItems, (hup w).1 d]
        have hdL : d < L := by omega
        simp [hdL]
      have hpref_eq : ∀ w : Fin m, w.val % B ^ (d + 1) = 0 →
          getLevelVal e (d + 1) (st w) = rangeProd op e v 0 w.val := by
        intro w hw
        rw [getLevelVal_eq_rightItems, (ihk w).2, ← hd1]
        simp [hw]
      let g : Fin m → List (Fin m × TreeMsg M) := fun w ↦
        if w.val % B ^ (d + 1) = 0 then
          (List.range B).filterMap fun c ↦
            if hlt : w.val + c * B ^ d < m then
              some (⟨w.val + c * B ^ d, hlt⟩,
                Sum.inr (d, rangeProd op e v 0 (w.val + c * B ^ d)))
            else none
        else []
      have hstep_eq : ∀ w : Fin m,
          (treePrefixProto m B L op e).step r w (st w) =
          (leftItems (st w)).map (fun x ↦ (w, (Sum.inl x : TreeMsg M))) ++ g w := by
        intro w
        rw [treePrefixProto_step_downsweep op e hr1 hlt2L w (st w)]
        dsimp only [g]
        simp only [hd, hneL, ↓reduceIte]
        by_cases hw : w.val % B ^ (d + 1) = 0
        · simp only [hw, ↓reduceIte]
          change _ ++ ((scanChildren op (getLevelVal e (d + 1) (st w))
            (getLevelChildren d (st w))).filterMap _) = _
          rw [hpref_eq w hw, hglc_eq w,
            scanChildren_expectedChildren op e hassoc hleft hright v d w hw]
          congr 1
          generalize List.range B = Lr
          induction Lr with
          | nil => rfl
          | cons c t iht =>
            simp only [List.filterMap_cons]
            by_cases hlt : w.val + c * B ^ d < m <;> simp [hlt, iht]
        · simp only [hw, ↓reduceIte]
      have hdel : (treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) (r + 1) u =
          deliver (fun w ↦ (treePrefixProto m B L op e).step r w (st w)) u := by
        rw [MPCProtocol.run_succ, MPCProtocol.stepRound_apply]
      change leftItems ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) (r + 1) u) =
          _ ∧
        rightItems ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) (r + 1) u) = _
      rw [hdel]
      simp_rw [hstep_eq]
      have hg_inr : ∀ w p, p ∈ g w → ∀ a, p.2 ≠ Sum.inl a := by
        intro w p hp a
        dsimp only [g] at hp
        split_ifs at hp with hw
        · rcases List.mem_filterMap.mp hp with ⟨c, _, hcEq⟩
          split_ifs at hcEq with hlt
          simp only [Option.some.injEq] at hcEq
          rw [← hcEq]; intro h; cases h
        · cases hp
      have hsp := deliver_keepInl_append_inr st g hg_inr u
      refine ⟨hsp.1.trans (ihk u).1, ?_⟩
      rw [hsp.2]
      let p₀ : Fin m :=
        ⟨(u.val / B ^ (d + 1)) * B ^ (d + 1),
          lt_of_le_of_lt (Nat.div_mul_le_self _ _) u.isLt⟩
      have hpow_pos : 0 < B ^ d := pow_pos hB d
      have hpow1_pos : 0 < B ^ (d + 1) := pow_pos hB (d + 1)
      have hpiece : ∀ w : Fin m,
          rightItems ((g w).filterMap fun p ↦ if p.1 = u then some p.2 else none) =
          if w = p₀ then
            if u.val % B ^ d = 0 then [(d, rangeProd op e v 0 u.val)] else []
          else [] := by
        intro w
        dsimp only [g]
        by_cases hw : w.val % B ^ (d + 1) = 0
        · simp only [hw, ↓reduceIte]
          have hmatch_iff : ∀ c : ℕ, c < B →
              (w.val + c * B ^ d = u.val ↔
                w = p₀ ∧ u.val % B ^ d = 0 ∧ (u.val / B ^ d) % B = c) := by
            intro c hcB
            have hwm := Nat.div_add_mod w.val (B ^ (d + 1))
            rw [hw, add_zero] at hwm
            have h4 : B ^ (d + 1) = B ^ d * B := pow_succ B d
            constructor
            · intro hEq
              have hdiv1 : u.val / B ^ (d + 1) = w.val / B ^ (d + 1) := by
                have hlt_rem : c * B ^ d < B ^ (d + 1) := by
                  rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right hcB hpow_pos
                have hdec : u.val = B ^ (d + 1) * (w.val / B ^ (d + 1)) + c * B ^ d := by
                  rw [← hEq, hwm]
                rw [hdec, Nat.mul_add_div hpow1_pos, Nat.div_eq_of_lt hlt_rem, add_zero]
              have hwp : w = p₀ := by
                apply Fin.ext; simp only [p₀]; rw [hdiv1, mul_comm, hwm]
              have humul : u.val = B ^ d * (B * (w.val / B ^ (d + 1)) + c) := by
                calc u.val = (B ^ d * B) * (w.val / B ^ (d + 1)) + c * B ^ d := by
                      rw [← hEq, ← h4, hwm]
                  _ = B ^ d * (B * (w.val / B ^ (d + 1)) + c) := by ring
              refine ⟨hwp, ?_, ?_⟩
              · rw [humul, Nat.mul_mod_right]
              · rw [humul, Nat.mul_div_cancel_left _ hpow_pos, Nat.mul_add_mod,
                  Nat.mod_eq_of_lt hcB]
            · rintro ⟨rfl, hmod, hcm⟩
              have h1 := Nat.div_add_mod u.val (B ^ d)
              rw [hmod, add_zero] at h1
              have h2 := Nat.div_add_mod (u.val / B ^ d) B
              have h3 : (u.val / B ^ d) / B = u.val / B ^ (d + 1) := by
                rw [Nat.div_div_eq_div_mul, ← pow_succ]
              rw [h3, hcm] at h2
              calc p₀.val + c * B ^ d
                  = (u.val / B ^ (d + 1)) * (B ^ d * B) + c * B ^ d := by
                    simp only [p₀, h4]
                _ = B ^ d * (B * (u.val / B ^ (d + 1)) + c) := by ring
                _ = B ^ d * (u.val / B ^ d) := by rw [h2]
                _ = u.val := h1
          have haux : ∀ (ls : List ℕ), ls.Nodup → (∀ c ∈ ls, c < B) →
              rightItems ((ls.filterMap fun c ↦
                if hlt : w.val + c * B ^ d < m then
                  some ((⟨w.val + c * B ^ d, hlt⟩ : Fin m),
                    (Sum.inr (d, rangeProd op e v 0 (w.val + c * B ^ d)) : TreeMsg M))
                else none).filterMap fun p ↦ if p.1 = u then some p.2 else none) =
              if w = p₀ ∧ u.val % B ^ d = 0 ∧ (u.val / B ^ d) % B ∈ ls then
                [(d, rangeProd op e v 0 u.val)]
              else [] := by
            intro ls hlsnd hlsB
            induction ls with
            | nil => simp
            | cons c t iht =>
              rw [List.nodup_cons] at hlsnd
              have hcB : c < B := hlsB c List.mem_cons_self
              simp only [List.filterMap_cons]
              by_cases hlt : w.val + c * B ^ d < m
              · simp only [hlt, ↓reduceDIte, List.filterMap_cons]
                by_cases heq : (⟨w.val + c * B ^ d, hlt⟩ : Fin m) = u
                · have hval : w.val + c * B ^ d = u.val := congrArg Fin.val heq
                  obtain ⟨hwp, hmod, hcm⟩ := (hmatch_iff c hcB).mp hval
                  have hnotmem : (u.val / B ^ d) % B ∉ t := by rw [hcm]; exact hlsnd.1
                  have hmem : (u.val / B ^ d) % B ∈ c :: t := by
                    rw [hcm]; exact List.mem_cons_self
                  simp only [heq, ↓reduceIte, rightItems_cons_inr]
                  have htail := iht hlsnd.2 (fun x hx ↦ hlsB x (List.mem_cons_of_mem c hx))
                  rw [htail, hval]
                  simp [hwp, hmod, hnotmem, hmem]
                · have hne : ¬ (w = p₀ ∧ u.val % B ^ d = 0 ∧ (u.val / B ^ d) % B = c) :=
                    fun h ↦ heq (Fin.ext ((hmatch_iff c hcB).mpr h))
                  simp only [heq, ↓reduceIte]
                  rw [iht hlsnd.2 (fun x hx ↦ hlsB x (List.mem_cons_of_mem c hx))]
                  have hiff : (w = p₀ ∧ u.val % B ^ d = 0 ∧ (u.val / B ^ d) % B ∈ t) ↔
                      (w = p₀ ∧ u.val % B ^ d = 0 ∧ (u.val / B ^ d) % B ∈ c :: t) := by
                    simp only [List.mem_cons]
                    constructor
                    · rintro ⟨a, b, hc⟩; exact ⟨a, b, Or.inr hc⟩
                    · rintro ⟨a, b, rfl | hc⟩
                      · exact absurd ⟨a, b, rfl⟩ hne
                      · exact ⟨a, b, hc⟩
                  simp only [hiff]
              · simp only [hlt, ↓reduceDIte]
                rw [iht hlsnd.2 (fun x hx ↦ hlsB x (List.mem_cons_of_mem c hx))]
                have hne : ¬ (w = p₀ ∧ u.val % B ^ d = 0 ∧ (u.val / B ^ d) % B = c) :=
                  fun h ↦ hlt (((hmatch_iff c hcB).mpr h).symm ▸ u.isLt)
                have hiff : (w = p₀ ∧ u.val % B ^ d = 0 ∧ (u.val / B ^ d) % B ∈ t) ↔
                    (w = p₀ ∧ u.val % B ^ d = 0 ∧ (u.val / B ^ d) % B ∈ c :: t) := by
                  simp only [List.mem_cons]
                  constructor
                  · rintro ⟨a, b, hc⟩; exact ⟨a, b, Or.inr hc⟩
                  · rintro ⟨a, b, rfl | hc⟩
                    · exact absurd ⟨a, b, rfl⟩ hne
                    · exact ⟨a, b, hc⟩
                simp only [hiff]
          rw [haux (List.range B) List.nodup_range (fun c hc ↦ List.mem_range.mp hc)]
          have hmodB : (u.val / B ^ d) % B ∈ List.range B :=
            List.mem_range.mpr (Nat.mod_lt _ hB)
          by_cases hwp : w = p₀ <;> simp [hwp, hmodB]
        · simp only [hw, ↓reduceIte, List.filterMap_nil, rightItems_nil]
          have hne : w ≠ p₀ := by
            intro h; subst h; exact hw (Nat.mul_mod_left _ _)
          simp [hne]
      simp_rw [hpiece]
      exact finRange_flatMap_ite p₀
        (if u.val % B ^ d = 0 then [(d, rangeProd op e v 0 u.val)] else [])
  intro u
  have res := hmain (j - 1) (by omega) u
  have h1 : L + (j - 1 + 1) = L + j := by omega
  have h2 : L - 1 - (j - 1) = L - j := by omega
  rw [h1, h2] at res
  exact res

/-- **Correctness of `treePrefixProto`** (`\label{lem:tools_prefix}`, `main.tex:332-335`):
for any associative monoid `(M, op, e)`, branching factor `B > 0`, and depth `L ≥ 1` with
`m ≤ B ^ L`, after `2 * L` rounds every machine `u : Fin m` holds the exact exclusive prefix
product `rangeProd op e v 0 u.val` at level `0`. -/
theorem treePrefixProto_correct (op : M → M → M) (e : M)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a)
    {m B L : ℕ} (hB : 0 < B) (hL : 1 ≤ L) (hmL : m ≤ B ^ L) (v : Fin m → M) (u : Fin m) :
    getLevelVal e 0
      ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) (2 * L) u) =
      rangeProd op e v 0 u.val := by
  have h2L : 2 * L = L + L := by omega
  rw [h2L]
  have hd := (treePrefixProto_downsweep op e hassoc hleft hright hB hmL v hL le_rfl u).2
  rw [getLevelVal_eq_rightItems, hd]
  simp [Nat.mod_one]

/-- Space bound for `treePrefixProto`: every machine sends and receives at most `(L + 1) * B + 1`
messages in every round `0 ≤ r ≤ 2 * L`. -/
theorem treePrefixProto_respectsSpace (op : M → M → M) (e : M)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a)
    {m B L : ℕ} (hB : 0 < B) (hmL : m ≤ B ^ L) (v : Fin m → M) :
    (treePrefixProto m B L op e).RespectsSpace
      (fun w ↦ [Sum.inr (0, v w)]) (2 * L) ((L + 1) * B + 1) := by
  have hup := fun {r} (hr : r ≤ L) ↦
    treePrefixProto_upsweep op e hassoc hleft hright hB (L := L) v hr
  have hdown := fun {j} (hj1 : 1 ≤ j) (hj2 : j ≤ L) ↦
    treePrefixProto_downsweep op e hassoc hleft hright hB hmL v hj1 hj2
  have hstate_len : ∀ r ≤ 2 * L, ∀ u : Fin m,
      ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) r u).length ≤
        L * B + 1 := by
    intro r hr u
    rw [length_eq_leftItems_add_rightItems]
    by_cases hrL : r ≤ L
    · have h := hup hrL u
      have h1 := h.2.1
      have h2 : (rightItems ((treePrefixProto m B L op e).run
          (fun w ↦ [Sum.inr (0, v w)]) r u)).length ≤ 1 := by
        rw [h.2.2]; split_ifs <;> simp
      have h3 : r * B ≤ L * B := Nat.mul_le_mul_right B hrL
      omega
    · have hEq : r = L + (r - L) := by omega
      have hd := hdown (j := r - L) (by omega) (by omega) u
      rw [hEq]
      have h1 : (leftItems ((treePrefixProto m B L op e).run
          (fun w ↦ [Sum.inr (0, v w)]) (L + (r - L)) u)).length ≤ L * B := by
        rw [hd.1]; exact (hup le_rfl u).2.1
      have h2 : (rightItems ((treePrefixProto m B L op e).run
          (fun w ↦ [Sum.inr (0, v w)]) (L + (r - L)) u)).length ≤ 1 := by
        rw [hd.2]; split_ifs <;> simp
      omega
  rw [MPCProtocol.respectsSpace_iff]
  refine ⟨fun u ↦ by simp, ?_, ?_⟩
  · intro r hr u
    by_cases hrL : r < L
    · have h1 := (hup (le_of_lt hrL) u).2.1
      have h2 : r * B ≤ L * B := Nat.mul_le_mul_right B (le_of_lt hrL)
      rw [treePrefixProto_step_upsweep op e hrL]
      have hLB : (L + 1) * B = L * B + B := Nat.succ_mul L B
      by_cases hmod : u.val % B ^ r = 0
      · simp only [hmod, ↓reduceIte, List.length_append, List.length_map, List.length_singleton]
        omega
      · simp only [hmod, ↓reduceIte, List.append_nil, List.length_map]
        omega
    · have hrge : L ≤ r := by omega
      have hleft_le : (leftItems
          ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) r u)).length ≤ L * B := by
        by_cases hEq : r = L
        · subst hEq; exact (hup le_rfl u).2.1
        · have hEq' : r = L + (r - L) := by omega
          rw [hEq', (hdown (by omega) (by omega) u).1]
          exact (hup le_rfl u).2.1
      have hch_le : (getLevelChildren (2 * L - 1 - r)
          ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) r u)).length ≤ B := by
        have hlEq : leftItems ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) r u) =
            leftItems ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) L u) := by
          by_cases hEq : r = L
          · subst hEq; rfl
          · have hEq' : r = L + (r - L) := by omega
            rw [hEq']; exact (hdown (by omega) (by omega) u).1
        rw [getLevelChildren_eq_leftItems, hlEq, ← getLevelChildren_eq_leftItems,
          (hup le_rfl u).1 (2 * L - 1 - r)]
        have hltL : 2 * L - 1 - r < L := by omega
        simp only [hltL, ↓reduceIte]
        exact expectedChildren_length_le op e B v _ u
      rw [treePrefixProto_step_downsweep op e hrge hr]
      have hLB : (L + 1) * B = L * B + B := Nat.succ_mul L B
      by_cases hmod : u.val % B ^ (2 * L - 1 - r + 1) = 0
      · simp only [hmod, ↓reduceIte, List.length_append, List.length_map]
        have hdm : ((scanChildren op (if r = L then e else
              getLevelVal e (2 * L - 1 - r + 1)
                ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) r u))
            (getLevelChildren (2 * L - 1 - r)
              ((treePrefixProto m B L op e).run (fun w ↦ [Sum.inr (0, v w)]) r u))).filterMap
            fun p ↦ if hlt : u.val + p.1 * B ^ (2 * L - 1 - r) < m then
              some ((⟨u.val + p.1 * B ^ (2 * L - 1 - r), hlt⟩ : Fin m),
                (Sum.inr (2 * L - 1 - r, p.2) : TreeMsg M))
            else none).length ≤ B :=
          le_trans (List.length_filterMap_le _ _) (by rw [scanChildren_length]; exact hch_le)
        omega
      · simp only [hmod, ↓reduceIte, List.append_nil, List.length_map]
        omega
  · intro r hr u
    have h := hstate_len r hr u
    have : (L + 1) * B = L * B + B := Nat.succ_mul L B
    omega

/-- Round-0 preparation local step for `mpcPrefixScanExclProto` and `mpcPrefixScanInclProto`. -/
private def scanPrepStep (op : M → M → M) (e : M) {m : ℕ} :
    MPCProtocol m (TreeMsg M ⊕ (M × M)) :=
  MPCProtocol.localStep fun _ mem ↦
    let xs := (rightItems mem).map Prod.fst
    [Sum.inl (Sum.inr (0, xs.foldl op e))] ++ xs.map fun x ↦ Sum.inr (x, e)

/-- Full `(2 * L + 2)`-round array prefix-scan protocol (`\label{lem:tools_prefix}`,
`main.tex:332-335`) over any monoid `(M, op, e)`:
given a distributed array of lists `xs u : List M` (each length `≤ b`), computes on every machine
`u` the exact exclusive prefix scan `scanListExcl op (∏_{w < u} (xs w).foldl op e) (xs u)`. -/
def mpcPrefixScanExclProto (m B L : ℕ) (op : M → M → M) (e : M) :
    MPCProtocol m (TreeMsg M ⊕ (M × M)) :=
  (scanPrepStep op e).seq 1
  ((treePrefixProto m B L op e).liftLeft.seq (2 * L)
    (MPCProtocol.localStep fun _ mem ↦
      let pref := getLevelVal e 0 (leftItems mem)
      let xs := (rightItems mem).map Prod.fst
      (scanListExcl op pref xs).map Sum.inr))

/-- Full `(2 * L + 2)`-round inclusive array prefix-scan protocol over any monoid `(M, op, e)`. -/
def mpcPrefixScanInclProto (m B L : ℕ) (op : M → M → M) (e : M) :
    MPCProtocol m (TreeMsg M ⊕ (M × M)) :=
  (scanPrepStep op e).seq 1
  ((treePrefixProto m B L op e).liftLeft.seq (2 * L)
    (MPCProtocol.localStep fun _ mem ↦
      let pref := getLevelVal e 0 (leftItems mem)
      let xs := (rightItems mem).map Prod.fst
      (scanListIncl op pref xs).map Sum.inr))

private lemma rightItems_map_inr_fn {A B C : Type*} (l : List B) (f : B → C) :
    rightItems (A := A) (l.map fun x ↦ Sum.inr (f x)) = l.map f := by
  induction l with
  | nil => simp
  | cons x t ih => simp [ih]

private lemma leftItems_map_inr_fn {A B C : Type*} (l : List B) (f : B → C) :
    leftItems (A := A) (l.map fun x ↦ Sum.inr (f x)) = [] := by
  induction l with
  | nil => simp
  | cons x t ih => simp [ih]

private lemma scanPrepStep_left_right (op : M → M → M) (e : M) {m : ℕ} (xs : Fin m → List M)
    (w : Fin m) :
    leftItems ((scanPrepStep op e).run (fun z ↦ (xs z).map fun x ↦ Sum.inr (x, e)) 1 w) =
      [Sum.inr (0, (xs w).foldl op e)] ∧
    rightItems ((scanPrepStep op e).run (fun z ↦ (xs z).map fun x ↦ Sum.inr (x, e)) 1 w) =
      (xs w).map fun x ↦ (x, e) := by
  unfold scanPrepStep
  rw [MPCProtocol.run_localStep]
  have hfst : ((xs w).map fun x ↦ (x, e)).map Prod.fst = xs w := by
    rw [List.map_map]; exact List.map_id (xs w)
  constructor
  · rw [rightItems_map_inr_fn, hfst, leftItems_append, leftItems_cons_inl, leftItems_nil,
      leftItems_map_inr_fn, List.append_nil]
  · rw [rightItems_map_inr_fn, hfst, rightItems_append, rightItems_cons_inl, rightItems_nil,
      List.nil_append, rightItems_map_inr_fn]

/-- **Correctness of `mpcPrefixScanExclProto`** (`\label{lem:tools_prefix}`, `main.tex:332-335`):
computes the exact exclusive global prefix scan of `xs : Fin m → List M` in `2 * L + 2` rounds. -/
theorem mpcPrefixScanExclProto_correct (op : M → M → M) (e : M)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a)
    {m B L : ℕ} (hB : 0 < B) (hL : 1 ≤ L) (hmL : m ≤ B ^ L)
    (xs : Fin m → List M) (u : Fin m) :
    (mpcPrefixScanExclProto m B L op e).run
      (fun w ↦ (xs w).map fun x ↦ Sum.inr (x, e)) (2 * L + 2) u =
      (scanListExcl op (rangeProd op e (fun w ↦ (xs w).foldl op e) 0 u.val) (xs u)).map
        Sum.inr := by
  have hR : 2 * L + 2 = 1 + (2 * L + 1) := by omega
  rw [hR, mpcPrefixScanExclProto, MPCProtocol.run_seq, MPCProtocol.run_seq,
    MPCProtocol.run_localStep]
  rw [(MPCProtocol.run_liftLeft _ _ (2 * L) u).1, (MPCProtocol.run_liftLeft _ _ (2 * L) u).2]
  have hf1 : (fun w ↦ leftItems ((scanPrepStep op e).run
      (fun z ↦ (xs z).map fun x ↦ Sum.inr (x, e)) 1 w)) =
      fun w ↦ [Sum.inr (0, (xs w).foldl op e)] :=
    funext fun w ↦ (scanPrepStep_left_right op e xs w).1
  rw [hf1, (scanPrepStep_left_right op e xs u).2,
    treePrefixProto_correct op e hassoc hleft hright hB hL hmL _ u]
  have hfst : ((xs u).map fun x ↦ (x, e)).map Prod.fst = xs u := by
    rw [List.map_map]; exact List.map_id (xs u)
  rw [hfst]

/-- Space bound for `mpcPrefixScanExclProto`: `(L + 1) * B + 1 + b` messages per machine. -/
theorem mpcPrefixScanExclProto_respectsSpace (op : M → M → M) (e : M)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a)
    {m B L b : ℕ} (hB : 0 < B) (hmL : m ≤ B ^ L)
    (xs : Fin m → List M) (hxs : ∀ u, (xs u).length ≤ b) :
    (mpcPrefixScanExclProto m B L op e).RespectsSpace
      (fun w ↦ (xs w).map fun x ↦ Sum.inr (x, e)) (2 * L + 2) ((L + 1) * B + 1 + b) := by
  have hR : 2 * L + 2 = 1 + (2 * L + 1) := by omega
  rw [hR, mpcPrefixScanExclProto]
  have hinitLen : ∀ u : Fin m, ((xs u).map fun x ↦ (Sum.inr (x, e) : TreeMsg M ⊕ M × M)).length ≤
      (L + 1) * B + 1 + b := by
    intro u; simp only [List.length_map]; have := hxs u; omega
  have hstep1 : (scanPrepStep op e).RespectsSpace
      (fun w ↦ (xs w).map fun x ↦ Sum.inr (x, e)) 1 ((L + 1) * B + 1 + b) := by
    unfold scanPrepStep
    refine MPCProtocol.respectsSpace_localStep _ _ _ hinitLen fun u ↦ ?_
    rw [rightItems_map_inr_fn]
    simp only [List.length_append, List.length_singleton, List.length_map]
    have := hxs u; omega
  refine MPCProtocol.respectsSpace_seq hstep1 ?_
  have hlift : (treePrefixProto m B L op e).liftLeft.RespectsSpace
      ((scanPrepStep op e).run (fun w ↦ (xs w).map fun x ↦ Sum.inr (x, e)) 1) (2 * L)
      ((L + 1) * B + 1 + b) := by
    refine MPCProtocol.respectsSpace_liftLeft ?_ ?_
    · have hf1 : (fun w ↦ leftItems ((scanPrepStep op e).run
          (fun z ↦ (xs z).map fun x ↦ Sum.inr (x, e)) 1 w)) =
          fun w ↦ [Sum.inr (0, (xs w).foldl op e)] :=
        funext fun w ↦ (scanPrepStep_left_right op e xs w).1
      rw [hf1]
      exact treePrefixProto_respectsSpace op e hassoc hleft hright hB hmL _
    · intro u
      rw [(scanPrepStep_left_right op e xs u).2, List.length_map]
      exact hxs u
  refine MPCProtocol.respectsSpace_seq hlift ?_
  refine MPCProtocol.respectsSpace_localStep _ _ _
    (((MPCProtocol.respectsSpace_iff ..).mp hlift).2.2 (2 * L) le_rfl) (fun u ↦ ?_)
  simp only [List.length_map, scanListExcl_length]
  rw [(MPCProtocol.run_liftLeft _ _ (2 * L) u).2, (scanPrepStep_left_right op e xs u).2]
  simp only [List.length_map]
  have := hxs u; omega

/-- **Correctness of `mpcPrefixScanInclProto`**: computes the exact inclusive global prefix scan
of `xs : Fin m → List M` in `2 * L + 2` rounds. -/
theorem mpcPrefixScanInclProto_correct (op : M → M → M) (e : M)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a)
    {m B L : ℕ} (hB : 0 < B) (hL : 1 ≤ L) (hmL : m ≤ B ^ L)
    (xs : Fin m → List M) (u : Fin m) :
    (mpcPrefixScanInclProto m B L op e).run
      (fun w ↦ (xs w).map fun x ↦ Sum.inr (x, e)) (2 * L + 2) u =
      (scanListIncl op (rangeProd op e (fun w ↦ (xs w).foldl op e) 0 u.val) (xs u)).map
        Sum.inr := by
  have hR : 2 * L + 2 = 1 + (2 * L + 1) := by omega
  rw [hR, mpcPrefixScanInclProto, MPCProtocol.run_seq, MPCProtocol.run_seq,
    MPCProtocol.run_localStep]
  rw [(MPCProtocol.run_liftLeft _ _ (2 * L) u).1, (MPCProtocol.run_liftLeft _ _ (2 * L) u).2]
  have hf1 : (fun w ↦ leftItems ((scanPrepStep op e).run
      (fun z ↦ (xs z).map fun x ↦ Sum.inr (x, e)) 1 w)) =
      fun w ↦ [Sum.inr (0, (xs w).foldl op e)] :=
    funext fun w ↦ (scanPrepStep_left_right op e xs w).1
  rw [hf1, (scanPrepStep_left_right op e xs u).2,
    treePrefixProto_correct op e hassoc hleft hright hB hL hmL _ u]
  have hfst : ((xs u).map fun x ↦ (x, e)).map Prod.fst = xs u := by
    rw [List.map_map]; exact List.map_id (xs u)
  rw [hfst]

/-- Space bound for `mpcPrefixScanInclProto`: `(L + 1) * B + 1 + b` messages per machine. -/
theorem mpcPrefixScanInclProto_respectsSpace (op : M → M → M) (e : M)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a)
    {m B L b : ℕ} (hB : 0 < B) (hmL : m ≤ B ^ L)
    (xs : Fin m → List M) (hxs : ∀ u, (xs u).length ≤ b) :
    (mpcPrefixScanInclProto m B L op e).RespectsSpace
      (fun w ↦ (xs w).map fun x ↦ Sum.inr (x, e)) (2 * L + 2) ((L + 1) * B + 1 + b) := by
  have hR : 2 * L + 2 = 1 + (2 * L + 1) := by omega
  rw [hR, mpcPrefixScanInclProto]
  have hinitLen : ∀ u : Fin m, ((xs u).map fun x ↦ (Sum.inr (x, e) : TreeMsg M ⊕ M × M)).length ≤
      (L + 1) * B + 1 + b := by
    intro u; simp only [List.length_map]; have := hxs u; omega
  have hstep1 : (scanPrepStep op e).RespectsSpace
      (fun w ↦ (xs w).map fun x ↦ Sum.inr (x, e)) 1 ((L + 1) * B + 1 + b) := by
    unfold scanPrepStep
    refine MPCProtocol.respectsSpace_localStep _ _ _ hinitLen fun u ↦ ?_
    rw [rightItems_map_inr_fn]
    simp only [List.length_append, List.length_singleton, List.length_map]
    have := hxs u; omega
  refine MPCProtocol.respectsSpace_seq hstep1 ?_
  have hlift : (treePrefixProto m B L op e).liftLeft.RespectsSpace
      ((scanPrepStep op e).run (fun w ↦ (xs w).map fun x ↦ Sum.inr (x, e)) 1) (2 * L)
      ((L + 1) * B + 1 + b) := by
    refine MPCProtocol.respectsSpace_liftLeft ?_ ?_
    · have hf1 : (fun w ↦ leftItems ((scanPrepStep op e).run
          (fun z ↦ (xs z).map fun x ↦ Sum.inr (x, e)) 1 w)) =
          fun w ↦ [Sum.inr (0, (xs w).foldl op e)] :=
        funext fun w ↦ (scanPrepStep_left_right op e xs w).1
      rw [hf1]
      exact treePrefixProto_respectsSpace op e hassoc hleft hright hB hmL _
    · intro u
      rw [(scanPrepStep_left_right op e xs u).2, List.length_map]
      exact hxs u
  refine MPCProtocol.respectsSpace_seq hlift ?_
  refine MPCProtocol.respectsSpace_localStep _ _ _
    (((MPCProtocol.respectsSpace_iff ..).mp hlift).2.2 (2 * L) le_rfl) (fun u ↦ ?_)
  simp only [List.length_map, scanListIncl_length]
  rw [(MPCProtocol.run_liftLeft _ _ (2 * L) u).2, (scanPrepStep_left_right op e xs u).2]
  simp only [List.length_map]
  have := hxs u; omega

end TreeDownsweepAndScans

section ParallelReplication

/-- The "last-`some`-wins" monoid operation on `Option X`: used for congestion-free MPC segmented
broadcast and parallel replication (Case-1 repair of subgrid point population). -/
def lastSomeOp {X : Type*} (a b : Option X) : Option X :=
  match b with
  | some y => some y
  | none => a

/-- Associativity of `lastSomeOp`. -/
theorem lastSomeOp_assoc {X : Type*} (a b c : Option X) :
    lastSomeOp (lastSomeOp a b) c = lastSomeOp a (lastSomeOp b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Left identity of `lastSomeOp`. -/
theorem lastSomeOp_none_left {X : Type*} (a : Option X) : lastSomeOp none a = a := by
  cases a <;> rfl

/-- Right identity of `lastSomeOp`. -/
theorem lastSomeOp_none_right {X : Type*} (a : Option X) : lastSomeOp a none = a := by
  cases a <;> rfl

/-- Right-absorbing property of `lastSomeOp` on `some y`. -/
theorem lastSomeOp_some_right {X : Type*} (a : Option X) (y : X) :
    lastSomeOp a (some y) = some y := by rfl

/-- Given a distributed array of `Option X` markers (where position `off_i` holds `some x_i` and
all other positions hold `none`), `mpcPrefixScanInclProto` on `(Option X, lastSomeOp, none)` fills
every segment `[off_i, off_{i+1})` with `some x_i` in `2 * L + 2` rounds and
`(L + 1) * B + 1 + b` space. -/
theorem mpcSegmentedFill_correct {X : Type*} {m B L : ℕ} (hB : 0 < B) (hL : 1 ≤ L)
    (hmL : m ≤ B ^ L) (xs : Fin m → List (Option X)) (u : Fin m) :
    (mpcPrefixScanInclProto m B L (lastSomeOp (X := X)) none).run
      (fun w ↦ (xs w).map fun x ↦ Sum.inr (x, none)) (2 * L + 2) u =
      (scanListIncl lastSomeOp
        (rangeProd lastSomeOp none (fun w ↦ (xs w).foldl lastSomeOp none) 0 u.val) (xs u)).map
        Sum.inr :=
  mpcPrefixScanInclProto_correct lastSomeOp none lastSomeOp_assoc lastSomeOp_none_left
    lastSomeOp_none_right hB hL hmL xs u

/-- Space bound for segmented fill / parallel replication via `lastSomeOp`. -/
theorem mpcSegmentedFill_respectsSpace {X : Type*} {m B L b : ℕ} (hB : 0 < B) (hmL : m ≤ B ^ L)
    (xs : Fin m → List (Option X)) (hxs : ∀ u, (xs u).length ≤ b) :
    (mpcPrefixScanInclProto m B L (lastSomeOp (X := X)) none).RespectsSpace
      (fun w ↦ (xs w).map fun x ↦ Sum.inr (x, none)) (2 * L + 2) ((L + 1) * B + 1 + b) :=
  mpcPrefixScanInclProto_respectsSpace lastSomeOp none lastSomeOp_assoc lastSomeOp_none_left
    lastSomeOp_none_right hB hmL xs hxs

/-- Semantic correctness of `scanListIncl lastSomeOp`: if `markers` places `some x` at the
start of each non-empty run of length `k` followed by `k - 1` `none`s, then the inclusive scan
of `markers` yields `runs.flatMap (fun p ↦ List.replicate p.2 p.1)` wrapped in `some`. -/
theorem scanListIncl_lastSome_replicate {X : Type*} (runs : List (X × ℕ)) :
    let markers : List (Option X) :=
      runs.flatMap fun p ↦ if p.2 = 0 then [] else some p.1 :: List.replicate (p.2 - 1) none
    ((scanListIncl lastSomeOp none markers).map Prod.snd) =
      (runs.flatMap fun p ↦ List.replicate p.2 p.1).map some := by
  have haux : ∀ (acc : Option X) (rs : List (X × ℕ)),
      ((scanListIncl lastSomeOp acc (rs.flatMap fun p ↦
        if p.2 = 0 then [] else some p.1 :: List.replicate (p.2 - 1) none)).map Prod.snd) =
      (rs.flatMap fun p ↦ List.replicate p.2 p.1).map some := by
    intro acc rs
    induction rs generalizing acc with
    | nil => simp
    | cons p t ih =>
      simp only [List.flatMap_cons]
      by_cases hp : p.2 = 0
      · simp only [hp, ↓reduceIte, List.nil_append, List.replicate_zero]
        exact ih acc
      · simp only [hp, ↓reduceIte, List.cons_append, scanListIncl_cons, List.map_cons, lastSomeOp]
        have hrep : ∀ (k : ℕ) (x : X) (rest : List (Option X)),
            (scanListIncl lastSomeOp (some x) (List.replicate k none ++ rest)).map Prod.snd =
            List.replicate k (some x) ++ (scanListIncl lastSomeOp (some x) rest).map Prod.snd := by
          intro k x rest
          induction k with
          | zero => rfl
          | succ k ihk =>
            simp only [List.replicate_succ, List.cons_append, scanListIncl_cons, List.map_cons,
              lastSomeOp]
            exact congrArg (some x :: ·) ihk
        rw [hrep (p.2 - 1) p.1, ih (some p.1)]
        have hpEq : p.2 = (p.2 - 1) + 1 := by omega
        conv_rhs => rw [hpEq]
        simp [List.replicate_succ, List.map_append]
  exact haux none runs

/-- `mpcInvPermProto` preserves coordinate bounds `p.1 < n ∧ p.2 < n` across all 2 rounds. -/
theorem mpcInvPermProto_preservesGood {m n b : ℕ} (hm : 0 < m)
    (σ : Equiv.Perm (Fin n)) :
    (mpcInvPermProto m b hm).PreservesGood
      (distArray b (fun i : Fin n ↦ (i.val, (σ i).val))) 2 (fun p ↦ p.1 < n ∧ p.2 < n) := by
  have hinit : ∀ u : Fin m, ∀ x ∈ distArray (m := m) b (fun i : Fin n ↦ (i.val, (σ i).val)) u,
      x.1 < n ∧ x.2 < n := by
    intro u x hx
    rw [distArray_eq_filterMap] at hx
    rcases List.mem_filterMap.mp hx with ⟨i, _, hi⟩
    split_ifs at hi
    simp only [Option.some.injEq] at hi; subst hi
    exact ⟨i.isLt, (σ i).isLt⟩
  have hstep1 : (MPCProtocol.route (m := m) fun _ mem ↦
      mem.map fun p : ℕ × ℕ ↦ (⟨min (p.2 / b) (m - 1), by omega⟩, (p.2, p.1))).PreservesGood
      (distArray b (fun i : Fin n ↦ (i.val, (σ i).val))) 1 (fun p ↦ p.1 < n ∧ p.2 < n) := by
    refine MPCProtocol.preservesGood_route _ _ _ hinit fun u p hp ↦ ?_
    rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
    have hx' := hinit u x hx
    exact ⟨hx'.2, hx'.1⟩
  have h2 : (2 : ℕ) = 1 + 1 := rfl
  rw [h2, mpcInvPermProto]
  refine MPCProtocol.preservesGood_seq hstep1 ?_
  refine MPCProtocol.preservesGood_localStep _ _ _
    (fun u x hx ↦ MPCProtocol.preservesGood_run_mem hstep1 le_rfl u hx) fun u x hx ↦ ?_
  have hmem : x ∈ (MPCProtocol.route (m := m) fun _ mem ↦
      mem.map fun p : ℕ × ℕ ↦ (⟨min (p.2 / b) (m - 1), by omega⟩, (p.2, p.1))).run
      (distArray b (fun i : Fin n ↦ (i.val, (σ i).val))) 1 u :=
    (List.mergeSort_perm _ _).subset hx
  exact MPCProtocol.preservesGood_run_mem hstep1 le_rfl u hmem

/-- `mpcPrefixScanExclProto` preserves `TreeMsgGood B L` on its left channel across all
`2 * L + 2` rounds. -/
theorem mpcPrefixScanExclProto_preservesGood {M : Type*} (op : M → M → M) (e : M)
    {m B L : ℕ} (hB : 0 < B) (xs : Fin m → List M) :
    (mpcPrefixScanExclProto m B L op e).PreservesGood
      (fun w ↦ (xs w).map fun x ↦ Sum.inr (x, e)) (2 * L + 2)
      (Sum.elim (TreeMsgGood B L) (fun _ ↦ True)) := by
  have hR : 2 * L + 2 = 1 + (2 * L + 1) := by omega
  rw [hR, mpcPrefixScanExclProto]
  have hstep1 : (scanPrepStep (m := m) op e).PreservesGood
      (fun w ↦ (xs w).map fun x ↦ Sum.inr (x, e)) 1
      (Sum.elim (TreeMsgGood B L) (fun _ ↦ True)) := by
    unfold scanPrepStep
    refine MPCProtocol.preservesGood_localStep _ _ _
      (fun u x hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; trivial) fun u x hx ↦ ?_
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at hx
    rcases hx with rfl | ⟨_, _, rfl⟩
    · exact (treeMsgGood_inr B L 0 _).mpr (Nat.zero_le L)
    · trivial
  refine MPCProtocol.preservesGood_seq hstep1 ?_
  have hlift : (treePrefixProto m B L op e).liftLeft.PreservesGood
      ((scanPrepStep op e).run (fun w ↦ (xs w).map fun x ↦ Sum.inr (x, e)) 1) (2 * L)
      (Sum.elim (TreeMsgGood B L) (fun _ ↦ True)) := by
    refine MPCProtocol.preservesGood_liftLeft ?_ (fun _ _ _ ↦ trivial)
    have hf1 : (fun w ↦ leftItems ((scanPrepStep op e).run
        (fun z ↦ (xs z).map fun x ↦ Sum.inr (x, e)) 1 w)) =
        fun w ↦ [Sum.inr (0, (xs w).foldl op e)] :=
      funext fun w ↦ (scanPrepStep_left_right op e xs w).1
    rw [hf1]
    exact treePrefixProto_preservesGood op e hB _
  refine MPCProtocol.preservesGood_seq hlift ?_
  refine MPCProtocol.preservesGood_localStep _ _ _
    (fun u x hx ↦ MPCProtocol.preservesGood_run_mem hlift le_rfl u hx) fun u x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; trivial

/-- `mpcPrefixScanInclProto` preserves `TreeMsgGood B L` on its left channel across all
`2 * L + 2` rounds. -/
theorem mpcPrefixScanInclProto_preservesGood {M : Type*} (op : M → M → M) (e : M)
    {m B L : ℕ} (hB : 0 < B) (xs : Fin m → List M) :
    (mpcPrefixScanInclProto m B L op e).PreservesGood
      (fun w ↦ (xs w).map fun x ↦ Sum.inr (x, e)) (2 * L + 2)
      (Sum.elim (TreeMsgGood B L) (fun _ ↦ True)) := by
  have hR : 2 * L + 2 = 1 + (2 * L + 1) := by omega
  rw [hR, mpcPrefixScanInclProto]
  have hstep1 : (scanPrepStep (m := m) op e).PreservesGood
      (fun w ↦ (xs w).map fun x ↦ Sum.inr (x, e)) 1
      (Sum.elim (TreeMsgGood B L) (fun _ ↦ True)) := by
    unfold scanPrepStep
    refine MPCProtocol.preservesGood_localStep _ _ _
      (fun u x hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; trivial) fun u x hx ↦ ?_
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at hx
    rcases hx with rfl | ⟨_, _, rfl⟩
    · exact (treeMsgGood_inr B L 0 _).mpr (Nat.zero_le L)
    · trivial
  refine MPCProtocol.preservesGood_seq hstep1 ?_
  have hlift : (treePrefixProto m B L op e).liftLeft.PreservesGood
      ((scanPrepStep op e).run (fun w ↦ (xs w).map fun x ↦ Sum.inr (x, e)) 1) (2 * L)
      (Sum.elim (TreeMsgGood B L) (fun _ ↦ True)) := by
    refine MPCProtocol.preservesGood_liftLeft ?_ (fun _ _ _ ↦ trivial)
    have hf1 : (fun w ↦ leftItems ((scanPrepStep op e).run
        (fun z ↦ (xs z).map fun x ↦ Sum.inr (x, e)) 1 w)) =
        fun w ↦ [Sum.inr (0, (xs w).foldl op e)] :=
      funext fun w ↦ (scanPrepStep_left_right op e xs w).1
    rw [hf1]
    exact treePrefixProto_preservesGood op e hB _
  refine MPCProtocol.preservesGood_seq hlift ?_
  refine MPCProtocol.preservesGood_localStep _ _ _
    (fun u x hx ↦ MPCProtocol.preservesGood_run_mem hlift le_rfl u hx) fun u x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; trivial

end ParallelReplication

end Papers.arxiv_2404_13486
