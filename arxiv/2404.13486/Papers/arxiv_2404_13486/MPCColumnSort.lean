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

public import Papers.arxiv_2404_13486.ColumnSortMath
public import Papers.arxiv_2404_13486.MPCToolsBasic

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Constant-Round MPC Sorting via Recursive ColumnSort

This module implements Leighton's ColumnSort (proved in `ColumnSortMath.lean`) as a recursive
deterministic $O_\delta(1)$-round fully-scalable MPC protocol (`\label{lem:tools_sort}`,
`main.tex:337-340`).

For any list of branching factors `cs = [c₁, …, c_d]` with `2 ≤ cᵢ`, `2 * cᵢ ^ 2 ≤ b`, and
`2 ∣ b`, `colSortProto b hb cs` sorts `cs.prod * b` items across `cs.prod` machines in exactly
`colSortRounds cs.length` rounds (`R(0) = 1`, `R(d + 1) = 4 * R(d) + 8`), using exact space `b`
per machine in every round, for any `[LinearOrder α]`. Wrapping with `WithTop α` padding yields
`mpcSortArrayProto`, which sorts arbitrary distributed machine lists of load `≤ b`.

## Main definitions

- `fullLayout`: canonical exact-size `b`-item machine layout for `f : Fin (m * b) → α`.
- `routePermProto`: 2-round exact-space `b` deterministic MPC bijection routing protocol.
- `colSortRounds`, `colSortProto`: recursive deterministic MPC ColumnSort protocol.
- `mpcSortArrayProto`: distributed array sorting protocol with `WithTop α` padding.

## Main results

- `routePermProto_correct`, `routePermProto_respectsSpace`: exactness and exact space `b` for
  arbitrary bijections on `Fin (m * b)`.
- `colSortProto_correct_and_space`: exactness and exact space `b` for recursive MPC ColumnSort.
- `mpcSortArrayProto_correct_and_space`: distributed array sorting correctness and exact space `b`.
-/

public section

namespace Papers.arxiv_2404_13486

section MPCColumnSortProtocol

variable {α : Type*}

private lemma list_prod_pos (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hl a List.mem_cons_self)
      (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

/-- Canonical exact-size machine layout for a full array `f : Fin (m * b) → α`: machine `u` holds
`[(0, f (u * b + 0)), ..., (b - 1, f (u * b + b - 1))]`. -/
def fullLayout {m b : ℕ} (f : Fin (m * b) → α) (u : Fin m) : List (ℕ × α) :=
  List.ofFn fun off : Fin b ↦
    (off.val, f ⟨u.val * b + off.val, by
      have h1 : u.val * b ≤ (m - 1) * b := Nat.mul_le_mul_right b (Nat.le_sub_one_of_lt u.isLt)
      have h2 : (m - 1) * b + b = m * b := by
        cases m with | zero => exact Fin.elim0 u | succ m' => simp [Nat.succ_mul]
      omega⟩)

/-- Every machine holds exactly `b` pairs under `fullLayout`. -/
theorem fullLayout_length {m b : ℕ} (f : Fin (m * b) → α) (u : Fin m) :
    (fullLayout f u).length = b := by
  simp [fullLayout]

/-- 2-round deterministic MPC bijection routing protocol: routes every `(off, x)` on machine `u`
to machine `π(u * b + off) / b` with local offset `π(u * b + off) % b`, then sorts locally by
offset via `sortByKey`. -/
def routePermProto {m b : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin (m * b))) :
    MPCProtocol m (ℕ × α) :=
  (MPCProtocol.route fun u mem ↦
    mem.map fun p ↦
      if hlt : u.val * b + p.1 < m * b then
        let dst := π ⟨u.val * b + p.1, hlt⟩
        (⟨dst.val / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ dst.isLt)⟩, (dst.val % b, p.2))
      else
        (⟨0, hm⟩, p)).seq 1
  (MPCProtocol.localStep fun _ mem ↦ sortByKey mem)

/-- **Correctness of `routePermProto`**: running 2 rounds on `fullLayout f` produces
`fullLayout (f ∘ π.symm)`. -/
theorem routePermProto_correct {m b : ℕ} (hm : 0 < m) (hb : 0 < b) (π : Equiv.Perm (Fin (m * b)))
    (f : Fin (m * b) → α) (v : Fin m) :
    (routePermProto hm π).run (fullLayout f) 2 v = fullLayout (f ∘ π.symm) v := by
  have h2 : (2 : ℕ) = 1 + 1 := rfl
  rw [h2, routePermProto, MPCProtocol.run_seq, MPCProtocol.run_localStep, MPCProtocol.run_route]
  let recL := deliver (fun u : Fin m ↦
    (fullLayout f u).map fun p ↦
      if hlt : u.val * b + p.1 < m * b then
        let dst := π ⟨u.val * b + p.1, hlt⟩
        (⟨dst.val / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ dst.isLt)⟩, (dst.val % b, p.2))
      else (⟨0, hm⟩, p)) v
  let tgt := fullLayout (f ∘ π.symm) v
  change sortByKey recL = tgt
  have hflat : recL =
      (List.finRange (m * b)).filterMap fun idx ↦
        if (π idx).val / b = v.val then some ((π idx).val % b, f idx) else none := by
    dsimp only [recL]
    rw [deliver_eq_flatMap]
    have hstep : ∀ u : Fin m,
        (((fullLayout f u).map fun p ↦
          if hlt : u.val * b + p.1 < m * b then
            let dst := π ⟨u.val * b + p.1, hlt⟩
            (⟨dst.val / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ dst.isLt)⟩, (dst.val % b, p.2))
          else (⟨0, hm⟩, p)).filterMap fun q ↦ if q.1 = v then some q.2 else none) =
        (List.ofFn (colSlice (c := m) (r := b) (fun idx : Fin (m * b) ↦ idx) u)).filterMap
          fun idx ↦ if (π idx).val / b = v.val then some ((π idx).val % b, f idx) else none := by
      intro u
      unfold fullLayout
      rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map, List.filterMap_map, List.filterMap_map]
      refine List.filterMap_congr fun off _ ↦ ?_
      have hlt : u.val * b + off.val < m * b := by
        have h1 : u.val * b ≤ (m - 1) * b := Nat.mul_le_mul_right b (Nat.le_sub_one_of_lt u.isLt)
        have h2 : (m - 1) * b + b = m * b := by
          cases m with | zero => exact Fin.elim0 u | succ m' => simp [Nat.succ_mul]
        omega
      simp only [Function.comp_apply, hlt, ↓reduceDIte, colSlice_apply]
      have hiff : (⟨(π ⟨u.val * b + off.val, hlt⟩).val / b,
          Nat.div_lt_of_lt_mul (mul_comm m b ▸ (π ⟨u.val * b + off.val, hlt⟩).isLt)⟩ : Fin m) = v ↔
          (π ⟨u.val * b + off.val, hlt⟩).val / b = v.val :=
        ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩
      by_cases hc : (π ⟨u.val * b + off.val, hlt⟩).val / b = v.val
      · simp [hc]
      · have hne : (⟨(π ⟨u.val * b + off.val, hlt⟩).val / b,
            Nat.div_lt_of_lt_mul (mul_comm m b ▸ (π ⟨u.val * b + off.val, hlt⟩).isLt)⟩ : Fin m) ≠
            v := fun h ↦ hc (hiff.mp h)
        simp [hne, hc]
    simp_rw [hstep, ← List.filterMap_flatMap]
    rw [← ofFn_eq_flatMap_colSlice (fun idx : Fin (m * b) ↦ idx), List.ofFn_eq_map]
    simp
  have hrec_eq : recL =
      ((List.finRange (m * b)).filter fun idx ↦ decide ((π idx).val / b = v.val)).map
        fun idx ↦ ((π idx).val % b, f idx) := by
    rw [hflat]
    generalize List.finRange (m * b) = L
    induction L with
    | nil => rfl
    | cons idx t ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases hc : (π idx).val / b = v.val
      · simp only [hc, decide_true, ↓reduceIte, List.map_cons, ih]
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
  have htgt_eq : tgt =
      ((List.finRange (m * b)).filter fun j ↦ decide (j.val / b = v.val)).map
        fun j ↦ (j.val % b, f (π.symm j)) := by
    have hfilt : (List.finRange (m * b)).filter (fun j : Fin (m * b) ↦ decide (j.val / b = v.val)) =
        List.ofFn (colSlice (c := m) (r := b) (fun j : Fin (m * b) ↦ j) v) := by
      have hpw1 : ((List.finRange (m * b)).filter
          fun j : Fin (m * b) ↦ decide (j.val / b = v.val)).Pairwise (· < ·) :=
        (List.pairwise_iff_getElem.mpr fun a b' ha hb' hab ↦ by
          simp only [List.getElem_finRange]; exact hab).filter _
      have hpw2 : (List.ofFn (colSlice (c := m) (r := b)
          (fun j : Fin (m * b) ↦ j) v)).Pairwise (· < ·) :=
        List.pairwise_iff_getElem.mpr fun a b' ha hb' hab ↦ by
          simp only [List.getElem_ofFn, colSlice_apply]; exact Fin.lt_def.mpr (by dsimp only; omega)
      have hperm : ((List.finRange (m * b)).filter
          fun j : Fin (m * b) ↦ decide (j.val / b = v.val)).Perm
          (List.ofFn (colSlice (c := m) (r := b) (fun j : Fin (m * b) ↦ j) v)) := by
        rw [List.perm_ext_iff_of_nodup (List.Pairwise.imp ne_of_lt hpw1)
          (List.Pairwise.imp ne_of_lt hpw2)]
        intro j
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          List.mem_ofFn, colSlice_apply]
        constructor
        · intro hdiv
          refine ⟨⟨j.val % b, Nat.mod_lt _ hb⟩, ?_⟩
          apply Fin.ext; dsimp only; rw [← hdiv]; exact Nat.div_add_mod' j.val b
        · rintro ⟨off, rfl⟩
          dsimp only; rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt off.isLt, add_zero]
      exact eq_of_perm_pairwise_le hperm (List.Pairwise.imp le_of_lt hpw1)
        (List.Pairwise.imp le_of_lt hpw2)
    rw [hfilt, List.map_ofFn]
    dsimp only [tgt, fullLayout]
    congr 1; funext off
    simp only [Function.comp_apply, colSlice_apply]
    have hmod : (v.val * b + off.val) % b = off.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt off.isLt]
    simp [hmod]
  have hperm : recL.Perm tgt := by
    rw [hrec_eq, htgt_eq]
    have hperm_fin : ((List.finRange (m * b)).map π).Perm (List.finRange (m * b)) := by
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map π.injective)
        (List.nodup_finRange _)]
      intro j
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨π.symm j, Equiv.apply_symm_apply π j⟩
    have hfilt := hperm_fin.filter (fun j : Fin (m * b) ↦ decide (j.val / b = v.val))
    rw [List.filter_map] at hfilt
    have hmap := hfilt.map (fun j : Fin (m * b) ↦ (j.val % b, f (π.symm j)))
    rw [List.map_map] at hmap
    have hfn : (fun j : Fin (m * b) ↦ (j.val % b, f (π.symm j))) ∘ π =
        fun idx : Fin (m * b) ↦ ((π idx).val % b, f idx) := by
      funext idx; simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [hfn] at hmap
    exact hmap
  have hpair : tgt.Pairwise (fun x y ↦ x.1 < y.1) := by
    dsimp only [tgt, fullLayout]
    exact List.pairwise_iff_getElem.mpr fun a b' ha hb' hab ↦ by
      simp only [List.getElem_ofFn]; exact hab
  exact sortByKey_eq_of_perm_pairwise hperm hpair

/-- Space bound for `routePermProto`: exact space `b` per machine in both rounds. -/
theorem routePermProto_respectsSpace {m b : ℕ} (hm : 0 < m) (hb : 0 < b)
    (π : Equiv.Perm (Fin (m * b))) (f : Fin (m * b) → α) :
    (routePermProto hm π).RespectsSpace (fullLayout f) 2 b := by
  have h2 : (2 : ℕ) = 1 + 1 := rfl
  rw [h2, routePermProto]
  have hlen_rec : ∀ v : Fin m,
      ((MPCProtocol.route fun u mem ↦
        mem.map fun p : ℕ × α ↦
          if hlt : u.val * b + p.1 < m * b then
            let dst := π ⟨u.val * b + p.1, hlt⟩
            (⟨dst.val / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ dst.isLt)⟩, (dst.val % b, p.2))
          else (⟨0, hm⟩, p)).run (fullLayout f) 1 v).length ≤ b := by
    intro v
    have hc := routePermProto_correct hm hb π f v
    rw [h2, routePermProto, MPCProtocol.run_seq, MPCProtocol.run_localStep] at hc
    have hlen := congrArg List.length hc
    rw [sortByKey_length, fullLayout_length] at hlen
    exact le_of_eq hlen
  refine MPCProtocol.respectsSpace_seq
    (MPCProtocol.respectsSpace_route _ _ _ (fun u ↦ le_of_eq (fullLayout_length f u))
      (fun u ↦ by simp only [List.length_map, fullLayout_length, le_rfl])
      (fun v ↦ by simpa [MPCProtocol.run_route] using hlen_rec v))
    (MPCProtocol.respectsSpace_localStep _ _ _ hlen_rec
      (fun v ↦ by rw [sortByKey_length]; exact hlen_rec v))

/-- Exact round count of `colSortProto` at depth `d`: `R(0) = 1`, `R(d + 1) = 4 * R(d) + 8`. -/
def colSortRounds : ℕ → ℕ
  | 0 => 1
  | d + 1 => 4 * colSortRounds d + 8

/-- `colSortRounds 0 = 1`. -/
@[simp]
theorem colSortRounds_zero : colSortRounds 0 = 1 := by rfl

/-- `colSortRounds (d + 1) = 4 * colSortRounds d + 8`. -/
@[simp]
theorem colSortRounds_succ (d : ℕ) : colSortRounds (d + 1) = 4 * colSortRounds d + 8 := by rfl

/-- Locally sort a machine's `b` pairs `(off, val)` by `val` and re-index `off` in `0 .. b - 1`. -/
def localSortPairs [LinearOrder α] (mem : List (ℕ × α)) : List (ℕ × α) :=
  let sorted := (mem.map Prod.snd).mergeSort (fun x y ↦ decide (x ≤ y))
  (List.range sorted.length).zip sorted

/-- Length preservation for `localSortPairs`. -/
theorem localSortPairs_length [LinearOrder α] (mem : List (ℕ × α)) :
    (localSortPairs mem).length = mem.length := by
  unfold localSortPairs
  simp

/-- `localSortPairs` on `fullLayout f u` (`m = 1`) computes `fullLayout (sortFn f) u`. -/
theorem localSortPairs_fullLayout [LinearOrder α] {b : ℕ} (f : Fin (1 * b) → α) (u : Fin 1) :
    localSortPairs (fullLayout f u) = fullLayout (sortFn f) u := by
  have hu : u = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
  subst hu
  unfold localSortPairs fullLayout
  have hmap : (List.ofFn fun off : Fin b ↦ (off.val, f ⟨0 * b + off.val, by omega⟩)).map Prod.snd =
      List.ofFn (fun off : Fin b ↦ f ⟨off.val, by omega⟩) := by
    rw [List.map_ofFn]; congr 1; funext off; simp
  have hof1 : List.ofFn (fun off : Fin b ↦ f ⟨off.val, by omega⟩) = List.ofFn f := by
    apply List.ext_getElem <;> simp
  rw [hmap, hof1, ← ofFn_sortFn]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_ofFn] at h2
    simp [List.getElem_zip, List.getElem_range]

/-- Recursive deterministic MPC ColumnSort protocol for branching-factor schedule `cs : List ℕ`
and exact machine load `b` (`2 ∣ b`, `∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ b`). Runs on `cs.prod`
machines in `colSortRounds cs.length` rounds and exact space `b`. -/
def colSortProto [LinearOrder α] (b : ℕ) :
    (cs : List ℕ) → (∀ c ∈ cs, 1 ≤ c) → MPCProtocol cs.prod (ℕ × α)
  | [], _ => MPCProtocol.localStep fun _ mem ↦ localSortPairs mem
  | c :: rest, hcs =>
      have hc1 : 1 ≤ c := hcs c List.mem_cons_self
      have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦ hcs x (List.mem_cons_of_mem c hx)
      have hr_pos : 0 < rest.prod := list_prod_pos rest hrest
      have hm_pos : 0 < (c :: rest).prod := by
        rw [List.prod_cons]; exact Nat.mul_pos hc1 hr_pos
      have hle_m : c * rest.prod ≤ (c :: rest).prod := by rw [List.prod_cons]
      let sub := colSortProto b rest hrest
      let R := colSortRounds rest.length
      let batchAll : MPCProtocol (c :: rest).prod (ℕ × α) :=
        MPCProtocol.batchParallel c rest.prod hle_m hr_pos (fun _ ↦ sub)
      let batchShift : MPCProtocol (c :: rest).prod (ℕ × α) :=
        MPCProtocol.batchParallel c rest.prod hle_m hr_pos
          (fun q ↦ if q.val + 1 < c then sub else MPCProtocol.idle rest.prod (ℕ × α))
      let eCast : Fin ((c :: rest).prod * b) ≃ Fin (c * (rest.prod * b)) :=
        finCongr (by rw [List.prod_cons, mul_assoc])
      let πT : Equiv.Perm (Fin ((c :: rest).prod * b)) :=
        eCast.trans ((transposePerm c (rest.prod * b)).trans eCast.symm)
      let πS : Equiv.Perm (Fin ((c :: rest).prod * b)) :=
        eCast.trans ((shiftPerm c (rest.prod * b) hc1).trans eCast.symm)
      batchAll.seq R <|
      (routePermProto hm_pos πT).seq 2 <|
      batchAll.seq R <|
      (routePermProto hm_pos πT.symm).seq 2 <|
      batchAll.seq R <|
      (routePermProto hm_pos πS).seq 2 <|
      batchShift.seq R <|
      routePermProto hm_pos πS.symm

/-- Helper: running `batchParallel` of `colSortProto` slices on `fullLayout f` equals
`fullLayout (sortCols active g ∘ e)` for any `m = c * k`. -/
private lemma run_batchParallel_colSort [LinearOrder α] {m c k b R : ℕ}
    (hm : c * k = m) (hHm : c * k ≤ m) (hk_pos : 0 < k)
    (sub : MPCProtocol k (ℕ × α))
    (hsub : ∀ (g : Fin (k * b) → α) (i : Fin k), sub.run (fullLayout g) R i =
      fullLayout (sortFn g) i)
    (active : Fin c → Bool) (g : Fin (c * (k * b)) → α)
    (e : Fin (m * b) ≃ Fin (c * (k * b))) (he : ∀ x, (e x).val = x.val) (u : Fin m) :
    (MPCProtocol.batchParallel c k hHm hk_pos
      (fun q ↦ if active q then sub else MPCProtocol.idle k (ℕ × α))).run
      (fullLayout (g ∘ e)) R u =
    fullLayout (sortCols active g ∘ e) u := by
  have hu_lt : u.val < c * k := hm.symm ▸ u.isLt
  let q : Fin c := ⟨u.val / k, Nat.div_lt_of_lt_mul (mul_comm c k ▸ hu_lt)⟩
  let i : Fin k := ⟨u.val % k, Nat.mod_lt _ hk_pos⟩
  have huEq : sliceMachine c k hHm q i = u := by
    apply Fin.ext; rw [sliceMachine_val]; dsimp only [q, i]; exact Nat.div_add_mod' u.val k
  rw [← huEq, (MPCProtocol.run_batchParallel ..).1]
  have hinit : (fun j : Fin k ↦ fullLayout (g ∘ e) (sliceMachine c k hHm q j)) =
      fullLayout (colSlice g q) := by
    funext j; unfold fullLayout
    congr 1; funext off
    simp only [colSlice_apply, Function.comp_apply]
    congr 2; apply Fin.ext; rw [he]; dsimp only; rw [sliceMachine_val]; ring
  rw [hinit]
  by_cases hact : active q = true
  · simp only [hact, ↓reduceIte]
    rw [hsub _ i]
    unfold fullLayout
    congr 1; funext off
    simp only [Function.comp_apply]
    congr 1
    have hcs := congrFun (colSlice_sortCols active g q)
      ⟨i.val * b + off.val, by
        have h1 : i.val * b ≤ (k - 1) * b := Nat.mul_le_mul_right b (Nat.le_sub_one_of_lt i.isLt)
        have h2 : (k - 1) * b + b = k * b := by
          cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
        omega⟩
    simp only [hact, ↓reduceIte, colSlice_apply] at hcs
    rw [← hcs]
    congr 1; apply Fin.ext; rw [he]; dsimp only; rw [sliceMachine_val]; ring
  · have hfls : active q = false := by cases h : active q <;> simp_all
    simp only [hfls, Bool.false_eq_true, ↓reduceIte, MPCProtocol.run_idle]
    unfold fullLayout
    congr 1; funext off
    simp only [Function.comp_apply]
    congr 1
    have hcs := congrFun (colSlice_sortCols active g q)
      ⟨i.val * b + off.val, by
        have h1 : i.val * b ≤ (k - 1) * b := Nat.mul_le_mul_right b (Nat.le_sub_one_of_lt i.isLt)
        have h2 : (k - 1) * b + b = k * b := by
          cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
        omega⟩
    simp only [hfls, Bool.false_eq_true, ↓reduceIte, colSlice_apply] at hcs
    rw [colSlice_apply, ← hcs]
    congr 1; apply Fin.ext; rw [he]; dsimp only; rw [sliceMachine_val]; ring

/-- Helper: space bound for `batchParallel` of `colSortProto` slices on `fullLayout (g ∘ e)`. -/
private lemma respectsSpace_batchParallel_colSort {m c k b R : ℕ}
    (hHm : c * k ≤ m) (hk_pos : 0 < k)
    (sub : MPCProtocol k (ℕ × α))
    (hsub_sp : ∀ (g : Fin (k * b) → α), sub.RespectsSpace (fullLayout g) R b)
    (active : Fin c → Bool) (g : Fin (c * (k * b)) → α)
    (e : Fin (m * b) ≃ Fin (c * (k * b))) (he : ∀ x, (e x).val = x.val) :
    (MPCProtocol.batchParallel c k hHm hk_pos
      (fun q ↦ if active q then sub else MPCProtocol.idle k (ℕ × α))).RespectsSpace
      (fullLayout (g ∘ e)) R b := by
  refine MPCProtocol.respectsSpace_batchParallel c k hHm hk_pos _ _ _ _ ?_ ?_
  · intro q
    have hinit : (fun j : Fin k ↦ fullLayout (g ∘ e) (sliceMachine c k hHm q j)) =
        fullLayout (colSlice g q) := by
      funext j; unfold fullLayout
      congr 1; funext off; simp only [colSlice_apply, Function.comp_apply]
      congr 2; apply Fin.ext; rw [he]; dsimp only; rw [sliceMachine_val]; ring
    rw [hinit]
    by_cases hact : active q = true
    · simp only [hact, ↓reduceIte]; exact hsub_sp _
    · simp only [hact]
      exact MPCProtocol.respectsSpace_idle _ _ _ fun j ↦ le_of_eq (fullLayout_length _ j)
  · intro u _
    exact le_of_eq (fullLayout_length (g ∘ e) u)

/-- **Correctness and exact space bound of `colSortProto`**: for any branching schedule `cs`
with `2 ≤ c` and `2 * c ^ 2 ≤ b` for all `c ∈ cs` and `2 ∣ b`, `colSortProto` computes `sortFn f`
in `colSortRounds cs.length` rounds and exact space `b` per machine. -/
theorem colSortProto_correct_and_space [LinearOrder α] {b : ℕ} (hb : 0 < b) (h2b : 2 ∣ b)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ b) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    ∀ (f : Fin (cs.prod * b) → α),
      (∀ u : Fin cs.prod,
        (colSortProto b cs hcs1).run (fullLayout f) (colSortRounds cs.length) u =
          fullLayout (sortFn f) u) ∧
      (colSortProto b cs hcs1).RespectsSpace (fullLayout f) (colSortRounds cs.length) b := by
  induction cs with
  | nil =>
    intro hcs1 f
    simp only [List.length_nil, colSortRounds_zero, colSortProto]
    refine ⟨fun u ↦ ?_, ?_⟩
    · rw [MPCProtocol.run_localStep]
      exact localSortPairs_fullLayout f u
    · exact MPCProtocol.respectsSpace_localStep _ _ _
        (fun u ↦ le_of_eq (fullLayout_length f u))
        (fun u ↦ by rw [localSortPairs_length, fullLayout_length])
  | cons c rest ih =>
    intro hcs1 f
    have hc2 : 2 ≤ c := (hcs c List.mem_cons_self).1
    have hcb : 2 * c ^ 2 ≤ b := (hcs c List.mem_cons_self).2
    have hrest : ∀ x ∈ rest, 2 ≤ x ∧ 2 * x ^ 2 ≤ b :=
      fun x hx ↦ hcs x (List.mem_cons_of_mem c hx)
    have ih_r := ih hrest
    have hc1 : 1 ≤ c := by omega
    have hrest1 : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦ le_trans (by omega) (hrest x hx).1
    have hrest_pos : 0 < rest.prod := list_prod_pos rest hrest1
    have hm_pos : 0 < (c :: rest).prod := by rw [List.prod_cons]; exact Nat.mul_pos hc1 hrest_pos
    have hle_m : c * rest.prod ≤ (c :: rest).prod := by rw [List.prod_cons]
    have h2r : 2 ∣ rest.prod * b := dvd_mul_of_dvd_right h2b rest.prod
    have hcr : 2 * c ^ 2 ≤ rest.prod * b :=
      le_trans hcb (Nat.le_mul_of_pos_left b hrest_pos)
    let sub := colSortProto (α := α) b rest hrest1
    let R := colSortRounds rest.length
    let eCast : Fin ((c :: rest).prod * b) ≃ Fin (c * (rest.prod * b)) :=
      finCongr (by rw [List.prod_cons, mul_assoc])
    have heCast_val : ∀ x, (eCast x).val = x.val := fun _ ↦ rfl
    have heCast_symm_val : ∀ x, (eCast.symm x).val = x.val := fun _ ↦ rfl
    let πT : Equiv.Perm (Fin ((c :: rest).prod * b)) :=
      eCast.trans ((transposePerm c (rest.prod * b)).trans eCast.symm)
    let πS : Equiv.Perm (Fin ((c :: rest).prod * b)) :=
      eCast.trans ((shiftPerm c (rest.prod * b) hc1).trans eCast.symm)
    let f0 : Fin (c * (rest.prod * b)) → α := f ∘ eCast.symm
    let allCols : Fin c → Bool := fun _ ↦ true
    let shiftCols : Fin c → Bool := fun q ↦ decide (q.val + 1 < c)
    let f1 := sortCols allCols f0
    let f2 := f1 ∘ (transposePerm c (rest.prod * b)).symm
    let f3 := sortCols allCols f2
    let f4 := f3 ∘ transposePerm c (rest.prod * b)
    let f5 := sortCols allCols f4
    let f6 := f5 ∘ (shiftPerm c (rest.prod * b) hc1).symm
    let f7 := sortCols shiftCols f6
    let f8 := f7 ∘ shiftPerm c (rest.prod * b) hc1
    have hbatch : ∀ (active : Fin c → Bool) (g : Fin (c * (rest.prod * b)) → α),
        (∀ u : Fin (c :: rest).prod,
          (MPCProtocol.batchParallel c rest.prod hle_m hrest_pos
            (fun q ↦ if active q then sub else MPCProtocol.idle rest.prod (ℕ × α))).run
            (fullLayout (g ∘ eCast)) R u =
          fullLayout (sortCols active g ∘ eCast) u) ∧
        (MPCProtocol.batchParallel c rest.prod hle_m hrest_pos
          (fun q ↦ if active q then sub else MPCProtocol.idle rest.prod (ℕ × α))).RespectsSpace
          (fullLayout (g ∘ eCast)) R b := fun active g ↦
      ⟨fun u ↦ run_batchParallel_colSort List.prod_cons.symm hle_m hrest_pos sub
          (fun h' j ↦ (ih_r h').1 j) active g eCast heCast_val u,
       respectsSpace_batchParallel_colSort hle_m hrest_pos sub
          (fun h' ↦ (ih_r h').2) active g eCast heCast_val⟩
    have h1 := hbatch allCols f0
    have hf0_eq : f0 ∘ eCast = f := by
      funext x; simp only [f0, Function.comp_apply, Equiv.symm_apply_apply]
    rw [hf0_eq] at h1
    have h2_run : ∀ u, (routePermProto hm_pos πT).run (fullLayout (f1 ∘ eCast)) 2 u =
        fullLayout (f2 ∘ eCast) u := by
      intro u; rw [routePermProto_correct hm_pos hb]
      have hcomp : (f1 ∘ eCast) ∘ πT.symm = f2 ∘ eCast := by
        funext x; simp only [πT, f2, Function.comp_apply, Equiv.symm_trans_apply,
          Equiv.symm_symm, Equiv.apply_symm_apply]
      rw [hcomp]
    have h2_sp := routePermProto_respectsSpace hm_pos hb πT (f1 ∘ eCast)
    have h3 := hbatch allCols f2
    have h4_run : ∀ u, (routePermProto hm_pos πT.symm).run (fullLayout (f3 ∘ eCast)) 2 u =
        fullLayout (f4 ∘ eCast) u := by
      intro u; rw [routePermProto_correct hm_pos hb]
      have hcomp : (f3 ∘ eCast) ∘ πT.symm.symm = f4 ∘ eCast := by
        funext x; simp only [πT, f4, Function.comp_apply, Equiv.symm_symm,
          Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [hcomp]
    have h4_sp := routePermProto_respectsSpace hm_pos hb πT.symm (f3 ∘ eCast)
    have h5 := hbatch allCols f4
    have h6_run : ∀ u, (routePermProto hm_pos πS).run (fullLayout (f5 ∘ eCast)) 2 u =
        fullLayout (f6 ∘ eCast) u := by
      intro u; rw [routePermProto_correct hm_pos hb]
      have hcomp : (f5 ∘ eCast) ∘ πS.symm = f6 ∘ eCast := by
        funext x; simp only [πS, f6, Function.comp_apply, Equiv.symm_trans_apply,
          Equiv.symm_symm, Equiv.apply_symm_apply]
      rw [hcomp]
    have h6_sp := routePermProto_respectsSpace hm_pos hb πS (f5 ∘ eCast)
    have h7 := hbatch shiftCols f6
    have h8_run : ∀ u, (routePermProto hm_pos πS.symm).run (fullLayout (f7 ∘ eCast)) 2 u =
        fullLayout (f8 ∘ eCast) u := by
      intro u; rw [routePermProto_correct hm_pos hb]
      have hcomp : (f7 ∘ eCast) ∘ πS.symm.symm = f8 ∘ eCast := by
        funext x; simp only [πS, f8, Function.comp_apply, Equiv.symm_symm,
          Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [hcomp]
    have h8_sp := routePermProto_respectsSpace hm_pos hb πS.symm (f7 ∘ eCast)
    have hf8_eq : f8 ∘ eCast = sortFn f := by
      have hstep : f8 = sortFn f0 := by
        have h := colSortStep_eq_sortFn hc2 h2r hcr f0
        rw [colSortStep_eq] at h
        exact h
      rw [hstep]
      apply eq_sortFn_of_perm_monotone
      · have h1 : (List.ofFn (sortFn f0 ∘ eCast)).Perm (List.ofFn (sortFn f0)) := by
          rw [List.ofFn_eq_map, List.ofFn_eq_map]
          have : (List.finRange ((c :: rest).prod * b)).map (sortFn f0 ∘ eCast) =
              ((List.finRange ((c :: rest).prod * b)).map eCast).map (sortFn f0) := by
            rw [List.map_map]
          rw [this]
          have hfin : (List.finRange ((c :: rest).prod * b)).map eCast =
              List.finRange (c * (rest.prod * b)) := by
            apply List.ext_getElem
            · simp [List.prod_cons, mul_assoc]
            · intro i ha hb'
              apply Fin.ext
              simp only [List.getElem_map, List.getElem_finRange, heCast_val]; rfl
          rw [hfin]
        have h2 : (List.ofFn f0).Perm (List.ofFn f) := by
          rw [List.ofFn_eq_map, List.ofFn_eq_map]
          have : (List.finRange (c * (rest.prod * b))).map f0 =
              ((List.finRange (c * (rest.prod * b))).map eCast.symm).map f := by
            rw [List.map_map]
          rw [this]
          have hfin : (List.finRange (c * (rest.prod * b))).map eCast.symm =
              List.finRange ((c :: rest).prod * b) := by
            apply List.ext_getElem
            · simp [List.prod_cons, mul_assoc]
            · intro i ha hb'
              apply Fin.ext
              simp only [List.getElem_map, List.getElem_finRange, heCast_symm_val]; rfl
          rw [hfin]
        exact h1.trans ((sortFn_perm f0).trans h2)
      · intro i j hij
        exact sortFn_monotone f0 (Fin.le_def.mpr (by rw [heCast_val, heCast_val]; exact hij))
    have hR : colSortRounds (c :: rest).length =
        R + (2 + (R + (2 + (R + (2 + (R + 2)))))) := by
      simp only [List.length_cons, colSortRounds_succ, R]; omega
    have hbatchAll_eq : (MPCProtocol.batchParallel c rest.prod hle_m hrest_pos
        (fun _ ↦ sub) : MPCProtocol (c :: rest).prod (ℕ × α)) =
        MPCProtocol.batchParallel c rest.prod hle_m hrest_pos
          (fun q ↦ if allCols q then sub else MPCProtocol.idle rest.prod (ℕ × α)) := by
      simp [allCols]
    have hbatchShift_eq : (MPCProtocol.batchParallel c rest.prod hle_m hrest_pos
        (fun q ↦ if q.val + 1 < c then sub else MPCProtocol.idle rest.prod (ℕ × α)) :
          MPCProtocol (c :: rest).prod (ℕ × α)) =
        MPCProtocol.batchParallel c rest.prod hle_m hrest_pos
          (fun q ↦ if shiftCols q then sub else MPCProtocol.idle rest.prod (ℕ × α)) := by
      simp [shiftCols]
    constructor
    · intro u
      rw [hR, colSortProto]
      rw [hbatchAll_eq, hbatchShift_eq]
      rw [MPCProtocol.run_seq, funext h1.1,
        MPCProtocol.run_seq, funext h2_run,
        MPCProtocol.run_seq, funext h3.1,
        MPCProtocol.run_seq, funext h4_run,
        MPCProtocol.run_seq, funext h5.1,
        MPCProtocol.run_seq, funext h6_run,
        MPCProtocol.run_seq, funext h7.1,
        h8_run u, hf8_eq]
    · rw [hR, colSortProto]
      rw [hbatchAll_eq, hbatchShift_eq]
      refine MPCProtocol.respectsSpace_seq h1.2 ?_; rw [funext h1.1]
      refine MPCProtocol.respectsSpace_seq h2_sp ?_; rw [funext h2_run]
      refine MPCProtocol.respectsSpace_seq h3.2 ?_; rw [funext h3.1]
      refine MPCProtocol.respectsSpace_seq h4_sp ?_; rw [funext h4_run]
      refine MPCProtocol.respectsSpace_seq h5.2 ?_; rw [funext h5.1]
      refine MPCProtocol.respectsSpace_seq h6_sp ?_; rw [funext h6_run]
      refine MPCProtocol.respectsSpace_seq h7.2 ?_; rw [funext h7.1]
      exact h8_sp

/-- Padding + ColumnSort + Unpadding protocol (`colSortRounds cs.length + 2` rounds, exact space
`b`) that sorts ANY distributed lists `xs : Fin cs.prod → List α` (each length `≤ b`) into
canonical sorted `distArray b` order. -/
def mpcSortArrayProto [LinearOrder α] (b : ℕ) (cs : List ℕ)
    (hcs : ∀ c ∈ cs, 1 ≤ c) : MPCProtocol cs.prod (ℕ × WithTop α) :=
  (MPCProtocol.localStep fun _ mem ↦
    let vals : List (WithTop α) := mem.map Prod.snd
    let padded : List (WithTop α) := vals ++ List.replicate (b - vals.length) ⊤
    (List.range b).zip padded).seq 1 <|
  (colSortProto (α := WithTop α) b cs hcs).seq (colSortRounds cs.length) <|
  MPCProtocol.localStep fun _ mem ↦
    mem.filterMap fun p ↦ match p.2 with | some a => some (0, WithTop.some a) | none => none

/-- **Correctness and space bound of `mpcSortArrayProto`**: given any distributed array
`xs : Fin cs.prod → List α` with `∀ u, (xs u).length ≤ b` and total list
`flat := (List.finRange cs.prod).flatMap xs`, after `colSortRounds cs.length + 2` rounds using
space `b`, machine `u` holds the exact `u`-th block of size `b` of
`flat.mergeSort (fun x y ↦ decide (x ≤ y))` (wrapped as `(0, WithTop.some a)`). -/
theorem mpcSortArrayProto_correct_and_space [LinearOrder α] {b : ℕ} (hb : 0 < b) (h2b : 2 ∣ b)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ b)
    (xs : Fin cs.prod → List α) (hxs : ∀ u, (xs u).length ≤ b) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let init : Fin cs.prod → List (ℕ × WithTop α) :=
      fun u ↦ (xs u).map fun a ↦ (0, WithTop.some a)
    let flat := (List.finRange cs.prod).flatMap xs
    let sorted := flat.mergeSort (fun x y ↦ decide (x ≤ y))
    (∀ u : Fin cs.prod,
      (mpcSortArrayProto b cs hcs1).run init (colSortRounds cs.length + 2) u =
        (distArray b (fun i : Fin sorted.length ↦ sorted[i.val]) u).map
          fun a ↦ (0, WithTop.some a)) ∧
    (mpcSortArrayProto b cs hcs1).RespectsSpace init (colSortRounds cs.length + 2) b := by
  intro hcs1 init flat sorted
  let padU : Fin cs.prod → List (WithTop α) := fun u ↦
    (xs u).map WithTop.some ++ List.replicate (b - (xs u).length) ⊤
  have hpad_len : ∀ u, (padU u).length = b := fun u ↦ by
    dsimp only [padU]; simp only [List.length_append, List.length_map, List.length_replicate]
    have := hxs u; omega
  let f : Fin (cs.prod * b) → WithTop α := fun idx ↦
    let u : Fin cs.prod := ⟨idx.val / b, Nat.div_lt_of_lt_mul (mul_comm cs.prod b ▸ idx.isLt)⟩
    (padU u)[idx.val % b]'(by rw [hpad_len u]; exact Nat.mod_lt _ hb)
  have hr0_eq : ∀ u : Fin cs.prod,
      (MPCProtocol.localStep (m := cs.prod) fun _ mem ↦
        let vals : List (WithTop α) := mem.map Prod.snd
        let padded : List (WithTop α) := vals ++ List.replicate (b - vals.length) ⊤
        (List.range b).zip padded).run init 1 u = fullLayout f u := by
    intro u
    rw [MPCProtocol.run_localStep]
    dsimp only
    have hvals : (init u).map Prod.snd = (xs u).map WithTop.some := by
      simp [init, List.map_map, Function.comp_def]
    have hpad_eq : (init u).map Prod.snd ++ List.replicate (b - ((init u).map Prod.snd).length) ⊤ =
        padU u := by
      rw [hvals]; simp [padU]
    rw [hpad_eq]
    apply List.ext_getElem
    · simp [fullLayout, hpad_len u]
    · intro i h1 h2
      simp only [fullLayout, List.length_ofFn] at h2
      simp only [List.getElem_zip, List.getElem_range, fullLayout, List.getElem_ofFn, f]
      refine Prod.ext rfl ?_
      have hdiv : (u.val * b + i) / b = u.val := by
        rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt h2, add_zero]
      have hmod : (u.val * b + i) % b = i := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
      have hu' : (⟨(u.val * b + i) / b,
          Nat.div_lt_of_lt_mul (mul_comm cs.prod b ▸ by
            have h1' : u.val * b ≤ (cs.prod - 1) * b :=
              Nat.mul_le_mul_right b (Nat.le_sub_one_of_lt u.isLt)
            have h2' : (cs.prod - 1) * b + b = cs.prod * b := by
              cases hm : cs.prod with
              | zero => exact Fin.elim0 (hm ▸ u)
              | succ m' => simp [Nat.succ_mul]
            omega)⟩ : Fin cs.prod) = u := Fin.ext hdiv
      simp only [hu', hmod]
  have hsorted_len : sorted.length = flat.length := List.length_mergeSort flat
  have hflat_le : flat.length ≤ cs.prod * b := by
    dsimp only [flat]
    rw [List.length_flatMap]
    calc ((List.finRange cs.prod).map fun u ↦ (xs u).length).sum
        ≤ ((List.finRange cs.prod).map fun _ ↦ b).sum := by
          have haux : ∀ l : List (Fin cs.prod),
              (l.map fun u ↦ (xs u).length).sum ≤ (l.map fun _ ↦ b).sum := by
            intro l; induction l with
            | nil => simp
            | cons a t iht => simp only [List.map_cons, List.sum_cons]; have := hxs a; omega
          exact haux _
      _ = cs.prod * b := by simp [List.map_const', List.sum_replicate]
  have hsortf_eq : List.ofFn (sortFn f) =
      sorted.map (fun a : α ↦ (a : WithTop α)) ++
        List.replicate (cs.prod * b - sorted.length) (⊤ : WithTop α) := by
    have hperm_f : (List.ofFn f).Perm
        (flat.map (fun a : α ↦ (a : WithTop α)) ++
          List.replicate (cs.prod * b - flat.length) (⊤ : WithTop α)) := by
      have hcol_f : List.ofFn f = (List.finRange cs.prod).flatMap padU := by
        rw [ofFn_eq_flatMap_colSlice]
        refine List.flatMap_congr fun u _ ↦ ?_
        apply List.ext_getElem
        · simp [hpad_len u]
        · intro i h1 h2
          simp only [List.length_ofFn] at h1
          simp only [List.getElem_ofFn, colSlice_apply, f]
          have hdiv : (u.val * b + i) / b = u.val := by
            rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt h1, add_zero]
          have hmod : (u.val * b + i) % b = i := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
          have hu' : (⟨(u.val * b + i) / b, by rw [hdiv]; exact u.isLt⟩ : Fin cs.prod) = u :=
            Fin.ext hdiv
          simp only [hu', hmod]
      rw [hcol_f]
      have hsep : ∀ l : List (Fin cs.prod),
          (l.flatMap padU).Perm
            ((l.flatMap xs).map (fun a : α ↦ (a : WithTop α)) ++
              List.replicate (l.length * b - (l.flatMap xs).length) (⊤ : WithTop α)) := by
        intro l
        induction l with
        | nil => simp
        | cons u t iht =>
          simp only [List.flatMap_cons, List.map_append, List.length_cons, List.length_append]
          have hp1 : (padU u ++ t.flatMap padU).Perm
              (((xs u).map (fun a : α ↦ (a : WithTop α)) ++
                List.replicate (b - (xs u).length) ⊤) ++
               ((t.flatMap xs).map (fun a : α ↦ (a : WithTop α)) ++
                List.replicate (t.length * b - (t.flatMap xs).length) ⊤)) :=
            List.Perm.append List.Perm.rfl iht
          have ht_le : (t.flatMap xs).length ≤ t.length * b := by
            rw [List.length_flatMap]
            have haux : ∀ s : List (Fin cs.prod),
                (s.map fun w ↦ (xs w).length).sum ≤ s.length * b := by
              intro s; induction s with
              | nil => simp
              | cons a r ihr =>
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
                have := hxs a; omega
            exact haux t
          have hcomm : (((xs u).map (fun a : α ↦ (a : WithTop α)) ++
                List.replicate (b - (xs u).length) (⊤ : WithTop α)) ++
               ((t.flatMap xs).map (fun a : α ↦ (a : WithTop α)) ++
                List.replicate (t.length * b - (t.flatMap xs).length) ⊤)).Perm
              (((xs u).map (fun a : α ↦ (a : WithTop α)) ++
                (t.flatMap xs).map (fun a : α ↦ (a : WithTop α))) ++
               (List.replicate (b - (xs u).length) (⊤ : WithTop α) ++
                List.replicate (t.length * b - (t.flatMap xs).length) ⊤)) := by
            simp only [List.append_assoc]
            refine List.Perm.append_left _ ?_
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.Perm.append_right _ List.perm_append_comm
          have hrep : List.replicate (b - (xs u).length) (⊤ : WithTop α) ++
              List.replicate (t.length * b - (t.flatMap xs).length) ⊤ =
              List.replicate ((t.length + 1) * b - ((xs u).length + (t.flatMap xs).length)) ⊤ := by
            rw [← List.replicate_add]
            congr 1; have := hxs u; rw [Nat.succ_mul]; omega
          rw [hrep] at hcomm
          exact hp1.trans hcomm
      simpa [flat] using hsep (List.finRange cs.prod)
    have hperm_tgt : (List.ofFn (sortFn f)).Perm
        (sorted.map (fun a : α ↦ (a : WithTop α)) ++
          List.replicate (cs.prod * b - sorted.length) (⊤ : WithTop α)) := by
      refine (sortFn_perm f).trans (hperm_f.trans ?_)
      rw [hsorted_len]
      exact List.Perm.append_right _ ((List.mergeSort_perm flat _).symm.map _)
    have hpw1 : (List.ofFn (sortFn f)).Pairwise (· ≤ ·) :=
      List.pairwise_iff_getElem.mpr fun a b' ha hb' hab ↦ by
        simp only [List.getElem_ofFn]; exact sortFn_monotone f (Fin.le_def.mpr (le_of_lt hab))
    have hpw2 : (sorted.map (fun a : α ↦ (a : WithTop α)) ++
        List.replicate (cs.prod * b - sorted.length) (⊤ : WithTop α)).Pairwise (· ≤ ·) := by
      rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_map]
        have hs : sorted.Pairwise (fun x y ↦ decide (x ≤ y) = true) := by
          apply List.pairwise_mergeSort
          · intro a b' c' hab hbc
            simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc
          · intro a b'
            simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b'
        exact List.Pairwise.imp (fun h ↦ WithTop.coe_le_coe.mpr (of_decide_eq_true h)) hs
      · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
      · intro x _ y hy
        rw [(List.mem_replicate.mp hy).2]; exact le_top
    exact eq_of_perm_pairwise_le hperm_tgt hpw1 hpw2
  have hcol := colSortProto_correct_and_space hb h2b cs hcs f
  have hR : colSortRounds cs.length + 2 = 1 + (colSortRounds cs.length + 1) := by omega
  constructor
  · intro u
    rw [hR, mpcSortArrayProto, MPCProtocol.run_seq, MPCProtocol.run_seq, MPCProtocol.run_localStep,
      funext hr0_eq, hcol.1 u]
    unfold fullLayout
    rw [distArray_eq_filterMap, List.ofFn_eq_map, List.filterMap_map]
    have hsortf_get : ∀ idx : Fin (cs.prod * b),
        sortFn f idx =
          if hlt : idx.val < sorted.length then (sorted[idx.val] : WithTop α) else ⊤ := by
      intro idx
      have hget := congrArg (fun l : List (WithTop α) ↦ l[idx.val]?) hsortf_eq
      simp only [List.getElem?_ofFn, idx.isLt, ↓reduceDIte] at hget
      by_cases hlt : idx.val < sorted.length
      · simp only [hlt, ↓reduceDIte]
        rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
          List.getElem?_eq_getElem hlt] at hget
        exact Option.some.inj hget
      · simp only [hlt, ↓reduceDIte]
        rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate] at hget
        have hlt2 : idx.val - (sorted.map (fun a : α ↦ (a : WithTop α))).length <
            cs.prod * b - sorted.length := by
          simp only [List.length_map]; have := idx.isLt; omega
        simp only [hlt2, ↓reduceIte] at hget
        exact Option.some.inj hget
    have hleft : ((List.finRange b).filterMap
          ((fun p : ℕ × WithTop α ↦
            match p.2 with | some a => some (0, WithTop.some a) | none => none) ∘
           fun off : Fin b ↦ (off.val, sortFn f ⟨u.val * b + off.val, by
            have h1 : u.val * b ≤ (cs.prod - 1) * b :=
              Nat.mul_le_mul_right b (Nat.le_sub_one_of_lt u.isLt)
            have h2 : (cs.prod - 1) * b + b = cs.prod * b := by
              cases hm : cs.prod with
              | zero => exact Fin.elim0 (hm ▸ u)
              | succ m' => simp [Nat.succ_mul]
            omega⟩))) =
        ((List.finRange b).filterMap fun off : Fin b ↦
          if hlt : u.val * b + off.val < sorted.length then
            some (0, WithTop.some sorted[u.val * b + off.val])
          else none) := by
      refine List.filterMap_congr fun off _ ↦ ?_
      simp only [Function.comp_apply]
      rw [hsortf_get]
      split_ifs <;> rfl
    rw [hleft]
    have hright : ((List.finRange sorted.length).filterMap fun i : Fin sorted.length ↦
          if i.val / b = u.val then some sorted[i.val] else none).map
          (fun a ↦ (0, WithTop.some a)) =
        (List.finRange b).filterMap fun off : Fin b ↦
          if hlt : u.val * b + off.val < sorted.length then
            some (0, WithTop.some sorted[u.val * b + off.val])
          else none := by
      have hidx : ((List.finRange sorted.length).filter fun i : Fin sorted.length ↦
            decide (i.val / b = u.val)) =
          (List.finRange b).filterMap fun off : Fin b ↦
            if hlt : u.val * b + off.val < sorted.length then
              some ⟨u.val * b + off.val, hlt⟩
            else none := by
        have hpw1 : ((List.finRange sorted.length).filter
            fun i : Fin sorted.length ↦ decide (i.val / b = u.val)).Pairwise (· < ·) :=
          (List.pairwise_iff_getElem.mpr fun a b' ha hb' hab ↦ by
            simp only [List.getElem_finRange]; exact hab).filter _
        have hpw2 : ((List.finRange b).filterMap fun off : Fin b ↦
            if hlt : u.val * b + off.val < sorted.length then
              some (⟨u.val * b + off.val, hlt⟩ : Fin sorted.length)
            else none).Pairwise (· < ·) := by
          have haux : ∀ l : List (Fin b), l.Pairwise (· < ·) →
              (l.filterMap fun off : Fin b ↦
                if hlt : u.val * b + off.val < sorted.length then
                  some (⟨u.val * b + off.val, hlt⟩ : Fin sorted.length)
                else none).Pairwise (· < ·) := by
            intro l hp; induction l with
            | nil => simp
            | cons a t iht =>
              rw [List.pairwise_cons] at hp
              simp only [List.filterMap_cons]
              by_cases hlt : u.val * b + a.val < sorted.length
              · simp only [hlt, ↓reduceDIte, List.pairwise_cons]
                refine ⟨fun y hy ↦ ?_, iht hp.2⟩
                rcases List.mem_filterMap.mp hy with ⟨c', hc', hEq⟩
                split_ifs at hEq with hlt'
                simp only [Option.some.injEq] at hEq; subst hEq
                exact Fin.lt_def.mpr (by have := hp.1 c' hc'; dsimp only; omega)
              · simp only [hlt, ↓reduceDIte]; exact iht hp.2
          exact haux (List.finRange b) (List.pairwise_iff_getElem.mpr fun a b' ha hb' hab ↦ by
            simp only [List.getElem_finRange]; exact hab)
        have hperm : ((List.finRange sorted.length).filter
            fun i : Fin sorted.length ↦ decide (i.val / b = u.val)).Perm
            ((List.finRange b).filterMap fun off : Fin b ↦
              if hlt : u.val * b + off.val < sorted.length then
                some ⟨u.val * b + off.val, hlt⟩
              else none) := by
          rw [List.perm_ext_iff_of_nodup (List.Pairwise.imp ne_of_lt hpw1)
            (List.Pairwise.imp ne_of_lt hpw2)]
          intro i
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
            List.mem_filterMap]
          constructor
          · intro hdiv
            refine ⟨⟨i.val % b, Nat.mod_lt _ hb⟩, ?_⟩
            have hEq : u.val * b + i.val % b = i.val := by
              rw [← hdiv]; exact Nat.div_add_mod' i.val b
            have hlt : u.val * b + i.val % b < sorted.length := by have := i.isLt; omega
            simp only [hlt, ↓reduceDIte, Option.some.injEq]
            exact Fin.ext hEq
          · rintro ⟨off, hEq⟩
            split_ifs at hEq with hlt
            simp only [Option.some.injEq] at hEq; subst hEq
            dsimp only; rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt off.isLt, add_zero]
        exact eq_of_perm_pairwise_le hperm (List.Pairwise.imp le_of_lt hpw1)
          (List.Pairwise.imp le_of_lt hpw2)
      have hfm1 : ((List.finRange sorted.length).filterMap fun i : Fin sorted.length ↦
            if i.val / b = u.val then some sorted[i.val] else none) =
          ((List.finRange sorted.length).filter fun i : Fin sorted.length ↦
            decide (i.val / b = u.val)).map fun i ↦ sorted[i.val] := by
        generalize List.finRange sorted.length = Ls
        induction Ls with
        | nil => rfl
        | cons i t iht =>
          simp only [List.filterMap_cons, List.filter_cons]
          by_cases h : i.val / b = u.val
          · simp only [h, decide_true, ↓reduceIte, List.map_cons, iht]
          · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, iht]
      rw [hfm1, hidx, List.map_map]
      generalize List.finRange b = Lb
      induction Lb with
      | nil => rfl
      | cons off t iht =>
        simp only [List.filterMap_cons]
        by_cases hlt : u.val * b + off.val < sorted.length
        · simp only [hlt, ↓reduceDIte, List.map_cons, Function.comp_apply, iht]
        · simp only [hlt, ↓reduceDIte, iht]
    rw [hright]
  · rw [hR, mpcSortArrayProto]
    have hstep0 : (MPCProtocol.localStep (m := cs.prod) fun _ mem ↦
        let vals : List (WithTop α) := mem.map Prod.snd
        let padded : List (WithTop α) := vals ++ List.replicate (b - vals.length) ⊤
        (List.range b).zip padded).RespectsSpace init 1 b := by
      refine MPCProtocol.respectsSpace_localStep _ _ _ (fun u ↦ by simp [init, hxs u]) fun u ↦ ?_
      have hlen : ((init u).map Prod.snd).length = (xs u).length := by simp [init]
      simp only [List.length_zip, List.length_range, List.length_append, List.length_replicate,
        hlen]
      have := hxs u; omega
    refine MPCProtocol.respectsSpace_seq hstep0 ?_
    rw [funext hr0_eq]
    refine MPCProtocol.respectsSpace_seq hcol.2 ?_
    rw [funext hcol.1]
    refine MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ le_of_eq (fullLayout_length (sortFn f) u)) fun u ↦ ?_
    exact le_trans (List.length_filterMap_le _ _) (le_of_eq (fullLayout_length (sortFn f) u))

/-- `routePermProto` preserves offset bound `p.1 < b` across both rounds. -/
theorem routePermProto_preservesGood {m b : ℕ} (hm : 0 < m) (hb : 0 < b)
    (π : Equiv.Perm (Fin (m * b))) (f : Fin (m * b) → α) :
    (routePermProto hm π).PreservesGood (fullLayout f) 2 (fun p ↦ p.1 < b) := by
  have hinit : ∀ u, ∀ x ∈ fullLayout f u, x.1 < b := by
    intro u x hx
    simp only [fullLayout, List.mem_ofFn] at hx
    rcases hx with ⟨off, rfl⟩; exact off.isLt
  have h2 : (2 : ℕ) = 1 + 1 := rfl
  rw [h2, routePermProto]
  have hstep1 : (MPCProtocol.route fun u mem ↦
      mem.map fun p : ℕ × α ↦
        if hlt : u.val * b + p.1 < m * b then
          let dst := π ⟨u.val * b + p.1, hlt⟩
          (⟨dst.val / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ dst.isLt)⟩, (dst.val % b, p.2))
        else (⟨0, hm⟩, p)).PreservesGood (fullLayout f) 1 (fun p ↦ p.1 < b) := by
    refine MPCProtocol.preservesGood_route _ _ _ hinit fun u p hp ↦ ?_
    rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
    split_ifs with hlt
    · exact Nat.mod_lt _ hb
    · exact hinit u x hx
  refine MPCProtocol.preservesGood_seq hstep1 ?_
  refine MPCProtocol.preservesGood_localStep _ _ _
    (fun u x hx ↦ MPCProtocol.preservesGood_run_mem hstep1 le_rfl u hx) fun u x hx ↦ ?_
  have hmem := (sortByKey_perm _).subset hx
  exact MPCProtocol.preservesGood_run_mem hstep1 le_rfl u hmem

/-- `colSortProto` preserves offset bound `p.1 < b` across all `colSortRounds cs.length` rounds. -/
theorem colSortProto_preservesGood [LinearOrder α] {b : ℕ} (hb : 0 < b) (h2b : 2 ∣ b) :
    ∀ (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ b)
      (f : Fin (cs.prod * b) → α),
      (colSortProto b cs (fun c hc ↦ le_trans (by omega) (hcs c hc).1)).PreservesGood
        (fullLayout f) (colSortRounds cs.length) (fun p ↦ p.1 < b)
  | [], _, f => by
    have hinit : ∀ u, ∀ x ∈ fullLayout f u, x.1 < b := fun u x hx ↦ by
      simp only [fullLayout, List.mem_ofFn] at hx; rcases hx with ⟨off, rfl⟩; exact off.isLt
    simp only [colSortProto, List.length_nil, colSortRounds]
    refine MPCProtocol.preservesGood_localStep _ _ _ hinit fun u x hx ↦ ?_
    simp only [localSortPairs] at hx
    have hlen : ((fullLayout f u).map Prod.snd |>.mergeSort
        (fun a b' ↦ decide (a ≤ b'))).length = b := by
      rw [List.length_mergeSort, List.length_map, fullLayout_length]
    exact hlen ▸ List.mem_range.mp (List.of_mem_zip hx).1
  | c :: rest, hcs, f => by
    have hc := hcs c List.mem_cons_self
    have hrest : ∀ c' ∈ rest, 2 ≤ c' ∧ 2 * c' ^ 2 ≤ b :=
      fun c' hc' ↦ hcs c' (List.mem_cons_of_mem c hc')
    have hrest1 : ∀ c' ∈ rest, 1 ≤ c' := fun c' hc' ↦ le_trans (by omega) (hrest c' hc').1
    have hrest_pos : 0 < rest.prod := list_prod_pos rest hrest1
    have hm_pos : 0 < (c :: rest).prod := by
      rw [List.prod_cons]; exact Nat.mul_pos (by omega) hrest_pos
    have hle_m : c * rest.prod ≤ (c :: rest).prod := by rw [List.prod_cons]
    let sub := colSortProto (α := α) b rest hrest1
    let R := colSortRounds rest.length
    let eCast : Fin ((c :: rest).prod * b) ≃ Fin (c * (rest.prod * b)) :=
      finCongr (by rw [List.prod_cons, mul_assoc])
    have heCast_val : ∀ x, (eCast x).val = x.val := fun _ ↦ rfl
    have hsub_pg : ∀ g : Fin (rest.prod * b) → α, sub.PreservesGood (fullLayout g) R
        (fun p ↦ p.1 < b) := colSortProto_preservesGood hb h2b rest hrest
    have hsub_run : ∀ (g : Fin (rest.prod * b) → α) (i : Fin rest.prod),
        sub.run (fullLayout g) R i = fullLayout (sortFn g) i :=
      fun g ↦ (colSortProto_correct_and_space hb h2b rest hrest g).1
    have hbatch_pg : ∀ (active : Fin c → Bool) (g : Fin (c * (rest.prod * b)) → α),
        (MPCProtocol.batchParallel c rest.prod hle_m hrest_pos
          (fun q ↦ if active q then sub else MPCProtocol.idle rest.prod (ℕ × α))).PreservesGood
            (fullLayout (g ∘ eCast)) R (fun p ↦ p.1 < b) := by
      intro active g
      refine MPCProtocol.preservesGood_batchParallel c rest.prod hle_m hrest_pos _ _ R _
        (fun q ↦ ?_) (fun u _ x hx ↦ by
          simp only [fullLayout, List.mem_ofFn] at hx; rcases hx with ⟨off, rfl⟩; exact off.isLt)
      have hinit : (fun j : Fin rest.prod ↦ fullLayout (g ∘ eCast)
          (sliceMachine c rest.prod hle_m q j)) = fullLayout (colSlice g q) := by
        funext j; unfold fullLayout; congr 1; funext off
        simp only [colSlice_apply, Function.comp_apply]
        congr 2; apply Fin.ext; rw [heCast_val]; dsimp only; rw [sliceMachine_val]; ring
      rw [hinit]
      by_cases hact : active q = true
      · simp only [hact, ↓reduceIte]; exact hsub_pg _
      · simp only [hact, Bool.false_eq_true, ↓reduceIte]
        exact MPCProtocol.preservesGood_idle _ _ _ fun j x hx ↦ by
          simp only [fullLayout, List.mem_ofFn] at hx; rcases hx with ⟨off, rfl⟩; exact off.isLt
    have hbatch_run : ∀ (active : Fin c → Bool) (g : Fin (c * (rest.prod * b)) → α),
        (MPCProtocol.batchParallel c rest.prod hle_m hrest_pos
          (fun q ↦ if active q then sub else MPCProtocol.idle rest.prod (ℕ × α))).run
            (fullLayout (g ∘ eCast)) R = fullLayout (sortCols active g ∘ eCast) :=
      fun active g ↦ funext fun u ↦
        run_batchParallel_colSort (List.prod_cons.symm) hle_m hrest_pos sub hsub_run
          active g eCast heCast_val u
    have hbatch_pg_all : ∀ g : Fin (c * (rest.prod * b)) → α,
        (MPCProtocol.batchParallel c rest.prod hle_m hrest_pos (fun _ ↦ sub)).PreservesGood
          (fullLayout (g ∘ eCast)) R (fun p ↦ p.1 < b) :=
      fun g ↦ by simpa only [↓reduceIte] using hbatch_pg (fun _ ↦ true) g
    have hbatch_run_all : ∀ g : Fin (c * (rest.prod * b)) → α,
        (MPCProtocol.batchParallel c rest.prod hle_m hrest_pos (fun _ ↦ sub)).run
          (fullLayout (g ∘ eCast)) R = fullLayout (sortCols (fun _ ↦ true) g ∘ eCast) :=
      fun g ↦ by simpa only [↓reduceIte] using hbatch_run (fun _ ↦ true) g
    have hbatch_pg_shift : ∀ g : Fin (c * (rest.prod * b)) → α,
        (MPCProtocol.batchParallel c rest.prod hle_m hrest_pos
          (fun q ↦ if q.val + 1 < c then sub else MPCProtocol.idle rest.prod (ℕ × α))).PreservesGood
            (fullLayout (g ∘ eCast)) R (fun p ↦ p.1 < b) :=
      fun g ↦ by simpa only [decide_eq_true_eq] using hbatch_pg (fun q ↦ decide (q.val + 1 < c)) g
    have hbatch_run_shift : ∀ g : Fin (c * (rest.prod * b)) → α,
        (MPCProtocol.batchParallel c rest.prod hle_m hrest_pos
          (fun q ↦ if q.val + 1 < c then sub else MPCProtocol.idle rest.prod (ℕ × α))).run
            (fullLayout (g ∘ eCast)) R =
          fullLayout (sortCols (fun q ↦ decide (q.val + 1 < c)) g ∘ eCast) :=
      fun g ↦ by simpa only [decide_eq_true_eq] using hbatch_run (fun q ↦ decide (q.val + 1 < c)) g
    have hroute_run : ∀ (π : Equiv.Perm (Fin ((c :: rest).prod * b)))
        (g : Fin (c * (rest.prod * b)) → α),
        (routePermProto hm_pos π).run (fullLayout (g ∘ eCast)) 2 =
          fullLayout ((g ∘ eCast ∘ π.symm ∘ eCast.symm) ∘ eCast) := by
      intro π g; funext u; rw [routePermProto_correct hm_pos hb]; rfl
    have hf0 : fullLayout f = fullLayout ((f ∘ eCast.symm) ∘ eCast) := rfl
    rw [show colSortRounds (c :: rest).length =
        R + (2 + (R + (2 + (R + (2 + (R + 2)))))) by simp [R]; omega]
    unfold colSortProto; rw [hf0]
    refine MPCProtocol.preservesGood_seq (hbatch_pg_all _) ?_
    rw [hbatch_run_all]
    refine MPCProtocol.preservesGood_seq (routePermProto_preservesGood hm_pos hb _ _) ?_
    rw [hroute_run]
    refine MPCProtocol.preservesGood_seq (hbatch_pg_all _) ?_
    rw [hbatch_run_all]
    refine MPCProtocol.preservesGood_seq (routePermProto_preservesGood hm_pos hb _ _) ?_
    rw [hroute_run]
    refine MPCProtocol.preservesGood_seq (hbatch_pg_all _) ?_
    rw [hbatch_run_all]
    refine MPCProtocol.preservesGood_seq (routePermProto_preservesGood hm_pos hb _ _) ?_
    rw [hroute_run]
    refine MPCProtocol.preservesGood_seq (hbatch_pg_shift _) ?_
    rw [hbatch_run_shift]
    exact routePermProto_preservesGood hm_pos hb _ _

/-- `mpcSortArrayProto` preserves offset bound `p.1 < b` across all `colSortRounds cs.length + 2`
rounds. -/
theorem mpcSortArrayProto_preservesGood [LinearOrder α] {b : ℕ} (hb : 0 < b) (h2b : 2 ∣ b)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ b)
    (xs : Fin cs.prod → List α) (hxs : ∀ u, (xs u).length ≤ b) :
    (mpcSortArrayProto b cs (fun c hc ↦ le_trans (by omega) (hcs c hc).1)).PreservesGood
      (fun u ↦ (xs u).map fun a ↦ (0, WithTop.some a))
      (colSortRounds cs.length + 2) (fun p ↦ p.1 < b) := by
  let init : Fin cs.prod → List (ℕ × WithTop α) := fun u ↦ (xs u).map fun a ↦ (0, WithTop.some a)
  let padU : Fin cs.prod → List (WithTop α) := fun u ↦
    (xs u).map WithTop.some ++ List.replicate (b - (xs u).length) ⊤
  have hpad_len : ∀ u, (padU u).length = b := fun u ↦ by
    dsimp only [padU]; simp only [List.length_append, List.length_map, List.length_replicate]
    have := hxs u; omega
  let f : Fin (cs.prod * b) → WithTop α := fun idx ↦
    let u : Fin cs.prod := ⟨idx.val / b, Nat.div_lt_of_lt_mul (mul_comm cs.prod b ▸ idx.isLt)⟩
    (padU u)[idx.val % b]'(by rw [hpad_len u]; exact Nat.mod_lt _ hb)
  have hr0_eq : (MPCProtocol.localStep (m := cs.prod) fun _ mem ↦
      let vals : List (WithTop α) := mem.map Prod.snd
      let padded : List (WithTop α) := vals ++ List.replicate (b - vals.length) ⊤
      (List.range b).zip padded).run init 1 = fullLayout f := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only
    have hvals : (init u).map Prod.snd = (xs u).map WithTop.some := by
      simp [init, List.map_map, Function.comp_def]
    have hpad_eq : (init u).map Prod.snd ++ List.replicate (b - ((init u).map Prod.snd).length) ⊤ =
        padU u := by rw [hvals]; simp [padU]
    rw [hpad_eq]; apply List.ext_getElem
    · simp [fullLayout, hpad_len u]
    · intro i h1 h2
      simp only [fullLayout, List.length_ofFn] at h2
      simp only [List.getElem_zip, List.getElem_range, fullLayout, List.getElem_ofFn, f]
      refine Prod.ext rfl ?_
      have hdiv : (u.val * b + i) / b = u.val := by
        rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt h2, add_zero]
      have hmod : (u.val * b + i) % b = i := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
      have hu' : (⟨(u.val * b + i) / b, by rw [hdiv]; exact u.isLt⟩ : Fin cs.prod) = u :=
        Fin.ext hdiv
      simp only [hu', hmod]
  have hR : colSortRounds cs.length + 2 = 1 + (colSortRounds cs.length + 1) := by omega
  rw [hR, mpcSortArrayProto]
  have hstep0 : (MPCProtocol.localStep (m := cs.prod) fun _ mem ↦
      let vals : List (WithTop α) := mem.map Prod.snd
      let padded : List (WithTop α) := vals ++ List.replicate (b - vals.length) ⊤
      (List.range b).zip padded).PreservesGood init 1 (fun p ↦ p.1 < b) := by
    refine MPCProtocol.preservesGood_localStep _ _ _
      (fun u x hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact hb) fun u x hx ↦ ?_
    exact List.mem_range.mp (List.of_mem_zip hx).1
  refine MPCProtocol.preservesGood_seq hstep0 ?_
  rw [hr0_eq]
  have hcol := colSortProto_preservesGood hb h2b cs hcs f
  refine MPCProtocol.preservesGood_seq hcol ?_
  refine MPCProtocol.preservesGood_localStep _ _ _
    (fun u x hx ↦ MPCProtocol.preservesGood_run_mem hcol le_rfl u hx) fun u x hx ↦ ?_
  rcases List.mem_filterMap.mp hx with ⟨p, _, hp⟩
  split at hp
  · exact (Option.some.inj hp ▸ hb)
  · cases hp

end MPCColumnSortProtocol

end Papers.arxiv_2404_13486
