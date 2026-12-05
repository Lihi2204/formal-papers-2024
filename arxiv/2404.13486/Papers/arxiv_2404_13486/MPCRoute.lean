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

public import Papers.arxiv_2404_13486.MPCFixedWidth

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.MPCReplicate

/-!
# Fixed-Width `WVec` Routing, Key Placement, Bias Encoding, and Redistribution

This module provides reusable fixed-width `Fin (2 ^ w)` MPC routing and local reconstruction
combinators shared across Section 3 and Section 4:
- `routeWVecMap`: 1-round fixed-width `WVec w k` routing protocol;
- `placeByKey`: local length-`b` array reconstruction by `List.find?` lookup;
- `encodeBiasInt` / `decodeBiasInt`: signed integer bias coding in `Fin (2 ^ w)`;
- `length_filterMap_bijection` / `mem_filterMap_bijection`: exact counting and membership for
  bijection-routed messages;
- `route2bToB` and `sliceCompactSort`: redistributing `distArray (2 * b)` to `distArray b` and
  sorting 3-word records directly into `distArray b`.

## Main definitions

- `mulAddFin`, `routeWVecMap`, `placeByKey`, `encodeBiasInt`, `decodeBiasInt`
- `route2bToB`, `sliceCompactSort`

## Main results

- `distArray_eq_map_finRange`, `distArray_length_eq`
- `routeWVecMap_run`, `routeWVecMap_respectsSpace`
- `placeByKey_eq`, `decodeBiasInt_encodeBiasInt`, `mergeSort_map_of_mono`
- `length_filterMap_bijection`, `mem_filterMap_bijection`, `filterMap_self_route`
- `route2bToB_correct_and_space`, `sliceCompactSort_correct_and_space`
-/

public section

namespace Papers.arxiv_2404_13486

section MPCRouteHelpers

/-- Helper constructing `Fin (m * b)` from `(u : Fin m, off : Fin b)`. -/
def mulAddFin {m b : ℕ} (u : Fin m) (off : Fin b) : Fin (m * b) :=
  ⟨u.val * b + off.val, by
    have hu := u.isLt; have hoff := off.isLt
    have h1 : (u.val + 1) * b ≤ m * b := Nat.mul_le_mul_right b hu
    have h2 : (u.val + 1) * b = u.val * b + b := by ring
    omega⟩

/-- Underlying value of `mulAddFin u off`. -/
theorem mulAddFin_val {m b : ℕ} (u : Fin m) (off : Fin b) :
    (mulAddFin u off).val = u.val * b + off.val := by rfl

/-- When `n = m * b` and `0 < b`, `distArray b f u` maps directly over `List.finRange b`. -/
theorem distArray_eq_map_finRange {m b : ℕ} {X : Type*} (hb : 0 < b)
    (f : Fin (m * b) → X) (u : Fin m) :
    distArray b f u = (List.finRange b).map fun off : Fin b ↦ f (mulAddFin u off) := by
  rw [distArray_eq_finRange_b hb f u]
  have hmap : ∀ l : List (Fin b),
      (l.filterMap fun off : Fin b ↦
        if hlt : u.val * b + off.val < m * b then some (f ⟨u.val * b + off.val, hlt⟩) else none) =
      l.map fun off : Fin b ↦ f (mulAddFin u off) := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a t ih =>
      have hlt : u.val * b + a.val < m * b := (mulAddFin u a).isLt
      simp [hlt, mulAddFin, ih]
  exact hmap (List.finRange b)

/-- When `n = m * b` and `0 < b`, every machine slice `distArray b f u` has exact length `b`. -/
theorem distArray_length_eq {m b : ℕ} {X : Type*} (hb : 0 < b)
    (f : Fin (m * b) → X) (u : Fin m) :
    (distArray b f u).length = b := by
  rw [distArray_eq_map_finRange hb f u, List.length_map, List.length_finRange]

/-- Product of a list of numbers `≥ 1` is positive. -/
theorem prod_pos_of_ge_one (L : List ℕ) (hL : ∀ c ∈ L, 1 ≤ c) : 0 < L.prod := by
  induction L with
  | nil => simp
  | cons c t ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hL c List.mem_cons_self) (ih fun x hx ↦ hL x (List.mem_cons_of_mem c hx))

/-- Single-round fixed-width routing: machine `u` locally emits `(dst, vec)` pairs and sends each
`k`-word vector `vec` to machine `dst`. -/
def routeWVecMap {m w k : ℕ} (emit : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w k)) :
    MPCProtocol m (Fin (2 ^ w)) :=
  MPCProtocol.route fun u mem ↦
    (emit u mem).flatMap fun p ↦ p.2.toList.map fun x ↦ (p.1, x)

private lemma length_flatMap_routeWVec {m w k : ℕ} (l : List (Fin m × WVec w k)) :
    (l.flatMap fun p ↦ p.2.toList.map fun x ↦ (p.1, x)).length = k * l.length := by
  induction l with
  | nil => simp
  | cons p t ih => simp [p.2.hlen, ih]; ring

/-- Exact 1-round output of `routeWVecMap`. -/
theorem routeWVecMap_run {m w k : ℕ}
    (emit : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w k))
    (init : Fin m → List (Fin (2 ^ w))) (v : Fin m) :
    (routeWVecMap emit).run init 1 v =
      ((List.finRange m).flatMap fun u ↦
        (emit u (init u)).filterMap fun p ↦ if p.1 = v then some p.2 else none).flatMap
          WVec.toList := by
  rw [routeWVecMap, MPCProtocol.run_route, deliver_flatMap, deliver_eq_flatMap]

/-- 1-round space bound for `routeWVecMap`. -/
theorem routeWVecMap_respectsSpace {m w k : ℕ}
    (emit : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w k))
    (init : Fin m → List (Fin (2 ^ w))) (S : ℕ)
    (hinit : ∀ u, (init u).length ≤ S)
    (hsend : ∀ u, k * (emit u (init u)).length ≤ S)
    (hrecv : ∀ v, k * ((List.finRange m).flatMap fun u ↦
      (emit u (init u)).filterMap fun p ↦ if p.1 = v then some p.2 else none).length ≤ S) :
    (routeWVecMap emit).RespectsSpace init 1 S := by
  refine MPCProtocol.respectsSpace_route _ init S hinit
    (fun u ↦ by rw [length_flatMap_routeWVec]; exact hsend u)
    (fun v ↦ ?_)
  rw [deliver_flatMap, deliver_eq_flatMap, length_flatMap_wvec]
  exact hrecv v

/-- Self-routed messages deliver identically to the sending machine. -/
theorem filterMap_self_route {m : ℕ} {X : Type*} (f : Fin m → List X) (v : Fin m) :
    ((List.finRange m).flatMap fun u ↦
      ((f u).map fun x ↦ (u, x)).filterMap fun p ↦ if p.1 = v then some p.2 else none) = f v := by
  rw [← deliver_eq_flatMap, deliver_self]

/-- Reconstruct a length-`b` array from an unordered list `L` by finding each local key `0..b-1`. -/
def placeByKey {X Y : Type*} (b : ℕ) (keyOf : X → ℕ) (valOf : X → Y) (default : Y)
    (L : List X) : List Y :=
  (List.finRange b).map fun off : Fin b ↦
    match L.find? fun x ↦ decide (keyOf x = off.val) with
    | some x => valOf x
    | none => default

/-- Length of `placeByKey` is always `b`. -/
theorem placeByKey_length {X Y : Type*} (b : ℕ) (keyOf : X → ℕ) (valOf : X → Y) (default : Y)
    (L : List X) : (placeByKey b keyOf valOf default L).length = b := by
  simp [placeByKey]

/-- Soundness of `placeByKey`: if every key `off : Fin b` occurs in `L` and every element with
key `< b` maps via `valOf` to `target`, then `placeByKey` equals `(List.finRange b).map target`. -/
theorem placeByKey_eq {X Y : Type*} {b : ℕ} {keyOf : X → ℕ} {valOf : X → Y} {default : Y}
    {L : List X} {target : Fin b → Y}
    (hmem : ∀ off : Fin b, ∃ x ∈ L, keyOf x = off.val)
    (hval : ∀ x ∈ L, ∀ h : keyOf x < b, valOf x = target ⟨keyOf x, h⟩) :
    placeByKey b keyOf valOf default L = (List.finRange b).map target := by
  unfold placeByKey
  refine List.map_congr_left fun off _ ↦ ?_
  cases hf : L.find? (fun x ↦ decide (keyOf x = off.val)) with
  | none =>
    rcases hmem off with ⟨x, hxL, hkx⟩
    have hfalse := List.find?_eq_none.mp hf x hxL
    simp [hkx] at hfalse
  | some x =>
    have hxL : x ∈ L := List.mem_of_find?_eq_some hf
    have hkx : keyOf x = off.val := by have := List.find?_some hf; simpa using this
    have hlt : keyOf x < b := hkx ▸ off.isLt
    dsimp only []
    rw [hval x hxL hlt]
    exact congrArg target (Fin.ext hkx)

/-- Biased signed-integer encoding `val ↦ val + (bias + 1)` into `Fin (2 ^ w)`. -/
def encodeBiasInt (w bias : ℕ) (val : ℤ) : Fin (2 ^ w) :=
  encodeNatWord w (val + (bias + 1 : ℤ)).toNat

/-- Inverse of `encodeBiasInt` decoding a `Fin (2 ^ w)` word back to `ℤ`. -/
def decodeBiasInt {w : ℕ} (bias : ℕ) (x : Fin (2 ^ w)) : ℤ :=
  (x.val : ℤ) - (bias + 1 : ℤ)

/-- `decodeBiasInt` inverts `encodeBiasInt` on `[-(bias + 1), 2 ^ w - bias - 2]`. -/
theorem decodeBiasInt_encodeBiasInt {w bias : ℕ} {val : ℤ}
    (hlo : -(bias + 1 : ℤ) ≤ val) (hhi : val + (bias + 1 : ℤ) < (2 ^ w : ℕ)) :
    decodeBiasInt bias (encodeBiasInt w bias val) = val := by
  unfold decodeBiasInt encodeBiasInt
  have hlt : (val + (bias + 1 : ℤ)).toNat < 2 ^ w := by omega
  rw [encodeNatWord_val hlt]
  omega

/-- Order-preserving map commutes with `List.mergeSort`. -/
theorem mergeSort_map_of_mono {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (l : List α) (hmono : ∀ x ∈ l, ∀ y ∈ l, f x ≤ f y ↔ x ≤ y) :
    (l.map f).mergeSort (fun x y ↦ decide (x ≤ y)) =
      (l.mergeSort (fun x y ↦ decide (x ≤ y))).map f := by
  have hpermL : ((l.map f).mergeSort (fun x y ↦ decide (x ≤ y))).Perm (l.map f) :=
    List.mergeSort_perm _ _
  have hpermR : ((l.mergeSort (fun x y ↦ decide (x ≤ y))).map f).Perm (l.map f) :=
    (List.mergeSort_perm l _).map f
  have hpwL : ((l.map f).mergeSort (fun x y ↦ decide (x ≤ y))).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun x y : β ↦ decide (x ≤ y))
      (fun a b c h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b ↦ by cases le_total a b <;> simp [*]) _).imp fun h ↦ of_decide_eq_true h
  have hpwS : (l.mergeSort (fun x y ↦ decide (x ≤ y))).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun x y : α ↦ decide (x ≤ y))
      (fun a b c h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b ↦ by cases le_total a b <;> simp [*]) _).imp fun h ↦ of_decide_eq_true h
  have hmemS : ∀ x ∈ l.mergeSort (fun x y ↦ decide (x ≤ y)), x ∈ l := fun x hx ↦
    (List.mergeSort_perm l _).mem_iff.mp hx
  have hpwR : ((l.mergeSort (fun x y ↦ decide (x ≤ y))).map f).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab ↦ ?_) hpwS
    exact (hmono a (hmemS a ha) b (hmemS b hb)).mpr hab
  exact eq_of_perm_pairwise_le (hpermL.trans hpermR.symm) hpwL hpwR

/-- Counting lemma for bijection-routed messages: when a bijection `e : Fin (m * b) ≃ Fin (m * b)`
assigns each index `i` to machine `(e i).val / b`, every machine `v : Fin m` receives exactly `b`
messages. -/
theorem length_filterMap_bijection {m b : ℕ} {X : Type*} (hb : 0 < b)
    (e : Equiv.Perm (Fin (m * b))) (g : Fin (m * b) → X) (v : Fin m) :
    ((List.finRange m).flatMap fun u ↦
      (distArray b (fun i : Fin (m * b) ↦
        (⟨(e i).val / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ (e i).isLt)⟩, g i)) u).filterMap
        fun p ↦ if p.1 = v then some p.2 else none).length = b := by
  have hflat : ((List.finRange m).flatMap fun u ↦
      (distArray b (fun i : Fin (m * b) ↦
        (⟨(e i).val / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ (e i).isLt)⟩, g i)) u).filterMap
        fun p ↦ if p.1 = v then some p.2 else none) =
      (List.finRange (m * b)).filterMap fun i ↦
        if (e i).val / b = v.val then some (g i) else none := by
    rw [← List.filterMap_flatMap, distArray_flatMap_eq hb le_rfl, List.ofFn_eq_map,
      List.filterMap_map]
    refine List.filterMap_congr fun i _ ↦ ?_
    simp [Fin.ext_iff]
  rw [hflat]
  have hlen_filter : ∀ (l : List (Fin (m * b))),
      (l.filterMap fun i ↦ if (e i).val / b = v.val then some (g i) else none).length =
        (l.filter fun i ↦ decide ((e i).val / b = v.val)).length := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases h : (e a).val / b = v.val <;> simp [h, ih]
  rw [hlen_filter]
  have hperm : ((List.finRange (m * b)).filter fun i ↦ decide ((e i).val / b = v.val)).length =
      (Finset.univ.filter fun i : Fin (m * b) ↦ (e i).val / b = v.val).card := by
    have hnd : ((List.finRange (m * b)).filter fun i ↦ decide ((e i).val / b = v.val)).Nodup :=
      (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext i; simp
  rw [hperm]
  have hcard : (Finset.univ.filter fun i : Fin (m * b) ↦ (e i).val / b = v.val).card =
      (Finset.univ.filter fun j : Fin (m * b) ↦ j.val / b = v.val).card :=
    Finset.card_bij (fun i _ ↦ e i)
      (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun j hj ↦ ⟨e.symm j, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; simpa using hj,
        e.apply_symm_apply j⟩)
  rw [hcard]
  have hdist : (Finset.univ.filter fun j : Fin (m * b) ↦ j.val / b = v.val).card =
      (distArray b (fun j : Fin (m * b) ↦ j) v).length := by
    rw [distArray_eq_filterMap]
    have hnd : ((List.finRange (m * b)).filter fun j ↦ decide (j.val / b = v.val)).Nodup :=
      (List.nodup_finRange _).filter _
    have hlen : ((List.finRange (m * b)).filterMap fun j ↦
        if j.val / b = v.val then some j else none).length =
        ((List.finRange (m * b)).filter fun j ↦ decide (j.val / b = v.val)).length := by
      generalize List.finRange (m * b) = l
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        by_cases h : a.val / b = v.val <;> simp [h, ih]
    rw [hlen, ← List.toFinset_card_of_nodup hnd]
    congr 1; ext j; simp
  rw [hdist, distArray_length_eq hb]

/-- Membership characterization for bijection-routed messages. -/
theorem mem_filterMap_bijection {m b : ℕ} {X : Type*} (hb : 0 < b)
    (e : Equiv.Perm (Fin (m * b))) (g : Fin (m * b) → X) (v : Fin m) (x : X) :
    x ∈ ((List.finRange m).flatMap fun u ↦
      (distArray b (fun i : Fin (m * b) ↦
        (⟨(e i).val / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ (e i).isLt)⟩, g i)) u).filterMap
        fun p ↦ if p.1 = v then some p.2 else none) ↔
    ∃ i : Fin (m * b), (e i).val / b = v.val ∧ g i = x := by
  rw [← List.filterMap_flatMap, distArray_flatMap_eq hb le_rfl, List.ofFn_eq_map,
    List.filterMap_map, List.mem_filterMap]
  constructor
  · rintro ⟨i, _, hi⟩
    simp only [Function.comp_apply] at hi
    by_cases h : (⟨(e i).val / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ (e i).isLt)⟩ : Fin m) = v
    · simp only [h, ↓reduceIte, Option.some.injEq] at hi
      exact ⟨i, congrArg Fin.val h, hi⟩
    · simp only [h, ↓reduceIte, reduceCtorEq] at hi
  · rintro ⟨i, hdiv, rfl⟩
    refine ⟨i, List.mem_finRange i, ?_⟩
    have hEq : (⟨(e i).val / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ (e i).isLt)⟩ : Fin m) = v :=
      Fin.ext hdiv
    simp [hEq]

/-- Filter helper on concatenated tagged streams where every element of `L` has head word `t`. -/
theorem filter_head_eq_self {w k : ℕ} {t : ℕ} {L : List (WVec w k)}
    (h : ∀ v ∈ L, match v.toList with | x :: _ => x.val = t | [] => False) :
    L.filter (fun v ↦ match v.toList with | x :: _ => decide (x.val = t) | [] => false) = L :=
  List.filter_eq_self.mpr fun v hv ↦ by
    have h1 := h v hv
    cases htl : v.toList with
    | nil => simp [htl] at h1
    | cons x rest => simp only [htl] at h1 ⊢; exact decide_eq_true h1

/-- Filter helper on tagged streams where no element of `L` has head word `t`. -/
theorem filter_head_eq_nil {w k : ℕ} {t : ℕ} {L : List (WVec w k)}
    (h : ∀ v ∈ L, match v.toList with | x :: _ => x.val ≠ t | [] => True) :
    L.filter (fun v ↦ match v.toList with | x :: _ => decide (x.val = t) | [] => false) = [] :=
  List.filter_eq_nil_iff.mpr fun v hv ↦ by
    have h1 := h v hv
    cases htl : v.toList with
    | nil => simp
    | cons x rest => simp only [htl] at h1 ⊢; exact by simp [h1]

/-- 2-round fixed-width redistribution from `distArray (2 * b)` to `distArray b` for a length
`m * b` array of `WVec w k`. -/
def route2bToB (k m b w : ℕ) (hk : 0 < k) : MPCProtocol m (Fin (2 ^ w)) :=
  let r1 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap (k := k + 1) fun u mem ↦
    ((decodeStream k hk (WVec.ofList? k) mem).zipIdx).filterMap fun p ↦
      let idx := u.val * (2 * b) + p.2
      if h : idx / b < m then
        some (⟨idx / b, h⟩, WVec.cons (encodeNatWord w (idx % b)) p.1)
      else none
  let r2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vecs := decodeStream (k + 1) (Nat.succ_pos k) (WVec.ofList? (k + 1)) mem
    let placed := placeByKey b (fun v ↦ match v.toList with | x :: _ => x.val | [] => 0)
      (fun v ↦ match v.toList with
        | _ :: rest => (WVec.ofList? k rest).getD (WVec.zero w k)
        | [] => WVec.zero w k)
      (WVec.zero w k) vecs
    placed.flatMap WVec.toList
  r1.seq 1 r2

/-- Correctness and space bound for `route2bToB`. -/
theorem route2bToB_correct_and_space {k m b w : ℕ} (hk : 0 < k) (hb : 0 < b)
    (hb_w : b < 2 ^ w) (f : Fin (m * b) → WVec w k) :
    let init : Fin m → List (Fin (2 ^ w)) :=
      fun u ↦ (distArray (2 * b) f u).flatMap WVec.toList
    (∀ u : Fin m, (route2bToB k m b w hk).run init 2 u = (distArray b f u).flatMap WVec.toList) ∧
    (route2bToB k m b w hk).RespectsSpace init 2 (2 * (k + 1) * b) := by
  intro init
  have h2b : 0 < 2 * b := by omega
  let emit : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w (k + 1)) := fun u mem ↦
    ((decodeStream k hk (WVec.ofList? k) mem).zipIdx).filterMap fun p ↦
      let idx := u.val * (2 * b) + p.2
      if h : idx / b < m then
        some (⟨idx / b, h⟩, WVec.cons (encodeNatWord w (idx % b)) p.1)
      else none
  let r1 := routeWVecMap emit
  let r2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vecs := decodeStream (k + 1) (Nat.succ_pos k) (WVec.ofList? (k + 1)) mem
    let placed := placeByKey b (fun v ↦ match v.toList with | x :: _ => x.val | [] => 0)
      (fun v ↦ match v.toList with
        | _ :: rest => (WVec.ofList? k rest).getD (WVec.zero w k)
        | [] => WVec.zero w k)
      (WVec.zero w k) vecs
    placed.flatMap WVec.toList
  have hemit_eq : ∀ u : Fin m,
      emit u (init u) = distArray (2 * b) (fun i : Fin (m * b) ↦
        (⟨i.val / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ i.isLt)⟩,
          WVec.cons (encodeNatWord w (i.val % b)) (f i))) u := by
    intro u
    dsimp only [emit, init]
    rw [decodeStream_wvec hk, distArray_zipIdx h2b f u, distArray_eq_filterMap,
      List.filterMap_filterMap]
    refine List.filterMap_congr fun i _ ↦ ?_
    by_cases h : i.val / (2 * b) = u.val
    · have hidx : u.val * (2 * b) + i.val % (2 * b) = i.val := by
        rw [← h]; exact Nat.div_add_mod' i.val (2 * b)
      have hdiv : i.val / b < m := Nat.div_lt_of_lt_mul (mul_comm m b ▸ i.isLt)
      simp [h, hidx, hdiv]
    · simp [h]
  let recv : Fin m → List (WVec w (k + 1)) := fun v ↦
    (List.finRange m).flatMap fun u ↦
      (emit u (init u)).filterMap fun p ↦ if p.1 = v then some p.2 else none
  have hrecv_eq : ∀ v : Fin m, recv v = (List.finRange (m * b)).filterMap fun i : Fin (m * b) ↦
      if i.val / b = v.val then some (WVec.cons (encodeNatWord w (i.val % b)) (f i)) else none :=
    fun v ↦ by
      dsimp only [recv]
      simp_rw [hemit_eq]
      rw [← List.filterMap_flatMap, distArray_flatMap_eq h2b (by nlinarith), List.ofFn_eq_map,
        List.filterMap_map]
      refine List.filterMap_congr fun i _ ↦ ?_
      simp [Fin.ext_iff]
  have hrecv_len : ∀ v : Fin m, (recv v).length = b := fun v ↦ by
    rw [hrecv_eq v]
    have h := distArray_length_eq hb (fun i : Fin (m * b) ↦
      WVec.cons (encodeNatWord w (i.val % b)) (f i)) v
    rwa [distArray_eq_filterMap] at h
  have hr1_run : r1.run init 1 = fun v ↦ (recv v).flatMap WVec.toList :=
    funext fun v ↦ routeWVecMap_run emit init v
  have hr1_sp : r1.RespectsSpace init 1 (2 * (k + 1) * b) :=
    routeWVecMap_respectsSpace emit init (2 * (k + 1) * b)
      (fun u ↦ by
        dsimp only [init]; rw [length_flatMap_wvec]
        have hle := distArray_length_le h2b f u; nlinarith)
      (fun u ↦ by
        rw [hemit_eq u]
        have hle := distArray_length_le h2b (fun i : Fin (m * b) ↦
          ((⟨i.val / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ i.isLt)⟩ : Fin m),
            WVec.cons (encodeNatWord w (i.val % b)) (f i))) u
        nlinarith)
      (fun v ↦ by
        change (k + 1) * (recv v).length ≤ _
        rw [hrecv_len v]; nlinarith)
  have hr2_run : r2.run (fun v ↦ (recv v).flatMap WVec.toList) 1 =
      fun v ↦ (distArray b f v).flatMap WVec.toList := by
    funext v
    rw [MPCProtocol.run_localStep, decodeStream_wvec (Nat.succ_pos k)]
    dsimp only []
    congr 1
    rw [distArray_eq_map_finRange hb f v]
    refine placeByKey_eq (fun off ↦ ?_) (fun vec hvec _ ↦ ?_)
    · refine ⟨WVec.cons (encodeNatWord w off.val) (f (mulAddFin v off)), ?_, ?_⟩
      · rw [hrecv_eq v, List.mem_filterMap]
        refine ⟨mulAddFin v off, List.mem_finRange _, ?_⟩
        have hdiv : (mulAddFin v off).val / b = v.val := by
          rw [mulAddFin_val, mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt off.isLt, add_zero]
        have hmod : (mulAddFin v off).val % b = off.val := by
          rw [mulAddFin_val, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt off.isLt]
        simp [hdiv, hmod]
      · simp [WVec.cons_toList, encodeNatWord_val (lt_trans off.isLt hb_w)]
    · rw [hrecv_eq v, List.mem_filterMap] at hvec
      rcases hvec with ⟨i, _, hi⟩
      by_cases hdiv : i.val / b = v.val
      · simp only [hdiv, ↓reduceIte, Option.some.injEq] at hi; subst hi
        have hmod_lt : i.val % b < b := Nat.mod_lt _ hb
        simp only [WVec.cons_toList, WVec.ofList?_toList, Option.getD_some,
          encodeNatWord_val (lt_trans hmod_lt hb_w)]
        congr 1; apply Fin.ext; rw [mulAddFin_val, ← hdiv]; exact (Nat.div_add_mod' _ _).symm
      · simp only [hdiv, ↓reduceIte, reduceCtorEq] at hi
  have hr2_sp : r2.RespectsSpace (fun v ↦ (recv v).flatMap WVec.toList) 1 (2 * (k + 1) * b) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun v ↦ by rw [length_flatMap_wvec, hrecv_len v]; nlinarith)
      (fun v ↦ by rw [length_flatMap_wvec, placeByKey_length]; nlinarith)
  refine ⟨fun u ↦ ?_, ?_⟩
  · change (r1.seq 1 r2).run init (1 + 1) u = _
    rw [MPCProtocol.run_seq, hr1_run, hr2_run]
  · change (r1.seq 1 r2).RespectsSpace init (1 + 1) _
    refine MPCProtocol.respectsSpace_seq hr1_sp ?_
    rw [hr1_run]; exact hr2_sp

/-- Sort a `distArray b` array of `WVec w 3` records and redistribute the sorted result directly
into `distArray b` in `colSortRounds cs.length + 6` rounds and `10 * b` space. -/
def sliceCompactSort (b w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  (fwSortWVec 3 (2 * b) w (by omega) cs hcs1).seq (colSortRounds cs.length + 4)
    (route2bToB 3 cs.prod b w (by omega))

/-- Correctness and space bound for `sliceCompactSort`. -/
theorem sliceCompactSort_correct_and_space {b w : ℕ} (hb : 0 < b) (h1 : 1 < 2 ^ w)
    (h2b_w : 2 * b < 2 ^ w) (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (xs : Fin cs.prod → List (WVec w 3)) (hxs : ∀ u, (xs u).length = b) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let init : Fin cs.prod → List (Fin (2 ^ w)) := fun u ↦ (xs u).flatMap WVec.toList
    let sorted := ((List.finRange cs.prod).flatMap xs).mergeSort (fun x y ↦ decide (x ≤ y))
    have hlen : sorted.length = cs.prod * b := by
      have hp := (List.mergeSort_perm ((List.finRange cs.prod).flatMap xs)
        (fun x y ↦ decide (x ≤ y))).length_eq
      rw [hp, List.length_flatMap]; simp [hxs]
    let R := colSortRounds cs.length + 6
    (∀ u : Fin cs.prod,
      (sliceCompactSort b w cs hcs1).run init R u =
        (distArray b (fun i : Fin (cs.prod * b) ↦ sorted[i.val]'(by omega)) u).flatMap
          WVec.toList) ∧
    (sliceCompactSort b w cs hcs1).RespectsSpace init R (10 * b) := by
  intro hcs1 init sorted hlen R
  have hsort := fwSortWVec_correct_and_space (k := 3) (b_sort := 2 * b) (w := w)
    (by omega) (by omega) (dvd_mul_right 2 b) h1 h2b_w cs hcs xs (fun u ↦ by rw [hxs u]; omega)
  let f : Fin (cs.prod * b) → WVec w 3 := fun i ↦ sorted[i.val]'(by omega)
  have hdist_eq : ∀ u : Fin cs.prod,
      distArray (2 * b) (fun i : Fin sorted.length ↦ sorted[i.val]) u = distArray (2 * b) f u := by
    intro u
    rw [distArray_eq_finRange_b (by omega), distArray_eq_finRange_b (by omega)]
    refine List.filterMap_congr fun off _ ↦ ?_
    by_cases hlt : u.val * (2 * b) + off.val < cs.prod * b
    · have hlt' : u.val * (2 * b) + off.val < sorted.length := hlen ▸ hlt
      simp [hlt, hlt', f]
    · have hlt' : ¬ u.val * (2 * b) + off.val < sorted.length := hlen ▸ hlt
      simp [hlt, hlt']
  have hsort_run : (fwSortWVec 3 (2 * b) w (by omega) cs hcs1).run init
      (colSortRounds cs.length + 4) = fun v ↦ (distArray (2 * b) f v).flatMap WVec.toList :=
    funext fun v ↦ by rw [hsort.1 v, hdist_eq v]
  have hr2 := route2bToB_correct_and_space (k := 3) (m := cs.prod) (b := b) (w := w)
    (by omega) hb (by omega) f
  have hRsplit : R = (colSortRounds cs.length + 4) + 2 := rfl
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; unfold sliceCompactSort
    rw [MPCProtocol.run_seq, hsort_run, hr2.1 u]
  · rw [hRsplit]; unfold sliceCompactSort
    refine MPCProtocol.respectsSpace_seq (MPCProtocol.respectsSpace_mono hsort.2 (by omega)) ?_
    rw [hsort_run]
    exact MPCProtocol.respectsSpace_mono hr2.2 (by omega)

/-- 2-round fixed-width permutation routing: given
`distArray b (fun i ↦ encodeNatWord w (e i).val) u ++ (distArray b pay u).flatMap WVec.toList`
on each machine `u`, outputs `(distArray b (fun j ↦ pay (e.symm j)) u).flatMap WVec.toList` in
2 rounds and `(k + 1) * b` space. -/
def mpcPermuteWVec (k m b w : ℕ) (hk : 0 < k) : MPCProtocol m (Fin (2 ^ w)) :=
  let r1 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap (k := k + 1) fun _ mem ↦
    let eSlice := mem.take b
    let payVecs := decodeStream k hk (WVec.ofList? k) (mem.drop b)
    (eSlice.zip payVecs).filterMap fun p ↦
      if hdst : p.1.val / b < m then
        some (⟨p.1.val / b, hdst⟩, WVec.cons (encodeNatWord w (p.1.val % b)) p.2)
      else none
  let r2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vecs := decodeStream (k + 1) (Nat.succ_pos k) (WVec.ofList? (k + 1)) mem
    let placed := placeByKey b
      (fun v ↦ match v.toList with | x :: _ => x.val | [] => 0)
      (fun v ↦ match v.toList with
        | _ :: rest => (WVec.ofList? k rest).getD (WVec.zero w k)
        | [] => WVec.zero w k)
      (WVec.zero w k) vecs
    placed.flatMap WVec.toList
  r1.seq 1 r2

/-- Correctness and space bound for `mpcPermuteWVec`. -/
theorem mpcPermuteWVec_correct_and_space {k m b w : ℕ} (hk : 0 < k) (hb : 0 < b)
    (hn_w : m * b < 2 ^ w) (e : Equiv.Perm (Fin (m * b))) (pay : Fin (m * b) → WVec w k) :
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      distArray b (fun i ↦ encodeNatWord w (e i).val) u ++
        (distArray b pay u).flatMap WVec.toList
    (∀ u : Fin m, (mpcPermuteWVec k m b w hk).run init 2 u =
      (distArray b (fun j ↦ pay (e.symm j)) u).flatMap WVec.toList) ∧
    (mpcPermuteWVec k m b w hk).RespectsSpace init 2 ((k + 1) * b) := by
  intro init
  let emit : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w (k + 1)) := fun _ mem ↦
    let eSlice := mem.take b
    let payVecs := decodeStream k hk (WVec.ofList? k) (mem.drop b)
    (eSlice.zip payVecs).filterMap fun p ↦
      if hdst : p.1.val / b < m then
        some (⟨p.1.val / b, hdst⟩, WVec.cons (encodeNatWord w (p.1.val % b)) p.2)
      else none
  let r1 := routeWVecMap emit
  let r2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vecs := decodeStream (k + 1) (Nat.succ_pos k) (WVec.ofList? (k + 1)) mem
    let placed := placeByKey b
      (fun v ↦ match v.toList with | x :: _ => x.val | [] => 0)
      (fun v ↦ match v.toList with
        | _ :: rest => (WVec.ofList? k rest).getD (WVec.zero w k)
        | [] => WVec.zero w k)
      (WVec.zero w k) vecs
    placed.flatMap WVec.toList
  have hemit_eq : ∀ u : Fin m,
      emit u (init u) = distArray b (fun i : Fin (m * b) ↦
        (⟨(e i).val / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ (e i).isLt)⟩,
          WVec.cons (encodeNatWord w ((e i).val % b)) (pay i))) u := by
    intro u
    dsimp only [emit, init]
    have hzip : ∀ {α β γ : Type} (l : List α) (f : α → β) (g : α → γ),
        (l.map f).zip (l.map g) = l.map fun x ↦ (f x, g x) := fun l f g ↦ by
      induction l with | nil => rfl | cons a t ih => simp [ih]
    rw [List.take_left' (distArray_length_eq hb _ u), List.drop_left' (distArray_length_eq hb _ u),
      decodeStream_wvec hk, distArray_eq_map_finRange hb, distArray_eq_map_finRange hb,
      distArray_eq_map_finRange hb, hzip, List.filterMap_map]
    have hfm : ∀ l : List (Fin b),
        (l.filterMap fun off : Fin b ↦
          let i := mulAddFin u off
          if hdst : (encodeNatWord w (e i).val).val / b < m then
            some ((⟨(encodeNatWord w (e i).val).val / b, hdst⟩ : Fin m),
              WVec.cons (encodeNatWord w ((encodeNatWord w (e i).val).val % b)) (pay i))
          else none) =
        l.map fun off : Fin b ↦
          let i := mulAddFin u off
          ((⟨(e i).val / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ (e i).isLt)⟩ : Fin m),
            WVec.cons (encodeNatWord w ((e i).val % b)) (pay i)) := fun l ↦ by
      induction l with
      | nil => rfl
      | cons a t ih =>
        have hev : (encodeNatWord w (e (mulAddFin u a)).val).val = (e (mulAddFin u a)).val :=
          encodeNatWord_val (lt_trans (e (mulAddFin u a)).isLt hn_w)
        have hdst : (e (mulAddFin u a)).val / b < m :=
          Nat.div_lt_of_lt_mul (mul_comm m b ▸ (e (mulAddFin u a)).isLt)
        simp only [List.filterMap_cons, List.map_cons, ih, hev, hdst, ↓reduceDIte]
    exact hfm (List.finRange b)
  let recv : Fin m → List (WVec w (k + 1)) := fun v ↦
    (List.finRange m).flatMap fun u ↦
      (emit u (init u)).filterMap fun p ↦ if p.1 = v then some p.2 else none
  have hrecv_len : ∀ v : Fin m, (recv v).length = b := fun v ↦ by
    dsimp only [recv]; simp_rw [hemit_eq]
    exact length_filterMap_bijection hb e _ v
  have hr1_run : r1.run init 1 = fun v ↦ (recv v).flatMap WVec.toList :=
    funext fun v ↦ routeWVecMap_run emit init v
  have hr1_sp : r1.RespectsSpace init 1 ((k + 1) * b) :=
    routeWVecMap_respectsSpace emit init ((k + 1) * b)
      (fun u ↦ by
        dsimp only [init]
        rw [List.length_append, distArray_length_eq hb, length_flatMap_wvec, distArray_length_eq hb]
        nlinarith)
      (fun u ↦ by rw [hemit_eq u, distArray_length_eq hb])
      (fun v ↦ by change (k + 1) * (recv v).length ≤ _; rw [hrecv_len v])
  have hr2_run : r2.run (fun v ↦ (recv v).flatMap WVec.toList) 1 =
      fun v ↦ (distArray b (fun j ↦ pay (e.symm j)) v).flatMap WVec.toList := by
    funext v
    have hb_w : b < 2 ^ w :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_left b (Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt)) hn_w
    rw [MPCProtocol.run_localStep, decodeStream_wvec (Nat.succ_pos k)]
    dsimp only []
    congr 1
    rw [distArray_eq_map_finRange hb]
    have hmem_iff : ∀ x, x ∈ recv v ↔
        ∃ i : Fin (m * b), (e i).val / b = v.val ∧
          x = WVec.cons (encodeNatWord w ((e i).val % b)) (pay i) := fun x ↦ by
      dsimp only [recv]; simp_rw [hemit_eq]
      rw [mem_filterMap_bijection hb e]
      exact ⟨fun ⟨i, h1, h2⟩ ↦ ⟨i, h1, h2.symm⟩, fun ⟨i, h1, h2⟩ ↦ ⟨i, h1, h2.symm⟩⟩
    refine placeByKey_eq (fun off ↦ ?_) (fun vec hvec _ ↦ ?_)
    · let j := mulAddFin v off
      refine ⟨WVec.cons (encodeNatWord w off.val) (pay (e.symm j)), ?_, ?_⟩
      · rw [hmem_iff]
        refine ⟨e.symm j, ?_, ?_⟩
        · rw [e.apply_symm_apply, mulAddFin_val, mul_comm, Nat.mul_add_div hb,
            Nat.div_eq_of_lt off.isLt, add_zero]
        · have hmod : (v.val * b + off.val) % b = off.val := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt off.isLt]
          rw [e.apply_symm_apply, mulAddFin_val, hmod]
      · simp [WVec.cons_toList, encodeNatWord_val (lt_trans off.isLt hb_w)]
    · rcases (hmem_iff vec).mp hvec with ⟨i, hdiv, rfl⟩
      have hmod_lt : (e i).val % b < b := Nat.mod_lt _ hb
      simp only [WVec.cons_toList, WVec.ofList?_toList, Option.getD_some,
        encodeNatWord_val (lt_trans hmod_lt hb_w)]
      have hjEq : mulAddFin v ⟨(e i).val % b, hmod_lt⟩ = e i := by
        apply Fin.ext; rw [mulAddFin_val, ← hdiv]; exact Nat.div_add_mod' _ _
      rw [hjEq, e.symm_apply_apply]
  have hr2_sp : r2.RespectsSpace (fun v ↦ (recv v).flatMap WVec.toList) 1 ((k + 1) * b) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun v ↦ by rw [length_flatMap_wvec, hrecv_len v])
      (fun v ↦ by rw [length_flatMap_wvec, placeByKey_length]; nlinarith)
  refine ⟨fun u ↦ ?_, ?_⟩
  · change (r1.seq 1 r2).run init (1 + 1) u = _
    rw [MPCProtocol.run_seq, hr1_run, hr2_run]
  · change (r1.seq 1 r2).RespectsSpace init (1 + 1) _
    refine MPCProtocol.respectsSpace_seq hr1_sp ?_
    rw [hr1_run]; exact hr2_sp

end MPCRouteHelpers

end Papers.arxiv_2404_13486
