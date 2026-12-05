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

public import Papers.arxiv_2404_13486.LISTreeAlgebra

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.UnitMongeStepEnumCols

/-!
# Constant-Round LIS Tree-Step Sorting and Column Relabeling Protocol

This module implements Phase A of each level transition (`d → d + 1`) of the bottom-up binary-tree
semi-local LIS merge (`\label{thm:main_lis}`, `\label{cor:main_semilocal_lis}`,
`main.tex:231-234, 247-250, 676-681`): sorting entries from `lisLevelState π d` into level-`(d + 1)`
value-bucket order and relabeling every sub-permutation column pointer via two hotspot-free MPC
scatters (`relabelScatterProto`, `lisTreeRelabelProto`).

## Main definitions

- `lisTreeRelabelRounds`, `lisTreeRelabelSpace`: exact round and local space bounds.
- `relabelScatterProto`: 3-round hotspot-free scatter-reply column relabeling subprotocol.
- `lisTreeRelabelProto`: `O_δ(1)`-round MPC protocol transforming `lisLevelState π d` into
  `lisRelabeledState π d`.

## Main results

- `lisTreeRelabel_correct_and_space`: exact correctness and local space bound for
  `lisTreeRelabelProto`.
-/

public section

namespace Papers.arxiv_2404_13486

section LISTreeRelabelProtocol

/-- Exact round count of `lisTreeRelabelProto`. -/
@[expose] def lisTreeRelabelRounds (d : ℕ) : ℕ :=
  colSortRounds d + 14

/-- Equational formula for `lisTreeRelabelRounds`. -/
theorem lisTreeRelabelRounds_eq (d : ℕ) : lisTreeRelabelRounds d = colSortRounds d + 14 := by rfl

/-- Exact local per-machine space bound of `lisTreeRelabelProto`. -/
@[expose] def lisTreeRelabelSpace (b : ℕ) : ℕ :=
  32 * b + 16

/-- Equational formula for `lisTreeRelabelSpace`. -/
theorem lisTreeRelabelSpace_eq (b : ℕ) : lisTreeRelabelSpace b = 32 * b + 16 := by rfl

/-- 3-round hotspot-free scatter-reply subprotocol computing `lisRelabeledCol π d newX` for all
slots `newX : Fin n` from `distArray b` of `wvec5 newBlk origPos oldX parity oldMatCol`. -/
def relabelScatterProto (n m b w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  let z := encodeNatWord w 0
  let r1 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap (k := 3) fun u mem ↦
    let vs := decodeStream 5 (by decide) (WVec.ofList? 5) mem
    (vs.zipIdx).flatMap fun p ↦
      let newX := u.val * b + p.2
      let oldX := (p.1.toList.getD 2 z).val
      let oldCol := (p.1.toList.getD 4 z).val
      let m0 : List (Fin m × WVec w 3) :=
        if h0 : oldX / b < m then
          [(⟨oldX / b, h0⟩,
            wvec3 (encodeNatWord w 0) (encodeNatWord w (oldX % b)) (encodeNatWord w newX))]
        else []
      let m1 : List (Fin m × WVec w 3) :=
        if h1 : oldCol < n ∧ oldCol / b < m then
          [(⟨oldCol / b, h1.2⟩,
            wvec3 (encodeNatWord w 1) (encodeNatWord w (oldCol % b)) (encodeNatWord w newX))]
        else []
      m0 ++ m1
  let r2 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap (k := 2) fun _ mem ↦
    let msgs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    msgs.filterMap fun q ↦
      if (q.toList.getD 0 z).val = 1 then
        let off := (q.toList.getD 1 z).val
        let reqX := (q.toList.getD 2 z).val
        if hdst : reqX / b < m then
          match msgs.find? fun a ↦
              decide ((a.toList.getD 0 z).val = 0 ∧ (a.toList.getD 1 z).val = off) with
          | some a =>
              some (⟨reqX / b, hdst⟩, wvec2 (encodeNatWord w (reqX % b)) (a.toList.getD 2 z))
          | none => none
        else none
      else none
  let r3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let reps := decodeStream 2 (by decide) (WVec.ofList? 2) mem
    (List.finRange (min b (n - u.val * b))).map fun off ↦
      match reps.find? fun v ↦ decide ((v.toList.getD 0 z).val = off.val) with
      | some v => v.toList.getD 1 z
      | none => encodeNatWord w n
  r1.seq 1 (r2.seq 1 r3)

private lemma relabelScatter_correct_and_space {n m b w : ℕ}
    (hb : 0 < b) (hn : n ≤ m * b) (h2 : 2 < 2 ^ w) (hn_w : n + 1 < 2 ^ w)
    (π : Equiv.Perm (Fin n)) (d : ℕ) :
    let in5 : Fin n → WVec w 5 := fun newX ↦
      wvec5 (encodeNatWord w ((π (lisLevelPos π (d + 1) newX)).val / 2 ^ (d + 1)))
        (encodeNatWord w (lisLevelPos π (d + 1) newX).val)
        (encodeNatWord w (lisStepPerm π d newX).val)
        (encodeNatWord w (((π (lisLevelPos π (d + 1) newX)).val / 2 ^ d) % 2))
        (encodeNatWord w (blockSubPermCol (lisLevelPart π d) (lisLevelBlockMat π d)
          (lisStepPerm π d newX)))
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b in5 u).flatMap WVec.toList
    (∀ u : Fin m, (relabelScatterProto n m b w).run init 3 u =
      distArray b (fun newX ↦ encodeNatWord w (lisRelabeledCol π d newX)) u) ∧
    (relabelScatterProto n m b w).RespectsSpace init 3 (6 * b) := by
  intro in5 init
  let z := encodeNatWord w 0
  let ρ := lisStepPerm π d
  let colOf : Fin n → ℕ := fun x ↦ blockSubPermCol (lisLevelPart π d) (lisLevelBlockMat π d) x
  have hdiv_lt : ∀ x : Fin n, x.val / b < m := fun x ↦
    Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le x.isLt hn)
  have hb_lt_w : ∀ x : Fin n, x.val % b < 2 ^ w := fun x ↦
    lt_trans (lt_of_le_of_lt (Nat.mod_le x.val b) x.isLt) (by omega)
  let emit1 : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 3) := fun u mem ↦
    let vs := decodeStream 5 (by decide) (WVec.ofList? 5) mem
    (vs.zipIdx).flatMap fun p ↦
      let newX := u.val * b + p.2
      let oldX := (p.1.toList.getD 2 z).val
      let oldCol := (p.1.toList.getD 4 z).val
      let m0 : List (Fin m × WVec w 3) :=
        if h0 : oldX / b < m then
          [(⟨oldX / b, h0⟩,
            wvec3 (encodeNatWord w 0) (encodeNatWord w (oldX % b)) (encodeNatWord w newX))]
        else []
      let m1 : List (Fin m × WVec w 3) :=
        if h1 : oldCol < n ∧ oldCol / b < m then
          [(⟨oldCol / b, h1.2⟩,
            wvec3 (encodeNatWord w 1) (encodeNatWord w (oldCol % b)) (encodeNatWord w newX))]
        else []
      m0 ++ m1
  let emit2 : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun _ mem ↦
    let msgs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    msgs.filterMap fun q ↦
      if (q.toList.getD 0 z).val = 1 then
        let off := (q.toList.getD 1 z).val
        let reqX := (q.toList.getD 2 z).val
        if hdst : reqX / b < m then
          match msgs.find? fun a ↦
              decide ((a.toList.getD 0 z).val = 0 ∧ (a.toList.getD 1 z).val = off) with
          | some a =>
              some (⟨reqX / b, hdst⟩, wvec2 (encodeNatWord w (reqX % b)) (a.toList.getD 2 z))
          | none => none
        else none
      else none
  let r1 := routeWVecMap emit1
  let r2 := routeWVecMap emit2
  let r3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let reps := decodeStream 2 (by decide) (WVec.ofList? 2) mem
    (List.finRange (min b (n - u.val * b))).map fun off ↦
      match reps.find? fun v ↦ decide ((v.toList.getD 0 z).val = off.val) with
      | some v => v.toList.getD 1 z
      | none => encodeNatWord w n
  let msgOf : Fin n → List (Fin m × WVec w 3) := fun newX ↦
    let oldX := ρ newX
    let oldCol := colOf oldX
    [(⟨oldX.val / b, hdiv_lt oldX⟩,
      wvec3 (encodeNatWord w 0) (encodeNatWord w (oldX.val % b)) (encodeNatWord w newX.val))] ++
    if h : oldCol < n then
      [(⟨oldCol / b, hdiv_lt ⟨oldCol, h⟩⟩,
        wvec3 (encodeNatWord w 1) (encodeNatWord w (oldCol % b)) (encodeNatWord w newX.val))]
    else []
  have hemit1 : ∀ u : Fin m, emit1 u (init u) = (distArray b msgOf u).flatMap id := fun u ↦ by
    have hfl_fm : ∀ {α β γ : Type} (l : List α) (p : α → Option β) (g : β → List γ),
        (l.filterMap p).flatMap g = l.flatMap fun x ↦ match p x with | some a => g a | none => [] :=
      fun l p g ↦ by
        induction l with
        | nil => simp
        | cons x t ih => rw [List.filterMap_cons, List.flatMap_cons]; cases p x <;> simp [ih]
    dsimp only [emit1, init]
    rw [decodeStream_wvec (by decide), distArray_zipIdx hb, distArray_eq_filterMap, hfl_fm, hfl_fm]
    refine List.flatMap_congr fun newX _ ↦ ?_
    by_cases hdiv : newX.val / b = u.val
    · have hidx : u.val * b + newX.val % b = newX.val := by
        rw [← hdiv]; exact Nat.div_add_mod' newX.val b
      have hcol_le : colOf (ρ newX) ≤ n := blockSubPermCol_le ..
      have hn_lt : n < 2 ^ w := by omega
      have hcol_lt_w : colOf (ρ newX) < 2 ^ w := lt_of_le_of_lt hcol_le hn_lt
      have hrho_lt_w : (ρ newX).val < 2 ^ w := lt_trans (ρ newX).isLt hn_lt
      simp only [hdiv, ↓reduceIte, hidx, in5, wvec5_getD_2, wvec5_getD_4, id_eq, msgOf]
      have he1 : (encodeNatWord w (lisStepPerm π d newX).val).val = (ρ newX).val :=
        encodeNatWord_val hrho_lt_w
      have he2 : (encodeNatWord w (blockSubPermCol (lisLevelPart π d) (lisLevelBlockMat π d)
          (lisStepPerm π d newX))).val = colOf (ρ newX) := encodeNatWord_val hcol_lt_w
      simp only [he1, he2, hdiv_lt (ρ newX), ↓reduceDIte]
      congr 1
      by_cases hlt : colOf (ρ newX) < n
      · have hd' : colOf (ρ newX) / b < m := hdiv_lt ⟨colOf (ρ newX), hlt⟩
        simp only [hlt, hd', and_self, ↓reduceDIte]
      · simp only [hlt, false_and, ↓reduceDIte]
    · simp [hdiv]
  have hemit1_len : ∀ u : Fin m, (emit1 u (init u)).length ≤ 2 * b := fun u ↦ by
    rw [hemit1 u, List.length_flatMap]
    have hle : ((distArray b msgOf u).map fun x ↦ (id x).length).sum ≤
        ((distArray b msgOf u).map fun _ ↦ 2).sum := by
      have haux : ∀ l : List (List (Fin m × WVec w 3)), (∀ x ∈ l, x.length ≤ 2) →
          (l.map fun x ↦ (id x).length).sum ≤ (l.map fun _ ↦ 2).sum := fun l hl ↦ by
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 : (id a).length ≤ 2 := hl a (List.mem_cons_self ..)
          have h2 := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
          omega
      refine haux _ fun x hx ↦ ?_
      rw [distArray_eq_filterMap, List.mem_filterMap] at hx
      rcases hx with ⟨newX, _, hEq⟩
      split_ifs at hEq
      simp only [Option.some.injEq] at hEq; subst hEq
      dsimp only [msgOf]; split_ifs <;> simp
    have hconst : ((distArray b msgOf u).map fun _ ↦ 2).sum = 2 * (distArray b msgOf u).length := by
      induction (distArray b msgOf u) with
      | nil => simp
      | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    have hda := distArray_length_le hb msgOf u
    omega
  let recv1 : Fin m → List (WVec w 3) := fun v ↦
    (List.finRange m).flatMap fun u ↦
      (emit1 u (init u)).filterMap fun p ↦ if p.1 = v then some p.2 else none
  have hrecv1_eq : ∀ v : Fin m, recv1 v = (List.finRange n).flatMap fun newX ↦
      (msgOf newX).filterMap fun p ↦ if p.1 = v then some p.2 else none := fun v ↦ by
    dsimp only [recv1]; simp_rw [hemit1]
    rw [← List.filterMap_flatMap, ← List.flatMap_assoc,
      distArray_flatMap_eq hb hn, List.ofFn_eq_map, List.flatMap_map, List.filterMap_flatMap]
    rfl
  have hrecv1_mem : ∀ (v : Fin m) (q : WVec w 3), q ∈ recv1 v ↔
      (∃ newX : Fin n, (ρ newX).val / b = v.val ∧
        q = wvec3 (encodeNatWord w 0) (encodeNatWord w ((ρ newX).val % b))
          (encodeNatWord w newX.val)) ∨
      (∃ newX : Fin n, colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val ∧
        q = wvec3 (encodeNatWord w 1) (encodeNatWord w (colOf (ρ newX) % b))
          (encodeNatWord w newX.val)) := fun v q ↦ by
    rw [hrecv1_eq v, List.mem_flatMap]
    constructor
    · rintro ⟨newX, _, hq⟩
      rw [List.mem_filterMap] at hq
      rcases hq with ⟨p, hp, hpv⟩
      split_ifs at hpv with hEq
      simp only [Option.some.injEq] at hpv; subst hpv
      dsimp only [msgOf] at hp
      rw [List.mem_append, List.mem_singleton] at hp
      rcases hp with rfl | h1
      · exact Or.inl ⟨newX, congrArg Fin.val hEq, rfl⟩
      · split_ifs at h1 with hlt
        · rw [List.mem_singleton] at h1; subst h1
          exact Or.inr ⟨newX, hlt, congrArg Fin.val hEq, rfl⟩
        · cases h1
    · rintro (⟨newX, hdiv, rfl⟩ | ⟨newX, hlt, hdiv, rfl⟩)
      · refine ⟨newX, List.mem_finRange _, List.mem_filterMap.mpr ?_⟩
        refine ⟨(⟨(ρ newX).val / b, hdiv_lt (ρ newX)⟩,
            wvec3 (encodeNatWord w 0) (encodeNatWord w ((ρ newX).val % b))
              (encodeNatWord w newX.val)), ?_, ?_⟩
        · dsimp only [msgOf]; simp
        · have hv : (⟨(ρ newX).val / b, hdiv_lt (ρ newX)⟩ : Fin m) = v := Fin.ext hdiv
          simp [hv]
      · refine ⟨newX, List.mem_finRange _, List.mem_filterMap.mpr ?_⟩
        refine ⟨(⟨colOf (ρ newX) / b, hdiv_lt ⟨colOf (ρ newX), hlt⟩⟩,
            wvec3 (encodeNatWord w 1) (encodeNatWord w (colOf (ρ newX) % b))
              (encodeNatWord w newX.val)), ?_, ?_⟩
        · dsimp only [msgOf]; simp [hlt]
        · have hv : (⟨colOf (ρ newX) / b, hdiv_lt ⟨colOf (ρ newX), hlt⟩⟩ : Fin m) = v :=
            Fin.ext hdiv
          simp [hv]
  have hrecv1_len : ∀ v : Fin m, (recv1 v).length ≤ 2 * b := fun v ↦ by
    rw [hrecv1_eq v]
    let f0 : Fin n → Option (Fin b) := fun newX ↦
      if (ρ newX).val / b = v.val then some ⟨(ρ newX).val % b, Nat.mod_lt _ hb⟩ else none
    let f1 : Fin n → Option (Fin b) := fun newX ↦
      if colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val then
        some ⟨colOf (ρ newX) % b, Nat.mod_lt _ hb⟩
      else none
    have hsplit : ((List.finRange n).flatMap fun newX ↦
        (msgOf newX).filterMap fun p ↦ if p.1 = v then some p.2 else none).length =
        ((List.finRange n).filterMap f0).length + ((List.finRange n).filterMap f1).length := by
      have haux : ∀ l : List (Fin n),
          (l.flatMap fun newX ↦
            (msgOf newX).filterMap fun p ↦ if p.1 = v then some p.2 else none).length =
          (l.filterMap f0).length + (l.filterMap f1).length := fun l ↦ by
        induction l with
        | nil => simp
        | cons newX tl ih =>
          rw [List.flatMap_cons, List.length_append, ih, List.filterMap_cons, List.filterMap_cons]
          dsimp only [msgOf, f0, f1]
          have h1 : ([(⟨(ρ newX).val / b, hdiv_lt (ρ newX)⟩,
              wvec3 (encodeNatWord w 0) (encodeNatWord w ((ρ newX).val % b))
                (encodeNatWord w newX.val))].filterMap fun p ↦
                  if p.1 = v then some p.2 else none).length =
              if (ρ newX).val / b = v.val then 1 else 0 := by
            simp only [List.filterMap_cons, List.filterMap_nil, Fin.ext_iff]
            split_ifs <;> rfl
          have h2 : ((if h : colOf (ρ newX) < n then
              [(⟨colOf (ρ newX) / b, hdiv_lt ⟨colOf (ρ newX), h⟩⟩,
                wvec3 (encodeNatWord w 1) (encodeNatWord w (colOf (ρ newX) % b))
                  (encodeNatWord w newX.val))]
              else []).filterMap fun p ↦ if p.1 = v then some p.2 else none).length =
              if colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val then 1 else 0 := by
            by_cases hlt : colOf (ρ newX) < n
            · simp only [hlt, ↓reduceDIte, true_and, List.filterMap_cons, List.filterMap_nil,
                Fin.ext_iff]
              split_ifs <;> rfl
            · simp [hlt]
          rw [List.filterMap_append, List.length_append, h1, h2]
          split_ifs <;> simp <;> omega
      exact haux (List.finRange n)
    have hnd0 : ((List.finRange n).filterMap f0).Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange n)
      intro x y z hx hy
      dsimp only [f0] at hx hy
      split_ifs at hx with h1 <;> [skip; cases hx]
      split_ifs at hy with h2 <;> [skip; cases hy]
      have hmod : (ρ x).val % b = (ρ y).val % b :=
        congrArg Fin.val ((Option.some.inj hx).trans (Option.some.inj hy).symm)
      exact ρ.injective (Fin.ext (by
        rw [← Nat.div_add_mod' (ρ x).val b, ← Nat.div_add_mod' (ρ y).val b, h1, h2, hmod]))
    have hnd1 : ((List.finRange n).filterMap f1).Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange n)
      intro x y z hx hy
      dsimp only [f1] at hx hy
      split_ifs at hx with h1 <;> [skip; cases hx]
      split_ifs at hy with h2 <;> [skip; cases hy]
      have hmod : colOf (ρ x) % b = colOf (ρ y) % b :=
        congrArg Fin.val ((Option.some.inj hx).trans (Option.some.inj hy).symm)
      have hEq : colOf (ρ x) = colOf (ρ y) := by
        rw [← Nat.div_add_mod' (colOf (ρ x)) b, ← Nat.div_add_mod' (colOf (ρ y)) b,
          h1.2, h2.2, hmod]
      exact ρ.injective (blockSubPermCol_inj _ _ h1.1 hEq)
    have hb0 : ((List.finRange n).filterMap f0).length ≤ b := by
      rw [← List.toFinset_card_of_nodup hnd0]; exact le_trans (Finset.card_le_univ _) (by simp)
    have hb1 : ((List.finRange n).filterMap f1).length ≤ b := by
      rw [← List.toFinset_card_of_nodup hnd1]; exact le_trans (Finset.card_le_univ _) (by simp)
    omega
  have hr1_run : r1.run init 1 = fun v ↦ (recv1 v).flatMap WVec.toList :=
    funext fun v ↦ routeWVecMap_run emit1 init v
  have hr1_sp : r1.RespectsSpace init 1 (6 * b) :=
    routeWVecMap_respectsSpace emit1 init (6 * b)
      (fun u ↦ by
        dsimp only [init]; rw [length_flatMap_wvec]; have := distArray_length_le hb in5 u; omega)
      (fun u ↦ by have := hemit1_len u; omega)
      (fun v ↦ by change 3 * (recv1 v).length ≤ 6 * b; have := hrecv1_len v; omega)
  have hfind0 : ∀ (v : Fin m) (y : Fin n), y.val / b = v.val →
      ∃ a, (recv1 v).find? (fun a ↦
          decide ((a.toList.getD 0 z).val = 0 ∧ (a.toList.getD 1 z).val = y.val % b)) = some a ∧
        a.toList.getD 2 z = encodeNatWord w (ρ.symm y).val := fun v y hdiv ↦ by
    cases hf : (recv1 v).find? (fun a ↦
        decide ((a.toList.getD 0 z).val = 0 ∧ (a.toList.getD 1 z).val = y.val % b)) with
    | none =>
      have hnone := List.find?_eq_none.mp hf
      have hmem : wvec3 (encodeNatWord w 0) (encodeNatWord w (y.val % b))
          (encodeNatWord w (ρ.symm y).val) ∈ recv1 v :=
        (hrecv1_mem v _).mpr (Or.inl ⟨ρ.symm y, by simpa using hdiv, by simp⟩)
      have hfalse := hnone _ hmem
      simp only [wvec3_getD_0, wvec3_getD_1, encodeNatWord_val (by omega : 0 < 2 ^ w),
        encodeNatWord_val (hb_lt_w y), and_self, decide_true] at hfalse
      exact False.elim (hfalse trivial)
    | some a =>
      have ha_mem := List.mem_of_find?_eq_some hf
      have ha_p : (a.toList.getD 0 z).val = 0 ∧ (a.toList.getD 1 z).val = y.val % b := by
        simpa using List.find?_some hf
      rcases (hrecv1_mem v a).mp ha_mem with ⟨newX, hdiv', rfl⟩ | ⟨newX, hlt, _, rfl⟩
      · simp only [wvec3_getD_1, encodeNatWord_val (hb_lt_w (ρ newX))] at ha_p
        have hy_eq : ρ newX = y := Fin.ext (by
          rw [← Nat.div_add_mod' (ρ newX).val b, ← Nat.div_add_mod' y.val b, hdiv', hdiv, ha_p.2])
        have hnx : newX = ρ.symm y := by rw [← hy_eq, Equiv.symm_apply_apply]
        exact ⟨_, rfl, by rw [wvec3_getD_2, hnx]⟩
      · simp only [wvec3_getD_0, encodeNatWord_val (by omega : 1 < 2 ^ w)] at ha_p
        omega
  let st1 : Fin m → List (Fin (2 ^ w)) := fun v ↦ (recv1 v).flatMap WVec.toList
  have hemit2_eq : ∀ v : Fin m, emit2 v (st1 v) =
      (List.finRange n).filterMap fun newX ↦
        if h : colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val then
          some ((⟨newX.val / b, hdiv_lt newX⟩ : Fin m),
            wvec2 (encodeNatWord w (newX.val % b))
              (encodeNatWord w (ρ.symm ⟨colOf (ρ newX), h.1⟩).val))
        else none := fun v ↦ by
    dsimp only [emit2, st1]
    rw [decodeStream_wvec (by decide), hrecv1_eq v, List.filterMap_flatMap]
    let g2 : WVec w 3 → Option (Fin m × WVec w 2) := fun q ↦
      if (q.toList.getD 0 z).val = 1 then
        let off := (q.toList.getD 1 z).val
        let reqX := (q.toList.getD 2 z).val
        if hdst : reqX / b < m then
          match (recv1 v).find? fun a ↦
              decide ((a.toList.getD 0 z).val = 0 ∧ (a.toList.getD 1 z).val = off) with
          | some a =>
              some ((⟨reqX / b, hdst⟩ : Fin m),
                wvec2 (encodeNatWord w (reqX % b)) (a.toList.getD 2 z))
          | none => none
        else none
      else none
    have hEq_lhs : ((List.finRange n).flatMap fun a ↦
        ((msgOf a).filterMap fun p ↦ if p.1 = v then some p.2 else none).filterMap fun q ↦
          if (q.toList.getD 0 z).val = 1 then
            let off := (q.toList.getD 1 z).val
            let reqX := (q.toList.getD 2 z).val
            if hdst : reqX / b < m then
              match ((List.finRange n).flatMap fun newX ↦
                  (msgOf newX).filterMap fun p ↦ if p.1 = v then some p.2 else none).find? fun a ↦
                  decide ((a.toList.getD 0 z).val = 0 ∧ (a.toList.getD 1 z).val = off) with
              | some a =>
                  some ((⟨reqX / b, hdst⟩ : Fin m),
                    wvec2 (encodeNatWord w (reqX % b)) (a.toList.getD 2 z))
              | none => none
            else none
          else none) =
      (List.finRange n).flatMap fun newX ↦
        ((msgOf newX).filterMap fun p ↦ if p.1 = v then some p.2 else none).filterMap g2 := by
      simp_rw [← hrecv1_eq v]; rfl
    rw [hEq_lhs]
    have haux : ∀ l : List (Fin n),
        (l.flatMap fun newX ↦
          ((msgOf newX).filterMap fun p ↦ if p.1 = v then some p.2 else none).filterMap g2) =
        l.filterMap fun newX ↦
          if h : colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val then
            some ((⟨newX.val / b, hdiv_lt newX⟩ : Fin m),
              wvec2 (encodeNatWord w (newX.val % b))
                (encodeNatWord w (ρ.symm ⟨colOf (ρ newX), h.1⟩).val))
          else none := fun l ↦ by
      induction l with
      | nil => simp
      | cons newX tl ih =>
        rw [List.flatMap_cons, ih, List.filterMap_cons]
        dsimp only [msgOf]
        rw [List.filterMap_append, List.filterMap_append]
        have h0 : (([(⟨(ρ newX).val / b, hdiv_lt (ρ newX)⟩,
            wvec3 (encodeNatWord w 0) (encodeNatWord w ((ρ newX).val % b))
              (encodeNatWord w newX.val))].filterMap fun p ↦
                if p.1 = v then some p.2 else none).filterMap g2) = [] := by
          simp only [List.filterMap_cons, List.filterMap_nil, Fin.ext_iff]
          split_ifs
          · simp only [List.filterMap_cons, List.filterMap_nil, g2, wvec3_getD_0,
              encodeNatWord_val (by omega : 0 < 2 ^ w), Nat.zero_ne_one, ↓reduceIte]
          · rfl
        rw [h0, List.nil_append]
        by_cases hlt : colOf (ρ newX) < n
        · by_cases hdiv : colOf (ρ newX) / b = v.val
          · have hcond : colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val := ⟨hlt, hdiv⟩
            rcases hfind0 v ⟨colOf (ρ newX), hlt⟩ hdiv with ⟨a, hfa, ha2⟩
            have h1_lt : 1 < 2 ^ w := by omega
            have hnx_lt : newX.val < 2 ^ w := lt_trans newX.isLt (by omega)
            have hg2_val : g2 (wvec3 (encodeNatWord w 1) (encodeNatWord w (colOf (ρ newX) % b))
                (encodeNatWord w newX.val)) =
                some ((⟨newX.val / b, hdiv_lt newX⟩ : Fin m),
                  wvec2 (encodeNatWord w (newX.val % b))
                    (encodeNatWord w (ρ.symm ⟨colOf (ρ newX), hlt⟩).val)) := by
              dsimp only [g2]
              rw [wvec3_getD_0, encodeNatWord_val h1_lt]
              simp only [↓reduceIte, wvec3_getD_1, wvec3_getD_2,
                encodeNatWord_val (hb_lt_w ⟨colOf (ρ newX), hlt⟩),
                encodeNatWord_val hnx_lt, hdiv_lt newX, ↓reduceDIte]
              change (match (recv1 v).find? _ with | some a => _ | none => none) = _
              rw [hfa]; dsimp only []; rw [ha2]
            simp only [hcond, and_self, ↓reduceDIte, List.filterMap_cons, List.filterMap_nil,
              ↓reduceIte, hg2_val, List.cons_append, List.nil_append]
          · have hnot : ¬ (colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val) := fun h ↦ hdiv h.2
            have hne : (⟨colOf (ρ newX) / b, hdiv_lt ⟨colOf (ρ newX), hlt⟩⟩ : Fin m) ≠ v :=
              fun h ↦ hdiv (congrArg Fin.val h)
            simp only [hnot, ↓reduceDIte]
            simp only [hlt, ↓reduceDIte, List.filterMap_cons, List.filterMap_nil, hne, ↓reduceIte,
              List.nil_append]
        · have hnot : ¬ (colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val) := fun h ↦ hlt h.1
          simp only [hnot, ↓reduceDIte]
          simp only [hlt, ↓reduceDIte, List.filterMap_nil, List.nil_append]
    exact haux (List.finRange n)
  have hemit2_len : ∀ v : Fin m, (emit2 v (st1 v)).length ≤ b := fun v ↦ by
    rw [hemit2_eq v]
    have hnd : (((List.finRange n).filterMap fun newX ↦
        if colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val then
          some (⟨colOf (ρ newX) % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none)).Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange n)
      intro x y a hx hy
      split_ifs at hx with h1 <;> [skip; cases hx]
      split_ifs at hy with h2 <;> [skip; cases hy]
      have hmod : colOf (ρ x) % b = colOf (ρ y) % b :=
        congrArg Fin.val ((Option.some.inj hx).trans (Option.some.inj hy).symm)
      have hEq : colOf (ρ x) = colOf (ρ y) := by
        rw [← Nat.div_add_mod' (colOf (ρ x)) b, ← Nat.div_add_mod' (colOf (ρ y)) b,
          h1.2, h2.2, hmod]
      exact ρ.injective (blockSubPermCol_inj _ _ h1.1 hEq)
    have hlen_eq : ((List.finRange n).filterMap fun newX ↦
        if h : colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val then
          some ((⟨newX.val / b, hdiv_lt newX⟩ : Fin m),
            wvec2 (encodeNatWord w (newX.val % b))
              (encodeNatWord w (ρ.symm ⟨colOf (ρ newX), h.1⟩).val))
        else none).length =
        ((List.finRange n).filterMap fun newX ↦
          if colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val then
            some (⟨colOf (ρ newX) % b, Nat.mod_lt _ hb⟩ : Fin b)
          else none).length := by
      have haux : ∀ l : List (Fin n),
          (l.filterMap fun newX ↦
            if h : colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val then
              some ((⟨newX.val / b, hdiv_lt newX⟩ : Fin m),
                wvec2 (encodeNatWord w (newX.val % b))
                  (encodeNatWord w (ρ.symm ⟨colOf (ρ newX), h.1⟩).val))
            else none).length =
          (l.filterMap fun newX ↦
            if colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val then
              some (⟨colOf (ρ newX) % b, Nat.mod_lt _ hb⟩ : Fin b)
            else none).length := fun l ↦ by
        induction l with
        | nil => simp
        | cons x t ih => rw [List.filterMap_cons, List.filterMap_cons]; split_ifs <;> simp [ih]
      exact haux (List.finRange n)
    rw [hlen_eq, ← List.toFinset_card_of_nodup hnd]
    exact le_trans (Finset.card_le_univ _) (by simp)
  let recv2 : Fin m → List (WVec w 2) := fun u ↦
    (List.finRange m).flatMap fun v ↦
      (emit2 v (st1 v)).filterMap fun p ↦ if p.1 = u then some p.2 else none
  have hrecv2_mem : ∀ (u : Fin m) (q : WVec w 2), q ∈ recv2 u ↔
      ∃ newX : Fin n, ∃ hlt : colOf (ρ newX) < n,
        newX.val / b = u.val ∧
        q = wvec2 (encodeNatWord w (newX.val % b))
          (encodeNatWord w (ρ.symm ⟨colOf (ρ newX), hlt⟩).val) := fun u q ↦ by
    dsimp only [recv2]
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨v, _, hq⟩
      rw [hemit2_eq v, List.mem_filterMap] at hq
      rcases hq with ⟨p, hp, hpu⟩
      split_ifs at hpu with hEq
      simp only [Option.some.injEq] at hpu; subst hpu
      rw [List.mem_filterMap] at hp
      rcases hp with ⟨newX, _, hnx⟩
      split_ifs at hnx with hcond
      simp only [Option.some.injEq] at hnx; subst hnx
      exact ⟨newX, hcond.1, congrArg Fin.val hEq, rfl⟩
    · rintro ⟨newX, hlt, hdiv, rfl⟩
      refine ⟨⟨colOf (ρ newX) / b, hdiv_lt ⟨colOf (ρ newX), hlt⟩⟩, List.mem_finRange _, ?_⟩
      rw [hemit2_eq, List.mem_filterMap]
      have hu : (⟨newX.val / b, hdiv_lt newX⟩ : Fin m) = u := Fin.ext hdiv
      refine ⟨((⟨newX.val / b, hdiv_lt newX⟩ : Fin m),
          wvec2 (encodeNatWord w (newX.val % b))
            (encodeNatWord w (ρ.symm ⟨colOf (ρ newX), hlt⟩).val)),
        List.mem_filterMap.mpr ⟨newX, List.mem_finRange _, ?_⟩, by simp [hu]⟩
      split_ifs with hc
      · rfl
      · exact False.elim (hc ⟨hlt, rfl⟩)
  have hrecv2_len : ∀ u : Fin m, (recv2 u).length ≤ b := fun u ↦ by
    dsimp only [recv2]; simp_rw [hemit2_eq]
    have hstep : ∀ v : Fin m,
        (((List.finRange n).filterMap fun newX ↦
            if h : colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val then
              some ((⟨newX.val / b, hdiv_lt newX⟩ : Fin m),
                wvec2 (encodeNatWord w (newX.val % b))
                  (encodeNatWord w (ρ.symm ⟨colOf (ρ newX), h.1⟩).val))
            else none).filterMap fun p ↦ if p.1 = u then some p.2 else none).length =
        ((List.finRange n).map fun newX ↦
          if colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val ∧ newX.val / b = u.val then
            1 else 0).sum := fun v ↦ by
      rw [List.filterMap_filterMap]
      have haux : ∀ l : List (Fin n),
          (l.filterMap fun newX ↦
            (if h : colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val then
              some ((⟨newX.val / b, hdiv_lt newX⟩ : Fin m),
                wvec2 (encodeNatWord w (newX.val % b))
                  (encodeNatWord w (ρ.symm ⟨colOf (ρ newX), h.1⟩).val))
            else none).bind fun p ↦ if p.1 = u then some p.2 else none).length =
          (l.map fun newX ↦
            if colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val ∧ newX.val / b = u.val then
              1 else 0).sum := fun l ↦ by
        induction l with
        | nil => simp
        | cons x t ih =>
          rw [List.filterMap_cons, List.map_cons, List.sum_cons]
          by_cases h1 : colOf (ρ x) < n ∧ colOf (ρ x) / b = v.val
          · have hd : (if h : colOf (ρ x) < n ∧ colOf (ρ x) / b = v.val then
                some ((⟨x.val / b, hdiv_lt x⟩ : Fin m),
                  wvec2 (encodeNatWord w (x.val % b))
                    (encodeNatWord w (ρ.symm ⟨colOf (ρ x), h.1⟩).val))
              else none) =
              some ((⟨x.val / b, hdiv_lt x⟩ : Fin m),
                wvec2 (encodeNatWord w (x.val % b))
                  (encodeNatWord w (ρ.symm ⟨colOf (ρ x), h1.1⟩).val)) := by
              simp only [h1, and_self, ↓reduceDIte]
            by_cases h2 : x.val / b = u.val
            · have hc : colOf (ρ x) < n ∧ colOf (ρ x) / b = v.val ∧ x.val / b = u.val :=
                ⟨h1.1, h1.2, h2⟩
              have hu : (⟨x.val / b, hdiv_lt x⟩ : Fin m) = u := Fin.ext h2
              rw [hd, Option.bind_some, ite_eq_left_iff.mpr fun h ↦ False.elim (h hu),
                ite_eq_left_iff.mpr fun h ↦ False.elim (h hc)]
              simp only [List.length_cons, ih]; omega
            · have hnot : ¬ (colOf (ρ x) < n ∧ colOf (ρ x) / b = v.val ∧ x.val / b = u.val) :=
                fun h ↦ h2 h.2.2
              have hne : (⟨x.val / b, hdiv_lt x⟩ : Fin m) ≠ u := fun h ↦ h2 (congrArg Fin.val h)
              rw [hd, Option.bind_some, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
                ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]
              simp only [ih, zero_add]
          · have hd : (if h : colOf (ρ x) < n ∧ colOf (ρ x) / b = v.val then
                some ((⟨x.val / b, hdiv_lt x⟩ : Fin m),
                  wvec2 (encodeNatWord w (x.val % b))
                    (encodeNatWord w (ρ.symm ⟨colOf (ρ x), h.1⟩).val))
              else none) = none := by
              simp only [h1, ↓reduceDIte]
            have hnot : ¬ (colOf (ρ x) < n ∧ colOf (ρ x) / b = v.val ∧ x.val / b = u.val) :=
              fun h ↦ h1 ⟨h.1, h.2.1⟩
            rw [hd, Option.bind_none, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]
            simp only [ih, zero_add]
      exact haux (List.finRange n)
    rw [List.length_flatMap]
    have hL : ((List.finRange m).map fun v ↦
          (((List.finRange n).filterMap fun newX ↦
              if h : colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val then
                some ((⟨newX.val / b, hdiv_lt newX⟩ : Fin m),
                  wvec2 (encodeNatWord w (newX.val % b))
                    (encodeNatWord w (ρ.symm ⟨colOf (ρ newX), h.1⟩).val))
              else none).filterMap fun p ↦ if p.1 = u then some p.2 else none).length) =
        (List.finRange m).map fun v ↦
          ((List.finRange n).map fun newX ↦
            if colOf (ρ newX) < n ∧ colOf (ρ newX) / b = v.val ∧ newX.val / b = u.val then
              1 else 0).sum := List.map_congr_left fun v _ ↦ hstep v
    rw [hL]
    have hsum_comm : ∀ (l₁ : List (Fin m)) (l₂ : List (Fin n)) (g : Fin m → Fin n → ℕ),
        (l₁.map fun v ↦ (l₂.map fun x ↦ g v x).sum).sum =
        (l₂.map fun x ↦ (l₁.map fun v ↦ g v x).sum).sum := by
      intro l₁ l₂ g; induction l₁ with
      | nil => simp
      | cons v tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        have hadd : ∀ (l : List (Fin n)) (f₁ f₂ : Fin n → ℕ),
            (l.map f₁).sum + (l.map f₂).sum = (l.map fun x ↦ f₁ x + f₂ x).sum := by
          intro l f₁ f₂; induction l with
          | nil => simp
          | cons a t ih2 => simp only [List.map_cons, List.sum_cons]; omega
        exact hadd l₂ _ _
    rw [hsum_comm]
    have hinner : ∀ x : Fin n,
        ((List.finRange m).map fun v ↦
          if colOf (ρ x) < n ∧ colOf (ρ x) / b = v.val ∧ x.val / b = u.val then 1 else 0).sum ≤
        if x.val / b = u.val then 1 else 0 := fun x ↦ by
      by_cases hc : colOf (ρ x) < n ∧ x.val / b = u.val
      · simp only [hc.1, hc.2, true_and, and_true, ↓reduceIte]
        have hcnt : ((List.finRange m).map fun v ↦
            if colOf (ρ x) / b = v.val then (1 : ℕ) else 0).sum = 1 := by
          let vt : Fin m := ⟨colOf (ρ x) / b, hdiv_lt ⟨colOf (ρ x), hc.1⟩⟩
          have h1 : ((List.finRange m).map fun v ↦
              if colOf (ρ x) / b = v.val then (1 : ℕ) else 0) =
              (List.finRange m).map fun v ↦ if v = vt then 1 else 0 :=
            List.map_congr_left fun v _ ↦ by simp [vt, Fin.ext_iff, eq_comm]
          rw [h1]
          have haux : ∀ l : List (Fin m), l.Nodup → vt ∈ l →
              (l.map fun v ↦ if v = vt then (1 : ℕ) else 0).sum = 1 := by
            intro l hnd hm; induction l with
            | nil => simp at hm
            | cons a t ih =>
              rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
              by_cases hav : a = vt
              · subst hav; simp only [↓reduceIte]
                have h0 : ∀ l' : List (Fin m), vt ∉ l' →
                    (l'.map fun v ↦ if v = vt then (1 : ℕ) else 0).sum = 0 := fun l' hl' ↦ by
                  induction l' with
                  | nil => simp
                  | cons y ys ihy =>
                    simp only [List.map_cons, List.sum_cons]
                    have hne : y ≠ vt := fun h ↦ hl' (h ▸ List.mem_cons_self ..)
                    simp only [hne, ↓reduceIte, zero_add]
                    exact ihy fun h ↦ hl' (List.mem_cons_of_mem _ h)
                rw [h0 t hnd.1]
              · simp only [hav, ↓reduceIte, zero_add]
                exact ih hnd.2 ((List.mem_cons.mp hm).resolve_left (Ne.symm hav))
          exact haux (List.finRange m) (List.nodup_finRange m) (List.mem_finRange vt)
        omega
      · have h0 : ((List.finRange m).map fun v ↦
            if colOf (ρ x) < n ∧ colOf (ρ x) / b = v.val ∧ x.val / b = u.val then
              (1 : ℕ) else 0).sum = 0 := by
          have : ∀ v : Fin m,
              (if colOf (ρ x) < n ∧ colOf (ρ x) / b = v.val ∧ x.val / b = u.val then
                (1 : ℕ) else 0) = 0 := fun v ↦ by
            have hnot : ¬ (colOf (ρ x) < n ∧ colOf (ρ x) / b = v.val ∧ x.val / b = u.val) :=
              fun h ↦ hc ⟨h.1, h.2.2⟩
            simp [hnot]
          simp [this]
        rw [h0]; exact Nat.zero_le _
    have hsum_le : ∀ (l : List (Fin n)) (f g : Fin n → ℕ), (∀ x, f x ≤ g x) →
        (l.map f).sum ≤ (l.map g).sum := fun l f g hfg ↦ by
      induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons]; have := hfg a; omega
    have h1 := hsum_le (List.finRange n) _ (fun x ↦ if x.val / b = u.val then 1 else 0) hinner
    have h2 : ((List.finRange n).map fun x : Fin n ↦ if x.val / b = u.val then 1 else 0).sum =
        (distArray b (fun _ : Fin n ↦ (0 : ℕ)) u).length := by
      rw [distArray_eq_filterMap]
      have haux : ∀ l : List (Fin n),
          (l.map fun x : Fin n ↦ if x.val / b = u.val then 1 else 0).sum =
          (l.filterMap fun x : Fin n ↦
            if x.val / b = u.val then some (0 : ℕ) else none).length := fun l ↦ by
        induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.map_cons, List.sum_cons, List.filterMap_cons]
          split_ifs <;> simp [ih]; omega
      exact haux (List.finRange n)
    have h3 := distArray_length_le hb (fun _ : Fin n ↦ (0 : ℕ)) u
    omega
  have hr2_run : r2.run st1 1 = fun u ↦ (recv2 u).flatMap WVec.toList :=
    funext fun u ↦ routeWVecMap_run emit2 st1 u
  have hr2_sp : r2.RespectsSpace st1 1 (6 * b) :=
    routeWVecMap_respectsSpace emit2 st1 (6 * b)
      (fun v ↦ by dsimp only [st1]; rw [length_flatMap_wvec]; have := hrecv1_len v; omega)
      (fun v ↦ by have := hemit2_len v; omega)
      (fun u ↦ by change 2 * (recv2 u).length ≤ 6 * b; have := hrecv2_len u; omega)
  have hr3_run : r3.run (fun u ↦ (recv2 u).flatMap WVec.toList) 1 =
      fun u ↦ distArray b (fun newX ↦ encodeNatWord w (lisRelabeledCol π d newX)) u :=
    funext fun u ↦ by
      rw [MPCProtocol.run_localStep, decodeStream_wvec (by decide)]
      dsimp only []
      refine List.ext_getElem (by
          rw [List.length_map, List.length_finRange, distArray_length_min hb])
        fun i h1' h2' ↦ ?_
      have hi_min : i < min b (n - u.val * b) := by simpa using h1'
      let newX : Fin n := ⟨u.val * b + i, by omega⟩
      have hdiv_x : newX.val / b = u.val := by
        have : i < b := by omega
        dsimp only [newX]; rw [mul_comm u.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt this]; omega
      have hmod_x : newX.val % b = i := by
        have : i < b := by omega
        dsimp only [newX]; rw [mul_comm u.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt this]
      rw [List.getElem_map, List.getElem_finRange]
      have hdt : (distArray b (fun y ↦ encodeNatWord w (lisRelabeledCol π d y)) u)[i]'h2' =
          encodeNatWord w (lisRelabeledCol π d newX) := by
        simp [distArray_eq_drop_take hb, newX]
      rw [hdt, lisRelabeledCol_eq]
      change (match (recv2 u).find? fun v ↦ decide ((v.toList.getD 0 z).val = i) with
          | some v => v.toList.getD 1 z
          | none => encodeNatWord w n) =
        encodeNatWord w (if h : colOf (ρ newX) < n then (ρ.symm ⟨colOf (ρ newX), h⟩).val else n)
      by_cases hlt : colOf (ρ newX) < n
      · simp only [hlt, ↓reduceDIte]
        cases hf : (recv2 u).find? fun v ↦ decide ((v.toList.getD 0 z).val = i) with
        | none =>
          have hnone := List.find?_eq_none.mp hf
          have hmem : wvec2 (encodeNatWord w (newX.val % b))
              (encodeNatWord w (ρ.symm ⟨colOf (ρ newX), hlt⟩).val) ∈ recv2 u :=
            (hrecv2_mem u _).mpr ⟨newX, hlt, hdiv_x, rfl⟩
          have hfalse := hnone _ hmem
          rw [wvec2_getD_0, encodeNatWord_val (hb_lt_w newX), hmod_x] at hfalse
          simp at hfalse
        | some v =>
          have hv_mem := List.mem_of_find?_eq_some hf
          have hv_p : (v.toList.getD 0 z).val = i := by simpa using List.find?_some hf
          rcases (hrecv2_mem u v).mp hv_mem with ⟨newX', hlt', hdiv', rfl⟩
          simp only [wvec2_getD_0, encodeNatWord_val (hb_lt_w newX')] at hv_p
          have hEq : newX' = newX := Fin.ext (by
            rw [← Nat.div_add_mod' newX'.val b, hdiv', hv_p])
          subst hEq; dsimp only []; rw [wvec2_getD_1]
      · simp only [hlt, ↓reduceDIte]
        cases hf : (recv2 u).find? fun v ↦ decide ((v.toList.getD 0 z).val = i) with
        | none => rfl
        | some v =>
          have hv_mem := List.mem_of_find?_eq_some hf
          have hv_p : (v.toList.getD 0 z).val = i := by simpa using List.find?_some hf
          rcases (hrecv2_mem u v).mp hv_mem with ⟨newX', hlt', hdiv', rfl⟩
          simp only [wvec2_getD_0, encodeNatWord_val (hb_lt_w newX')] at hv_p
          have hEq : newX' = newX := Fin.ext (by
            rw [← Nat.div_add_mod' newX'.val b, hdiv', hv_p])
          subst hEq; exact False.elim (hlt hlt')
  have hr3_sp : r3.RespectsSpace (fun u ↦ (recv2 u).flatMap WVec.toList) 1 (6 * b) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by rw [length_flatMap_wvec]; have := hrecv2_len u; omega)
      (fun u ↦ by
        have h' := congrFun hr3_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        have := distArray_length_le hb (fun newX ↦ encodeNatWord w (lisRelabeledCol π d newX)) u
        omega)
  refine ⟨fun u ↦ ?_, ?_⟩
  · change (r1.seq 1 (r2.seq 1 r3)).run init (1 + (1 + 1)) u = _
    rw [MPCProtocol.run_seq, hr1_run, MPCProtocol.run_seq, hr2_run, hr3_run]
  · change (r1.seq 1 (r2.seq 1 r3)).RespectsSpace init (1 + (1 + 1)) (6 * b)
    refine MPCProtocol.respectsSpace_seq hr1_sp ?_; rw [hr1_run]
    refine MPCProtocol.respectsSpace_seq hr2_sp ?_; rw [hr2_run]
    exact hr3_sp

/-- Phase A of the LIS merge-tree step: sorts `lisLevelState π d` into level-`(d + 1)` order and
relabels every sub-permutation column pointer into `lisRelabeledState π d`. -/
def lisTreeRelabelProto (n b w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  let z := encodeNatWord w 0
  let rSort := colSortRounds cs.length + 4
  let q0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let vs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    ((vs.zipIdx).map fun p ↦
      let origPos := p.1.toList.getD 0 z
      let blk := (p.1.toList.getD 1 z).val
      let matCol := p.1.toList.getD 2 z
      let oldX := u.val * b + p.2
      wvec5 (encodeNatWord w (blk / 2)) origPos (encodeNatWord w oldX)
        (encodeNatWord w (blk % 2)) matCol).flatMap WVec.toList
  let q1 := fwSortWVec 5 (2 * b) w (by decide) cs hcs1
  let q2 := route2bToBPartialProto 5 m b w (by decide)
  let q3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦ packPair w mem mem
  let q4 := (relabelScatterProto n m b w).withSaved 3
  let q5 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (newCols, saved5W) := unpackPair mem
    let vs := decodeStream 5 (by decide) (WVec.ofList? 5) saved5W
    ((vs.zip newCols).map fun p ↦
      wvec4 (p.1.toList.getD 0 z) (p.1.toList.getD 1 z) (p.1.toList.getD 3 z) p.2).flatMap
        WVec.toList
  q0.seq 1 (q1.seq rSort (q2.seq 2 (q3.seq 1 (q4.seq 5 q5))))

/-- Exact correctness and local space bound for `lisTreeRelabelProto`. -/
theorem lisTreeRelabel_correct_and_space {n b w : ℕ}
    (hb : 0 < b) (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (hn : n ≤ cs.prod * b) (h2 : 2 < 2 ^ w) (h2b_w : 2 * b < 2 ^ w)
    (hn_w : n + 1 < 2 ^ w) (hS_w : lisTreeRelabelSpace b < 2 ^ w)
    (π : Equiv.Perm (Fin n)) (d : ℕ) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let init : Fin cs.prod → List (Fin (2 ^ w)) := fun u ↦
      (distArray b (lisLevelState π d w) u).flatMap WVec.toList
    let Q := lisTreeRelabelProto n b w cs hcs1
    let R := lisTreeRelabelRounds cs.length
    let S := lisTreeRelabelSpace b
    (∀ u : Fin cs.prod, Q.run init R u =
      (distArray b (lisRelabeledState π d w) u).flatMap WVec.toList) ∧
    Q.RespectsSpace init R S := by
  intro hcs1 init Q R S
  let m := cs.prod
  let z := encodeNatWord w 0
  let rSort := colSortRounds cs.length + 4
  have h1 : 1 < 2 ^ w := by omega
  have h2b_pos : 0 < 2 * b := by omega
  have h2b_even : 2 ∣ 2 * b := ⟨b, rfl⟩
  let unsorted5 : Fin n → WVec w 5 := fun oldX ↦
    let orig := lisLevelPos π d oldX
    let blk := (π orig).val / 2 ^ d
    wvec5 (encodeNatWord w (blk / 2)) (encodeNatWord w orig.val) (encodeNatWord w oldX.val)
      (encodeNatWord w (blk % 2))
      (encodeNatWord w (blockSubPermCol (lisLevelPart π d) (lisLevelBlockMat π d) oldX))
  let sorted5 : Fin n → WVec w 5 := fun newX ↦
    wvec5 (encodeNatWord w ((π (lisLevelPos π (d + 1) newX)).val / 2 ^ (d + 1)))
      (encodeNatWord w (lisLevelPos π (d + 1) newX).val)
      (encodeNatWord w (lisStepPerm π d newX).val)
      (encodeNatWord w (((π (lisLevelPos π (d + 1) newX)).val / 2 ^ d) % 2))
      (encodeNatWord w (blockSubPermCol (lisLevelPart π d) (lisLevelBlockMat π d)
        (lisStepPerm π d newX)))
  have hunsort_eq_sort : ∀ newX : Fin n, unsorted5 (lisStepPerm π d newX) = sorted5 newX :=
    fun newX ↦ by
      dsimp only [unsorted5, sorted5]
      rw [lisLevelPos_stepPerm, Nat.div_div_eq_div_mul, ← pow_succ]
  have hblk_lt_w : ∀ r : Fin n, ∀ k : ℕ, (π r).val / 2 ^ k < 2 ^ w := fun r k ↦
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans (π r).isLt (by omega))
  have hperm5 : ((List.finRange m).flatMap (distArray b unsorted5)).Perm
      (List.ofFn sorted5) := by
    rw [distArray_flatMap_eq hb hn, List.ofFn_eq_map, List.ofFn_eq_map]
    have h1' : (List.finRange n).map sorted5 =
        ((List.finRange n).map (lisStepPerm π d)).map unsorted5 := by
      rw [List.map_map]; exact List.map_congr_left fun newX _ ↦ (hunsort_eq_sort newX).symm
    rw [h1']
    have hperm_idx : (List.finRange n).Perm ((List.finRange n).map (lisStepPerm π d)) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_finRange n)
        ((List.nodup_finRange n).map (lisStepPerm π d).injective)).mpr fun x ↦ ?_
      simp only [List.mem_finRange, List.mem_map, true_iff, true_and]
      exact ⟨(lisStepPerm π d).symm x, Equiv.apply_symm_apply ..⟩
    exact hperm_idx.map unsorted5
  have hpw5 : (List.ofFn sorted5).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b' ha hb' hab
    simp only [List.length_ofFn] at ha hb'
    simp only [List.getElem_ofFn, WVec.le_iff]
    left
    rw [WVec.lt_iff]
    let x₁ : Fin n := ⟨a, ha⟩
    let x₂ : Fin n := ⟨b', hb'⟩
    have hkey := lisLevelPos_strictMono_key π (d + 1) (show x₁ < x₂ from hab)
    dsimp only [sorted5]
    rw [wvec5_toList, wvec5_toList]
    rcases hkey with hlt | ⟨heq, hpos⟩
    · exact List.Lex.rel (by
        change (encodeNatWord w _).val < (encodeNatWord w _).val
        rw [encodeNatWord_val (hblk_lt_w _ _), encodeNatWord_val (hblk_lt_w _ _)]
        exact hlt)
    · rw [heq]
      refine List.Lex.cons (List.Lex.rel ?_)
      change (encodeNatWord w _).val < (encodeNatWord w _).val
      rw [encodeNatWord_val (lt_trans (lisLevelPos π (d + 1) x₁).isLt (by omega)),
        encodeNatWord_val (lt_trans (lisLevelPos π (d + 1) x₂).isLt (by omega))]
      exact hpos
  let q0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let vs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    ((vs.zipIdx).map fun p ↦
      let origPos := p.1.toList.getD 0 z
      let blk := (p.1.toList.getD 1 z).val
      let matCol := p.1.toList.getD 2 z
      let oldX := u.val * b + p.2
      wvec5 (encodeNatWord w (blk / 2)) origPos (encodeNatWord w oldX)
        (encodeNatWord w (blk % 2)) matCol).flatMap WVec.toList
  let q1 := fwSortWVec 5 (2 * b) w (by decide) cs hcs1
  let q2 := route2bToBPartialProto 5 m b w (by decide)
  let q3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦ packPair w mem mem
  let q4 := (relabelScatterProto n m b w).withSaved 3
  let q5 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (newCols, saved5W) := unpackPair mem
    let vs := decodeStream 5 (by decide) (WVec.ofList? 5) saved5W
    ((vs.zip newCols).map fun p ↦
      wvec4 (p.1.toList.getD 0 z) (p.1.toList.getD 1 z) (p.1.toList.getD 3 z) p.2).flatMap
        WVec.toList
  let st0 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b unsorted5 u).flatMap WVec.toList
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray (2 * b) sorted5 u).flatMap WVec.toList
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b sorted5 u).flatMap WVec.toList
  let st3 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (st2 u) (st2 u)
  let newColsW : Fin m → List (Fin (2 ^ w)) := fun u ↦
    distArray b (fun newX ↦ encodeNatWord w (lisRelabeledCol π d newX)) u
  let st4 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (newColsW u) (st2 u)
  have hq0_run : q0.run init 1 = st0 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [init, st0]
    rw [decodeStream_wvec (by decide), distArray_zipIdx hb, distArray_eq_filterMap,
      List.map_filterMap]
    congr 1
    refine List.filterMap_congr fun oldX _ ↦ ?_
    by_cases hdiv : oldX.val / b = u.val
    · have hidx : u.val * b + oldX.val % b = oldX.val := by
        rw [← hdiv]; exact Nat.div_add_mod' oldX.val b
      simp only [hdiv, ↓reduceIte, Option.map_some, hidx, lisLevelState_eq, unsorted5,
        wvec3_getD_0, wvec3_getD_1, wvec3_getD_2, encodeNatWord_val (hblk_lt_w _ _)]
    · simp [hdiv]
  have hq0_sp : q0.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init, S, lisTreeRelabelSpace]; rw [length_flatMap_wvec]
        have := distArray_length_le hb (lisLevelState π d w) u; omega)
      (fun u ↦ by
        have h' := congrFun hq0_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st0, S, lisTreeRelabelSpace]; rw [length_flatMap_wvec]
        have := distArray_length_le hb unsorted5 u; omega)
  have hsort := fwSortWVec_correct_and_space (k := 5) (b_sort := 2 * b) (w := w) (by decide)
    h2b_pos h2b_even h1 h2b_w cs hcs (distArray b unsorted5)
    (fun u ↦ le_trans (distArray_length_le hb unsorted5 u) (by omega))
  have hq1_run : q1.run st0 rSort = st1 := funext fun u ↦ by
    rw [hsort.1 u]; dsimp only [st1]; congr 1
    have hms := mergeSort_perm_eq_of_pairwise_le hperm5 hpw5
    have hlen_eq : (((List.finRange m).flatMap (distArray b unsorted5)).mergeSort
        (fun x y ↦ decide (x ≤ y))).length = n := by rw [hms, List.length_ofFn]
    rw [distArray_eq_drop_take h2b_pos, distArray_eq_drop_take h2b_pos]
    congr 2
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn]; exact hlen_eq)
      fun i h1' h2' ↦ ?_
    simp only [List.getElem_ofFn]
    have hget : (((List.finRange m).flatMap (distArray b unsorted5)).mergeSort
        (fun x y ↦ decide (x ≤ y)))[i]'(by simpa using h1') =
        (List.ofFn sorted5)[i]'(by simpa using h2') := by congr 1
    rw [hget, List.getElem_ofFn]
  have hq1_sp : q1.RespectsSpace st0 rSort S :=
    MPCProtocol.respectsSpace_mono hsort.2 (by dsimp only [S, lisTreeRelabelSpace]; omega)
  have hroute := route2bToBPartial_correct_and_space (k := 5) (m := m) (b := b) (w := w)
    (by decide) hb (by omega) hn sorted5
  have hq2_run : q2.run st1 2 = st2 := funext hroute.1
  have hq2_sp : q2.RespectsSpace st1 2 S :=
    MPCProtocol.respectsSpace_mono hroute.2 (by dsimp only [S, lisTreeRelabelSpace]; omega)
  have hst2_len : ∀ u, (st2 u).length ≤ 5 * b := fun u ↦ by
    dsimp only [st2]; rw [length_flatMap_wvec]; have := distArray_length_le hb sorted5 u; omega
  have hq3_run : q3.run st2 1 = st3 := funext fun u ↦ by rw [MPCProtocol.run_localStep]
  have hq3_sp : q3.RespectsSpace st2 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by have := hst2_len u; dsimp only [S, lisTreeRelabelSpace]; omega)
      (fun u ↦ by
        dsimp only [S, lisTreeRelabelSpace]
        rw [packPair_length]; have := hst2_len u; omega)
  have hscat := relabelScatter_correct_and_space hb hn h2 hn_w π d
  have hq4_res := MPCProtocol.withSaved_run_and_space h1
    (by dsimp only [S, lisTreeRelabelSpace] at hS_w; omega) hscat.2 hst2_len
  have hq4_run : q4.run st3 5 = st4 := funext fun u ↦ by
    have h := hq4_res.1 u; rw [hscat.1 u] at h; exact h
  have hq4_sp : q4.RespectsSpace st3 5 S :=
    MPCProtocol.respectsSpace_mono hq4_res.2 (by dsimp only [S, lisTreeRelabelSpace]; omega)
  have hq5_run : q5.run st4 1 = fun u ↦
      (distArray b (lisRelabeledState π d w) u).flatMap WVec.toList := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st4, newColsW, st2]
    have hlt : (distArray b (fun newX ↦ encodeNatWord w (lisRelabeledCol π d newX)) u).length <
        2 ^ w := by
      have := distArray_length_le hb (fun newX ↦ encodeNatWord w (lisRelabeledCol π d newX)) u
      dsimp only [S, lisTreeRelabelSpace] at hS_w; omega
    rw [unpackPair_packPair hlt, decodeStream_wvec (by decide)]
    congr 1
    refine List.ext_getElem (by
        rw [List.length_map, List.length_zip, distArray_length_min hb, distArray_length_min hb,
          distArray_length_min hb, min_self]) fun i h1' h2' ↦ ?_
    simp only [List.getElem_map, List.getElem_zip, distArray_eq_drop_take hb, List.getElem_take,
      List.getElem_drop, List.getElem_ofFn, sorted5, lisRelabeledState_eq,
      wvec5_getD_0, wvec5_getD_1, wvec5_getD_3]
  have hq5_sp : q5.RespectsSpace st4 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st4, S, lisTreeRelabelSpace]; rw [packPair_length]
        have := distArray_length_le hb (fun newX ↦ encodeNatWord w (lisRelabeledCol π d newX)) u
        have := hst2_len u; dsimp only [newColsW]; omega)
      (fun u ↦ by
        have h' := congrFun hq5_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        rw [length_flatMap_wvec]; have := distArray_length_le hb (lisRelabeledState π d w) u
        dsimp only [S, lisTreeRelabelSpace]; omega)
  have hR_eq : R = 1 + (rSort + (2 + (1 + (5 + 1)))) := by
    dsimp only [R, lisTreeRelabelRounds, rSort]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR_eq]; dsimp only [Q]; unfold lisTreeRelabelProto
    change (q0.seq 1 (q1.seq rSort (q2.seq 2 (q3.seq 1 (q4.seq 5 q5))))).run init _ u = _
    rw [MPCProtocol.run_seq, hq0_run, MPCProtocol.run_seq, hq1_run, MPCProtocol.run_seq, hq2_run,
      MPCProtocol.run_seq, hq3_run, MPCProtocol.run_seq, hq4_run, hq5_run]
  · rw [hR_eq]; dsimp only [Q]; unfold lisTreeRelabelProto
    change (q0.seq 1 (q1.seq rSort (q2.seq 2 (q3.seq 1 (q4.seq 5 q5))))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hq0_sp ?_; rw [hq0_run]
    refine MPCProtocol.respectsSpace_seq hq1_sp ?_; rw [hq1_run]
    refine MPCProtocol.respectsSpace_seq hq2_sp ?_; rw [hq2_run]
    refine MPCProtocol.respectsSpace_seq hq3_sp ?_; rw [hq3_run]
    refine MPCProtocol.respectsSpace_seq hq4_sp ?_; rw [hq4_run]
    exact hq5_sp

end LISTreeRelabelProtocol

end Papers.arxiv_2404_13486
