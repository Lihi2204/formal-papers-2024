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

public import Papers.arxiv_2404_13486.MPCColumnSort

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel Replication and Modular Scan Helpers in Deterministic MPC

This module provides global prefix-scan flattening lemmas, `distArray` index-recovery lemmas,
bounded modular addition `addMod` on `Fin M`, and the uniform `(4 * L + 8)`-round deterministic
parallel replication protocol `mpcReplicateProto` (used in our Case-1 repair of subgrid point
population and downstream MPC constructions).

## Main definitions

- `addMod`: associative modular addition on `Fin M` (`0 < M`).
- `RepMsg`, `RepMsgGood`, `mpcReplicateProto`: uniform `(4 * L + 8)`-round parallel replication.

## Main results

- `flatMap_scanListExcl`, `flatMap_scanListIncl`: global flattening identities for distributed
  prefix scans.
- `distArray_zipIdx`, `distArray_eq_finRange_b`: exact global index recovery on `distArray`.
- `mpcReplicateProto_correct_and_space`: exactness, `(L + 1) * B + 2 * b + 2` space bound, and
  `PreservesGood` bounded-word invariant for parallel replication.
-/

public section

namespace Papers.arxiv_2404_13486

section ScanAndLayoutHelpers

/-- Monotonicity of `MPCProtocol.RespectsSpace` in the per-machine word cap `s`. -/
theorem MPCProtocol.respectsSpace_mono {m : ℕ} {W : Type*} {P : MPCProtocol m W}
    {init : Fin m → List W} {R s₁ s₂ : ℕ} (hP : P.RespectsSpace init R s₁) (hle : s₁ ≤ s₂) :
    P.RespectsSpace init R s₂ := by
  rw [respectsSpace_iff] at hP ⊢
  exact ⟨fun u ↦ le_trans (hP.1 u) hle, fun r hr u ↦ le_trans (hP.2.1 r hr u) hle,
    fun r hr u ↦ le_trans (hP.2.2 r hr u) hle⟩

/-- Modular addition on `Fin M` (`0 < M`), used inside prefix-sum channels to keep all internal
scan payloads strictly bounded below `M` by type. -/
def addMod (M : ℕ) (hM : 0 < M) (a b : Fin M) : Fin M :=
  ⟨(a.val + b.val) % M, Nat.mod_lt _ hM⟩

/-- Associativity of `addMod`. -/
theorem addMod_assoc (M : ℕ) (hM : 0 < M) (a b c : Fin M) :
    addMod M hM (addMod M hM a b) c = addMod M hM a (addMod M hM b c) := by
  apply Fin.ext; simp only [addMod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

/-- Left identity of `addMod`. -/
theorem addMod_zero_left (M : ℕ) (hM : 0 < M) (a : Fin M) :
    addMod M hM ⟨0, hM⟩ a = a := by
  apply Fin.ext; simp [addMod, Nat.mod_eq_of_lt a.isLt]

/-- Right identity of `addMod`. -/
theorem addMod_zero_right (M : ℕ) (hM : 0 < M) (a : Fin M) :
    addMod M hM a ⟨0, hM⟩ = a := by
  apply Fin.ext; simp [addMod, Nat.mod_eq_of_lt a.isLt]

/-- Appending two lists splits `scanListExcl` cleanly via `List.foldl`. -/
theorem scanListExcl_append {M : Type*} (op : M → M → M) (acc : M) (l₁ l₂ : List M) :
    scanListExcl op acc (l₁ ++ l₂) =
      scanListExcl op acc l₁ ++ scanListExcl op (l₁.foldl op acc) l₂ := by
  induction l₁ generalizing acc with
  | nil => simp
  | cons x t ih => simp only [List.cons_append, scanListExcl_cons, List.foldl_cons, ih]

/-- Appending two lists splits `scanListIncl` cleanly via `List.foldl`. -/
theorem scanListIncl_append {M : Type*} (op : M → M → M) (acc : M) (l₁ l₂ : List M) :
    scanListIncl op acc (l₁ ++ l₂) =
      scanListIncl op acc l₁ ++ scanListIncl op (l₁.foldl op acc) l₂ := by
  induction l₁ generalizing acc with
  | nil => simp
  | cons x t ih => simp only [List.cons_append, scanListIncl_cons, List.foldl_cons, ih]

/-- Folding addition from `acc` shifts `List.sum` by `acc`. -/
theorem foldl_add_eq_add_sum (acc : ℕ) (l : List ℕ) : l.foldl (· + ·) acc = acc + l.sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x t ih => simp only [List.foldl_cons, List.sum_cons, ih]; omega

/-- Folding `addMod M` agrees with exact `ℕ` addition modulo `M`. -/
theorem foldl_addMod_val (M : ℕ) (hM : 0 < M) (acc : ℕ) (l : List ℕ) (hacc : acc < M) :
    ((l.map fun x ↦ (⟨x % M, Nat.mod_lt _ hM⟩ : Fin M)).foldl (addMod M hM) ⟨acc, hacc⟩).val =
      (acc + l.sum) % M := by
  induction l generalizing acc with
  | nil => simp [Nat.mod_eq_of_lt hacc]
  | cons x t ih =>
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    have hstep := ih ((acc + x % M) % M) (Nat.mod_lt _ hM)
    have hEq : addMod M hM ⟨acc, hacc⟩ ⟨x % M, Nat.mod_lt _ hM⟩ =
        ⟨(acc + x % M) % M, Nat.mod_lt _ hM⟩ := rfl
    rw [hEq, hstep]
    simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

/-- Entry `i` of `scanListExcl (· + ·) acc l` is `(l[i], acc + (l.take i).sum)`. -/
theorem scanListExcl_add_getElem (acc : ℕ) (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    (scanListExcl (· + ·) acc l)[i]'(by rw [scanListExcl_length]; exact hi) =
      (l[i], acc + (l.take i).sum) := by
  induction l generalizing acc i with
  | nil => simp at hi
  | cons x t ih =>
    cases i with
    | zero => simp [scanListExcl_cons]
    | succ k =>
      simp only [scanListExcl_cons, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [ih (acc + x) k (by simpa using hi)]
      exact Prod.ext rfl (by omega)

/-- When `acc + l.sum < M`, `scanListExcl (addMod M)` produces the exact `ℕ` exclusive prefix
sums. -/
theorem scanListExcl_addMod_map_snd (M : ℕ) (hM : 0 < M) (acc : ℕ) (l : List ℕ)
    (hlt : acc + l.sum < M) :
    ((scanListExcl (addMod M hM) ⟨acc, by omega⟩
        (l.map fun x ↦ (⟨x % M, Nat.mod_lt _ hM⟩ : Fin M))).map fun p ↦ p.2.val) =
      (scanListExcl (· + ·) acc l).map Prod.snd := by
  induction l generalizing acc with
  | nil => simp
  | cons x t ih =>
    simp only [List.sum_cons] at hlt
    simp only [List.map_cons, scanListExcl_cons]
    congr 1
    have hnext : addMod M hM ⟨acc, by omega⟩ ⟨x % M, Nat.mod_lt _ hM⟩ =
        ⟨acc + x, by omega⟩ := by
      apply Fin.ext; simp only [addMod, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega : acc + x < M)]
    rw [hnext]
    exact ih (acc + x) (by omega)

private lemma foldl_op_shift' {M : Type*} (op : M → M → M) (e : M)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a) (a : M) (l : List M) :
    l.foldl op a = op a (l.foldl op e) := by
  induction l generalizing a with
  | nil => simp [hright]
  | cons x t ih => simp only [List.foldl_cons, hleft]; rw [ih (op a x), ih x, hassoc]

/-- Prefix product `rangeProd 0 k` equals folding the first `k` machine lists. -/
theorem rangeProd_eq_foldl_take {M : Type*} (op : M → M → M) (e : M)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a)
    {m : ℕ} (ys : Fin m → List M) (k : ℕ) (hk : k ≤ m) :
    rangeProd op e (fun w ↦ (ys w).foldl op e) 0 k =
      (((List.finRange m).take k).flatMap ys).foldl op e := by
  induction k with
  | zero => simp [rangeProd_empty]
  | succ k ih =>
    have hsplit := rangeProd_append op e hassoc hleft hright (fun w ↦ (ys w).foldl op e)
      (Nat.zero_le k) (Nat.le_add_right k 1)
    have hsingle := rangeProd_single op e hleft (fun w ↦ (ys w).foldl op e) ⟨k, hk⟩
    have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; simp
    rw [hsplit, hsingle, ih (by omega), htake, List.flatMap_append, List.flatMap_singleton,
      List.foldl_append]
    exact (foldl_op_shift' op e hassoc hleft hright _ _).symm

/-- Flattening per-machine exclusive prefix scans recovers the global `scanListExcl`. -/
theorem flatMap_scanListExcl {M : Type*} (op : M → M → M) (e : M)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a)
    {m : ℕ} (ys : Fin m → List M) :
    (List.finRange m).flatMap (fun u ↦
      scanListExcl op (rangeProd op e (fun w ↦ (ys w).foldl op e) 0 u.val) (ys u)) =
      scanListExcl op e ((List.finRange m).flatMap ys) := by
  have haux : ∀ k ≤ m,
      ((List.finRange m).take k).flatMap (fun u ↦
        scanListExcl op (rangeProd op e (fun w ↦ (ys w).foldl op e) 0 u.val) (ys u)) =
      scanListExcl op e (((List.finRange m).take k).flatMap ys) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; simp
      rw [htake, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
        List.flatMap_singleton, ih (by omega), scanListExcl_append,
        rangeProd_eq_foldl_take op e hassoc hleft hright ys k (by omega)]
  have htake_all : (List.finRange m).take m = List.finRange m := List.take_of_length_le (by simp)
  simpa only [htake_all] using haux m le_rfl

/-- Flattening per-machine inclusive prefix scans recovers the global `scanListIncl`. -/
theorem flatMap_scanListIncl {M : Type*} (op : M → M → M) (e : M)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a)
    {m : ℕ} (ys : Fin m → List M) :
    (List.finRange m).flatMap (fun u ↦
      scanListIncl op (rangeProd op e (fun w ↦ (ys w).foldl op e) 0 u.val) (ys u)) =
      scanListIncl op e ((List.finRange m).flatMap ys) := by
  have haux : ∀ k ≤ m,
      ((List.finRange m).take k).flatMap (fun u ↦
        scanListIncl op (rangeProd op e (fun w ↦ (ys w).foldl op e) 0 u.val) (ys u)) =
      scanListIncl op e (((List.finRange m).take k).flatMap ys) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; simp
      rw [htake, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
        List.flatMap_singleton, ih (by omega), scanListIncl_append,
        rangeProd_eq_foldl_take op e hassoc hleft hright ys k (by omega)]
  have htake_all : (List.finRange m).take m = List.finRange m := List.take_of_length_le (by simp)
  simpa only [htake_all] using haux m le_rfl

/-- Standard grid-offset bound `v * b + j < m * b` for `v : Fin m` and `j < b`. -/
theorem mul_add_lt_mul_of_fin {m b : ℕ} (v : Fin m) {j : ℕ} (hj : j < b) :
    v.val * b + j < m * b := by
  have h1 : v.val * b ≤ (m - 1) * b := Nat.mul_le_mul_right b (Nat.le_sub_one_of_lt v.isLt)
  have h2 : (m - 1) * b + b = m * b := by
    cases m with | zero => exact Fin.elim0 v | succ m' => simp [Nat.succ_mul]
  omega

/-- Direct `Fin b`-indexed expression for `distArray b f u`. -/
theorem distArray_eq_finRange_b {m n b : ℕ} {X : Type*} (hb : 0 < b) (f : Fin n → X) (u : Fin m) :
    distArray b f u =
      (List.finRange b).filterMap fun off : Fin b ↦
        if hlt : u.val * b + off.val < n then some (f ⟨u.val * b + off.val, hlt⟩) else none := by
  rw [distArray_eq_filterMap]
  have hidx : ((List.finRange n).filterMap fun i : Fin n ↦
      if i.val / b = u.val then some i else none) =
      (List.finRange b).filterMap fun off : Fin b ↦
        if hlt : u.val * b + off.val < n then some ⟨u.val * b + off.val, hlt⟩ else none := by
    have hpw1 : ((List.finRange n).filterMap fun i : Fin n ↦
        if i.val / b = u.val then some i else none).Pairwise (· < ·) := by
      have haux : ∀ l : List (Fin n), l.Pairwise (· < ·) →
          (l.filterMap fun i : Fin n ↦
            if i.val / b = u.val then some i else none).Pairwise (· < ·) := fun l hp ↦ by
        induction l with
        | nil => simp
        | cons a t iht =>
          rw [List.pairwise_cons] at hp; simp only [List.filterMap_cons]
          by_cases h : a.val / b = u.val
          · simp only [h, ↓reduceIte, List.pairwise_cons]
            refine ⟨fun y hy ↦ ?_, iht hp.2⟩
            rcases List.mem_filterMap.mp hy with ⟨c, hc, hEq⟩
            split_ifs at hEq; simp only [Option.some.injEq] at hEq; subst hEq; exact hp.1 c hc
          · simp only [h, ↓reduceIte]; exact iht hp.2
      exact haux _ (List.pairwise_iff_getElem.mpr fun a c _ _ hac ↦ by
        simp only [List.getElem_finRange]; exact hac)
    have hpw2 : ((List.finRange b).filterMap fun off : Fin b ↦
        if hlt : u.val * b + off.val < n then
          some (⟨u.val * b + off.val, hlt⟩ : Fin n)
        else none).Pairwise (· < ·) := by
      have haux : ∀ l : List (Fin b), l.Pairwise (· < ·) →
          (l.filterMap fun off : Fin b ↦
            if hlt : u.val * b + off.val < n then
              some (⟨u.val * b + off.val, hlt⟩ : Fin n)
            else none).Pairwise (· < ·) := fun l hp ↦ by
        induction l with
        | nil => simp
        | cons a t iht =>
          rw [List.pairwise_cons] at hp; simp only [List.filterMap_cons]
          by_cases hlt : u.val * b + a.val < n
          · simp only [hlt, ↓reduceDIte, List.pairwise_cons]
            refine ⟨fun y hy ↦ ?_, iht hp.2⟩
            rcases List.mem_filterMap.mp hy with ⟨c, hc, hEq⟩
            split_ifs at hEq; simp only [Option.some.injEq] at hEq; subst hEq
            exact Fin.lt_def.mpr (by have := hp.1 c hc; dsimp only; omega)
          · simp only [hlt, ↓reduceDIte]; exact iht hp.2
      exact haux _ (List.pairwise_iff_getElem.mpr fun a c _ _ hac ↦ by
        simp only [List.getElem_finRange]; exact hac)
    have hperm : ((List.finRange n).filterMap fun i : Fin n ↦
        if i.val / b = u.val then some i else none).Perm
        ((List.finRange b).filterMap fun off : Fin b ↦
          if hlt : u.val * b + off.val < n then some ⟨u.val * b + off.val, hlt⟩ else none) := by
      rw [List.perm_ext_iff_of_nodup (List.Pairwise.imp ne_of_lt hpw1)
        (List.Pairwise.imp ne_of_lt hpw2)]
      intro i; simp only [List.mem_filterMap, List.mem_finRange, true_and]
      constructor
      · rintro ⟨j, hj⟩
        split_ifs at hj with hdiv; simp only [Option.some.injEq] at hj; subst hj
        refine ⟨⟨j.val % b, Nat.mod_lt _ hb⟩, ?_⟩
        have hEq : u.val * b + j.val % b = j.val := by rw [← hdiv]; exact Nat.div_add_mod' j.val b
        have hlt : u.val * b + j.val % b < n := by have := j.isLt; omega
        simp only [hlt, ↓reduceDIte, Option.some.injEq]; exact Fin.ext hEq
      · rintro ⟨off, hoff⟩
        split_ifs at hoff with hlt; simp only [Option.some.injEq] at hoff; subst hoff
        refine ⟨⟨u.val * b + off.val, hlt⟩, ?_⟩
        have hdiv : (u.val * b + off.val) / b = u.val := by
          rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt off.isLt, add_zero]
        simp [hdiv]
    exact eq_of_perm_pairwise_le hperm (List.Pairwise.imp le_of_lt hpw1)
      (List.Pairwise.imp le_of_lt hpw2)
  have hmap1 : ((List.finRange n).filterMap fun i : Fin n ↦
      if i.val / b = u.val then some (f i) else none) =
      ((List.finRange n).filterMap fun i : Fin n ↦
        if i.val / b = u.val then some i else none).map f := by
    generalize List.finRange n = L
    induction L with
    | nil => rfl
    | cons a t iht =>
      simp only [List.filterMap_cons]; by_cases h : a.val / b = u.val <;> simp [h, iht]
  rw [hmap1, hidx, List.map_filterMap]
  refine List.filterMap_congr fun off _ ↦ ?_
  by_cases hlt : u.val * b + off.val < n <;> simp [hlt]

/-- `zipIdx` on a `distArray b f u` slice pairs each `f i` (`i / b = u`) with its local offset
`i % b`, so `u * b + offset = i`. -/
theorem distArray_zipIdx {m n b : ℕ} {X : Type*} (hb : 0 < b) (f : Fin n → X) (u : Fin m) :
    (distArray b f u).zipIdx =
      (List.finRange n).filterMap fun i : Fin n ↦
        if i.val / b = u.val then some (f i, i.val % b) else none := by
  have h1 := distArray_eq_finRange_b (m := m) hb f u
  have h2 := distArray_eq_finRange_b (m := m) hb (fun i : Fin n ↦ (f i, i.val % b)) u
  rw [distArray_eq_filterMap] at h2
  rw [h1, h2]
  let k := min b (n - u.val * b)
  have hk_le : k ≤ b := Nat.min_le_left _ _
  have htake_eq : ∀ {Y : Type _} (g : Fin n → Y),
      ((List.finRange b).filterMap fun off : Fin b ↦
        if hlt : u.val * b + off.val < n then some (g ⟨u.val * b + off.val, hlt⟩) else none) =
      (List.finRange k).map fun t : Fin k ↦
        g ⟨u.val * b + t.val, by have := t.isLt; dsimp only [k] at this; omega⟩ := by
    intro Y g
    have hsplit : List.finRange b =
        (List.finRange b).take k ++ (List.finRange b).drop k := (List.take_append_drop k _).symm
    rw [hsplit, List.filterMap_append]
    have hdrop : ((List.finRange b).drop k).filterMap (fun off : Fin b ↦
        if hlt : u.val * b + off.val < n then some (g ⟨u.val * b + off.val, hlt⟩) else none) =
          [] := by
      rw [List.filterMap_eq_nil_iff]; intro off hoff
      rw [List.mem_iff_getElem] at hoff; rcases hoff with ⟨idx, _, hEq⟩
      simp only [List.getElem_drop, List.getElem_finRange] at hEq
      have hval := congrArg Fin.val hEq
      have hk_off : k ≤ off.val := by change k + idx = off.val at hval; omega
      have hnot : ¬ (u.val * b + off.val < n) := by
        have := off.isLt; dsimp only [k] at hk_off; omega
      simp [hnot]
    rw [hdrop, List.append_nil]
    have htk : (List.finRange b).take k =
        (List.finRange k).map fun t : Fin k ↦ (⟨t.val, lt_of_lt_of_le t.isLt hk_le⟩ : Fin b) := by
      apply List.ext_getElem <;> simp [hk_le]
    rw [htk, List.filterMap_map]
    have haux : ∀ l : List (Fin k),
        (l.filterMap fun t : Fin k ↦
          if hlt : u.val * b + t.val < n then some (g ⟨u.val * b + t.val, hlt⟩) else none) =
        l.map fun t : Fin k ↦
          g ⟨u.val * b + t.val, by have := t.isLt; omega⟩ := fun l ↦ by
      induction l with
      | nil => rfl
      | cons t rest ih =>
        have hlt : u.val * b + t.val < n := by have := t.isLt; omega
        simp [hlt, ih]
    simpa [Function.comp_def] using haux (List.finRange k)
  have h2eq : ((List.finRange b).filterMap fun off : Fin b ↦
      if hlt : u.val * b + off.val < n then
        some (f ⟨u.val * b + off.val, hlt⟩, (u.val * b + off.val) % b)
      else none) =
      (List.finRange k).map fun t : Fin k ↦
        (f ⟨u.val * b + t.val, by have := t.isLt; dsimp only [k] at this; omega⟩,
          (u.val * b + t.val) % b) := htake_eq (fun i : Fin n ↦ (f i, i.val % b))
  rw [htake_eq f, h2eq]
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp only [List.length_zipIdx, List.length_map, List.length_finRange] at hi1
    simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_finRange, zero_add]
    refine Prod.ext rfl ?_
    have hi_b : i < b := lt_of_lt_of_le hi1 hk_le
    have hmod : (u.val * b + i) % b = i := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_b]
    exact hmod.symm

end ScanAndLayoutHelpers

section ParallelReplicationProto

/-- Message type for `mpcReplicateProto` (uniform `(4 * L + 8)`-round parallel replication)
parametrized by modulus `M = m * b + 1` so all scan payloads are bounded by type. -/
inductive RepMsg (X : Type*) (M : ℕ) where
  /-- Prefix-sum scan channel message over `Fin M`. -/
  | scan (m : TreeMsg (Fin M) ⊕ Fin M × Fin M)
  /-- Original `(value, count)` input item retained during the offset scan. -/
  | item (x : X) (cnt : ℕ)
  /-- Routed segment-start marker `(localOffset, some x)` or EOF sentinel `(localOffset, none)`. -/
  | placed (off : ℕ) (val : Option X)
  /-- Segmented-fill scan channel message over `(Option (Option X), lastSomeOp, none)`. -/
  | fill (m : TreeMsg (Option (Option X)) ⊕ Option (Option X) × Option (Option X))
  /-- Final replicated output element. -/
  | out (x : X)

/-- Bounded-integer message predicate on `RepMsg X M`. -/
def RepMsgGood {X : Type*} (B L b N_bound : ℕ) {M : ℕ} : RepMsg X M → Prop
  | RepMsg.scan (Sum.inl t) => TreeMsgGood B L t
  | RepMsg.scan (Sum.inr _) => True
  | RepMsg.item _ cnt => cnt ≤ N_bound
  | RepMsg.placed off _ => off < b
  | RepMsg.fill (Sum.inl t) => TreeMsgGood B L t
  | RepMsg.fill (Sum.inr _) => True
  | RepMsg.out _ => True

/-- Characterization of `RepMsgGood` on `RepMsg.scan (Sum.inl t)`. -/
theorem repMsgGood_scan_inl {X : Type*} {B L b N_bound M : ℕ} (t : TreeMsg (Fin M)) :
    RepMsgGood (X := X) B L b N_bound (RepMsg.scan (Sum.inl t)) ↔ TreeMsgGood B L t := Iff.rfl

/-- Characterization of `RepMsgGood` on `RepMsg.item x cnt`. -/
theorem repMsgGood_item {X : Type*} {B L b N_bound M : ℕ} (x : X) (cnt : ℕ) :
    RepMsgGood B L b N_bound (RepMsg.item (M := M) x cnt) ↔ cnt ≤ N_bound := Iff.rfl

/-- Characterization of `RepMsgGood` on `RepMsg.placed off val`. -/
theorem repMsgGood_placed {X : Type*} {B L b N_bound M : ℕ} (off : ℕ) (val : Option X) :
    RepMsgGood B L b N_bound (RepMsg.placed (M := M) off val) ↔ off < b := Iff.rfl

/-- Characterization of `RepMsgGood` on `RepMsg.fill (Sum.inl t)`. -/
theorem repMsgGood_fill_inl {X : Type*} {B L b N_bound M : ℕ}
    (t : TreeMsg (Option (Option X))) :
    RepMsgGood B L b N_bound (RepMsg.fill (M := M) (Sum.inl t)) ↔ TreeMsgGood B L t := Iff.rfl

/-- `RepMsgGood` holds unconditionally on `RepMsg.out x`. -/
theorem repMsgGood_out {X : Type*} {B L b N_bound M : ℕ} (x : X) :
    RepMsgGood B L b N_bound (RepMsg.out (M := M) x) := trivial

private def repScanIota {X : Type*} {M : ℕ} :
    ((TreeMsg (Fin M) ⊕ Fin M × Fin M) ⊕ (X × ℕ)) → RepMsg X M
  | Sum.inl m => RepMsg.scan m
  | Sum.inr p => RepMsg.item p.1 p.2

private def repScanPi {X : Type*} {M : ℕ} :
    RepMsg X M → Option ((TreeMsg (Fin M) ⊕ Fin M × Fin M) ⊕ (X × ℕ))
  | RepMsg.scan m => some (Sum.inl m)
  | RepMsg.item x k => some (Sum.inr (x, k))
  | _ => none

private def repFillPi {X : Type*} {M : ℕ} :
    RepMsg X M → Option (TreeMsg (Option (Option X)) ⊕ Option (Option X) × Option (Option X))
  | RepMsg.fill m => some m
  | _ => none

private def clampMachine (m : ℕ) (hm : 0 < m) (idx : ℕ) : Fin m :=
  ⟨min idx (m - 1), by omega⟩

private def getRepItem {X : Type*} {M : ℕ} : RepMsg X M → Option (X × ℕ)
  | RepMsg.item x k => some (x, k)
  | _ => none

private def getRepOff {X : Type*} {M : ℕ} : RepMsg X M → Option ℕ
  | RepMsg.scan (Sum.inr (_, off)) => some off.val
  | _ => none

private def getRepPlaced {X : Type*} {M : ℕ} : RepMsg X M → Option (ℕ × Option X)
  | RepMsg.placed off val => some (off, val)
  | _ => none

private def repRouteFn {X : Type*} (m b : ℕ) (hm : 0 < m) (u : Fin m)
    (mem : List (RepMsg X (m * b + 1))) : List (Fin m × RepMsg X (m * b + 1)) :=
  let offs : List ℕ := mem.filterMap getRepOff
  let items : List (X × ℕ) := mem.filterMap getRepItem
  let realMsgs : List (Fin m × RepMsg X (m * b + 1)) :=
    (items.zip offs).filterMap fun q ↦
      if 0 < q.1.2 ∧ q.2 < m * b then
        some (clampMachine m hm (q.2 / b), RepMsg.placed (q.2 % b) (some q.1.1))
      else none
  let eofMsg : List (Fin m × RepMsg X (m * b + 1)) :=
    if u.val + 1 = m then
      let totalOff := offs.getLastD (m * b)
      if totalOff < m * b then
        [(clampMachine m hm (totalOff / b), RepMsg.placed (totalOff % b) none)]
      else []
    else []
  realMsgs ++ eofMsg

private def repStage1 (X : Type*) (m b : ℕ) : MPCProtocol m (RepMsg X (m * b + 1)) :=
  let M := m * b + 1
  let hM : 0 < M := Nat.succ_pos _
  let zeroM : Fin M := ⟨0, hM⟩
  MPCProtocol.localStep fun u mem ↦
    let items : List (X × ℕ) := mem.filterMap getRepItem
    let counts : List (Fin M) :=
      (items.map fun p ↦ ⟨p.2 % M, Nat.mod_lt _ hM⟩) ++ if u.val + 1 = m then [zeroM] else []
    (counts.map fun k ↦ RepMsg.scan (Sum.inr (k, zeroM))) ++
      (items.map fun p ↦ RepMsg.item p.1 p.2)

private def repStage4 (X : Type*) (m b : ℕ) : MPCProtocol m (RepMsg X (m * b + 1)) :=
  MPCProtocol.localStep fun _ mem ↦
    let ps : List (ℕ × Option X) := mem.filterMap getRepPlaced
    (List.range b).map fun j ↦ RepMsg.fill (Sum.inr (ps.lookup j, none))

private def getRepOut {X : Type*} {M : ℕ} : RepMsg X M → Option (RepMsg X M)
  | RepMsg.fill (Sum.inr (_, some (some x))) => some (RepMsg.out x)
  | _ => none

private lemma getRepOut_eq_some {X : Type*} {M : ℕ} {m x : RepMsg X M}
    (h : getRepOut m = some x) : ∃ v, x = RepMsg.out v := by
  cases m with
  | fill z =>
    cases z with
    | inl _ => simp [getRepOut] at h
    | inr p =>
      cases p with
      | mk _ b' =>
        cases b' with
        | none => simp [getRepOut] at h
        | some o =>
          cases o with
          | none => simp [getRepOut] at h
          | some v => simp [getRepOut] at h; exact ⟨v, h.symm⟩
  | _ => simp [getRepOut] at h

private def repStage6 (X : Type*) (m b : ℕ) : MPCProtocol m (RepMsg X (m * b + 1)) :=
  MPCProtocol.localStep fun _ mem ↦ mem.filterMap getRepOut

/-- Uniform `(4 * L + 8)`-round deterministic MPC protocol for parallel replication: given
`xs : Fin m → List (X × ℕ)` encoded as `RepMsg.item x k` with `∀ u, (xs u).length ≤ b` and total
replicated count `N ≤ m * b`, outputs `distArray b` of the replicated sequence (wrapped as
`RepMsg.out`) using `(L + 1) * B + 2 * b + 2` space per machine. -/
def mpcReplicateProto {X : Type*} (m B L b : ℕ) (hm : 0 < m) :
    MPCProtocol m (RepMsg X (m * b + 1)) :=
  (repStage1 X m b).seq 1 <|
  (((mpcPrefixScanExclProto m B L (addMod (m * b + 1) (Nat.succ_pos _))
      ⟨0, Nat.succ_pos _⟩).liftLeft (B := X × ℕ)).embed
    repScanIota repScanPi).seq (2 * L + 2) <|
  (MPCProtocol.route (repRouteFn m b hm)).seq 1 <|
  (repStage4 X m b).seq 1 <|
  ((mpcPrefixScanInclProto m B L (lastSomeOp (X := Option X)) none).embed
    RepMsg.fill repFillPi).seq (2 * L + 2) <|
  repStage6 X m b

private lemma getLastD_append_singleton {α : Type*} (l : List α) (a d : α) :
    (l ++ [a]).getLastD d = a := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y ys => simpa using ih

private lemma sum_flatMap_eq {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons x t ih => simp [ih]

private lemma filterMap_repScanIota_offs {X : Type*} {M : ℕ}
    (l : List ((TreeMsg (Fin M) ⊕ Fin M × Fin M) ⊕ (X × ℕ))) :
    ((l.map repScanIota).filterMap getRepOff) =
    (leftItems l).filterMap fun s ↦
      match s with | Sum.inr (_, off) => some off.val | Sum.inl _ => none := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases x with
    | inl a =>
      cases a with
      | inl _ =>
        simp only [List.map_cons, repScanIota, List.filterMap_cons, getRepOff, leftItems_cons_inl]
        exact ih
      | inr p =>
        simp only [List.map_cons, repScanIota, List.filterMap_cons, getRepOff, leftItems_cons_inl,
          ih]
    | inr p =>
      simp only [List.map_cons, repScanIota, List.filterMap_cons, getRepOff, leftItems_cons_inr]
      exact ih

private lemma filterMap_repScanIota_items {X : Type*} {M : ℕ}
    (l : List ((TreeMsg (Fin M) ⊕ Fin M × Fin M) ⊕ (X × ℕ))) :
    ((l.map repScanIota).filterMap getRepItem) = rightItems l := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases x with
    | inl a =>
      simp only [List.map_cons, repScanIota, List.filterMap_cons, getRepItem, rightItems_cons_inl]
      exact ih
    | inr p =>
      simp only [List.map_cons, repScanIota, List.filterMap_cons, getRepItem, rightItems_cons_inr,
        ih]

private lemma mem_le_list_sum {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · simp
    · have := ih ht; simp only [List.sum_cons]; omega

private lemma lookup_eq_some_of_mem_nodup {V : Type*} {l : List (ℕ × V)} {k : ℕ} {v : V}
    (hnd : (l.map Prod.fst).Nodup) (hmem : (k, v) ∈ l) : l.lookup k = some v := by
  induction l with
  | nil => simp at hmem
  | cons p t ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hmem with rfl | ht
    · simp [List.lookup]
    · have hne : (k == p.1) = false := by
        simp only [beq_eq_false_iff_ne]; intro hEq; exact hnd.1 ⟨(k, v), ht, hEq⟩
      simp only [List.lookup, hne]; exact ih hnd.2 ht

private lemma lookup_eq_none_of_not_mem {V : Type*} {l : List (ℕ × V)} {k : ℕ}
    (hnot : ∀ v, (k, v) ∉ l) : l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    have hne : (k == p.1) = false := by
      simp only [beq_eq_false_iff_ne]
      intro hEq; exact hnot p.2 (by rw [hEq]; exact List.mem_cons_self)
    simp only [List.lookup, hne]; exact ih fun v hv ↦ hnot v (List.mem_cons_of_mem p hv)

private lemma markers_length {X : Type*} (runs : List (Option X × ℕ)) :
    (runs.flatMap fun p ↦ if p.2 = 0 then [] else
      some p.1 :: List.replicate (p.2 - 1) none).length = (runs.map Prod.snd).sum := by
  induction runs with
  | nil => simp
  | cons p t ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    by_cases hp : p.2 = 0 <;> simp [hp, ih]; omega

private lemma markers_getElem_eq {X : Type*} (runs : List (Option X × ℕ)) (pos : ℕ)
    (hpos : pos < (runs.map Prod.snd).sum) (val : Option X) :
    ((runs.flatMap fun p ↦ if p.2 = 0 then [] else
        some p.1 :: List.replicate (p.2 - 1) none)[pos]'(by rw [markers_length]; exact hpos) =
      some val) ↔
      ∃ i : Fin runs.length, 0 < (runs[i.val]).2 ∧
        ((runs.take i.val).map Prod.snd).sum = pos ∧ (runs[i.val]).1 = val := by
  induction runs generalizing pos with
  | nil => simp at hpos
  | cons p t ih =>
    have hpos' : pos < p.2 + (t.map Prod.snd).sum := by simpa using hpos
    by_cases hp : p.2 = 0
    · simp only [List.flatMap_cons, hp, ↓reduceIte, List.nil_append]
      have hpos_t : pos < (t.map Prod.snd).sum := by omega
      rw [ih pos hpos_t]
      constructor
      · rintro ⟨⟨i, hi⟩, h1, h2, h3⟩
        exact ⟨⟨i + 1, by simp only [List.length_cons]; omega⟩, h1, by
          dsimp only; rw [List.take_succ_cons, List.map_cons, List.sum_cons, hp, zero_add]
          exact h2, h3⟩
      · rintro ⟨⟨i, hi⟩, h1, h2, h3⟩
        cases i with
        | zero => simp [hp] at h1
        | succ k =>
          refine ⟨⟨k, by simpa using hi⟩, h1, ?_, h3⟩
          dsimp only at h2
          rw [List.take_succ_cons, List.map_cons, List.sum_cons, hp, zero_add] at h2
          exact h2
    · have hp_pos : 0 < p.2 := Nat.pos_of_ne_zero hp
      simp only [List.flatMap_cons, hp, ↓reduceIte, List.cons_append]
      cases pos with
      | zero =>
        simp only [List.getElem_cons_zero, Option.some.injEq]
        constructor
        · intro hEq; exact ⟨⟨0, by simp⟩, hp_pos, by simp, hEq⟩
        · rintro ⟨⟨i, hi⟩, h1, h2, h3⟩
          cases i with
          | zero => exact h3
          | succ k => simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at h2; omega
      | succ pos' =>
        let tailM := t.flatMap fun q ↦
          if q.2 = 0 then [] else some q.1 :: List.replicate (q.2 - 1) none
        have htail_len : tailM.length = (t.map Prod.snd).sum := markers_length t
        have hfull_len : pos' +
          1 < (some p.1 :: (List.replicate (p.2 - 1) none ++ tailM)).length := by
          simp only [List.length_cons, List.length_append, List.length_replicate, htail_len]; omega
        by_cases hlt : pos' < p.2 - 1
        · have hget : (some p.1 :: (List.replicate (p.2 - 1) none ++ tailM))[pos' + 1]'hfull_len =
              none := by
            simp only [List.getElem_cons_succ]
            rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
          rw [hget]
          constructor
          · intro h; cases h
          · rintro ⟨⟨i, hi⟩, h1, h2, _⟩
            cases i with
            | zero => simp at h2
            | succ k => simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at h2; omega
        · have hge : p.2 - 1 ≤ pos' := le_of_not_gt hlt
          have hpos_t : pos' - (p.2 - 1) < (t.map Prod.snd).sum := by omega
          have hget : (some p.1 :: (List.replicate (p.2 - 1) none ++ tailM))[pos' + 1]'hfull_len =
              tailM[pos' - (p.2 - 1)]'(by rw [htail_len]; exact hpos_t) := by
            simp only [List.getElem_cons_succ]
            rw [List.getElem_append_right (by simp [hge])]; simp only [List.length_replicate]
          rw [hget, ih (pos' - (p.2 - 1)) hpos_t]
          constructor
          · rintro ⟨⟨i, hi⟩, h1, h2, h3⟩
            refine ⟨⟨i + 1, by simp only [List.length_cons]; omega⟩, h1, ?_, h3⟩
            dsimp only at h2 ⊢; rw [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
          · rintro ⟨⟨i, hi⟩, h1, h2, h3⟩
            cases i with
            | zero => simp at h2
            | succ k =>
              dsimp only at h2
              rw [List.take_succ_cons, List.map_cons, List.sum_cons] at h2
              exact ⟨⟨k, by simpa using hi⟩, h1, by dsimp only; omega, h3⟩

private lemma take_sum_strictMono_of_pos {X : Type*} {l : List (X × ℕ)} {i j : ℕ}
    (hij : i < j) (hj : j < l.length) (hpos : 0 < (l[i]'(lt_trans hij hj)).2) :
    ((l.take i).map Prod.snd).sum < ((l.take j).map Prod.snd).sum := by
  have h1 : l.take j = l.take i ++ (l.drop i).take (j - i) := by
    have h := (List.take_append_drop i (l.take j)).symm
    rw [List.take_take, min_eq_left (le_of_lt hij), List.drop_take] at h; exact h
  have hhd : (l.drop i).take (j - i) = l[i] :: (l.drop (i + 1)).take (j - i - 1) := by
    conv_lhs => rw [show j - i = (j - i - 1) + 1 by omega]
    rw [List.drop_eq_getElem_cons (lt_trans hij hj), List.take_succ_cons]
  rw [h1, List.map_append, List.sum_append, hhd, List.map_cons, List.sum_cons]; omega

/-- Modular Stage 3 characterization: proves that routing run-start markers and the EOF sentinel
delivers pairwise-distinct local offsets matching `markers` with load `≤ b` per machine. -/
private lemma rep_stage3_char {X : Type*} {m b : ℕ} (hm : 0 < m) (hb : 0 < b)
    (xs : Fin m → List (X × ℕ))
    (hTot : (((List.finRange m).flatMap xs).map Prod.snd).sum ≤ m * b)
    (st2 : Fin m → List (RepMsg X (m * b + 1)))
    (hitems : ∀ u, (st2 u).filterMap getRepItem = xs u)
    (hoffs : ∀ u, (st2 u).filterMap getRepOff =
      (scanListExcl (· + ·) ((((List.finRange m).take u.val).flatMap xs).map Prod.snd).sum
        ((xs u).map Prod.snd ++ if u.val + 1 = m then [0] else [])).map Prod.snd) :
    let flat := (List.finRange m).flatMap xs
    let N := (flat.map Prod.snd).sum
    let runsExt : List (Option X × ℕ) := (flat.map fun p ↦ (some p.1, p.2)) ++ [(none, m * b - N)]
    let markers : List (Option (Option X)) :=
      runsExt.flatMap fun p ↦ if p.2 = 0 then [] else some p.1 :: List.replicate (p.2 - 1) none
    have hmlen : markers.length = m * b := by
      have hN_le : N ≤ m * b := hTot
      dsimp only [markers, runsExt, N]
      rw [markers_length, List.map_append, List.sum_append, List.map_map]
      simp only [Function.comp_def, List.map_singleton, List.sum_singleton]
      change (flat.map Prod.snd).sum + (m * b - (flat.map Prod.snd).sum) = m * b
      dsimp only [N] at hN_le; omega
    ∀ v : Fin m,
      let st3v := (MPCProtocol.route (repRouteFn m b hm)).run st2 1 v
      let ps : List (ℕ × Option X) := st3v.filterMap getRepPlaced
      (ps.map Prod.fst).Nodup ∧
      (∀ j (hj : j < b) (val : Option X),
        (j, val) ∈ ps ↔ markers[v.val * b + j]'(hmlen.symm ▸ mul_add_lt_mul_of_fin v hj) =
          some val) ∧
      st3v.length ≤ b := by
  intro flat N runsExt markers hmlen v st3v ps
  let prevU : Fin m → ℕ := fun u ↦ ((((List.finRange m).take u.val).flatMap xs).map Prod.snd).sum
  let countsNat : Fin m → List ℕ := fun u ↦ (xs u).map Prod.snd ++ if u.val + 1 = m then [0] else []
  have hrunsExt_sum : (runsExt.map Prod.snd).sum = m * b := by
    rw [← markers_length]; exact hmlen
  have hzip_u : ∀ u : Fin m,
      (xs u).zip ((scanListExcl (· + ·) (prevU u) (countsNat u)).map Prod.snd) =
        (xs u).zip ((scanListExcl (· + ·) (prevU u) ((xs u).map Prod.snd)).map Prod.snd) := by
    intro u; dsimp only [countsNat]; rw [scanListExcl_append, List.map_append]
    apply List.ext_getElem
    · simp only [List.length_zip, List.length_append, List.length_map, scanListExcl_length]; omega
    · intro i _ hi2
      simp only [List.length_zip, List.length_map, scanListExcl_length] at hi2
      simp only [List.getElem_zip]
      rw [List.getElem_append_left (by simp only [List.length_map, scanListExcl_length]; omega)]
  have hlast_m : ∀ u : Fin m, u.val + 1 = m →
      ((scanListExcl (· + ·) (prevU u) (countsNat u)).map Prod.snd).getLastD (m * b) = N := by
    intro u hu; dsimp only [countsNat]; simp only [hu, ↓reduceIte]
    rw [scanListExcl_append, scanListExcl_cons, scanListExcl_nil, List.map_append,
      List.map_singleton, getLastD_append_singleton, foldl_add_eq_add_sum]
    have htake : (List.finRange m).take u.val ++ [u] = List.finRange m := by
      have h1 : (List.finRange m).take (u.val + 1) = (List.finRange m).take u.val ++ [u] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp)]; simp
      rw [← h1, hu]; exact List.take_of_length_le (by simp)
    dsimp only [prevU, N, flat]
    conv_rhs => rw [← htake]
    rw [List.flatMap_append, List.flatMap_singleton, List.map_append, List.sum_append]
  have hreal_flat :
      (List.finRange m).flatMap (fun u ↦
        (xs u).zip ((scanListExcl (· + ·) (prevU u) ((xs u).map Prod.snd)).map Prod.snd)) =
      flat.zip ((scanListExcl (· + ·) 0 (flat.map Prod.snd)).map Prod.snd) := by
    have haux : ∀ k ≤ m,
        ((List.finRange m).take k).flatMap (fun u ↦
          (xs u).zip ((scanListExcl (· + ·) (prevU u) ((xs u).map Prod.snd)).map Prod.snd)) =
        (((List.finRange m).take k).flatMap xs).zip
          ((scanListExcl (· + ·) 0 ((((List.finRange m).take k).flatMap xs).map Prod.snd)).map
            Prod.snd) := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; simp
        rw [htake, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
          List.flatMap_singleton, List.map_append, scanListExcl_append, List.map_append,
          List.zip_append (by simp [scanListExcl_length]), ih (by omega),
          foldl_add_eq_add_sum, zero_add]
    have htk : (List.finRange m).take m = List.finRange m := List.take_of_length_le (by simp)
    simpa only [htk, flat] using haux m le_rfl
  let allSent : List (Fin m × RepMsg X (m * b + 1)) :=
    (List.finRange m).flatMap fun u ↦ repRouteFn m b hm u (st2 u)
  have hps_eq : ps = allSent.filterMap fun p ↦
      if p.1 = v then getRepPlaced p.2 else none := by
    dsimp only [ps, st3v, allSent]
    rw [MPCProtocol.run_route, deliver_eq_flatMap, List.filterMap_flatMap, List.filterMap_flatMap]
    refine List.flatMap_congr fun u _ ↦ ?_
    generalize repRouteFn m b hm u (st2 u) = L
    induction L with
    | nil => rfl
    | cons p t ih =>
      simp only [List.filterMap_cons]
      by_cases h1 : p.1 = v
      · simp only [h1, ↓reduceIte, List.filterMap_cons]
        cases h2 : getRepPlaced p.2 <;> simp [ih]
      · simp [h1, ih]
  have hallSent_eq : allSent =
      (flat.zip ((scanListExcl (· + ·) 0 (flat.map Prod.snd)).map Prod.snd)).filterMap (fun q ↦
        if 0 < q.1.2 ∧ q.2 < m * b then
          some (clampMachine m hm (q.2 / b), RepMsg.placed (q.2 % b) (some q.1.1))
        else none) ++
      (if N < m * b then
        [(clampMachine m hm (N / b), RepMsg.placed (N % b) none)]
      else []) := by
    have htake_last : List.finRange m =
        (List.finRange m).take (m - 1) ++ [⟨m - 1, by omega⟩] := by
      have h1 : (List.finRange m).take ((m - 1) + 1) =
          (List.finRange m).take (m - 1) ++ [⟨m - 1, by omega⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; simp
      rw [show (m - 1) + 1 = m by omega, List.take_of_length_le (by simp)] at h1; exact h1
    let f₁ : Fin m → List (Fin m × RepMsg X (m * b + 1)) := fun u ↦
      ((xs u).zip ((scanListExcl (· + ·) (prevU u) ((xs u).map Prod.snd)).map Prod.snd)).filterMap
        fun q ↦
          if 0 < q.1.2 ∧ q.2 < m * b then
            some (clampMachine m hm (q.2 / b), RepMsg.placed (q.2 % b) (some q.1.1))
          else none
    let eof : List (Fin m × RepMsg X (m * b + 1)) :=
      if N < m * b then [(clampMachine m hm (N / b), RepMsg.placed (N % b) none)] else []
    have hfn_eq : ∀ u : Fin m,
        repRouteFn m b hm u (st2 u) = f₁ u ++ if u.val + 1 = m then eof else [] := by
      intro u; dsimp only [repRouteFn, f₁, eof]; rw [hitems u, hoffs u, hzip_u u]
      by_cases hu : u.val + 1 = m
      · have hlm := hlast_m u hu
        dsimp only [countsNat] at hlm
        simp only [hu, ↓reduceIte] at hlm ⊢
        rw [hlm]
      · simp only [hu, ↓reduceIte]
    have h1 : allSent = (List.finRange m).flatMap f₁ ++ eof := by
      dsimp only [allSent]; simp_rw [hfn_eq]
      conv_lhs => rw [htake_last]
      rw [List.flatMap_append, List.flatMap_singleton]
      have hpref : ((List.finRange m).take (m - 1)).flatMap
          (fun u ↦ f₁ u ++ if u.val + 1 = m then eof else []) =
          ((List.finRange m).take (m - 1)).flatMap f₁ := by
        refine List.flatMap_congr fun u hu ↦ ?_
        rw [List.mem_iff_getElem] at hu; rcases hu with ⟨idx, hidx, hEq⟩
        simp only [List.length_take, List.length_finRange] at hidx
        simp only [List.getElem_take, List.getElem_finRange] at hEq
        have hval := congrArg Fin.val hEq
        have hu_lt : u.val < m - 1 := by change idx = u.val at hval; omega
        simp [show u.val + 1 ≠ m by omega]
      rw [hpref]
      have hlast_cond : (⟨m - 1, by omega⟩ : Fin m).val + 1 = m := by dsimp only; omega
      simp only [hlast_cond, ↓reduceIte]
      rw [← List.append_assoc]
      congr 1; conv_rhs => rw [htake_last]
      rw [List.flatMap_append, List.flatMap_singleton]
    rw [h1, ← List.filterMap_flatMap, hreal_flat]
  have hps_len : ps.length = st3v.length := by
    dsimp only [ps]
    have hmem : ∀ x ∈ st3v, ∃ off val, x = RepMsg.placed off val := by
      intro x hx; dsimp only [st3v] at hx
      rw [MPCProtocol.run_route, mem_deliver_iff] at hx; rcases hx with ⟨u, hu⟩
      have hall : (v, x) ∈ allSent := List.mem_flatMap.mpr ⟨u, List.mem_finRange u, hu⟩
      rw [hallSent_eq, List.mem_append] at hall
      rcases hall with h1 | h2
      · rcases List.mem_filterMap.mp h1 with ⟨q, _, hq⟩
        split_ifs at hq; simp only [Option.some.injEq] at hq
        exact ⟨_, _, congrArg Prod.snd hq.symm⟩
      · split_ifs at h2
        · simp only [List.mem_singleton] at h2; exact ⟨_, _, congrArg Prod.snd h2⟩
        · simp at h2
    generalize st3v = L at hmem ⊢
    induction L with
    | nil => rfl
    | cons x t ih =>
      rcases hmem x List.mem_cons_self with ⟨off, val, rfl⟩
      simp [getRepPlaced, ih fun y hy ↦ hmem y (List.mem_cons_of_mem _ hy)]
  have hallSent_runs : allSent =
      (List.finRange runsExt.length).filterMap fun i : Fin runsExt.length ↦
        let off := ((runsExt.take i.val).map Prod.snd).sum
        if 0 < (runsExt[i.val]).2 then
          some (clampMachine m hm (off / b), RepMsg.placed (off % b) (runsExt[i.val]).1)
        else none := by
    rw [hallSent_eq]
    have hlen_ext : runsExt.length = flat.length + 1 := by simp [runsExt]
    have hfr : List.finRange runsExt.length =
        (List.finRange flat.length).map (fun i : Fin flat.length ↦
          (⟨i.val, by omega⟩ : Fin runsExt.length)) ++ [⟨flat.length, by omega⟩] := by
      apply List.ext_getElem
      · simp [hlen_ext]
      · intro k hk1 _
        simp only [List.getElem_finRange]
        by_cases hk : k < flat.length
        · rw [List.getElem_append_left (by simp [hk]), List.getElem_map, List.getElem_finRange]
          rfl
        · have hkEq : k = flat.length := by simp [hlen_ext] at hk1; omega
          subst hkEq; rw [List.getElem_append_right (by simp)]; simp
    rw [hfr, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.filterMap_map]
    congr 1
    · have hzip_fr : flat.zip ((scanListExcl (· + ·) 0 (flat.map Prod.snd)).map Prod.snd) =
          (List.finRange flat.length).map fun i : Fin flat.length ↦
            (flat[i.val], ((flat.take i.val).map Prod.snd).sum) := by
        apply List.ext_getElem
        · simp [scanListExcl_length]
        · intro k _ hk2
          simp only [List.length_finRange, List.length_map] at hk2
          simp only [List.getElem_zip, List.getElem_map, List.getElem_finRange]
          refine Prod.ext rfl ?_
          rw [scanListExcl_add_getElem 0 (flat.map Prod.snd) k (by simp [hk2])]
          simp [List.map_take]
      rw [hzip_fr, List.filterMap_map]
      refine List.filterMap_congr fun i _ ↦ ?_
      simp only [Function.comp_apply]
      have hget : runsExt[i.val]'(by omega) = (some (flat[i.val]).1, (flat[i.val]).2) := by
        dsimp only [runsExt]; rw [List.getElem_append_left (by simp), List.getElem_map]
      have htake : ((runsExt.take i.val).map Prod.snd).sum =
          ((flat.take i.val).map Prod.snd).sum := by
        dsimp only [runsExt]
        rw [List.take_append_of_le_length (by simp only [List.length_map]; exact le_of_lt i.isLt),
          ← List.map_take, List.map_map]; rfl
      have hsum_lt : 0 < (flat[i.val]).2 → ((flat.take i.val).map Prod.snd).sum < m * b := by
        intro hpos
        have hle : ((flat.take i.val).map Prod.snd).sum + (flat[i.val]).2 ≤ N := by
          have h1 : flat = flat.take i.val ++ flat[i.val] :: flat.drop (i.val + 1) := by
            rw [← List.drop_eq_getElem_cons i.isLt, List.take_append_drop]
          dsimp only [N]; conv_rhs => rw [h1]
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
        have hN_le : N ≤ m * b := hTot
        omega
      rw [hget, htake]
      by_cases hpos : 0 < (flat[i.val]).2
      · simp only [hpos, hsum_lt hpos, and_self, ↓reduceIte]
      · simp only [hpos, false_and, ↓reduceIte]
    · have hget : runsExt[flat.length]'(by omega) = (none, m * b - N) := by
        dsimp only [runsExt]; rw [List.getElem_append_right (by simp)]; simp
      have htake : ((runsExt.take flat.length).map Prod.snd).sum = N := by
        dsimp only [runsExt, N]
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
          List.map_map]; rfl
      rw [hget, htake]
      by_cases hlt : N < m * b
      · simp [hlt, show 0 < m * b - N by omega]
      · simp [hlt, show ¬ (0 < m * b - N) by omega]
  have hps_runs : ps = (List.finRange runsExt.length).filterMap fun i : Fin runsExt.length ↦
      let off := ((runsExt.take i.val).map Prod.snd).sum
      if 0 < (runsExt[i.val]).2 ∧ off / b = v.val then
        some (off % b, (runsExt[i.val]).1)
      else none := by
    rw [hps_eq, hallSent_runs, List.filterMap_filterMap]
    refine List.filterMap_congr fun i _ ↦ ?_
    by_cases hpos : 0 < (runsExt[i.val]).2
    · simp only [hpos, ↓reduceIte, true_and, Option.bind_some]
      have hoff_lt : ((runsExt.take i.val).map Prod.snd).sum < m * b := by
        have h1 : runsExt = runsExt.take i.val ++ runsExt[i.val] :: runsExt.drop (i.val + 1) := by
          rw [← List.drop_eq_getElem_cons i.isLt, List.take_append_drop]
        have hsum : (runsExt.map Prod.snd).sum =
            ((runsExt.take i.val).map Prod.snd).sum + (runsExt[i.val]).2 +
              ((runsExt.drop (i.val + 1)).map Prod.snd).sum := by
          conv_lhs => rw [h1]
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
        omega
      have hdiv_lt : ((runsExt.take i.val).map Prod.snd).sum / b < m :=
        Nat.div_lt_of_lt_mul (mul_comm m b ▸ hoff_lt)
      have hmin : (clampMachine m hm (((runsExt.take i.val).map Prod.snd).sum / b)).val =
          ((runsExt.take i.val).map Prod.snd).sum / b := Nat.min_eq_left (by omega)
      by_cases hdiv : ((runsExt.take i.val).map Prod.snd).sum / b = v.val
      · have hfin : clampMachine m hm (((runsExt.take i.val).map Prod.snd).sum / b) = v :=
          Fin.ext (by rw [hmin, hdiv])
        rw [hfin]; simp only [hdiv, ↓reduceIte]; rfl
      · have hfin : clampMachine m hm (((runsExt.take i.val).map Prod.snd).sum / b) ≠ v := by
          intro h; apply hdiv; have := congrArg Fin.val h; rwa [hmin] at this
        simp only [hfin, hdiv, ↓reduceIte]
    · simp only [hpos, false_and, ↓reduceIte, Option.bind_none]
  have hnd_ps : (ps.map Prod.fst).Nodup := by
    rw [hps_runs]
    have hpw : ((List.finRange runsExt.length).filterMap fun i : Fin runsExt.length ↦
        let off := ((runsExt.take i.val).map Prod.snd).sum
        if 0 < (runsExt[i.val]).2 ∧ off / b = v.val then some (off % b) else none).Pairwise
        (· < ·) := by
      have haux : ∀ l : List (Fin runsExt.length), l.Pairwise (· < ·) →
          (l.filterMap fun i : Fin runsExt.length ↦
            let off := ((runsExt.take i.val).map Prod.snd).sum
            if 0 < (runsExt[i.val]).2 ∧ off / b = v.val then
              some (off % b)
            else none).Pairwise (· < ·) := fun l hp ↦ by
        induction l with
        | nil => simp
        | cons i t iht =>
          rw [List.pairwise_cons] at hp; simp only [List.filterMap_cons]
          by_cases hi :
              0 < (runsExt[i.val]).2 ∧ ((runsExt.take i.val).map Prod.snd).sum / b = v.val
          · simp only [hi.1, hi.2, and_self, ↓reduceIte, List.pairwise_cons]
            refine ⟨fun y hy ↦ ?_, iht hp.2⟩
            rcases List.mem_filterMap.mp hy with ⟨j, hj, hEq⟩
            split_ifs at hEq with hjc; simp only [Option.some.injEq] at hEq; subst hEq
            have hlt := take_sum_strictMono_of_pos (hp.1 j hj) j.isLt hi.1
            have hdm1 := Nat.div_add_mod ((runsExt.take i.val).map Prod.snd).sum b
            have hdm2 := Nat.div_add_mod ((runsExt.take j.val).map Prod.snd).sum b
            rw [hi.2] at hdm1; rw [hjc.2] at hdm2; omega
          · simp only [hi, ↓reduceIte]; exact iht hp.2
      exact haux _ (List.pairwise_iff_getElem.mpr fun a c _ _ hac ↦ by
        simp only [List.getElem_finRange]; exact hac)
    have hmap_fm : ((((List.finRange runsExt.length).filterMap fun i : Fin runsExt.length ↦
          let off := ((runsExt.take i.val).map Prod.snd).sum
          if 0 < (runsExt[i.val]).2 ∧ off / b = v.val then
            some (off % b, (runsExt[i.val]).1)
          else none).map Prod.fst)) =
        ((List.finRange runsExt.length).filterMap fun i : Fin runsExt.length ↦
          let off := ((runsExt.take i.val).map Prod.snd).sum
          if 0 < (runsExt[i.val]).2 ∧ off / b = v.val then some (off % b) else none) := by
      generalize List.finRange runsExt.length = L
      induction L with
      | nil => rfl
      | cons i t iht =>
        simp only [List.filterMap_cons]
        by_cases hi :
            0 < (runsExt[i.val]).2 ∧ ((runsExt.take i.val).map Prod.snd).sum / b = v.val
        · simp only [hi.1, hi.2, and_self, ↓reduceIte, List.map_cons, iht]
        · simp only [hi, ↓reduceIte, iht]
    rw [hmap_fm]; exact List.Pairwise.imp ne_of_lt hpw
  have hmem_ps : ∀ j (hj : j < b) (val : Option X),
      (j, val) ∈ ps ↔ markers[v.val * b + j]'(hmlen.symm ▸ mul_add_lt_mul_of_fin v hj) =
        some val := by
    intro j hj val
    have hpos : v.val * b + j < (runsExt.map Prod.snd).sum :=
      hrunsExt_sum.symm ▸ mul_add_lt_mul_of_fin v hj
    rw [markers_getElem_eq runsExt (v.val * b + j) hpos val, hps_runs]
    simp only [List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hic; simp only [Option.some.injEq, Prod.mk.injEq] at hi
      refine ⟨i, hic.1, ?_, hi.2⟩
      have hdm := Nat.div_add_mod' ((runsExt.take i.val).map Prod.snd).sum b
      rw [hic.2, hi.1] at hdm; exact hdm.symm
    · rintro ⟨i, h1, h2, h3⟩
      refine ⟨i, ?_⟩
      have hdiv : ((runsExt.take i.val).map Prod.snd).sum / b = v.val := by
        rw [h2, mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hj, add_zero]
      have hmod : ((runsExt.take i.val).map Prod.snd).sum % b = j := by
        rw [h2, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      simp only [h1, hdiv, and_self, ↓reduceIte, hmod, h3]
  have hlen_le : st3v.length ≤ b := by
    rw [← hps_len, ← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hnd_ps]
    have hsub : (ps.map Prod.fst).toFinset ⊆ Finset.range b := by
      intro x hx; rw [List.mem_toFinset, List.mem_map] at hx; rcases hx with ⟨p, hp, rfl⟩
      rw [hps_runs, List.mem_filterMap] at hp; rcases hp with ⟨i, _, hi⟩
      dsimp only at hi
      split_ifs at hi; simp only [Option.some.injEq] at hi; subst hi
      exact Finset.mem_range.mpr (Nat.mod_lt _ hb)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  exact ⟨hnd_ps, hmem_ps, hlen_le⟩

/-- Modular helper: exact length-`b` slot array on machine `v` for a full `m * b`-length list. -/
private lemma distArray_full_eq_map_range {m b : ℕ} {Y : Type*} (hb : 0 < b)
    (l : List Y) (hlen : l.length = m * b) (v : Fin m) :
    distArray b (fun idx : Fin l.length ↦ l[idx.val]) v =
      (List.finRange b).map fun off : Fin b ↦
        l[v.val * b + off.val]'(hlen.symm ▸ mul_add_lt_mul_of_fin v off.isLt) := by
  rw [distArray_eq_finRange_b hb]
  have haux : ∀ s : List (Fin b),
      (s.filterMap fun off : Fin b ↦
        if hlt : v.val * b + off.val < l.length then
          some l[v.val * b + off.val]
        else none) =
      s.map fun off : Fin b ↦
        l[v.val * b + off.val]'(hlen.symm ▸ mul_add_lt_mul_of_fin v off.isLt) := fun s ↦ by
    induction s with
    | nil => rfl
    | cons off t ih =>
      have hlt : v.val * b + off.val < l.length := hlen.symm ▸ mul_add_lt_mul_of_fin v off.isLt
      simp [hlt, ih]
  exact haux (List.finRange b)

/-- Modular helper: per-machine slice of a globally scanned `m * b`-length `slotArr` equals the
corresponding `b`-block of the flattened result. -/
private lemma flatMap_block_getElem {m b : ℕ} {Y : Type*} (g : Fin m → List Y)
    (hlen : ∀ w, (g w).length = b) (target : List Y)
    (hflat : (List.finRange m).flatMap g = target) (v : Fin m) :
    g v = (List.finRange b).map fun off : Fin b ↦
      target[v.val * b + off.val]'(by
        rw [← hflat, List.length_flatMap]
        have hmap : (List.finRange m).map (fun w ↦ (g w).length) = List.replicate m b := by
          apply List.ext_getElem <;> simp [hlen]
        rw [hmap, List.sum_replicate]; simpa using mul_add_lt_mul_of_fin v off.isLt) := by
  apply List.ext_getElem
  · simp [hlen v]
  · intro j hj1 _
    rw [hlen v] at hj1
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
    have hsplit : List.finRange m =
        (List.finRange m).take v.val ++ v :: (List.finRange m).drop (v.val + 1) := by
      have : (List.finRange m).drop v.val = v :: (List.finRange m).drop (v.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; exact v.isLt)]
        simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta]
      rw [← this, List.take_append_drop]
    have hpref_len : (((List.finRange m).take v.val).flatMap g).length = v.val * b := by
      rw [List.length_flatMap]
      have hmap : ((List.finRange m).take v.val).map (fun w ↦ (g w).length) =
          List.replicate v.val b := by
        apply List.ext_getElem
        · simp [le_of_lt v.isLt]
        · intro k _ _; simp only [List.getElem_map, List.getElem_replicate]; exact hlen _
      rw [hmap, List.sum_replicate]; simp
    have hlhs : (List.finRange m).flatMap g =
        ((List.finRange m).take v.val).flatMap g ++
          (g v ++ ((List.finRange m).drop (v.val + 1)).flatMap g) := by
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_cons]
    have hget_f := congrArg (fun l ↦ l[v.val * b + j]?) hflat
    have hpos_f : v.val * b + j < ((List.finRange m).flatMap g).length := by
      rw [List.length_flatMap]
      have hmap : (List.finRange m).map (fun w ↦ (g w).length) = List.replicate m b := by
        apply List.ext_getElem <;> simp [hlen]
      rw [hmap, List.sum_replicate]; simpa using mul_add_lt_mul_of_fin v hj1
    rw [List.getElem?_eq_getElem hpos_f, List.getElem?_eq_getElem (hflat ▸ hpos_f)] at hget_f
    rw [← Option.some.inj hget_f]
    simp_rw [hlhs]
    have hle_p : (((List.finRange m).take v.val).flatMap g).length ≤ v.val * b + j := by
      rw [hpref_len]; omega
    simp only [List.getElem_append_right hle_p, hpref_len, Nat.add_sub_cancel_left,
      List.getElem_append_left (by rw [hlen v]; exact hj1)]

/-- **Correctness, space bound, and bounded-word invariant of `mpcReplicateProto`**:
given `xs : Fin m → List (X × ℕ)` with `∀ u, (xs u).length ≤ b` and total replicated length
`N ≤ m * b`, `mpcReplicateProto` produces `distArray b` of the exact expanded list in `4 * L + 8`
rounds, space `(L + 1) * B + 2 * b + 2`, and preserves `RepMsgGood B L b (m * b)`. -/
theorem mpcReplicateProto_correct_and_space {X : Type*} {m B L b : ℕ}
    (hm : 0 < m) (hB : 0 < B) (hL : 1 ≤ L) (hb : 0 < b) (hmL : m ≤ B ^ L)
    (xs : Fin m → List (X × ℕ)) (hxs : ∀ u, (xs u).length ≤ b)
    (hTot : (((List.finRange m).flatMap xs).map Prod.snd).sum ≤ m * b) :
    let M := m * b + 1
    let init : Fin m → List (RepMsg X M) := fun u ↦ (xs u).map fun p ↦ RepMsg.item p.1 p.2
    let expanded : List X := ((List.finRange m).flatMap xs).flatMap fun p ↦ List.replicate p.2 p.1
    let R := 4 * L + 8
    (∀ u : Fin m,
      (mpcReplicateProto (X := X) m B L b hm).run init R u =
        (distArray b (fun i : Fin expanded.length ↦ expanded[i.val]) u).map RepMsg.out) ∧
    (mpcReplicateProto (X := X) m B L b hm).RespectsSpace init R ((L + 1) * B + 2 * b + 2) ∧
    (mpcReplicateProto (X := X) m B L b hm).PreservesGood init R (RepMsgGood B L b (m * b)) := by
  intro M init expanded R
  have hM : 0 < M := Nat.succ_pos _
  let zeroM : Fin M := ⟨0, hM⟩
  let flat := (List.finRange m).flatMap xs
  let N := (flat.map Prod.snd).sum
  let countsNat : Fin m → List ℕ := fun u ↦
    (xs u).map Prod.snd ++ if u.val + 1 = m then [0] else []
  let countsFin : Fin m → List (Fin M) := fun u ↦
    (countsNat u).map fun k ↦ ⟨k % M, Nat.mod_lt _ hM⟩
  have hcountsFin_eq : ∀ u : Fin m,
      countsFin u = ((xs u).map fun p ↦ (⟨p.2 % M, Nat.mod_lt _ hM⟩ : Fin M)) ++
        if u.val + 1 = m then [zeroM] else [] := fun u ↦ by
    dsimp only [countsFin, countsNat]; rw [List.map_append, List.map_map]; split_ifs <;> rfl
  have hpi_scan : ∀ z : (TreeMsg (Fin M) ⊕ Fin M × Fin M) ⊕ (X × ℕ),
      repScanPi (repScanIota z) = some z := fun z ↦ by cases z <;> rfl
  have hpi_fill : ∀ z : TreeMsg (Option (Option X)) ⊕ Option (Option X) × Option (Option X),
      repFillPi (RepMsg.fill (M := M) z) = some z := fun _ ↦ rfl
  have hfm_item : ∀ u : Fin m, (init u).filterMap getRepItem = xs u := fun u ↦ by
    dsimp only [init]; induction xs u with | nil => rfl | cons p t ih => simp [getRepItem, ih]
  have hcnt_le : ∀ u : Fin m, ∀ p ∈ xs u, p.2 ≤ m * b := fun u p hp ↦
    le_trans (mem_le_list_sum (List.mem_map.mpr ⟨p, List.mem_flatMap.mpr
      ⟨u, List.mem_finRange u, hp⟩, rfl⟩)) hTot
  -- Stage 1
  let s1_pair : Fin m → List ((TreeMsg (Fin M) ⊕ Fin M × Fin M) ⊕ (X × ℕ)) := fun u ↦
    ((countsFin u).map fun k ↦ Sum.inl (Sum.inr (k, zeroM))) ++ ((xs u).map Sum.inr)
  have hS1_run : (repStage1 X m b).run init 1 = fun u ↦ (s1_pair u).map repScanIota := by
    funext u; rw [repStage1, MPCProtocol.run_localStep]
    dsimp only
    rw [hfm_item u]
    simp only [s1_pair, hcountsFin_eq u, List.map_append, List.map_map]; rfl
  have hS1_sp : (repStage1 X m b).RespectsSpace init 1 ((L + 1) * B + 2 * b + 2) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by simp only [init, List.length_map]; have := hxs u; omega)
      (fun u ↦ by
        dsimp only; rw [hfm_item u]
        simp only [List.length_append, List.length_map]
        have := hxs u; split_ifs <;> simp <;> omega)
  have hS1_pg : (repStage1 X m b).PreservesGood init 1 (RepMsgGood B L b (m * b)) :=
    MPCProtocol.preservesGood_localStep _ _ _
      (fun u x hx ↦ by rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hcnt_le u p hp)
      (fun u x hx ↦ by
        dsimp only at hx; rw [hfm_item u] at hx; simp only [List.mem_append, List.mem_map] at hx
        rcases hx with ⟨_, _, rfl⟩ | ⟨p, hp, rfl⟩
        · trivial
        · exact hcnt_le u p hp)
  -- Stage 2
  have hS2_left : (fun u ↦ leftItems (s1_pair u)) =
      fun u ↦ (countsFin u).map fun k ↦ Sum.inr (k, zeroM) := by
    funext u; simp only [s1_pair, leftItems_append, leftItems_map_inr, List.append_nil]
    have haux : ∀ l : List (Fin M),
        leftItems (B := X × ℕ) (l.map fun k ↦ Sum.inl (Sum.inr (k, zeroM))) =
          l.map fun k ↦ (Sum.inr (k, zeroM) : TreeMsg (Fin M) ⊕ Fin M × Fin M) := fun l ↦ by
      induction l with | nil => simp | cons k t ih => simp [ih]
    exact haux _
  have hS2_right : (fun u ↦ rightItems (s1_pair u)) = xs := by
    funext u; simp only [s1_pair, rightItems_append, rightItems_map_inr]
    have haux : ∀ l : List (Fin M),
        rightItems (A := TreeMsg (Fin M) ⊕ Fin M × Fin M) (B := X × ℕ)
          (l.map fun k ↦ Sum.inl (Sum.inr (k, zeroM))) = [] := fun l ↦ by
      induction l with | nil => simp | cons k t ih => simpa using ih
    simp [haux]
  let S2_inner := (mpcPrefixScanExclProto m B L (addMod M hM) zeroM).liftLeft (B := X × ℕ)
  let S2 := S2_inner.embed repScanIota repScanPi
  let state2 := S2_inner.run s1_pair (2 * L + 2)
  have hS2_run : S2.run (fun u ↦ (s1_pair u).map repScanIota) (2 * L + 2) =
      fun u ↦ (state2 u).map repScanIota :=
    MPCProtocol.run_embed repScanIota repScanPi hpi_scan S2_inner s1_pair (2 * L + 2)
  have hS2_sp : S2.RespectsSpace (fun u ↦ (s1_pair u).map repScanIota) (2 * L + 2)
      ((L + 1) * B + 2 * b + 2) := by
    refine MPCProtocol.respectsSpace_embed repScanIota repScanPi hpi_scan ?_
    have hsp := MPCProtocol.respectsSpace_liftLeft
      (P := mpcPrefixScanExclProto m B L (addMod M hM) zeroM)
      (init := s1_pair) (R := 2 * L + 2) (sA := (L + 1) * B + 1 + (b + 1)) (sB := b)
      (by rw [hS2_left]; exact mpcPrefixScanExclProto_respectsSpace (addMod M hM) zeroM
            (addMod_assoc M hM) (addMod_zero_left M hM) (addMod_zero_right M hM) hB hmL countsFin
            fun u ↦ by
              dsimp only [countsFin, countsNat]; simp only [List.length_map, List.length_append]
              have := hxs u; split_ifs <;> simp <;> omega)
      (by intro u; rw [congrFun hS2_right u]; exact hxs u)
    exact MPCProtocol.respectsSpace_mono hsp (by omega)
  have hS2_pg : S2.PreservesGood (fun u ↦ (s1_pair u).map repScanIota) (2 * L + 2)
      (RepMsgGood B L b (m * b)) :=
    MPCProtocol.preservesGood_embed repScanIota repScanPi hpi_scan
      (MPCProtocol.preservesGood_liftLeft
        (by
          rw [hS2_left]
          exact mpcPrefixScanExclProto_preservesGood (addMod M hM) zeroM hB countsFin)
        (fun u p hp ↦ by rw [congrFun hS2_right u] at hp; exact hcnt_le u p hp))
      (fun z hz ↦ by
        cases z with
        | inl a => cases a with | inl _ => exact hz | inr _ => trivial
        | inr _ => exact hz)
  let prevU : Fin m → ℕ := fun u ↦ ((((List.finRange m).take u.val).flatMap xs).map Prod.snd).sum
  have hprevU_add_lt : ∀ u : Fin m, prevU u + (countsNat u).sum < M := by
    intro u
    have hsum_c : (countsNat u).sum = ((xs u).map Prod.snd).sum := by
      dsimp only [countsNat]; rw [List.sum_append]; split_ifs <;> simp
    rw [hsum_c]
    have htake : (List.finRange m).take (u.val + 1) = (List.finRange m).take u.val ++ [u] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp)]; simp
    have hle : prevU u + ((xs u).map Prod.snd).sum ≤ N := by
      have h1 : (((List.finRange m).take (u.val + 1)).flatMap xs).map Prod.snd =
          (((List.finRange m).take u.val).flatMap xs).map Prod.snd ++ (xs u).map Prod.snd := by
        rw [htake, List.flatMap_append, List.flatMap_singleton, List.map_append]
      have h2 : List.finRange m =
          (List.finRange m).take (u.val + 1) ++ (List.finRange m).drop (u.val + 1) :=
        (List.take_append_drop _ _).symm
      dsimp only [prevU, N, flat]; conv_rhs => rw [h2]
      rw [List.flatMap_append, List.map_append, List.sum_append, h1, List.sum_append]; omega
    have hN_le : N ≤ m * b := hTot
    dsimp only [M]
    omega
  have hoffs_eq : ∀ u : Fin m,
      ((state2 u).map repScanIota).filterMap getRepOff =
      (scanListExcl (· + ·) (prevU u) (countsNat u)).map Prod.snd := by
    intro u
    have hrange : rangeProd (addMod M hM) zeroM (fun w ↦ (countsFin w).foldl (addMod M hM) zeroM)
        0 u.val = ⟨prevU u, by have := hprevU_add_lt u; omega⟩ := by
      rw [rangeProd_eq_foldl_take (addMod M hM) zeroM (addMod_assoc M hM) (addMod_zero_left M hM)
        (addMod_zero_right M hM) countsFin u.val (le_of_lt u.isLt)]
      apply Fin.ext
      have hflat_map : (((List.finRange m).take u.val).flatMap countsFin) =
          (((List.finRange m).take u.val).flatMap countsNat).map
            fun k ↦ (⟨k % M, Nat.mod_lt _ hM⟩ : Fin M) := by rw [List.map_flatMap]
      rw [hflat_map, foldl_addMod_val M hM 0 _ hM, zero_add]
      have hsum_eq : (((List.finRange m).take u.val).flatMap countsNat).sum = prevU u := by
        dsimp only [prevU]; rw [List.map_flatMap, sum_flatMap_eq, sum_flatMap_eq]
        congr 1; refine List.map_congr_left fun w _ ↦ ?_
        dsimp only [countsNat]; rw [List.sum_append]; split_ifs <;> simp
      rw [hsum_eq, Nat.mod_eq_of_lt (by have := hprevU_add_lt u; omega)]
    rw [filterMap_repScanIota_offs,
      (MPCProtocol.run_liftLeft (mpcPrefixScanExclProto m B L (addMod M hM) zeroM) s1_pair
        (2 * L + 2) u).1, hS2_left,
      mpcPrefixScanExclProto_correct (addMod M hM) zeroM (addMod_assoc M hM) (addMod_zero_left M hM)
        (addMod_zero_right M hM) hB hL hmL countsFin u, hrange]
    have hfm : ∀ l : List (Fin M × Fin M),
        ((l.map (Sum.inr (α := TreeMsg (Fin M)))).filterMap fun s ↦
          match s with | Sum.inr (_, off) => some off.val | Sum.inl _ => none) =
        l.map fun p ↦ p.2.val := fun l ↦ by
      induction l with | nil => rfl | cons p t ih => simp [ih]
    rw [hfm]
    exact scanListExcl_addMod_map_snd M hM (prevU u) (countsNat u) (hprevU_add_lt u)
  have hitems_eq : ∀ u : Fin m,
      ((state2 u).map repScanIota).filterMap getRepItem = xs u := fun u ↦ by
    rw [filterMap_repScanIota_items,
      (MPCProtocol.run_liftLeft (mpcPrefixScanExclProto m B L (addMod M hM) zeroM) s1_pair
        (2 * L + 2) u).2, congrFun hS2_right u]
  -- Stage 3 (via modular lemma rep_stage3_char)
  let runsExt : List (Option X × ℕ) := (flat.map fun p ↦ (some p.1, p.2)) ++ [(none, m * b - N)]
  let markers : List (Option (Option X)) :=
    runsExt.flatMap fun p ↦ if p.2 = 0 then [] else some p.1 :: List.replicate (p.2 - 1) none
  have hmarkers_len : markers.length = m * b := by
    have hN_le : N ≤ m * b := hTot
    dsimp only [markers, runsExt, N]
    rw [markers_length, List.map_append, List.sum_append, List.map_map]
    simp only [Function.comp_def, List.map_singleton, List.sum_singleton]
    change (flat.map Prod.snd).sum + (m * b - (flat.map Prod.snd).sum) = m * b
    dsimp only [N] at hN_le; omega
  let state3 := (MPCProtocol.route (repRouteFn m b hm)).run (fun u ↦ (state2 u).map repScanIota) 1
  have hstate3_char := rep_stage3_char hm hb xs hTot (fun u ↦ (state2 u).map repScanIota)
    hitems_eq hoffs_eq
  have hS3_sp : (MPCProtocol.route (repRouteFn m b hm)).RespectsSpace
      (fun u ↦ (state2 u).map repScanIota) 1 ((L + 1) * B + 2 * b + 2) := by
    refine MPCProtocol.respectsSpace_route _ _ _
      (fun u ↦ by
        have := ((MPCProtocol.respectsSpace_iff ..).mp hS2_sp).2.2 (2 * L + 2) le_rfl u
        rwa [hS2_run] at this)
      (fun u ↦ ?_)
      (fun v ↦ by
        have hv : (deliver (fun u ↦ repRouteFn m b hm u ((state2 u).map repScanIota)) v).length ≤
            b := by
          rw [← MPCProtocol.run_route]; exact (hstate3_char v).2.2
        omega)
    dsimp only [repRouteFn]; rw [hitems_eq, hoffs_eq, List.length_append]
    have h1 : (((xs u).zip ((scanListExcl (· + ·) (prevU u) (countsNat u)).map Prod.snd)).filterMap
        fun q ↦ if 0 < q.1.2 ∧ q.2 < m * b then
          some (clampMachine m hm (q.2 / b), RepMsg.placed (M := M) (q.2 % b) (some q.1.1))
        else none).length ≤ (xs u).length := le_trans (List.length_filterMap_le _ _) (by simp)
    have h2 : (if u.val + 1 = m then
        if ((scanListExcl (· + ·) (prevU u) (countsNat u)).map Prod.snd).getLastD (m * b) < m * b
        then [(clampMachine m hm
              (((scanListExcl (· + ·) (prevU u) (countsNat u)).map Prod.snd).getLastD (m * b) / b),
            RepMsg.placed (M := M)
              (((scanListExcl (· + ·) (prevU u) (countsNat u)).map Prod.snd).getLastD (m * b) % b)
              (none : Option X))]
        else []
      else []).length ≤ 1 := by split_ifs <;> simp
    have := hxs u; omega
  have hS3_pg : (MPCProtocol.route (repRouteFn m b hm)).PreservesGood
      (fun u ↦ (state2 u).map repScanIota) 1 (RepMsgGood B L b (m * b)) :=
    MPCProtocol.preservesGood_route _ _ _
      (fun u x hx ↦ MPCProtocol.preservesGood_run_mem hS2_pg le_rfl u (hS2_run.symm ▸ hx))
      (fun u p hp ↦ by
        dsimp only [repRouteFn] at hp; rw [List.mem_append] at hp
        rcases hp with h1 | h2
        · rcases List.mem_filterMap.mp h1 with ⟨q, _, hq⟩
          split_ifs at hq; simp only [Option.some.injEq] at hq; subst hq; exact Nat.mod_lt _ hb
        · split_ifs at h2
          · simp only [List.mem_singleton] at h2; subst h2; exact Nat.mod_lt _ hb
          · simp at h2
          · simp at h2)
  -- Stage 4: materialize exact marker slices
  let slotArr : Fin m → List (Option (Option X)) := fun v ↦
    distArray b (fun idx : Fin markers.length ↦ markers[idx.val]) v
  have hslot_len : ∀ v : Fin m, (slotArr v).length = b := fun v ↦ by
    dsimp only [slotArr]; rw [distArray_full_eq_map_range hb markers hmarkers_len v]; simp
  have hS4_run : (repStage4 X m b).run state3 1 =
      fun v ↦ ((slotArr v).map fun x ↦ Sum.inr (x, none)).map RepMsg.fill := by
    funext v; rw [repStage4, MPCProtocol.run_localStep]
    dsimp only [slotArr]; rw [distArray_full_eq_map_range hb markers hmarkers_len v]
    apply List.ext_getElem
    · simp
    · intro j hj1 _
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Fin.val_cast]
      congr 2
      have hchar := hstate3_char v
      cases hget : markers[v.val * b + j]'(hmarkers_len.symm ▸ mul_add_lt_mul_of_fin v hj1) with
      | none =>
        have hnot : ∀ val, (j, val) ∉ (state3 v).filterMap getRepPlaced := fun val hmem ↦ by
          have := (hchar.2.1 j hj1 val).mp hmem; rw [hget] at this; cases this
        rw [lookup_eq_none_of_not_mem hnot]
      | some val =>
        rw [lookup_eq_some_of_mem_nodup hchar.1 ((hchar.2.1 j hj1 val).mpr hget)]
  have hS4_sp : (repStage4 X m b).RespectsSpace state3 1 ((L + 1) * B + 2 * b + 2) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun v ↦ le_trans (hstate3_char v).2.2 (by omega)) (fun _ ↦ by simp; omega)
  have hS4_pg : (repStage4 X m b).PreservesGood state3 1 (RepMsgGood B L b (m * b)) :=
    MPCProtocol.preservesGood_localStep _ _ _
      (fun u x hx ↦ MPCProtocol.preservesGood_run_mem hS3_pg le_rfl u hx)
      (fun _ x hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; trivial)
  -- Stage 5: segmented fill
  let S5 := (mpcPrefixScanInclProto m B L (lastSomeOp (X := Option X)) none).embed
    (RepMsg.fill (M := M)) repFillPi
  have hS5_run : S5.run (fun v ↦ ((slotArr v).map fun x ↦ Sum.inr (x, none)).map RepMsg.fill)
      (2 * L + 2) =
      fun v ↦ ((scanListIncl lastSomeOp
        (rangeProd lastSomeOp none (fun w ↦ (slotArr w).foldl lastSomeOp none) 0 v.val)
        (slotArr v)).map Sum.inr).map RepMsg.fill := by
    rw [MPCProtocol.run_embed RepMsg.fill repFillPi hpi_fill]
    funext v; rw [mpcSegmentedFill_correct hB hL hmL slotArr v]
  have hS5_sp : S5.RespectsSpace
      (fun v ↦ ((slotArr v).map fun x ↦ Sum.inr (x, none)).map RepMsg.fill) (2 * L + 2)
      ((L + 1) * B + 2 * b + 2) :=
    MPCProtocol.respectsSpace_embed RepMsg.fill repFillPi hpi_fill
      (MPCProtocol.respectsSpace_mono
        (mpcSegmentedFill_respectsSpace hB hmL slotArr fun v ↦ distArray_length_le hb _ v)
        (by omega))
  have hS5_pg : S5.PreservesGood
      (fun v ↦ ((slotArr v).map fun x ↦ Sum.inr (x, none)).map RepMsg.fill) (2 * L + 2)
      (RepMsgGood B L b (m * b)) :=
    MPCProtocol.preservesGood_embed RepMsg.fill repFillPi hpi_fill
      (mpcPrefixScanInclProto_preservesGood lastSomeOp none hB slotArr)
      (fun z hz ↦ by cases z with | inl _ => exact hz | inr _ => trivial)
  -- Global scan result matches expanded ++ EOF padding
  have hslot_flat : (List.finRange m).flatMap slotArr = markers := by
    dsimp only [slotArr]; rw [distArray_flatMap_eq hb (le_of_eq hmarkers_len)]
    apply List.ext_getElem <;> simp
  let targetAll : List (Option (Option X)) :=
    (expanded.map fun x ↦ some (some x)) ++ List.replicate (m * b - N) (some none)
  have hscan_flat : (List.finRange m).flatMap (fun v ↦
      (scanListIncl lastSomeOp
        (rangeProd lastSomeOp none (fun w ↦ (slotArr w).foldl lastSomeOp none) 0 v.val)
        (slotArr v)).map Prod.snd) = targetAll := by
    rw [← List.map_flatMap, flatMap_scanListIncl lastSomeOp none lastSomeOp_assoc
      lastSomeOp_none_left lastSomeOp_none_right slotArr, hslot_flat]
    have hrep := scanListIncl_lastSome_replicate runsExt
    dsimp only at hrep; rw [hrep]; dsimp only [runsExt, targetAll, expanded]
    rw [List.flatMap_append, List.flatMap_singleton, List.flatMap_map, List.map_append,
      List.map_replicate, List.map_flatMap, List.map_flatMap]
    congr 1
    refine List.flatMap_congr fun p _ ↦ ?_
    simp [List.map_replicate]
  -- Assemble all 6 stages
  have hR_split : R = 1 + ((2 * L + 2) + (1 + (1 + ((2 * L + 2) + 1)))) := by dsimp only [R]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro u
    rw [hR_split, mpcReplicateProto, MPCProtocol.run_seq, hS1_run, MPCProtocol.run_seq, hS2_run,
      MPCProtocol.run_seq, MPCProtocol.run_seq, hS4_run, MPCProtocol.run_seq, hS5_run,
      repStage6, MPCProtocol.run_localStep]
    have hfm_stage6 : ∀ l : List (Option (Option X) × Option (Option X)),
        ((l.map Sum.inr).map (RepMsg.fill (X := X) (M := M))).filterMap getRepOut =
        (l.map Prod.snd).filterMap fun o ↦
          match o with | some (some x) => some (RepMsg.out x) | _ => none := fun l ↦ by
      induction l with
      | nil => rfl
      | cons p t ih =>
        cases p with
        | mk _ b' =>
          cases b' with
          | none => simp only [List.map_cons, List.filterMap_cons, getRepOut]; exact ih
          | some c =>
            cases c with
            | none => simp only [List.map_cons, List.filterMap_cons, getRepOut]; exact ih
            | some x => simp only [List.map_cons, List.filterMap_cons, getRepOut, ih]
    rw [hfm_stage6,
      flatMap_block_getElem _ (fun w ↦ by rw [List.length_map, scanListIncl_length, hslot_len w])
        targetAll hscan_flat u,
      List.filterMap_map, distArray_eq_finRange_b hb, List.map_filterMap]
    refine List.filterMap_congr fun off _ ↦ ?_
    simp only [Function.comp_apply, targetAll]
    by_cases hlt : u.val * b + off.val < expanded.length
    · simp only [hlt, ↓reduceDIte]
      rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]; rfl
    · simp only [hlt, ↓reduceDIte]
      rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]; rfl
  · rw [hR_split, mpcReplicateProto]
    refine MPCProtocol.respectsSpace_seq hS1_sp ?_; rw [hS1_run]
    refine MPCProtocol.respectsSpace_seq hS2_sp ?_; rw [hS2_run]
    refine MPCProtocol.respectsSpace_seq hS3_sp ?_
    refine MPCProtocol.respectsSpace_seq hS4_sp ?_; rw [hS4_run]
    refine MPCProtocol.respectsSpace_seq hS5_sp ?_; rw [hS5_run]
    refine MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by simp only [List.length_map, scanListIncl_length, hslot_len u]; omega)
      (fun u ↦ le_trans (List.length_filterMap_le _ _) (by
        simp only [List.length_map, scanListIncl_length, hslot_len u]; omega))
  · rw [hR_split, mpcReplicateProto]
    refine MPCProtocol.preservesGood_seq hS1_pg ?_; rw [hS1_run]
    refine MPCProtocol.preservesGood_seq hS2_pg ?_; rw [hS2_run]
    refine MPCProtocol.preservesGood_seq hS3_pg ?_
    refine MPCProtocol.preservesGood_seq hS4_pg ?_; rw [hS4_run]
    refine MPCProtocol.preservesGood_seq hS5_pg ?_; rw [hS5_run]
    refine MPCProtocol.preservesGood_localStep _ _ _
      (fun _ _ hx ↦ by
        rcases List.mem_map.mp hx with ⟨m', hm', rfl⟩
        rcases List.mem_map.mp hm' with ⟨_, _, rfl⟩
        trivial)
      (fun _ x hx ↦ by
        rcases List.mem_filterMap.mp hx with ⟨m', _, hm'⟩
        rcases getRepOut_eq_some hm' with ⟨v, rfl⟩
        trivial)

end ParallelReplicationProto

end Papers.arxiv_2404_13486
