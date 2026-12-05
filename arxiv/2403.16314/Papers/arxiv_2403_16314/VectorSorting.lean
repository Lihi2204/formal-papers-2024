module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kleitos Papadopoulos, "A Novel exact
   algorithm for economic lot-sizing with piecewise linear production costs", arXiv:2403.16314,
   https://arxiv.org/abs/2403.16314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2403_16314.Defs
public import Papers.arxiv_2403_16314.Dominance

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shift-and-Merge Sorting of Arrangement Vectors (Lemma 3)

This module formalizes **Lemma 3** (`main.tex:437-470`) from Kleitos Papadopoulos, *"A Novel
exact algorithm for economic lot-sizing with piecewise linear production costs"*
(`arXiv:2403.16314`), using the `TimeM ℕ` cost monad and verified `merge`/`mergeSort` primitives
from `Cslib.Algorithms.Lean`.

## Cost model

Every operation is tracked in `Cslib.Algorithms.Lean.TimeM ℕ`:
- Elementary comparison in `Cslib.Algorithms.Lean.TimeM.merge` / `mergeSort`: `1` tick.
- Vector evaluation / coordinate copy / key shift for an `(m + 1)`-vector: `m + 2` ticks per
  vector (accounting for all `m + 1` coordinates plus the real key arithmetic).

## Main definitions

* `Papers.arxiv_2403_16314.enumPiK`, `enumPiLe`, `enumZeroCoord`: deterministic `Nodup` list
  enumerators of `Π_k`, `Π_{≤ k}`, and `{N ∈ Π_{≤ k} | N 0 = 0}`.
* `Papers.arxiv_2403_16314.KeyedVec`: `(key, vec)` pair equipped with a total lexicographic
  `LinearOrder` compatible with shifting coordinate `0` and translating keys by a constant.
* `Papers.arxiv_2403_16314.IsSortedKeyedList`: specification predicate asserting that a list
  of `KeyedVec m` is sorted, duplicate-free in `.vec`, matches `keyFn`, and covers a `Finset`.
* `Papers.arxiv_2403_16314.sortAllHat`, `sortAllTilde`: shift-and-merge sorting routines in
  `TimeM ℕ` producing sorted lists of `Π̂'_t` (by `Î_t`) and `Π̃'_t` (by `Ĩ_t`) for all `t < T`.

## Main results

* `Papers.arxiv_2403_16314.sortAllHat_correct`, `sortAllHat_time_le`: correctness and
  `O(T^{m+2})` time bound for sorting all `Π̂'_t`.
* `Papers.arxiv_2403_16314.sortAllTilde_correct`, `sortAllTilde_time_le`: correctness and
  `O(T^{m+2})` time bound for sorting all `Π̃'_t`.
* `Papers.arxiv_2403_16314.lemma3_sorting`, `lemma3_sorting_isBigO`: Lemma 3 (`main.tex:437-439`)
  in explicit polynomial and `Asymptotics.IsBigO` forms.
-/

public section

namespace Papers.arxiv_2403_16314

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

/-! ### Deterministic List Enumerators for `Π_k`, `Π_{≤ k}`, and Zero-Coordinate Slices -/

/-- Helper: `ν (Fin.cons c v) = c + ν v`. -/
private lemma nu_finCons {m : ℕ} (c : ℕ) (v : ArrVec m) :
    nu (Fin.cons c v : ArrVec (m + 1)) = c + nu v := by
  rw [nu_eq_sum, nu_eq_sum, Fin.sum_univ_succ]
  simp

/-- Helper: `Fin.cons c` is injective on `ArrVec m`. -/
private lemma finCons_injective {m : ℕ} (c : ℕ) :
    Function.Injective (fun v : ArrVec m ↦ (Fin.cons c v : ArrVec (m + 1))) := by
  intro v₁ v₂ h
  ext i
  have := congr_fun h i.succ
  simpa using this

/-- Deterministic duplicate-free list enumerating `Π_k = {n : ArrVec m | ν(n) = k}`. -/
def enumPiK : (m k : ℕ) → List (ArrVec m)
  | 0, k => [fun _ ↦ k]
  | m + 1, k =>
      (List.range (k + 1)).flatMap fun c ↦
        (enumPiK m (k - c)).map (Fin.cons c)

/-- Exact membership characterization for `enumPiK`. -/
theorem mem_enumPiK {m k : ℕ} {n : ArrVec m} : n ∈ enumPiK m k ↔ n ∈ PiK m k := by
  induction m generalizing k with
  | zero =>
    simp only [enumPiK, List.mem_singleton, mem_PiK, nu_eq_sum]
    rw [Fin.sum_univ_one]
    constructor
    · intro h; subst h; rfl
    · intro h; ext i; fin_cases i; exact h
  | succ m ih =>
    simp only [enumPiK, List.mem_flatMap, List.mem_range, List.mem_map, mem_PiK]
    constructor
    · rintro ⟨c, hc, v, hv, rfl⟩
      have hnu : nu v = k - c := mem_PiK.mp (ih.mp hv)
      rw [nu_finCons, hnu]
      omega
    · intro hn
      have h0le : n 0 ≤ k := by rw [← hn]; exact coord_le_nu n 0
      refine ⟨n 0, by omega, Fin.tail n, ih.mpr (mem_PiK.mpr ?_), Fin.cons_self_tail n⟩
      have hsum : nu n = n 0 + nu (Fin.tail n) := by
        conv_lhs => rw [← Fin.cons_self_tail n]
        exact nu_finCons (n 0) (Fin.tail n)
      omega

/-- `enumPiK m k` has no duplicate vectors. -/
theorem nodup_enumPiK (m k : ℕ) : (enumPiK m k).Nodup := by
  induction m generalizing k with
  | zero => simp [enumPiK]
  | succ m ih =>
    simp only [enumPiK]
    rw [List.nodup_flatMap]
    refine ⟨fun c _ ↦ (ih (k - c)).map (finCons_injective c), ?_⟩
    exact List.nodup_range.imp_of_mem fun {c₁ c₂} _ _ hne x hx₁ hx₂ ↦ by
      rcases List.mem_map.mp hx₁ with ⟨v₁, _, rfl⟩
      rcases List.mem_map.mp hx₂ with ⟨v₂, _, heq⟩
      have h0 : (Fin.cons c₁ v₁ : ArrVec (m + 1)) 0 = (Fin.cons c₂ v₂ : ArrVec (m + 1)) 0 :=
        congr_fun heq.symm 0
      simp only [Fin.cons_zero] at h0
      exact hne h0

/-- Exact length of `enumPiK m k` equals `|Π_k|`. -/
theorem length_enumPiK (m k : ℕ) : (enumPiK m k).length = (PiK m k).card := by
  classical
  have hfin : (enumPiK m k).toFinset = PiK m k := by
    ext n; simp [mem_enumPiK]
  rw [← hfin, List.toFinset_card_of_nodup (nodup_enumPiK m k)]

/-- Polynomial length upper bound `(enumPiK m k).length ≤ (k + 1) ^ m`. -/
theorem length_enumPiK_le (m k : ℕ) : (enumPiK m k).length ≤ (k + 1) ^ m := by
  rw [length_enumPiK]
  exact card_PiK_le m k

/-- Deterministic duplicate-free list enumerating `Π_{≤ k} = {n : ArrVec m | ν(n) ≤ k}`. -/
def enumPiLe (m k : ℕ) : List (ArrVec m) :=
  (List.range (k + 1)).flatMap (enumPiK m)

/-- Exact membership characterization for `enumPiLe`. -/
theorem mem_enumPiLe {m k : ℕ} {n : ArrVec m} : n ∈ enumPiLe m k ↔ n ∈ PiLe m k := by
  simp only [enumPiLe, List.mem_flatMap, List.mem_range, mem_enumPiK, mem_PiK, mem_PiLe]
  exact ⟨fun ⟨s, hs, hnu⟩ ↦ by omega, fun h ↦ ⟨nu n, by omega, rfl⟩⟩

/-- `enumPiLe m k` has no duplicate vectors. -/
theorem nodup_enumPiLe (m k : ℕ) : (enumPiLe m k).Nodup := by
  simp only [enumPiLe]
  rw [List.nodup_flatMap]
  refine ⟨fun s _ ↦ nodup_enumPiK m s, ?_⟩
  exact List.nodup_range.imp_of_mem fun {s₁ s₂} _ _ hne x hx₁ hx₂ ↦ by
    have h1 : nu x = s₁ := mem_PiK.mp (mem_enumPiK.mp hx₁)
    have h2 : nu x = s₂ := mem_PiK.mp (mem_enumPiK.mp hx₂)
    exact hne (h1.symm.trans h2)

/-- Exact length of `enumPiLe m k` equals `|Π_{≤ k}|`. -/
theorem length_enumPiLe (m k : ℕ) : (enumPiLe m k).length = (PiLe m k).card := by
  classical
  have hfin : (enumPiLe m k).toFinset = PiLe m k := by
    ext n; simp [mem_enumPiLe]
  rw [← hfin, List.toFinset_card_of_nodup (nodup_enumPiLe m k)]

/-- Polynomial length upper bound `(enumPiLe m k).length ≤ (k + 1) ^ (m + 1)`. -/
theorem length_enumPiLe_le (m k : ℕ) : (enumPiLe m k).length ≤ (k + 1) ^ (m + 1) := by
  rw [length_enumPiLe]
  exact card_PiLe_le m k

/-- Deterministic duplicate-free list enumerating the zero-first-coordinate slice
`{N ∈ Π_{≤ k} | N 0 = 0}` used in Lemma 3 (`main.tex:449-457`). -/
def enumZeroCoord : (m k : ℕ) → List (ArrVec m)
  | 0, _ => [0]
  | m + 1, k => (enumPiLe m k).map (Fin.cons 0)

/-- Exact membership characterization for `enumZeroCoord`. -/
theorem mem_enumZeroCoord {m k : ℕ} {N : ArrVec m} :
    N ∈ enumZeroCoord m k ↔ N ∈ PiLe m k ∧ N 0 = 0 := by
  cases m with
  | zero =>
    simp only [enumZeroCoord, List.mem_singleton, mem_PiLe]
    constructor
    · intro h; subst h; simp
    · rintro ⟨_, h0⟩; ext i; fin_cases i; exact h0
  | succ m =>
    simp only [enumZeroCoord, List.mem_map, mem_enumPiLe, mem_PiLe]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨?_, by simp⟩
      rw [nu_finCons, zero_add]
      exact hv
    · rintro ⟨hnu, h0⟩
      refine ⟨Fin.tail N, ?_, ?_⟩
      · have hsum : nu N = N 0 + nu (Fin.tail N) := by
          conv_lhs => rw [← Fin.cons_self_tail N]
          exact nu_finCons (N 0) (Fin.tail N)
        omega
      · rw [← h0]; exact Fin.cons_self_tail N

/-- `enumZeroCoord m k` has no duplicate vectors. -/
theorem nodup_enumZeroCoord (m k : ℕ) : (enumZeroCoord m k).Nodup := by
  cases m with
  | zero => simp [enumZeroCoord]
  | succ m => exact (nodup_enumPiLe m k).map (finCons_injective 0)

/-- Key cardinality bound of Lemma 3: `|{N ∈ Π_{≤ k} | N 0 = 0}| ≤ (k + 1) ^ m`. -/
theorem length_enumZeroCoord_le (m k : ℕ) : (enumZeroCoord m k).length ≤ (k + 1) ^ m := by
  cases m with
  | zero => simp [enumZeroCoord]
  | succ m =>
    simp only [enumZeroCoord, List.length_map]
    exact length_enumPiLe_le m k

/-! ### Keyed Arrangement Vectors and Shift-Compatible Total Order -/

/-- An arrangement vector paired with its real sorting key (`Î_t(N)` or `Ĩ_t(n)`). -/
@[ext]
structure KeyedVec (m : ℕ) where
  /-- Sorting key (`Î_t(N)` or `Ĩ_t(n)`). -/
  key : ℝ
  /-- Underlying arrangement vector in `ℕ^{m+1}`. -/
  vec : ArrVec m

/-- Canonical embedding of `KeyedVec m` into `ℝ ×ₗ List ℕ` (key first, then vector coordinates). -/
@[expose]
def keyedVecToLex {m : ℕ} (x : KeyedVec m) : ℝ ×ₗ List ℕ :=
  toLex (x.key, List.ofFn x.vec)

/-- Injectivity of `keyedVecToLex`. -/
theorem keyedVecToLex_injective {m : ℕ} :
    Function.Injective (keyedVecToLex (m := m)) := by
  intro a b h
  have hp : (a.key, List.ofFn a.vec) = (b.key, List.ofFn b.vec) := ofLex_inj.mp h
  have hkey : a.key = b.key := congr_arg Prod.fst hp
  have hvec : a.vec = b.vec := List.ofFn_injective (congr_arg Prod.snd hp)
  exact KeyedVec.ext hkey hvec

/-- Total lexicographic order on `KeyedVec m` (by `.key` first, then lexicographically on `.vec`).
-/
noncomputable instance instLinearOrderKeyedVec (m : ℕ) : LinearOrder (KeyedVec m) :=
  LinearOrder.lift' keyedVecToLex keyedVecToLex_injective

/-- Order characterization for `KeyedVec m` via `keyedVecToLex`. -/
private lemma keyedVec_le_iff {m : ℕ} {a b : KeyedVec m} :
    a ≤ b ↔ keyedVecToLex a ≤ keyedVecToLex b :=
  Iff.rfl

/-- Order on `KeyedVec m` refines the order on real keys. -/
theorem KeyedVec.key_le_of_le {m : ℕ} {a b : KeyedVec m} (h : a ≤ b) : a.key ≤ b.key := by
  have hlex : keyedVecToLex a ≤ keyedVecToLex b := keyedVec_le_iff.mp h
  rw [Prod.Lex.le_iff] at hlex
  rcases hlex with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Shift a `KeyedVec m` by translating its key by `c` and incrementing coordinate `0` (`+ e_0`). -/
def shiftKeyed {m : ℕ} (c : ℝ) (x : KeyedVec m) : KeyedVec m :=
  ⟨x.key + c, x.vec + basisVec 0⟩

/-- Helper: adding `basisVec 0` increments the head of `List.ofFn v` by `1` and leaves the tail
unchanged. -/
private lemma list_ofFn_add_basisVec_zero {m : ℕ} (v : ArrVec m) :
    List.ofFn (v + basisVec 0) = (v 0 + 1) :: List.ofFn (Fin.tail v) := by
  rw [List.ofFn_succ]
  congr 1
  · simp [basisVec_self]
  · congr 1
    ext i
    simp [Fin.tail]

/-- Helper: incrementing the head of a nonempty `List ℕ` preserves lexicographic order. -/
private lemma cons_succ_le_cons_succ {a b : ℕ} {as bs : List ℕ}
    (h : a :: as ≤ b :: bs) : (a + 1) :: as ≤ (b + 1) :: bs := by
  rcases eq_or_lt_of_le h with heq | hlt
  · injection heq with hab has
    subst hab; subst has; exact le_rfl
  · refine le_of_lt ?_
    change List.Lex (· < ·) (a :: as) (b :: bs) at hlt
    change List.Lex (· < ·) ((a + 1) :: as) ((b + 1) :: bs)
    cases hlt with
    | rel hab => exact List.Lex.rel (by omega)
    | cons htail => exact List.Lex.cons htail

/-- Shifting keys by a constant and incrementing coordinate `0` is monotone on `KeyedVec m`. -/
theorem shiftKeyed_mono {m : ℕ} (c : ℝ) {a b : KeyedVec m} (h : a ≤ b) :
    shiftKeyed c a ≤ shiftKeyed c b := by
  rw [keyedVec_le_iff] at h ⊢
  rw [Prod.Lex.le_iff] at h ⊢
  rcases h with hlt | ⟨heq, hvec⟩
  · left
    exact add_lt_add_left hlt c
  · right
    refine ⟨by
      have hkey : a.key = b.key := heq
      simp only [keyedVecToLex, shiftKeyed, ofLex_toLex, hkey], ?_⟩
    simp only [keyedVecToLex, shiftKeyed, ofLex_toLex]
    rw [list_ofFn_add_basisVec_zero, list_ofFn_add_basisVec_zero]
    simp only [keyedVecToLex, ofLex_toLex] at hvec
    rw [List.ofFn_succ, List.ofFn_succ] at hvec
    exact cons_succ_le_cons_succ hvec

/-- `shiftKeyed c` is injective on `KeyedVec m`. -/
theorem shiftKeyed_injective {m : ℕ} (c : ℝ) :
    Function.Injective (shiftKeyed (m := m) c) := by
  intro a b h
  have hkey : a.key + c = b.key + c := congr_arg KeyedVec.key h
  have hvec : a.vec + basisVec 0 = b.vec + basisVec 0 := congr_arg KeyedVec.vec h
  have hvec' : a.vec = b.vec := by
    have := congr_arg (fun v ↦ v - basisVec 0) hvec
    simpa [add_basisVec_sub] using this
  exact KeyedVec.ext (by linarith) hvec'

/-! ### Exact Shift Identities for `Î_t` and `Ĩ_t` -/

/-- Exact backward shift identity for `Î_t`: for `t + 1 < T`,
`Î_t(N + e_0) = Î_{t + 1}(N) + d_{t + 1}`. -/
theorem hatI_add_basisVec_zero {T m : ℕ} (inst : ELSPCInstance T m) {t : ℕ} (ht1 : t + 1 < T)
    (N : ArrVec m) :
    hatI inst t (N + basisVec 0) = hatI inst (t + 1) N + inst.demand ⟨t + 1, ht1⟩ := by
  rw [hatI_eq, hatI_eq, nu_add, nu_basisVec, omega_add, omega_basisVec,
    inst.breakpoints.val_zero, add_zero]
  have hlt : t + 1 < t + 1 + (nu N + 1) := by omega
  rw [cumDemand_succ_left inst.demand hlt ht1]
  have heq : t + 1 + (nu N + 1) = t + 1 + 1 + nu N := by omega
  rw [heq]
  ring

/-- Exact forward shift identity for `Ĩ_t`: for `t < T`,
`Ĩ_{t + 1}(n + e_0) = Ĩ_t(n) - d_t`. -/
theorem tildeI_add_basisVec_zero {T m : ℕ} (inst : ELSPCInstance T m) {t : ℕ} (ht : t < T)
    (n : ArrVec m) :
    tildeI inst (t + 1) (n + basisVec 0) = tildeI inst t n - inst.demand ⟨t, ht⟩ := by
  rw [tildeI_eq, tildeI_eq, nu_add, nu_basisVec, omega_add, omega_basisVec,
    inst.breakpoints.val_zero, add_zero, Nat.add_sub_add_right,
    cumDemand_succ_right inst.demand (Nat.sub_le t (nu n)) ht]
  ring

/-! ### Timed Mapping and Specification Predicate -/

/-- Timed list map charging `c` ticks per element. -/
def timedMap {α β : Type*} (c : ℕ) (f : α → β) : List α → TimeM ℕ (List β)
  | [] => pure []
  | x :: xs => do
      TimeM.tick c
      let ys ← timedMap c f xs
      return f x :: ys

/-- Pure output of `timedMap`. -/
@[simp]
theorem ret_timedMap {α β : Type*} (c : ℕ) (f : α → β) (xs : List α) :
    ⟪timedMap c f xs⟫ = xs.map f := by
  induction xs with
  | nil => simp [timedMap]
  | cons x xs ih => simp [timedMap, ih]

/-- Exact time cost of `timedMap`. -/
@[simp]
theorem time_timedMap {α β : Type*} (c : ℕ) (f : α → β) (xs : List α) :
    (timedMap c f xs).time = c * xs.length := by
  induction xs with
  | nil => simp [timedMap]
  | cons x xs ih =>
    simp [timedMap, ih]
    ring

/-- Specification predicate for a sorted keyed list covering a finite set `S` of arrangement
vectors with key function `keyFn`. -/
structure IsSortedKeyedList {m : ℕ} (S : Finset (ArrVec m)) (keyFn : ArrVec m → ℝ)
    (l : List (KeyedVec m)) : Prop where
  /-- Non-decreasing in the `KeyedVec` linear order (and hence in `.key`). -/
  sorted : l.Pairwise (· ≤ ·)
  /-- No duplicate arrangement vectors. -/
  nodup_vec : (l.map KeyedVec.vec).Nodup
  /-- Keys agree with `keyFn`. -/
  key_eq : ∀ x ∈ l, x.key = keyFn x.vec
  /-- Exact coverage of `S`. -/
  mem_vec_iff : ∀ v : ArrVec m, v ∈ l.map KeyedVec.vec ↔ v ∈ S

/-- A sorted keyed list is sorted in non-decreasing order of real keys. -/
theorem IsSortedKeyedList.sorted_key {m : ℕ} {S : Finset (ArrVec m)} {keyFn : ArrVec m → ℝ}
    {l : List (KeyedVec m)} (h : IsSortedKeyedList S keyFn l) :
    l.Pairwise (fun a b ↦ a.key ≤ b.key) :=
  h.sorted.imp fun hab ↦ KeyedVec.key_le_of_le hab

/-- The length of a sorted keyed list covering `S` equals `S.card`. -/
theorem IsSortedKeyedList.length_eq_card {m : ℕ} {S : Finset (ArrVec m)} {keyFn : ArrVec m → ℝ}
    {l : List (KeyedVec m)} (h : IsSortedKeyedList S keyFn l) :
    l.length = S.card := by
  classical
  have hfin : (l.map KeyedVec.vec).toFinset = S := by
    ext v; simp [h.mem_vec_iff]
  calc l.length = (l.map KeyedVec.vec).length := (List.length_map KeyedVec.vec).symm
    _ = (l.map KeyedVec.vec).toFinset.card := (List.toFinset_card_of_nodup h.nodup_vec).symm
    _ = S.card := by rw [hfin]

/-- Every vector in `S` appears paired with `keyFn v` in `l`. -/
theorem IsSortedKeyedList.mem_of_mem_set {m : ℕ} {S : Finset (ArrVec m)} {keyFn : ArrVec m → ℝ}
    {l : List (KeyedVec m)} (h : IsSortedKeyedList S keyFn l) {v : ArrVec m} (hv : v ∈ S) :
    (⟨keyFn v, v⟩ : KeyedVec m) ∈ l := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((h.mem_vec_iff v).mpr hv)
  have hk : x.key = keyFn x.vec := h.key_eq x hx
  have heq : (⟨keyFn x.vec, x.vec⟩ : KeyedVec m) = x := KeyedVec.ext hk.symm rfl
  rwa [heq]

/-- Helper: `Nat.clog 2 ((T + 1) ^ m) ≤ m * (T + 1)`. -/
private lemma clog2_pow_le (m T : ℕ) : Nat.clog 2 ((T + 1) ^ m) ≤ m * (T + 1) := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  calc (T + 1) ^ m ≤ (2 ^ (T + 1)) ^ m :=
        Nat.pow_le_pow_left (le_of_lt (Nat.lt_two_pow_self)) m
    _ = 2 ^ ((T + 1) * m) := (pow_mul 2 (T + 1) m).symm
    _ = 2 ^ (m * (T + 1)) := by rw [Nat.mul_comm]

/-- Helper: mergeSort on a list of length `≤ (T + 1) ^ m` uses at most `m * (T + 1) ^ (m + 1)`
comparisons. -/
private lemma mergeSort_time_le_pow {α : Type} [LinearOrder α] {xs : List α} {m T : ℕ}
    (hlen : xs.length ≤ (T + 1) ^ m) :
    (mergeSort xs).time ≤ m * (T + 1) ^ (m + 1) := by
  have h1 := mergeSort_time xs
  have h2 : Nat.clog 2 xs.length ≤ m * (T + 1) :=
    (Nat.clog_monotone 2 hlen).trans (clog2_pow_le m T)
  calc (mergeSort xs).time
      ≤ xs.length * Nat.clog 2 xs.length := h1
    _ ≤ (T + 1) ^ m * (m * (T + 1)) := Nat.mul_le_mul hlen h2
    _ = m * (T + 1) ^ (m + 1) := by rw [pow_succ]; ring

/-- Generic shift-and-merge step for `PiLe m (k + 1)` from a sorted keyed list for `PiLe m k`. -/
noncomputable def shiftMergeStep {m : ℕ} (k : ℕ) (shiftConst : ℝ) (keyFn : ArrVec m → ℝ)
    (prev : List (KeyedVec m)) : TimeM ℕ (List (KeyedVec m)) := do
  let shifted ← timedMap (m + 2) (shiftKeyed shiftConst) prev
  let zeroList ← timedMap (m + 2) (fun v ↦ (⟨keyFn v, v⟩ : KeyedVec m)) (enumZeroCoord m (k + 1))
  let zeroSorted ← mergeSort zeroList
  merge shifted zeroSorted

/-- Correctness of `shiftMergeStep`: given a sorted keyed list for `PiLe m k` and a shift identity
`keyFn (v + e_0) = prevKeyFn v + shiftConst`, `shiftMergeStep` produces a sorted keyed list for
`PiLe m (k + 1)`. -/
theorem shiftMergeStep_correct {m : ℕ} {k : ℕ} {shiftConst : ℝ}
    {prevKeyFn keyFn : ArrVec m → ℝ} {prev : List (KeyedVec m)}
    (hprev : IsSortedKeyedList (PiLe m k) prevKeyFn prev)
    (hshift : ∀ v : ArrVec m, keyFn (v + basisVec 0) = prevKeyFn v + shiftConst) :
    IsSortedKeyedList (PiLe m (k + 1)) keyFn ⟪shiftMergeStep k shiftConst keyFn prev⟫ := by
  let shifted : List (KeyedVec m) := prev.map (shiftKeyed shiftConst)
  let zeroList : List (KeyedVec m) :=
    (enumZeroCoord m (k + 1)).map (fun v ↦ (⟨keyFn v, v⟩ : KeyedVec m))
  let zeroSorted : List (KeyedVec m) := ⟪mergeSort zeroList⟫
  have hret : ⟪shiftMergeStep k shiftConst keyFn prev⟫ = ⟪merge shifted zeroSorted⟫ := by
    simp [shiftMergeStep, shifted, zeroList, zeroSorted]
  rw [hret]
  have hsh_sorted : shifted.Pairwise (· ≤ ·) :=
    hprev.sorted.map _ fun _ _ hab ↦ shiftKeyed_mono shiftConst hab
  have hzs_sorted : zeroSorted.Pairwise (· ≤ ·) := mergeSort_sorted zeroList
  have hperm_merge : ⟪merge shifted zeroSorted⟫.Perm (shifted ++ zeroSorted) :=
    merge_perm shifted zeroSorted
  have hperm_zs : zeroSorted.Perm zeroList := mergeSort_perm zeroList
  have hperm : ⟪merge shifted zeroSorted⟫.Perm (shifted ++ zeroList) :=
    hperm_merge.trans (List.Perm.append_left shifted hperm_zs)
  refine ⟨sorted_merge hsh_sorted hzs_sorted, ?_, ?_, ?_⟩
  · -- nodup_vec
    have hperm_vec : (⟪merge shifted zeroSorted⟫.map KeyedVec.vec).Perm
        (shifted.map KeyedVec.vec ++ zeroList.map KeyedVec.vec) := by
      simpa [List.map_append] using hperm.map KeyedVec.vec
    rw [hperm_vec.nodup_iff, List.nodup_append]
    have hsh_vec : shifted.map KeyedVec.vec = (prev.map KeyedVec.vec).map (· + basisVec 0) := by
      simp [shifted, List.map_map, Function.comp_def, shiftKeyed]
    have hzl_vec : zeroList.map KeyedVec.vec = enumZeroCoord m (k + 1) := by
      simp [zeroList, List.map_map, Function.comp_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [hsh_vec]
      refine hprev.nodup_vec.map ?_
      intro u v huv
      have := congr_arg (fun w ↦ w - basisVec 0) huv
      simpa [add_basisVec_sub] using this
    · rw [hzl_vec]
      exact nodup_enumZeroCoord m (k + 1)
    · intro a ha b hb heq
      subst heq
      rw [hsh_vec] at ha
      rw [hzl_vec] at hb
      rcases List.mem_map.mp ha with ⟨v, _, hv⟩
      have h0 : a 0 = 0 := (mem_enumZeroCoord.mp hb).2
      rw [← hv] at h0
      simp only [Pi.add_apply, basisVec_self] at h0
      omega
  · -- key_eq
    intro x hx
    have hx' : x ∈ shifted ++ zeroList := hperm.subset hx
    rcases List.mem_append.mp hx' with hxs | hxz
    · rcases List.mem_map.mp hxs with ⟨y, hy, rfl⟩
      simp only [shiftKeyed]
      rw [hshift y.vec, hprev.key_eq y hy]
    · rcases List.mem_map.mp hxz with ⟨v, _, rfl⟩
      rfl
  · -- mem_vec_iff
    intro v
    have hperm_vec : (⟪merge shifted zeroSorted⟫.map KeyedVec.vec).Perm
        (shifted.map KeyedVec.vec ++ zeroList.map KeyedVec.vec) := by
      simpa [List.map_append] using hperm.map KeyedVec.vec
    rw [hperm_vec.mem_iff, List.mem_append]
    have hsh_vec : shifted.map KeyedVec.vec = (prev.map KeyedVec.vec).map (· + basisVec 0) := by
      simp [shifted, List.map_map, Function.comp_def, shiftKeyed]
    have hzl_vec : zeroList.map KeyedVec.vec = enumZeroCoord m (k + 1) := by
      simp [zeroList, List.map_map, Function.comp_def]
    rw [hsh_vec, hzl_vec, List.mem_map, mem_enumZeroCoord]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨hv, _⟩)
      · rw [mem_PiLe, nu_add, nu_basisVec]
        have hu' : nu u ≤ k := mem_PiLe.mp ((hprev.mem_vec_iff u).mp hu)
        omega
      · exact hv
    · intro hv
      by_cases h0 : v 0 = 0
      · exact Or.inr ⟨hv, h0⟩
      · left
        have h1 : 1 ≤ v 0 := by omega
        refine ⟨v - basisVec 0, (hprev.mem_vec_iff _).mpr ?_, sub_basisVec_add h1⟩
        rw [mem_PiLe]
        have hnu := nu_sub_basisVec_add_one h1
        have hvnu := mem_PiLe.mp hv
        omega

/-- Time bound for a single `shiftMergeStep` when `k + 1 ≤ T` and `prev.length ≤ (T + 1) ^ (m + 1)`.
-/
theorem shiftMergeStep_time_le {m T : ℕ} {k : ℕ} (hk : k + 1 ≤ T) (shiftConst : ℝ)
    (keyFn : ArrVec m → ℝ) {prev : List (KeyedVec m)}
    (hprev_len : prev.length ≤ (T + 1) ^ (m + 1)) :
    (shiftMergeStep k shiftConst keyFn prev).time ≤ (3 * m + 6) * (T + 1) ^ (m + 1) := by
  simp only [shiftMergeStep, time_bind, time_timedMap, ret_timedMap]
  have hz_len : (enumZeroCoord m (k + 1)).length ≤ (T + 1) ^ m :=
    (length_enumZeroCoord_le m (k + 1)).trans (Nat.pow_le_pow_left (by omega) m)
  have hz_len' : (enumZeroCoord m (k + 1)).length ≤ (T + 1) ^ (m + 1) := by
    calc (enumZeroCoord m (k + 1)).length ≤ (T + 1) ^ m := hz_len
      _ = (T + 1) ^ m * 1 := (Nat.mul_one _).symm
      _ ≤ (T + 1) ^ m * (T + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (T + 1) ^ (m + 1) := (pow_succ (T + 1) m).symm
  have hms : (mergeSort ((enumZeroCoord m (k + 1)).map
      (fun v ↦ (⟨keyFn v, v⟩ : KeyedVec m)))).time ≤ m * (T + 1) ^ (m + 1) :=
    mergeSort_time_le_pow (by simpa using hz_len)
  have hmg : (merge (prev.map (shiftKeyed shiftConst))
      ⟪mergeSort ((enumZeroCoord m (k + 1)).map
        (fun v ↦ (⟨keyFn v, v⟩ : KeyedVec m)))⟫).time ≤
      2 * (T + 1) ^ (m + 1) := by
    have h1 := merge_time (prev.map (shiftKeyed shiftConst))
      ⟪mergeSort ((enumZeroCoord m (k + 1)).map (fun v ↦ (⟨keyFn v, v⟩ : KeyedVec m)))⟫
    rw [List.length_map, mergeSort_same_length, List.length_map] at h1
    omega
  have htm1 : (m + 2) * prev.length ≤ (m + 2) * (T + 1) ^ (m + 1) :=
    Nat.mul_le_mul_left (m + 2) hprev_len
  have htm2 : (m + 2) * (enumZeroCoord m (k + 1)).length ≤ (m + 2) * (T + 1) ^ (m + 1) :=
    Nat.mul_le_mul_left (m + 2) hz_len'
  have htot :
      (m + 2) * (T + 1) ^ (m + 1) +
        ((m + 2) * (T + 1) ^ (m + 1) +
          (m * (T + 1) ^ (m + 1) + 2 * (T + 1) ^ (m + 1))) =
      (3 * m + 6) * (T + 1) ^ (m + 1) := by ring
  omega

/-! ### Backward Sorting of `Π̂'_t` by `Î_t` and Forward Sorting of `Π̃'_t` by `Ĩ_t` -/

/-- Auxiliary backward recursion sorting `Π̂'_t` for the last `k` periods `t = T - k, ..., T - 1`.
Returns `(list_at_{T - k}, table)`. -/
noncomputable def sortAllHatAux {T m : ℕ} (inst : ELSPCInstance T m) :
    (k : ℕ) → k ≤ T → TimeM ℕ (List (KeyedVec m) × (ℕ → List (KeyedVec m)))
  | 0, _ => pure ([], fun _ ↦ [])
  | 1, _ => do
      TimeM.tick (m + 2)
      let l : List (KeyedVec m) := [⟨hatI inst (T - 1) 0, 0⟩]
      return (l, fun t ↦ if t = T - 1 then l else [])
  | k + 2, hk => do
      let (prev, tbl) ← sortAllHatAux inst (k + 1) (by omega)
      let t := T - (k + 2)
      let cur ← shiftMergeStep k (inst.demand ⟨t + 1, by omega⟩) (hatI inst t) prev
      return (cur, fun s ↦ if s = t then cur else tbl s)

/-- Lemma 3 algorithm for suffix vectors: produces sorted lists of `Π̂'_t` ordered by `Î_t(N)` for
every `t < T` in `O(T^{m+2})` total time (`main.tex:437-470`). -/
noncomputable def sortAllHat {T m : ℕ} (inst : ELSPCInstance T m) :
    TimeM ℕ (ℕ → List (KeyedVec m)) := do
  let res ← sortAllHatAux inst T le_rfl
  return res.2

/-- Inductive invariant for `sortAllHatAux`: correctness of head list and table, plus time bound. -/
private theorem sortAllHatAux_spec {T m : ℕ} (inst : ELSPCInstance T m) :
    ∀ (k : ℕ) (hk : k ≤ T),
      (1 ≤ k →
        IsSortedKeyedList (hatPiPrime T m (T - k)) (hatI inst (T - k))
          (⟪sortAllHatAux inst k hk⟫.1)) ∧
      (∀ t : ℕ, T - k ≤ t → t < T →
        IsSortedKeyedList (hatPiPrime T m t) (hatI inst t) (⟪sortAllHatAux inst k hk⟫.2 t)) ∧
      (sortAllHatAux inst k hk).time ≤ k * ((3 * m + 6) * (T + 1) ^ (m + 1)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨fun h ↦ by omega, fun t ht1 ht2 ↦ by omega, by simp [sortAllHatAux]⟩
  | succ k ih =>
    intro hk
    cases k with
    | zero =>
      have hbase : IsSortedKeyedList (hatPiPrime T m (T - 1)) (hatI inst (T - 1))
          [⟨hatI inst (T - 1) 0, 0⟩] := by
        refine ⟨by simp, by simp, by simp, fun v ↦ ?_⟩
        simp [hatPiPrime_last]
      refine ⟨fun _ ↦ by simpa [sortAllHatAux] using hbase, fun t ht1 ht2 ↦ ?_, ?_⟩
      · have ht_eq : t = T - 1 := by omega
        subst ht_eq
        simpa [sortAllHatAux] using hbase
      · simp only [sortAllHatAux, time_bind, time_tick, time_pure, add_zero]
        have hpow : 1 ≤ (T + 1) ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
    | succ k =>
      obtain ⟨ih_head, ih_tbl, ih_time⟩ := ih (by omega)
      have hprev_spec : IsSortedKeyedList (PiLe m k) (hatI inst (T - (k + 2) + 1))
          ⟪sortAllHatAux inst (k + 1) (by omega)⟫.1 := by
        have hsub : T - (k + 2) + 1 = T - (k + 1) := by omega
        have hhat : hatPiPrime T m (T - (k + 1)) = PiLe m k := by
          ext N; simp only [mem_hatPiPrime, mem_PiLe]; omega
        rw [hsub, ← hhat]
        exact ih_head (by omega)
      have hcur_spec : IsSortedKeyedList (hatPiPrime T m (T - (k + 2))) (hatI inst (T - (k + 2)))
          ⟪shiftMergeStep k (inst.demand ⟨T - (k + 2) + 1, by omega⟩) (hatI inst (T - (k + 2)))
            ⟪sortAllHatAux inst (k + 1) (by omega)⟫.1⟫ := by
        have hhat : hatPiPrime T m (T - (k + 2)) = PiLe m (k + 1) := by
          ext N; simp only [mem_hatPiPrime, mem_PiLe]; omega
        rw [hhat]
        exact shiftMergeStep_correct hprev_spec (fun v ↦ hatI_add_basisVec_zero inst (by omega) v)
      have hprev_len : ⟪sortAllHatAux inst (k + 1) (by omega)⟫.1.length ≤ (T + 1) ^ (m + 1) := by
        rw [hprev_spec.length_eq_card]
        exact (card_PiLe_le m k).trans (Nat.pow_le_pow_left (by omega) (m + 1))
      have hstep_time :=
        shiftMergeStep_time_le (T := T) (by omega : k + 1 ≤ T)
          (inst.demand ⟨T - (k + 2) + 1, by omega⟩) (hatI inst (T - (k + 2))) hprev_len
      refine ⟨fun _ ↦ by simpa [sortAllHatAux] using hcur_spec, fun t ht1 ht2 ↦ ?_, ?_⟩
      · simp only [sortAllHatAux, ret_bind, ret_pure]
        by_cases ht_eq : t = T - (k + 2)
        · subst ht_eq
          simpa using hcur_spec
        · simp only [ht_eq, ↓reduceIte]
          exact ih_tbl t (by omega) ht2
      · simp only [sortAllHatAux, time_bind, time_pure, add_zero]
        calc (sortAllHatAux inst (k + 1) (by omega)).time +
              (shiftMergeStep k (inst.demand ⟨T - (k + 2) + 1, by omega⟩)
                (hatI inst (T - (k + 2))) ⟪sortAllHatAux inst (k + 1) (by omega)⟫.1).time
            ≤ (k + 1) * ((3 * m + 6) * (T + 1) ^ (m + 1)) +
              (3 * m + 6) * (T + 1) ^ (m + 1) := Nat.add_le_add ih_time hstep_time
          _ = (k + 2) * ((3 * m + 6) * (T + 1) ^ (m + 1)) := by ring

/-- Correctness of `sortAllHat`: for every `t < T`, `⟪sortAllHat inst⟫ t` is a sorted,
duplicate-free keyed list of `Π̂'_t` ordered by `Î_t`. -/
theorem sortAllHat_correct {T m : ℕ} (inst : ELSPCInstance T m) {t : ℕ} (ht : t < T) :
    IsSortedKeyedList (hatPiPrime T m t) (hatI inst t) (⟪sortAllHat inst⟫ t) := by
  have h := (sortAllHatAux_spec inst T le_rfl).2.1 t (by omega) ht
  simpa [sortAllHat] using h

/-- Polynomial time bound for `sortAllHat`: `O(T^{m+2})` for fixed `m`. -/
theorem sortAllHat_time_le {T m : ℕ} (inst : ELSPCInstance T m) :
    (sortAllHat inst).time ≤ (3 * m + 6) * (T + 1) ^ (m + 2) := by
  have h := (sortAllHatAux_spec inst T le_rfl).2.2
  simp only [sortAllHat, time_bind, time_pure, add_zero]
  calc (sortAllHatAux inst T le_rfl).time
      ≤ T * ((3 * m + 6) * (T + 1) ^ (m + 1)) := h
    _ ≤ (T + 1) * ((3 * m + 6) * (T + 1) ^ (m + 1)) := Nat.mul_le_mul_right _ (by omega)
    _ = (3 * m + 6) * (T + 1) ^ (m + 2) := by rw [pow_succ]; ring

/-- Auxiliary forward recursion sorting `Π̃'_t` for the first `k` periods `t = 0, ..., k - 1`.
Returns `(list_at_{k - 1}, table)`. -/
noncomputable def sortAllTildeAux {T m : ℕ} (inst : ELSPCInstance T m) :
    (k : ℕ) → k ≤ T → TimeM ℕ (List (KeyedVec m) × (ℕ → List (KeyedVec m)))
  | 0, _ => pure ([], fun _ ↦ [])
  | 1, _ => do
      TimeM.tick (m + 2)
      let l : List (KeyedVec m) := [⟨tildeI inst 0 0, 0⟩]
      return (l, fun t ↦ if t = 0 then l else [])
  | k + 2, hk => do
      let (prev, tbl) ← sortAllTildeAux inst (k + 1) (by omega)
      let cur ← shiftMergeStep k (-inst.demand ⟨k, by omega⟩) (tildeI inst (k + 1)) prev
      return (cur, fun s ↦ if s = k + 1 then cur else tbl s)

/-- Lemma 3 algorithm for prefix vectors: produces sorted lists of `Π̃'_t` ordered by `Ĩ_t(n)` for
every `t < T` in `O(T^{m+2})` total time (`main.tex:437-470`). -/
noncomputable def sortAllTilde {T m : ℕ} (inst : ELSPCInstance T m) :
    TimeM ℕ (ℕ → List (KeyedVec m)) := do
  let res ← sortAllTildeAux inst T le_rfl
  return res.2

/-- Inductive invariant for `sortAllTildeAux`: correctness of head list and table, plus time bound.
-/
private theorem sortAllTildeAux_spec {T m : ℕ} (inst : ELSPCInstance T m) :
    ∀ (k : ℕ) (hk : k ≤ T),
      (1 ≤ k →
        IsSortedKeyedList (tildePiPrime m (k - 1)) (tildeI inst (k - 1))
          (⟪sortAllTildeAux inst k hk⟫.1)) ∧
      (∀ t : ℕ, t < k →
        IsSortedKeyedList (tildePiPrime m t) (tildeI inst t) (⟪sortAllTildeAux inst k hk⟫.2 t)) ∧
      (sortAllTildeAux inst k hk).time ≤ k * ((3 * m + 6) * (T + 1) ^ (m + 1)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨fun h ↦ by omega, fun t ht ↦ by omega, by simp [sortAllTildeAux]⟩
  | succ k ih =>
    intro hk
    cases k with
    | zero =>
      have hbase : IsSortedKeyedList (tildePiPrime m 0) (tildeI inst 0)
          [⟨tildeI inst 0 0, 0⟩] := by
        refine ⟨by simp, by simp, by simp, fun v ↦ ?_⟩
        simp [tildePiPrime_zero]
      refine ⟨fun _ ↦ by simpa [sortAllTildeAux] using hbase, fun t ht ↦ ?_, ?_⟩
      · have ht_eq : t = 0 := by omega
        subst ht_eq
        simpa [sortAllTildeAux] using hbase
      · simp only [sortAllTildeAux, time_bind, time_tick, time_pure, add_zero]
        have hpow : 1 ≤ (T + 1) ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
    | succ k =>
      obtain ⟨ih_head, ih_tbl, ih_time⟩ := ih (by omega)
      have hprev_spec : IsSortedKeyedList (PiLe m k) (tildeI inst k)
          ⟪sortAllTildeAux inst (k + 1) (by omega)⟫.1 := by
        have htilde : tildePiPrime m k = PiLe m k := by
          ext n; simp only [mem_tildePiPrime, mem_PiLe]
        have h := ih_head (by omega)
        simpa [htilde] using h
      have hcur_spec : IsSortedKeyedList (tildePiPrime m (k + 1)) (tildeI inst (k + 1))
          ⟪shiftMergeStep k (-inst.demand ⟨k, by omega⟩) (tildeI inst (k + 1))
            ⟪sortAllTildeAux inst (k + 1) (by omega)⟫.1⟫ := by
        have htilde : tildePiPrime m (k + 1) = PiLe m (k + 1) := by
          ext n; simp only [mem_tildePiPrime, mem_PiLe]
        rw [htilde]
        exact shiftMergeStep_correct hprev_spec (fun v ↦ by
          rw [tildeI_add_basisVec_zero inst (by omega) v, sub_eq_add_neg])
      have hprev_len : ⟪sortAllTildeAux inst (k + 1) (by omega)⟫.1.length ≤ (T + 1) ^ (m + 1) := by
        rw [hprev_spec.length_eq_card]
        exact (card_PiLe_le m k).trans (Nat.pow_le_pow_left (by omega) (m + 1))
      have hstep_time :=
        shiftMergeStep_time_le (T := T) (by omega : k + 1 ≤ T)
          (-inst.demand ⟨k, by omega⟩) (tildeI inst (k + 1)) hprev_len
      refine ⟨fun _ ↦ by simpa [sortAllTildeAux] using hcur_spec, fun t ht ↦ ?_, ?_⟩
      · simp only [sortAllTildeAux, ret_bind, ret_pure]
        by_cases ht_eq : t = k + 1
        · subst ht_eq
          simpa using hcur_spec
        · simp only [ht_eq, ↓reduceIte]
          exact ih_tbl t (by omega)
      · simp only [sortAllTildeAux, time_bind, time_pure, add_zero]
        calc (sortAllTildeAux inst (k + 1) (by omega)).time +
              (shiftMergeStep k (-inst.demand ⟨k, by omega⟩) (tildeI inst (k + 1))
                ⟪sortAllTildeAux inst (k + 1) (by omega)⟫.1).time
            ≤ (k + 1) * ((3 * m + 6) * (T + 1) ^ (m + 1)) +
              (3 * m + 6) * (T + 1) ^ (m + 1) := Nat.add_le_add ih_time hstep_time
          _ = (k + 2) * ((3 * m + 6) * (T + 1) ^ (m + 1)) := by ring

/-- Correctness of `sortAllTilde`: for every `t < T`, `⟪sortAllTilde inst⟫ t` is a sorted,
duplicate-free keyed list of `Π̃'_t` ordered by `Ĩ_t`. -/
theorem sortAllTilde_correct {T m : ℕ} (inst : ELSPCInstance T m) {t : ℕ} (ht : t < T) :
    IsSortedKeyedList (tildePiPrime m t) (tildeI inst t) (⟪sortAllTilde inst⟫ t) := by
  have h := (sortAllTildeAux_spec inst T le_rfl).2.1 t ht
  simpa [sortAllTilde] using h

/-- Polynomial time bound for `sortAllTilde`: `O(T^{m+2})` for fixed `m`. -/
theorem sortAllTilde_time_le {T m : ℕ} (inst : ELSPCInstance T m) :
    (sortAllTilde inst).time ≤ (3 * m + 6) * (T + 1) ^ (m + 2) := by
  have h := (sortAllTildeAux_spec inst T le_rfl).2.2
  simp only [sortAllTilde, time_bind, time_pure, add_zero]
  calc (sortAllTildeAux inst T le_rfl).time
      ≤ T * ((3 * m + 6) * (T + 1) ^ (m + 1)) := h
    _ ≤ (T + 1) * ((3 * m + 6) * (T + 1) ^ (m + 1)) := Nat.mul_le_mul_right _ (by omega)
    _ = (3 * m + 6) * (T + 1) ^ (m + 2) := by rw [pow_succ]; ring

/-- Combined Lemma 3 sorting pass (Step 2 of Algorithm 1, `main.tex:561-562`): sorts both
`Π̂'_t` (by `Î_t`) and `Π̃'_t` (by `Ĩ_t`) for all `t < T`. -/
noncomputable def sortAllVectors {T m : ℕ} (inst : ELSPCInstance T m) :
    TimeM ℕ ((ℕ → List (KeyedVec m)) × (ℕ → List (KeyedVec m))) := do
  let hatTbl ← sortAllHat inst
  let tildeTbl ← sortAllTilde inst
  return (hatTbl, tildeTbl)

/-- **Lemma 3 (`main.tex:437-439`)**: `sortAllVectors` produces sorted keyed lists of `Π̂'_t` (by
`Î_t`) and `Π̃'_t` (by `Ĩ_t`) for every `t < T`, running in at most
`(6 * m + 12) * (T + 1) ^ (m + 2)` steps. -/
theorem lemma3_sorting {T m : ℕ} (inst : ELSPCInstance T m) :
    (∀ t : ℕ, t < T →
      IsSortedKeyedList (hatPiPrime T m t) (hatI inst t) (⟪sortAllVectors inst⟫.1 t)) ∧
    (∀ t : ℕ, t < T →
      IsSortedKeyedList (tildePiPrime m t) (tildeI inst t) (⟪sortAllVectors inst⟫.2 t)) ∧
    (sortAllVectors inst).time ≤ (6 * m + 12) * (T + 1) ^ (m + 2) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · simpa [sortAllVectors] using sortAllHat_correct inst ht
  · simpa [sortAllVectors] using sortAllTilde_correct inst ht
  · simp only [sortAllVectors, time_bind, time_pure, add_zero]
    have h1 := sortAllHat_time_le inst
    have h2 := sortAllTilde_time_le inst
    linarith

/-- Asymptotic `O(T^{m+2})` statement of **Lemma 3 (`main.tex:437-439`)**: for fixed `m` and any
family of instances indexed by horizon `T`, the total sorting time is `O(T^{m+2})`. -/
theorem lemma3_sorting_isBigO (m : ℕ) (inst : (T : ℕ) → ELSPCInstance T m) :
    (fun T : ℕ ↦ ((sortAllVectors (inst T)).time : ℝ)) =O[Filter.atTop]
      (fun T : ℕ ↦ (T : ℝ) ^ (m + 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨((6 * m + 12) * 2 ^ (m + 2) : ℝ), ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨1, fun T hT ↦ ?_⟩
  have hle : ((sortAllVectors (inst T)).time : ℝ) ≤
      ((6 * m + 12 : ℕ) : ℝ) * ((T + 1 : ℕ) : ℝ) ^ (m + 2) := by
    exact_mod_cast (lemma3_sorting (inst T)).2.2
  have hT1 : ((T + 1 : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hpow : ((T + 1 : ℕ) : ℝ) ^ (m + 2) ≤ (2 : ℝ) ^ (m + 2) * (T : ℝ) ^ (m + 2) := by
    calc ((T + 1 : ℕ) : ℝ) ^ (m + 2)
        ≤ (2 * (T : ℝ)) ^ (m + 2) := by gcongr
      _ = (2 : ℝ) ^ (m + 2) * (T : ℝ) ^ (m + 2) := mul_pow 2 (T : ℝ) (m + 2)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  calc ((sortAllVectors (inst T)).time : ℝ)
      ≤ ((6 * m + 12 : ℕ) : ℝ) * ((T + 1 : ℕ) : ℝ) ^ (m + 2) := hle
    _ ≤ ((6 * m + 12 : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 2) * (T : ℝ) ^ (m + 2)) := by gcongr
    _ = ((6 * m + 12) * 2 ^ (m + 2) : ℝ) * (T : ℝ) ^ (m + 2) := by push_cast; ring

end Papers.arxiv_2403_16314
