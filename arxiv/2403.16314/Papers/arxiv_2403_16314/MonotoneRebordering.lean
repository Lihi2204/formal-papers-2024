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

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2403_16314.Defs
public import Papers.arxiv_2403_16314.DynamicProgram
public import Papers.arxiv_2403_16314.Dominance
public import Papers.arxiv_2403_16314.MonotoneDeque
public import Papers.arxiv_2403_16314.VectorSorting

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.1 Multi-Bucket Monotonic Rebordering

This module formalizes Section 5.1 (*Monotonic rebordering*, `main.tex:472-545`) from Kleitos
Papadopoulos, *"A Novel exact algorithm for economic lot-sizing with piecewise linear production
costs"* (`arXiv:2403.16314`), built atop the `O(1)`-amortized balanced and monotonic deques in
`Papers.arxiv_2403_16314.MonotoneDeque`.

## Cost model

Every deque operation, monotone-queue update, bucket transfer, piece-minimum query, and Eq. (18)
evaluation is explicitly ticked in `Cslib.Algorithms.Lean.TimeM ℕ`. The global sweep potential
`sweepPot = ∑ ℓ : Fin (m + 1), (35 * (ℓ + 1) * |qHat ℓ| + 4 * pot(qHat ℓ) + monoPot(qOpt ℓ))`
proves that for a fixed period `t`, sweeping all `n ∈ Π̃'_t` across all `m + 1` piece buckets
takes at most `60 * (m + 1) * (|Π̂'_t| + |Π̃'_t|) ≤ 120 * (m + 1) * (T + 1) ^ (m + 1)` ticks
(`O(T^{m+1})` for fixed `m`).

## Main definitions

* `Papers.arxiv_2403_16314.BucketState`, `sweepPot`, `concatBuckets`, `bucketWindow`:
  multi-bucket state across all `m + 1` production pieces (`ℓ ∈ Fin (m + 1)`).
* `Papers.arxiv_2403_16314.initBucketState`, `reborderStep`, `sweepFixedT`: Section 5.1
  initialization, downward rebordering pass, and full fixed-`t` sweep in `TimeM ℕ`.
* `Papers.arxiv_2403_16314.FullBucketInv`: exact partition and sliding-window invariant at
  border offset `a`.

## Main results

* `Papers.arxiv_2403_16314.sweepFixedT_correct`: exact Eq. (18) correctness of `sweepFixedT`
  for all `u < t` (and invariance for `t ≤ u`).
* `Papers.arxiv_2403_16314.sweepFixedT_time_le`, `sweepFixedT_time_le_pow`: `O(T^{m+1})`
  amortized running-time bound per period `t`.
-/

public section

namespace Papers.arxiv_2403_16314

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

/-! ### Multi-Bucket State and Structural Concatenation Lemmas -/

/-- State of the `m + 1` piece buckets (`qHat ℓ` holding suffix vectors in piece `ℓ`, and `qOpt ℓ`
holding the monotonic minimum deque for `G_{t, ℓ}` over bucket `ℓ`). -/
structure BucketState (m : ℕ) where
  /-- Sorted bucket deques `Q̂_ℓ` (`ℓ ∈ Fin (m + 1)`). -/
  qHat : Fin (m + 1) → BalDeque (KeyedVec m)
  /-- Monotonic minimum deques `Q*_ℓ` (`ℓ ∈ Fin (m + 1)`). -/
  qOpt : Fin (m + 1) → BalDeque (ℝ × WithTop ℝ)

/-- Global sweep potential `∑ ℓ, (35 * (ℓ + 1) * |Q̂_ℓ| + 4 * pot(Q̂_ℓ) + monoPot(Q*_ℓ))`. -/
def sweepPot {m : ℕ} (st : BucketState m) : ℕ :=
  ∑ ℓ : Fin (m + 1),
    (35 * (ℓ.val + 1) * (st.qHat ℓ).size + 4 * (st.qHat ℓ).pot + monoPot (st.qOpt ℓ))

/-- Concatenation of bucket `qHat` lists from index `0` up to `k` (`k ≤ m + 1`). -/
def concatBucketsAux {m : ℕ} (qHat : Fin (m + 1) → BalDeque (KeyedVec m)) :
    (k : ℕ) → k ≤ m + 1 → List (KeyedVec m)
  | 0, _ => []
  | k + 1, hk => concatBucketsAux qHat k (by omega) ++ (qHat ⟨k, hk⟩).toList

/-- Concatenation of all `m + 1` buckets `Q̂_0 ++ Q̂_1 ++ ... ++ Q̂_m`. -/
def concatBuckets {m : ℕ} (st : BucketState m) : List (KeyedVec m) :=
  concatBucketsAux st.qHat (m + 1) le_rfl

/-- Window of `(key, gVal ℓ vec)` pairs corresponding to bucket `ℓ`. -/
def bucketWindow {m : ℕ} (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ) (ℓ : Fin (m + 1))
    (q : BalDeque (KeyedVec m)) : List (ℝ × WithTop ℝ) :=
  q.toList.map fun x ↦ (x.key, gVal ℓ x.vec)

/-- Helper: updating two adjacent buckets `idx` and `idx + 1` while keeping their concatenation
equal preserves `concatBucketsAux` at every `k ≠ idx + 1`. -/
private lemma concatBucketsAux_update_adj {m : ℕ} (qHat qHat' : Fin (m + 1) → BalDeque (KeyedVec m))
    {idx : ℕ} (hidx : idx < m)
    (heq_other : ∀ j : Fin (m + 1), j.val ≠ idx → j.val ≠ idx + 1 →
      (qHat' j).toList = (qHat j).toList)
    (heq_pair : (qHat' ⟨idx, by omega⟩).toList ++ (qHat' ⟨idx + 1, by omega⟩).toList =
      (qHat ⟨idx, by omega⟩).toList ++ (qHat ⟨idx + 1, by omega⟩).toList) :
    ∀ (k : ℕ) (hk : k ≤ m + 1), k ≠ idx + 1 →
      concatBucketsAux qHat' k hk = concatBucketsAux qHat k hk := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hne
    cases k with
    | zero => rfl
    | succ k' =>
      by_cases hk2 : k' = idx + 1
      · subst hk2
        have hstep1 : concatBucketsAux qHat' (idx + 2) hk =
            concatBucketsAux qHat' idx (by omega) ++
              ((qHat' ⟨idx, by omega⟩).toList ++ (qHat' ⟨idx + 1, by omega⟩).toList) := by
          simp only [concatBucketsAux, List.append_assoc]
        have hstep2 : concatBucketsAux qHat (idx + 2) hk =
            concatBucketsAux qHat idx (by omega) ++
              ((qHat ⟨idx, by omega⟩).toList ++ (qHat ⟨idx + 1, by omega⟩).toList) := by
          simp only [concatBucketsAux, List.append_assoc]
        rw [hstep1, hstep2, heq_pair, ih idx (by omega) (by omega) (by omega)]
      · have hk1 : k' ≠ idx := by omega
        have hstep1 : concatBucketsAux qHat' (k' + 1) hk =
            concatBucketsAux qHat' k' (by omega) ++ (qHat' ⟨k', hk⟩).toList := rfl
        have hstep2 : concatBucketsAux qHat (k' + 1) hk =
            concatBucketsAux qHat k' (by omega) ++ (qHat ⟨k', hk⟩).toList := rfl
        rw [hstep1, hstep2, ih k' (by omega) (by omega) hk2,
          heq_other ⟨k', hk⟩ hk1 hk2]

/-- Helper: updating only bucket `0` preserves `concatBuckets` up to the prefix change at `0`. -/
private lemma concatBucketsAux_update_zero {m : ℕ}
    (qHat qHat' : Fin (m + 1) → BalDeque (KeyedVec m))
    (heq_pos : ∀ j : Fin (m + 1), j.val ≠ 0 → (qHat' j).toList = (qHat j).toList)
    (dropped : List (KeyedVec m))
    (h0 : (qHat ⟨0, Nat.zero_lt_succ m⟩).toList =
      dropped ++ (qHat' ⟨0, Nat.zero_lt_succ m⟩).toList) :
    ∀ (k : ℕ) (hk : k ≤ m + 1), 1 ≤ k →
      concatBucketsAux qHat k hk = dropped ++ concatBucketsAux qHat' k hk := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro hk _
    cases k with
    | zero =>
      simp only [concatBucketsAux, List.nil_append]
      exact h0
    | succ k' =>
      have h1 : concatBucketsAux qHat (k' + 2) hk =
          concatBucketsAux qHat (k' + 1) (by omega) ++ (qHat ⟨k' + 1, hk⟩).toList := rfl
      have h2 : concatBucketsAux qHat' (k' + 2) hk =
          concatBucketsAux qHat' (k' + 1) (by omega) ++ (qHat' ⟨k' + 1, hk⟩).toList := rfl
      rw [h1, h2, ih (by omega) (by omega), heq_pos ⟨k' + 1, hk⟩ (by simp), List.append_assoc]

/-- Helper: membership in `concatBucketsAux qHat k hk`. -/
private lemma mem_concatBucketsAux {m : ℕ} (qHat : Fin (m + 1) → BalDeque (KeyedVec m)) :
    ∀ (k : ℕ) (hk : k ≤ m + 1) (x : KeyedVec m),
      x ∈ concatBucketsAux qHat k hk ↔
        ∃ j : Fin (m + 1), j.val < k ∧ x ∈ (qHat j).toList := by
  intro k
  induction k with
  | zero => intro _ x; simp [concatBucketsAux]
  | succ k ih =>
    intro hk x
    simp only [concatBucketsAux, List.mem_append, ih (by omega)]
    constructor
    · rintro (⟨j, hj, hmem⟩ | hmem)
      · exact ⟨j, by omega, hmem⟩
      · exact ⟨⟨k, hk⟩, by simp, hmem⟩
    · rintro ⟨j, hj, hmem⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact Or.inl ⟨j, hlt, hmem⟩
      · right
        have hj' : j = ⟨k, hk⟩ := Fin.ext heq
        rwa [← hj']

/-- Membership characterization for `concatBuckets st`. -/
theorem mem_concatBuckets {m : ℕ} (st : BucketState m) (x : KeyedVec m) :
    x ∈ concatBuckets st ↔ ∃ ℓ : Fin (m + 1), x ∈ (st.qHat ℓ).toList := by
  rw [concatBuckets, mem_concatBucketsAux]
  exact ⟨fun ⟨ℓ, _, h⟩ ↦ ⟨ℓ, h⟩, fun ⟨ℓ, h⟩ ↦ ⟨ℓ, ℓ.isLt, h⟩⟩

/-- Helper: every `qHat ℓ` is a contiguous sublist of `concatBucketsAux`. -/
private lemma sublist_concatBucketsAux {m : ℕ} (qHat : Fin (m + 1) → BalDeque (KeyedVec m)) :
    ∀ (k : ℕ) (hk : k ≤ m + 1) (ℓ : Fin (m + 1)), ℓ.val < k →
      List.Sublist (qHat ℓ).toList (concatBucketsAux qHat k hk) := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro hk ℓ hℓ
    simp only [concatBucketsAux]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hℓ with hlt | heq
    · exact (ih (by omega) ℓ hlt).trans (List.sublist_append_left _ _)
    · have hfeq : ℓ = ⟨k, hk⟩ := Fin.ext heq
      rw [hfeq]
      exact List.sublist_append_right _ _

/-- Helper: every bucket `qHat ℓ` is a sublist of `concatBuckets st`. -/
private lemma sublist_concatBuckets {m : ℕ} (st : BucketState m) (ℓ : Fin (m + 1)) :
    List.Sublist (st.qHat ℓ).toList (concatBuckets st) :=
  sublist_concatBucketsAux st.qHat (m + 1) le_rfl ℓ ℓ.isLt

/-- Helper: every bucket inherits key-sortedness from `hatList`. -/
private lemma bucket_sorted_key {m : ℕ} {hatList : List (KeyedVec m)}
    (hhat : hatList.Pairwise (fun a b ↦ a.key ≤ b.key))
    {st : BucketState m} {discarded : List (KeyedVec m)}
    (hpart : discarded ++ concatBuckets st = hatList) (ℓ : Fin (m + 1)) :
    (st.qHat ℓ).toList.Pairwise (fun a b ↦ a.key ≤ b.key) := by
  have hsub1 : List.Sublist (concatBuckets st) hatList := by
    rw [← hpart]; exact List.sublist_append_right _ _
  exact hhat.sublist ((sublist_concatBuckets st ℓ).trans hsub1)

/-- Helper: every element of bucket `ℓ₁` precedes every element of bucket `ℓ₂` when `ℓ₁ < ℓ₂`. -/
private lemma bucket_key_le_of_lt {m : ℕ} {hatList : List (KeyedVec m)}
    (hhat : hatList.Pairwise (fun a b ↦ a.key ≤ b.key))
    {st : BucketState m} {discarded : List (KeyedVec m)}
    (hpart : discarded ++ concatBuckets st = hatList)
    {ℓ₁ ℓ₂ : Fin (m + 1)} (hlt : ℓ₁.val < ℓ₂.val)
    {x y : KeyedVec m} (hx : x ∈ (st.qHat ℓ₁).toList) (hy : y ∈ (st.qHat ℓ₂).toList) :
    x.key ≤ y.key := by
  have hpw : (concatBuckets st).Pairwise (fun a b ↦ a.key ≤ b.key) := by
    rw [← hpart] at hhat
    exact hhat.sublist (List.sublist_append_right _ _)
  have haux : ∀ (k : ℕ) (hk : k ≤ m + 1),
      (concatBucketsAux st.qHat k hk).Pairwise (fun a b ↦ a.key ≤ b.key) →
      ℓ₂.val < k → x.key ≤ y.key := by
    intro k
    induction k with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro hk hpwk hℓ2
      simp only [concatBucketsAux, List.pairwise_append] at hpwk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hℓ2 with hlt2 | heq2
      · exact ih (by omega) hpwk.1 hlt2
      · have hfeq : ℓ₂ = ⟨k, hk⟩ := Fin.ext heq2
        rw [hfeq] at hy
        have hxmem : x ∈ concatBucketsAux st.qHat k (by omega) :=
          (mem_concatBucketsAux st.qHat k (by omega) x).mpr ⟨ℓ₁, by omega, hx⟩
        exact hpwk.2.2 x hxmem y hy
  exact haux (m + 1) le_rfl hpw ℓ₂.isLt

/-! ### Bucket Initialization and Downward Rebordering -/

/-- Load all elements of `hatList` into the top bucket `Fin.last m` (and its monotone deque). -/
noncomputable def loadTopLoop {m : ℕ} (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ) :
    List (KeyedVec m) → BalDeque (KeyedVec m) → BalDeque (ℝ × WithTop ℝ) →
      TimeM ℕ (BalDeque (KeyedVec m) × BalDeque (ℝ × WithTop ℝ))
  | [], qh, qo => pure (qh, qo)
  | x :: xs, qh, qo => do
      let qh1 ← qh.pushBack x
      let qo1 ← pushBackMono qo (x.key, gVal (Fin.last m) x.vec)
      loadTopLoop gVal xs qh1 qo1

/-- Initialize `BucketState` with all of `hatList` placed into the top bucket `Fin.last m`. -/
noncomputable def initBucketState {m : ℕ} (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ)
    (hatList : List (KeyedVec m)) : TimeM ℕ (BucketState m) := do
  let (qhTop, qoTop) ← loadTopLoop gVal hatList BalDeque.empty BalDeque.empty
  return ⟨fun ℓ ↦ if ℓ = Fin.last m then qhTop else BalDeque.empty,
    fun ℓ ↦ if ℓ = Fin.last m then qoTop else BalDeque.empty⟩

/-- Specification and potential-bounded time of `loadTopLoop`. -/
private theorem loadTopLoop_spec {m : ℕ} (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ)
    (xs : List (KeyedVec m)) (qh : BalDeque (KeyedVec m)) (qo : BalDeque (ℝ × WithTop ℝ))
    (hsorted : (qh.toList ++ xs).Pairwise (fun a b ↦ a.key ≤ b.key))
    (hinv : MonoDequeInv (bucketWindow gVal (Fin.last m) qh) qo) :
    ⟪loadTopLoop gVal xs qh qo⟫.1.toList = qh.toList ++ xs ∧
    MonoDequeInv (bucketWindow gVal (Fin.last m) ⟪loadTopLoop gVal xs qh qo⟫.1)
      ⟪loadTopLoop gVal xs qh qo⟫.2 ∧
    (loadTopLoop gVal xs qh qo).time +
      (35 * (m + 1) * ⟪loadTopLoop gVal xs qh qo⟫.1.size +
        4 * ⟪loadTopLoop gVal xs qh qo⟫.1.pot +
        monoPot ⟪loadTopLoop gVal xs qh qo⟫.2) ≤
      (35 * (m + 1) * qh.size + 4 * qh.pot + monoPot qo) +
      (35 * (m + 1) + 25) * xs.length := by
  induction xs generalizing qh qo with
  | nil =>
    simp [loadTopLoop, hinv]
  | cons x xs ih =>
    let qh1 := ⟪qh.pushBack x⟫
    let qo1 := ⟪pushBackMono qo (x.key, gVal (Fin.last m) x.vec)⟫
    have hkey : ∀ w ∈ bucketWindow gVal (Fin.last m) qh, w.1 ≤ x.key := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨y, hy, rfl⟩
      rw [List.pairwise_append] at hsorted
      exact hsorted.2.2 y hy x (List.mem_cons_self ..)
    have hmono1 := pushBackMono_spec (x := (x.key, gVal (Fin.last m) x.vec)) hinv hkey
    have hwin1 : bucketWindow gVal (Fin.last m) qh1 =
        bucketWindow gVal (Fin.last m) qh ++ [(x.key, gVal (Fin.last m) x.vec)] := by
      simp [bucketWindow, qh1]
    have hinv1 : MonoDequeInv (bucketWindow gVal (Fin.last m) qh1) qo1 := by
      rw [hwin1]; exact hmono1.1
    have hsorted1 : (qh1.toList ++ xs).Pairwise (fun a b ↦ a.key ≤ b.key) := by
      have : qh1.toList ++ xs = qh.toList ++ x :: xs := by
        simp [qh1, List.append_assoc]
      rw [this]; exact hsorted
    obtain ⟨hto, hinv', htime⟩ := ih qh1 qo1 hsorted1 hinv1
    have hpush_am := BalDeque.pushBack_amortized qh x
    refine ⟨?_, ?_, ?_⟩
    · simp only [loadTopLoop, ret_bind]
      rw [hto]; simp [qh1, List.append_assoc]
    · simpa [loadTopLoop] using hinv'
    · simp only [loadTopLoop, time_bind, ret_bind, List.length_cons]
      have hsz1 : qh1.size = qh.size + 1 := BalDeque.size_pushBack qh x
      have hmul : (35 * (m + 1) + 25) * (xs.length + 1) =
          (35 * (m + 1) + 25) * xs.length + (35 * (m + 1) + 25) := by ring
      have hmul2 : 35 * (m + 1) * (qh.pushBack x).ret.size =
          35 * (m + 1) * qh.size + 35 * (m + 1) := by
        rw [show (qh.pushBack x).ret.size = qh.size + 1 from hsz1]; ring
      have hm2 := hmono1.2
      simp only [qh1, qo1] at htime
      omega

/-- Helper: `concatBuckets` of `initBucketState` equals `hatList`. -/
private lemma concatBucketsAux_init {m : ℕ} (qhTop : BalDeque (KeyedVec m)) :
    ∀ (k : ℕ) (hk : k ≤ m + 1),
      concatBucketsAux (fun ℓ ↦ if ℓ = Fin.last m then qhTop else BalDeque.empty) k hk =
        if k = m + 1 then qhTop.toList else [] := by
  intro k
  induction k with
  | zero => intro _; simp [concatBucketsAux]
  | succ k ih =>
    intro hk
    simp only [concatBucketsAux, ih (by omega), show k ≠ m + 1 by omega, ↓reduceIte,
      List.nil_append]
    by_cases hkm : k = m
    · subst k
      have hlast : (⟨m, hk⟩ : Fin (m + 1)) = Fin.last m := rfl
      simp [hlast]
    · have hne : (⟨k, hk⟩ : Fin (m + 1)) ≠ Fin.last m := fun h ↦
        hkm (congr_arg Fin.val h)
      simp [hne, hkm]

/-- Specification and potential-bounded time of `initBucketState`. -/
theorem initBucketState_spec {m : ℕ} (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ)
    (hatList : List (KeyedVec m)) (hsorted : hatList.Pairwise (fun a b ↦ a.key ≤ b.key)) :
    concatBuckets ⟪initBucketState gVal hatList⟫ = hatList ∧
    (∀ ℓ : Fin (m + 1), ℓ ≠ Fin.last m → (⟪initBucketState gVal hatList⟫.qHat ℓ).toList = []) ∧
    (∀ ℓ : Fin (m + 1),
      MonoDequeInv (bucketWindow gVal ℓ (⟪initBucketState gVal hatList⟫.qHat ℓ))
        (⟪initBucketState gVal hatList⟫.qOpt ℓ)) ∧
    (initBucketState gVal hatList).time + sweepPot ⟪initBucketState gVal hatList⟫ ≤
      (35 * (m + 1) + 25) * hatList.length := by
  have hload := loadTopLoop_spec gVal hatList BalDeque.empty BalDeque.empty (by simpa using hsorted)
    (by simpa [bucketWindow] using monoDequeInv_empty)
  obtain ⟨hto, hinvTop, htime⟩ := hload
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [initBucketState, ret_bind, ret_pure, concatBuckets,
      concatBucketsAux_init, ↓reduceIte]
    simpa using hto
  · intro ℓ hne
    simp [initBucketState, hne]
  · intro ℓ
    by_cases hℓ : ℓ = Fin.last m
    · subst hℓ; simpa [initBucketState] using hinvTop
    · simp only [initBucketState, ret_bind, ret_pure, hℓ, ↓reduceIte, bucketWindow,
        BalDeque.toList_empty, List.map_nil]
      exact monoDequeInv_empty
  · simp only [initBucketState, time_bind, time_pure, add_zero, ret_bind, ret_pure, sweepPot]
    have hsum : (∑ ℓ : Fin (m + 1),
        (35 * (ℓ.val + 1) * (if ℓ = Fin.last m then ⟪loadTopLoop gVal hatList BalDeque.empty
            BalDeque.empty⟫.1 else BalDeque.empty).size +
          4 * (if ℓ = Fin.last m then ⟪loadTopLoop gVal hatList BalDeque.empty
            BalDeque.empty⟫.1 else BalDeque.empty).pot +
          monoPot (if ℓ = Fin.last m then ⟪loadTopLoop gVal hatList BalDeque.empty
            BalDeque.empty⟫.2 else BalDeque.empty))) =
        35 * (m + 1) * ⟪loadTopLoop gVal hatList BalDeque.empty BalDeque.empty⟫.1.size +
        4 * ⟪loadTopLoop gVal hatList BalDeque.empty BalDeque.empty⟫.1.pot +
        monoPot ⟪loadTopLoop gVal hatList BalDeque.empty BalDeque.empty⟫.2 := by
      rw [Finset.sum_eq_single (Fin.last m)]
      · simp
      · intro b _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    simpa using htime

/-- Transfer loop for bucket `ℓ > 0`: pops every element `x` from the front of `qSrc` with
`x.key ≤ border`, pushing it onto the back of `qDst` and `qDstOpt`. -/
noncomputable def transferToLower {m : ℕ} (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ)
    (dstIdx : Fin (m + 1)) (border : ℝ)
    (qSrc qDst : BalDeque (KeyedVec m)) (qDstOpt : BalDeque (ℝ × WithTop ℝ)) :
    TimeM ℕ (BalDeque (KeyedVec m) × BalDeque (KeyedVec m) × BalDeque (ℝ × WithTop ℝ)) :=
  let step := qSrc.popFrontIf (fun x ↦ decide (x.key ≤ border))
  match _h : step.ret with
  | (some x, qSrc1) =>
      let push1 := qDst.pushBack x
      let push2 := pushBackMono qDstOpt (x.key, gVal dstIdx x.vec)
      let rest := transferToLower gVal dstIdx border qSrc1 push1.ret push2.ret
      ⟨rest.ret, step.time + push1.time + push2.time + rest.time⟩
  | (none, qSrc1) => ⟨(qSrc1, qDst, qDstOpt), step.time⟩
termination_by qSrc.size
decreasing_by
  have h1 : step.ret.1 = some x := by rw [_h]
  have h2 : step.ret.2 = qSrc1 := by rw [_h]
  have hsz := (BalDeque.popFrontIf_spec (fun x : KeyedVec m ↦ decide (x.key ≤ border)) qSrc).1 x h1
  rw [h2] at hsz
  omega

/-- Specification and potential-bounded time of `transferToLower`. -/
private theorem transferToLower_spec {m : ℕ} (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ)
    (dstIdx : Fin (m + 1)) (border : ℝ)
    (qSrc qDst : BalDeque (KeyedVec m)) (qDstOpt : BalDeque (ℝ × WithTop ℝ))
    (hsorted : (qDst.toList ++ qSrc.toList).Pairwise (fun a b ↦ a.key ≤ b.key))
    (hinvDst : MonoDequeInv (bucketWindow gVal dstIdx qDst) qDstOpt) :
    ∃ moved : List (KeyedVec m),
      qSrc.toList = moved ++ ⟪transferToLower gVal dstIdx border qSrc qDst qDstOpt⟫.1.toList ∧
      ⟪transferToLower gVal dstIdx border qSrc qDst qDstOpt⟫.2.1.toList = qDst.toList ++ moved ∧
      (∀ x ∈ moved, x.key ≤ border) ∧
      (∀ x ∈ ⟪transferToLower gVal dstIdx border qSrc qDst qDstOpt⟫.1.toList, border < x.key) ∧
      MonoDequeInv
        (bucketWindow gVal dstIdx ⟪transferToLower gVal dstIdx border qSrc qDst qDstOpt⟫.2.1)
        ⟪transferToLower gVal dstIdx border qSrc qDst qDstOpt⟫.2.2 ∧
      (transferToLower gVal dstIdx border qSrc qDst qDstOpt).time +
        (35 * (dstIdx.val + 2) * ⟪transferToLower gVal dstIdx border qSrc qDst qDstOpt⟫.1.size +
          4 * ⟪transferToLower gVal dstIdx border qSrc qDst qDstOpt⟫.1.pot +
          35 * (dstIdx.val + 1) * ⟪transferToLower gVal dstIdx border qSrc qDst qDstOpt⟫.2.1.size +
          4 * ⟪transferToLower gVal dstIdx border qSrc qDst qDstOpt⟫.2.1.pot +
          monoPot ⟪transferToLower gVal dstIdx border qSrc qDst qDstOpt⟫.2.2) ≤
        (35 * (dstIdx.val + 2) * qSrc.size + 4 * qSrc.pot +
          35 * (dstIdx.val + 1) * qDst.size + 4 * qDst.pot + monoPot qDstOpt) + 5 := by
  induction hn : qSrc.size using Nat.strong_induction_on generalizing qSrc qDst qDstOpt with
  | ind n ih =>
    let step := qSrc.popFrontIf (fun x ↦ decide (x.key ≤ border))
    have hspec := BalDeque.popFrontIf_spec (fun x : KeyedVec m ↦ decide (x.key ≤ border)) qSrc
    cases hret : step.ret with
    | mk opt qSrc1 =>
      have h1 : step.ret.1 = opt := by rw [hret]
      have h2 : step.ret.2 = qSrc1 := by rw [hret]
      cases opt with
      | none =>
        have htr : transferToLower gVal dstIdx border qSrc qDst qDstOpt =
            TimeM.mk (qSrc1, qDst, qDstOpt) step.time := by
          conv_lhs => rw [transferToLower]
          change (match _h : step.ret with
            | (some x, qSrc1) =>
                let push1 := qDst.pushBack x
                let push2 := pushBackMono qDstOpt (x.key, gVal dstIdx x.vec)
                let rest := transferToLower gVal dstIdx border qSrc1 push1.ret push2.ret
                TimeM.mk rest.ret (step.time + push1.time + push2.time + rest.time)
            | (none, qSrc1) => TimeM.mk (qSrc1, qDst, qDstOpt) step.time) = _
          split <;> simp_all
        rw [htr]
        obtain ⟨hto, hhead, ham⟩ := hspec.2 h1
        rw [h2] at hto ham
        refine ⟨[], ?_, by simp, by simp, ?_, hinvDst, ?_⟩
        · simp [hto]
        · intro x hx
          rw [hto] at hx
          have hpw : qSrc.toList.Pairwise (fun a b ↦ a.key ≤ b.key) :=
            hsorted.sublist (List.sublist_append_right _ _)
          cases hql : qSrc.toList with
          | nil => simp [hql] at hx
          | cons hd tl =>
            have hfalse := hhead hd tl hql
            simp only [decide_eq_false_iff_not, not_le] at hfalse
            rw [hql] at hx hpw
            rcases List.mem_cons.mp hx with rfl | htl
            · exact hfalse
            · rw [List.pairwise_cons] at hpw
              exact lt_of_lt_of_le hfalse (hpw.1 x htl)
        · have hsz : qSrc1.size = qSrc.size := by
            rw [← BalDeque.length_toList, hto, BalDeque.length_toList]
          have hst : step.time = (qSrc.popFrontIf (fun x ↦ decide (x.key ≤ border))).time := rfl
          dsimp only
          rw [hsz, ← hn]
          omega
      | some y =>
        let push1 := qDst.pushBack y
        let push2 := pushBackMono qDstOpt (y.key, gVal dstIdx y.vec)
        let rest := transferToLower gVal dstIdx border qSrc1 push1.ret push2.ret
        have htr : transferToLower gVal dstIdx border qSrc qDst qDstOpt =
            TimeM.mk rest.ret (step.time + push1.time + push2.time + rest.time) := by
          conv_lhs => rw [transferToLower]
          change (match _h : step.ret with
            | (some x, qSrc1) =>
                let push1 := qDst.pushBack x
                let push2 := pushBackMono qDstOpt (x.key, gVal dstIdx x.vec)
                let rest := transferToLower gVal dstIdx border qSrc1 push1.ret push2.ret
                TimeM.mk rest.ret (step.time + push1.time + push2.time + rest.time)
            | (none, qSrc1) => TimeM.mk (qSrc1, qDst, qDstOpt) step.time) = _
          split
          · rename_i x' qSrc1' heq'
            rw [hret] at heq'
            injection heq' with hopt' hq'
            injection hopt' with hxy'
            subst hxy'; subst hq'
            rfl
          · rename_i qSrc1' heq'
            rw [hret] at heq'
            exact absurd heq' (by simp)
        rw [htr]
        obtain ⟨hpy, hto, hsz, ham⟩ := hspec.1 y h1
        rw [h2] at hto hsz ham
        have hyb : y.key ≤ border := by simpa using hpy
        have hkey : ∀ w ∈ bucketWindow gVal dstIdx qDst, w.1 ≤ y.key := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
          rw [hto, List.pairwise_append] at hsorted
          exact hsorted.2.2 z hz y (List.mem_cons_self ..)
        have hmono1 := pushBackMono_spec (x := (y.key, gVal dstIdx y.vec)) hinvDst hkey
        have hwin1 : bucketWindow gVal dstIdx push1.ret =
            bucketWindow gVal dstIdx qDst ++ [(y.key, gVal dstIdx y.vec)] := by
          simp [bucketWindow, push1]
        have hinvDst1 : MonoDequeInv (bucketWindow gVal dstIdx push1.ret) push2.ret := by
          rw [hwin1]; exact hmono1.1
        have hsorted1 : (push1.ret.toList ++ qSrc1.toList).Pairwise (fun a b ↦ a.key ≤ b.key) := by
          have heq : push1.ret.toList ++ qSrc1.toList = qDst.toList ++ qSrc.toList := by
            simp [push1, hto, List.append_assoc]
          rw [heq]; exact hsorted
        obtain ⟨moved1, hsrc1, hdst1, hmv1, hrem1, hinv', htime1⟩ :=
          ih qSrc1.size (by omega) qSrc1 push1.ret push2.ret hsorted1 hinvDst1 rfl
        have hpush_am := BalDeque.pushBack_amortized qDst y
        have hszDst1 : push1.ret.size = qDst.size + 1 := BalDeque.size_pushBack qDst y
        refine ⟨y :: moved1, ?_, ?_, ?_, hrem1, hinv', ?_⟩
        · rw [hto, hsrc1]; rfl
        · rw [hdst1]; simp [push1, List.append_assoc]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hm
          · exact hyb
          · exact hmv1 x hm
        · have hm2 := hmono1.2
          have hst : step.time = (qSrc.popFrontIf (fun x ↦ decide (x.key ≤ border))).time := rfl
          have hp1t : push1.time = (qDst.pushBack y).time := rfl
          have hp2t : push2.time = (pushBackMono qDstOpt (y.key, gVal dstIdx y.vec)).time := rfl
          have hmul_s : 35 * (dstIdx.val + 2) * qSrc.size =
              35 * (dstIdx.val + 2) * qSrc1.size + 35 * (dstIdx.val + 2) := by
            rw [← hsz]; ring
          have hmul_d : 35 * (dstIdx.val + 1) * push1.ret.size =
              35 * (dstIdx.val + 1) * qDst.size + 35 * (dstIdx.val + 1) := by
            rw [hszDst1]; ring
          dsimp only
          rw [← hn]
          simp only [push1, push2, rest] at hmul_d htime1 hp1t hp2t ⊢
          omega

/-- Discard loop for bucket `0`: pops every element `x` from the front of `q0` with
`x.key ≤ border`. -/
noncomputable def discardFromZero {m : ℕ} (border : ℝ) (q0 : BalDeque (KeyedVec m)) :
    TimeM ℕ (BalDeque (KeyedVec m)) :=
  let step := q0.popFrontIf (fun x ↦ decide (x.key ≤ border))
  match _h : step.ret with
  | (some _y, q1) =>
      let rest := discardFromZero border q1
      ⟨rest.ret, step.time + rest.time⟩
  | (none, q1) => ⟨q1, step.time⟩
termination_by q0.size
decreasing_by
  have h1 : step.ret.1 = some _y := by rw [_h]
  have h2 : step.ret.2 = q1 := by rw [_h]
  have hsz := (BalDeque.popFrontIf_spec (fun x : KeyedVec m ↦ decide (x.key ≤ border)) q0).1 _y h1
  rw [h2] at hsz
  omega

/-- Specification and potential-bounded time of `discardFromZero`. -/
private theorem discardFromZero_spec {m : ℕ} (border : ℝ) (q0 : BalDeque (KeyedVec m))
    (hsorted : q0.toList.Pairwise (fun a b ↦ a.key ≤ b.key)) :
    ∃ dropped : List (KeyedVec m),
      q0.toList = dropped ++ ⟪discardFromZero border q0⟫.toList ∧
      (∀ x ∈ dropped, x.key ≤ border) ∧
      (∀ x ∈ ⟪discardFromZero border q0⟫.toList, border < x.key) ∧
      (discardFromZero border q0).time +
        (35 * 1 * ⟪discardFromZero border q0⟫.size + 4 * ⟪discardFromZero border q0⟫.pot) ≤
        (35 * 1 * q0.size + 4 * q0.pot) + 5 := by
  induction hn : q0.size using Nat.strong_induction_on generalizing q0 with
  | ind n ih =>
    let step := q0.popFrontIf (fun x ↦ decide (x.key ≤ border))
    have hspec := BalDeque.popFrontIf_spec (fun x : KeyedVec m ↦ decide (x.key ≤ border)) q0
    cases hret : step.ret with
    | mk opt q1 =>
      have h1 : step.ret.1 = opt := by rw [hret]
      have h2 : step.ret.2 = q1 := by rw [hret]
      cases opt with
      | none =>
        have hdis : discardFromZero border q0 = TimeM.mk q1 step.time := by
          conv_lhs => rw [discardFromZero]
          change (match _h : step.ret with
            | (some _, q1) =>
                TimeM.mk (discardFromZero border q1).ret
                  (step.time + (discardFromZero border q1).time)
            | (none, q1) => TimeM.mk q1 step.time) = _
          split <;> simp_all
        rw [hdis]
        obtain ⟨hto, hhead, ham⟩ := hspec.2 h1
        rw [h2] at hto ham
        refine ⟨[], ?_, by simp, ?_, ?_⟩
        · simp [hto]
        · intro x hx
          rw [hto] at hx
          cases hql : q0.toList with
          | nil => simp [hql] at hx
          | cons hd tl =>
            have hfalse := hhead hd tl hql
            simp only [decide_eq_false_iff_not, not_le] at hfalse
            rw [hql] at hx hsorted
            rcases List.mem_cons.mp hx with rfl | htl
            · exact hfalse
            · rw [List.pairwise_cons] at hsorted
              exact lt_of_lt_of_le hfalse (hsorted.1 x htl)
        · have hsz : q1.size = q0.size := by
            rw [← BalDeque.length_toList, hto, BalDeque.length_toList]
          have hst : step.time = (q0.popFrontIf (fun x ↦ decide (x.key ≤ border))).time := rfl
          dsimp only
          rw [hsz, ← hn]
          omega
      | some y =>
        have hdis : discardFromZero border q0 =
            TimeM.mk (discardFromZero border q1).ret
              (step.time + (discardFromZero border q1).time) := by
          conv_lhs => rw [discardFromZero]
          change (match _h : step.ret with
            | (some _, q1) =>
                TimeM.mk (discardFromZero border q1).ret
                  (step.time + (discardFromZero border q1).time)
            | (none, q1) => TimeM.mk q1 step.time) = _
          split <;> simp_all
        rw [hdis]
        obtain ⟨hpy, hto, hsz, ham⟩ := hspec.1 y h1
        rw [h2] at hto hsz ham
        have hyb : y.key ≤ border := by simpa using hpy
        have hsorted1 : q1.toList.Pairwise (fun a b ↦ a.key ≤ b.key) := by
          rw [hto, List.pairwise_cons] at hsorted; exact hsorted.2
        obtain ⟨dropped1, hto1, hdrop1, hrem1, htime1⟩ := ih q1.size (by omega) q1 hsorted1 rfl
        refine ⟨y :: dropped1, ?_, ?_, hrem1, ?_⟩
        · rw [hto, hto1]; rfl
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hd
          · exact hyb
          · exact hdrop1 x hd
        · have hst : step.time = (q0.popFrontIf (fun x ↦ decide (x.key ≤ border))).time := rfl
          dsimp only
          rw [← hn]
          omega

/-- Reborder a single bucket index `k` (`k ≤ m`) at offset `a`, looping downward from `k` to `0`. -/
noncomputable def reborderDown {m : ℕ} (B : Breakpoints m)
    (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ) (a : ℝ) :
    (k : ℕ) → k ≤ m → BucketState m → TimeM ℕ (BucketState m)
  | 0, _, st => do
      let idx0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
      let border := B.val idx0 + a
      let q0' ← discardFromZero border (st.qHat idx0)
      let qo0' ← popFrontLe border (st.qOpt idx0)
      return ⟨Function.update st.qHat idx0 q0', Function.update st.qOpt idx0 qo0'⟩
  | k + 1, hk, st => do
      let srcIdx : Fin (m + 1) := ⟨k + 1, by omega⟩
      let dstIdx : Fin (m + 1) := ⟨k, by omega⟩
      let border := B.val srcIdx + a
      let (qSrc', qDst', qDstOpt') ←
        transferToLower gVal dstIdx border (st.qHat srcIdx) (st.qHat dstIdx) (st.qOpt dstIdx)
      let qSrcOpt' ← popFrontLe border (st.qOpt srcIdx)
      let st1 : BucketState m :=
        { qHat := Function.update (Function.update st.qHat srcIdx qSrc') dstIdx qDst'
          qOpt := Function.update (Function.update st.qOpt srcIdx qSrcOpt') dstIdx qDstOpt' }
      reborderDown B gVal a k (by omega) st1

/-- One complete monotonic rebordering step at border offset `a` (`main.tex:506-525`): sweeps
buckets from `ℓ = m` down to `ℓ = 0`. -/
noncomputable def reborderStep {m : ℕ} (B : Breakpoints m)
    (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ) (a : ℝ) (st : BucketState m) :
    TimeM ℕ (BucketState m) :=
  reborderDown B gVal a m le_rfl st

/-- Complete bucket invariant at offset `a`. -/
structure FullBucketInv {m : ℕ} (B : Breakpoints m)
    (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ) (hatList : List (KeyedVec m))
    (a : ℝ) (st : BucketState m) : Prop where
  /-- Exact partition of `hatList` into discarded prefix and bucket concatenation. -/
  exists_discarded : ∃ discarded : List (KeyedVec m),
    discarded ++ concatBuckets st = hatList ∧
    ∀ x ∈ discarded, x.key ≤ B.val 0 + a
  /-- Every bucket element lies strictly above the lower border and at most the upper border. -/
  in_bounds : ∀ (ℓ : Fin (m + 1)) (x : KeyedVec m), x ∈ (st.qHat ℓ).toList →
    B.val ℓ + a < x.key ∧ (x.key : WithTop ℝ) ≤ B.upper ℓ + (a : WithTop ℝ)
  /-- Each bucket's monotone deque maintains its sliding-window minimum invariant. -/
  mono_inv : ∀ ℓ : Fin (m + 1), MonoDequeInv (bucketWindow gVal ℓ (st.qHat ℓ)) (st.qOpt ℓ)

/-- Partial invariant during `reborderDown B gVal a k hk st`. -/
private structure PartialBucketInv {m : ℕ} (B : Breakpoints m)
    (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ) (hatList : List (KeyedVec m))
    (a : ℝ) (k : ℕ) (st : BucketState m) : Prop where
  exists_discarded : ∃ discarded : List (KeyedVec m),
    discarded ++ concatBuckets st = hatList ∧
    ∀ x ∈ discarded, x.key ≤ B.val 0 + a
  upper_le : ∀ (ℓ : Fin (m + 1)) (x : KeyedVec m), x ∈ (st.qHat ℓ).toList →
    (x.key : WithTop ℝ) ≤ B.upper ℓ + (a : WithTop ℝ)
  lower_gt : ∀ (ℓ : Fin (m + 1)) (x : KeyedVec m), k < ℓ.val → x ∈ (st.qHat ℓ).toList →
    B.val ℓ + a < x.key
  mono_inv : ∀ ℓ : Fin (m + 1), MonoDequeInv (bucketWindow gVal ℓ (st.qHat ℓ)) (st.qOpt ℓ)

/-- Helper: `sweepPot` change when updating a single index `i`. -/
private lemma sweepPot_update_one {m : ℕ} (st : BucketState m) (i : Fin (m + 1))
    (qh' : BalDeque (KeyedVec m)) (qo' : BalDeque (ℝ × WithTop ℝ)) :
    sweepPot ⟨Function.update st.qHat i qh', Function.update st.qOpt i qo'⟩ +
      (35 * (i.val + 1) * (st.qHat i).size + 4 * (st.qHat i).pot + monoPot (st.qOpt i)) =
    sweepPot st + (35 * (i.val + 1) * qh'.size + 4 * qh'.pot + monoPot qo') := by
  classical
  unfold sweepPot
  let f : Fin (m + 1) → ℕ := fun ℓ ↦
    35 * (ℓ.val + 1) * (st.qHat ℓ).size + 4 * (st.qHat ℓ).pot + monoPot (st.qOpt ℓ)
  let g : Fin (m + 1) → ℕ := fun ℓ ↦
    35 * (ℓ.val + 1) * (Function.update st.qHat i qh' ℓ).size +
      4 * (Function.update st.qHat i qh' ℓ).pot +
      monoPot (Function.update st.qOpt i qo' ℓ)
  change (∑ ℓ : Fin (m + 1), g ℓ) + f i = (∑ ℓ : Fin (m + 1), f ℓ) + _
  rw [← Finset.add_sum_erase _ g (Finset.mem_univ i),
    ← Finset.add_sum_erase _ f (Finset.mem_univ i)]
  have hcongr : ∑ ℓ ∈ Finset.univ.erase i, g ℓ = ∑ ℓ ∈ Finset.univ.erase i, f ℓ := by
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hne : ℓ ≠ i := (Finset.mem_erase.mp hℓ).1
    simp [f, g, hne]
  have hgi : g i = 35 * (i.val + 1) * qh'.size + 4 * qh'.pot + monoPot qo' := by
    simp [g]
  rw [hcongr, hgi]
  ring

/-- Helper: `sweepPot` change when updating two distinct indices `i ≠ j`. -/
private lemma sweepPot_update_two {m : ℕ} (st : BucketState m) {i j : Fin (m + 1)} (hne : i ≠ j)
    (qhi' qhj' : BalDeque (KeyedVec m)) (qoi' qoj' : BalDeque (ℝ × WithTop ℝ)) :
    sweepPot ⟨Function.update (Function.update st.qHat i qhi') j qhj',
        Function.update (Function.update st.qOpt i qoi') j qoj'⟩ +
      (35 * (i.val + 1) * (st.qHat i).size + 4 * (st.qHat i).pot + monoPot (st.qOpt i) +
        (35 * (j.val + 1) * (st.qHat j).size + 4 * (st.qHat j).pot + monoPot (st.qOpt j))) =
    sweepPot st +
      (35 * (i.val + 1) * qhi'.size + 4 * qhi'.pot + monoPot qoi' +
        (35 * (j.val + 1) * qhj'.size + 4 * qhj'.pot + monoPot qoj')) := by
  let st1 : BucketState m := ⟨Function.update st.qHat i qhi', Function.update st.qOpt i qoi'⟩
  have h1 := sweepPot_update_one st i qhi' qoi'
  have h2 := sweepPot_update_one st1 j qhj' qoj'
  have hst1_j_hat : st1.qHat j = st.qHat j := by simp [st1, hne.symm]
  have hst1_j_opt : st1.qOpt j = st.qOpt j := by simp [st1, hne.symm]
  rw [hst1_j_hat, hst1_j_opt] at h2
  change sweepPot st1 + _ = _ at h1
  change sweepPot ⟨Function.update st1.qHat j qhj', Function.update st1.qOpt j qoj'⟩ + _ = _
  omega

/-- Inductive correctness and amortized time bound (`10 * (k + 1)`) for `reborderDown`. -/
private theorem reborderDown_spec {m : ℕ} (B : Breakpoints m)
    (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ) {hatList : List (KeyedVec m)}
    (hhat : hatList.Pairwise (fun a b ↦ a.key ≤ b.key)) (a : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m) (st : BucketState m),
      PartialBucketInv B gVal hatList a k st →
      FullBucketInv B gVal hatList a ⟪reborderDown B gVal a k hk st⟫ ∧
      (reborderDown B gVal a k hk st).time + sweepPot ⟪reborderDown B gVal a k hk st⟫ ≤
        sweepPot st + 10 * (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro hk st hinv
    let idx0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    let border := B.val idx0 + a
    obtain ⟨disc, hpart, hdisc⟩ := hinv.exists_discarded
    have hsorted0 : (st.qHat idx0).toList.Pairwise (fun x y ↦ x.key ≤ y.key) :=
      bucket_sorted_key hhat hpart idx0
    obtain ⟨dropped, hto0, hdrop_le, hrem_gt, htime_d⟩ :=
      discardFromZero_spec border (st.qHat idx0) hsorted0
    let q0' := ⟪discardFromZero border (st.qHat idx0)⟫
    have hwin0_split : bucketWindow gVal idx0 (st.qHat idx0) =
        (dropped.map fun x ↦ (x.key, gVal idx0 x.vec)) ++ bucketWindow gVal idx0 q0' := by
      simp [bucketWindow, hto0, q0']
    have hwin0_sorted : ((dropped.map fun x ↦ (x.key, gVal idx0 x.vec)) ++
        bucketWindow gVal idx0 q0').Pairwise (fun x y ↦ x.1 ≤ y.1) := by
      rw [← hwin0_split, bucketWindow]
      exact hsorted0.map _ fun _ _ h ↦ h
    have hpop0 := popFrontLe_spec hwin0_sorted
      (fun w hw ↦ by rcases List.mem_map.mp hw with ⟨x, hx, rfl⟩; exact hdrop_le x hx)
      (fun w hw ↦ by rcases List.mem_map.mp hw with ⟨x, hx, rfl⟩; exact hrem_gt x hx)
      (by rw [← hwin0_split]; exact hinv.mono_inv idx0)
    let qo0' := ⟪popFrontLe border (st.qOpt idx0)⟫
    let st' : BucketState m :=
      ⟨Function.update st.qHat idx0 q0', Function.update st.qOpt idx0 qo0'⟩
    have hret : ⟪reborderDown B gVal a 0 hk st⟫ = st' := by
      simp [reborderDown, st', q0', qo0', idx0, border]
    rw [hret]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · refine ⟨disc ++ dropped, ?_, ?_⟩
      · have h0_eq : (st.qHat ⟨0, Nat.zero_lt_succ m⟩).toList =
            dropped ++ (st'.qHat ⟨0, Nat.zero_lt_succ m⟩).toList := by
          have : st'.qHat idx0 = q0' := by simp [st']
          change (st.qHat idx0).toList = dropped ++ (st'.qHat idx0).toList
          rw [this]; exact hto0
        have hc := concatBucketsAux_update_zero st.qHat st'.qHat
          (fun j hj ↦ by
            have hne : j ≠ idx0 := fun h ↦ hj (congr_arg Fin.val h)
            simp [st', hne])
          dropped h0_eq (m + 1) le_rfl (by omega)
        change disc ++ dropped ++ concatBucketsAux st'.qHat (m + 1) le_rfl = hatList
        rw [List.append_assoc, ← hc]
        exact hpart
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hdisc x h1
        · exact hdrop_le x h2
    · intro ℓ x hx
      by_cases hℓ : ℓ = idx0
      · subst hℓ
        simp only [st', Function.update_self] at hx
        refine ⟨hrem_gt x hx, hinv.upper_le idx0 x ?_⟩
        rw [hto0]; exact List.mem_append_right _ hx
      · simp only [st', Function.update_of_ne hℓ] at hx
        have hpos : 0 < ℓ.val := by
          have : ℓ.val ≠ 0 := fun h ↦ hℓ (Fin.ext h)
          omega
        exact ⟨hinv.lower_gt ℓ x hpos hx, hinv.upper_le ℓ x hx⟩
    · intro ℓ
      by_cases hℓ : ℓ = idx0
      · subst hℓ; simpa [st', q0', qo0'] using hpop0.1
      · simpa [st', hℓ] using hinv.mono_inv ℓ
    · have hpot_eq := sweepPot_update_one st idx0 q0' qo0'
      have hpop_am := hpop0.2
      have ht_eq : (reborderDown B gVal a 0 hk st).time =
          (discardFromZero border (st.qHat idx0)).time +
          (popFrontLe border (st.qOpt idx0)).time := by
        simp [reborderDown, idx0, border]
      rw [ht_eq]
      have hi0 : idx0.val + 1 = 1 := rfl
      rw [hi0] at hpot_eq
      change (discardFromZero border (st.qHat idx0)).time +
        (35 * 1 * q0'.size + 4 * q0'.pot) ≤ _ at htime_d
      change (popFrontLe border (st.qOpt idx0)).time + monoPot qo0' ≤ _ at hpop_am
      change sweepPot st' + _ = _ at hpot_eq
      omega
  | succ k ih =>
    intro hk st hinv
    let srcIdx : Fin (m + 1) := ⟨k + 1, by omega⟩
    let dstIdx : Fin (m + 1) := ⟨k, by omega⟩
    have hne : srcIdx ≠ dstIdx := fun h ↦ by
      have := congr_arg Fin.val h; simp [srcIdx, dstIdx] at this
    let border := B.val srcIdx + a
    obtain ⟨disc, hpart, hdisc⟩ := hinv.exists_discarded
    have hpair_sorted : ((st.qHat dstIdx).toList ++ (st.qHat srcIdx).toList).Pairwise
        (fun x y ↦ x.key ≤ y.key) := by
      rw [List.pairwise_append]
      exact ⟨bucket_sorted_key hhat hpart dstIdx, bucket_sorted_key hhat hpart srcIdx,
        fun x hx y hy ↦ bucket_key_le_of_lt hhat hpart (by simp [dstIdx, srcIdx]) hx hy⟩
    obtain ⟨moved, hsrc_eq, hdst_eq, hmv_le, hrem_gt, hinv_dst', htime_tr⟩ :=
      transferToLower_spec gVal dstIdx border (st.qHat srcIdx) (st.qHat dstIdx) (st.qOpt dstIdx)
        hpair_sorted (hinv.mono_inv dstIdx)
    let tr := transferToLower gVal dstIdx border (st.qHat srcIdx) (st.qHat dstIdx) (st.qOpt dstIdx)
    let qSrc' := ⟪tr⟫.1
    let qDst' := ⟪tr⟫.2.1
    let qDstOpt' := ⟪tr⟫.2.2
    have hsorted_src : (st.qHat srcIdx).toList.Pairwise (fun x y ↦ x.key ≤ y.key) :=
      bucket_sorted_key hhat hpart srcIdx
    have hwin_src_split : bucketWindow gVal srcIdx (st.qHat srcIdx) =
        (moved.map fun x ↦ (x.key, gVal srcIdx x.vec)) ++ bucketWindow gVal srcIdx qSrc' := by
      simp [bucketWindow, hsrc_eq, qSrc', tr]
    have hwin_src_sorted : ((moved.map fun x ↦ (x.key, gVal srcIdx x.vec)) ++
        bucketWindow gVal srcIdx qSrc').Pairwise (fun x y ↦ x.1 ≤ y.1) := by
      rw [← hwin_src_split, bucketWindow]
      exact hsorted_src.map _ fun _ _ h ↦ h
    have hpop_src := popFrontLe_spec hwin_src_sorted
      (fun w hw ↦ by rcases List.mem_map.mp hw with ⟨x, hx, rfl⟩; exact hmv_le x hx)
      (fun w hw ↦ by rcases List.mem_map.mp hw with ⟨x, hx, rfl⟩; exact hrem_gt x hx)
      (by rw [← hwin_src_split]; exact hinv.mono_inv srcIdx)
    let qSrcOpt' := ⟪popFrontLe border (st.qOpt srcIdx)⟫
    let st1 : BucketState m :=
      { qHat := Function.update (Function.update st.qHat srcIdx qSrc') dstIdx qDst'
        qOpt := Function.update (Function.update st.qOpt srcIdx qSrcOpt') dstIdx qDstOpt' }
    have hinv1 : PartialBucketInv B gVal hatList a k st1 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine ⟨disc, ?_, hdisc⟩
        have hcat := concatBucketsAux_update_adj st.qHat st1.qHat (idx := k) (by omega)
          (fun j hj1 hj2 ↦ by
            have h1 : j ≠ dstIdx := fun h ↦ hj1 (congr_arg Fin.val h)
            have h2 : j ≠ srcIdx := fun h ↦ hj2 (congr_arg Fin.val h)
            simp [st1, h1, h2])
          (by
            have hd_eq : (st1.qHat dstIdx).toList = (st.qHat dstIdx).toList ++ moved := by
              simpa [st1, qDst', tr] using hdst_eq
            have hs_eq : (st1.qHat srcIdx).toList = qSrc'.toList := by
              simp [st1, hne]
            change (st1.qHat dstIdx).toList ++ (st1.qHat srcIdx).toList =
              (st.qHat dstIdx).toList ++ (st.qHat srcIdx).toList
            rw [hd_eq, hs_eq, List.append_assoc, ← hsrc_eq])
          (m + 1) le_rfl (by omega)
        change disc ++ concatBucketsAux st1.qHat (m + 1) le_rfl = hatList
        rw [hcat]; exact hpart
      · intro ℓ x hx
        by_cases h1 : ℓ = dstIdx
        · subst h1
          simp only [st1, Function.update_self] at hx
          rw [show qDst'.toList = (st.qHat dstIdx).toList ++ moved from hdst_eq] at hx
          rcases List.mem_append.mp hx with h_old | h_mv
          · exact hinv.upper_le dstIdx x h_old
          · have hup : B.upper dstIdx = (B.val srcIdx : WithTop ℝ) :=
              B.upper_eq_coe (by simp [dstIdx]; omega)
            rw [hup, ← WithTop.coe_add, WithTop.coe_le_coe]
            exact hmv_le x h_mv
        · by_cases h2 : ℓ = srcIdx
          · subst h2
            simp only [st1, Function.update_of_ne hne, Function.update_self] at hx
            exact hinv.upper_le srcIdx x (by rw [hsrc_eq]; exact List.mem_append_right _ hx)
          · simp only [st1, Function.update_of_ne h1, Function.update_of_ne h2] at hx
            exact hinv.upper_le ℓ x hx
      · intro ℓ x hℓgt hx
        by_cases h2 : ℓ = srcIdx
        · subst h2
          simp only [st1, Function.update_of_ne hne, Function.update_self] at hx
          exact hrem_gt x hx
        · have h1 : ℓ ≠ dstIdx := fun h ↦ by
            have := congr_arg Fin.val h; simp [dstIdx] at this; omega
          simp only [st1, Function.update_of_ne h1, Function.update_of_ne h2] at hx
          have hgt' : k + 1 < ℓ.val := by
            have : ℓ.val ≠ k + 1 := fun h ↦ h2 (Fin.ext h)
            omega
          exact hinv.lower_gt ℓ x hgt' hx
      · intro ℓ
        by_cases h1 : ℓ = dstIdx
        · subst h1; simpa [st1, qDst', qDstOpt', tr] using hinv_dst'
        · by_cases h2 : ℓ = srcIdx
          · subst h2; simpa [st1, hne, qSrc', qSrcOpt', tr] using hpop_src.1
          · simp only [st1, Function.update_of_ne h1, Function.update_of_ne h2]
            exact hinv.mono_inv ℓ
    obtain ⟨hfull, htime_rec⟩ := ih (by omega) st1 hinv1
    have hpot_eq := sweepPot_update_two st hne qSrc' qDst' qSrcOpt' qDstOpt'
    have hpop_am := hpop_src.2
    refine ⟨by simpa [reborderDown, st1, qSrc', qDst', qDstOpt', qSrcOpt', tr, srcIdx, dstIdx,
      border] using hfull, ?_⟩
    have ht_eq : (reborderDown B gVal a (k + 1) hk st).time =
        tr.time + (popFrontLe border (st.qOpt srcIdx)).time +
        (reborderDown B gVal a k (by omega) st1).time := by
      simp only [reborderDown, time_bind, st1, qSrc', qDst', qDstOpt', qSrcOpt', tr,
        srcIdx, dstIdx, border]
      ring
    have hr_eq : ⟪reborderDown B gVal a (k + 1) hk st⟫ =
        ⟪reborderDown B gVal a k (by omega) st1⟫ := by
      simp [reborderDown, st1, qSrc', qDst', qDstOpt', qSrcOpt', tr, srcIdx, dstIdx, border]
    rw [ht_eq, hr_eq]
    have hpot_st1 : tr.time + (popFrontLe border (st.qOpt srcIdx)).time + sweepPot st1 ≤
        sweepPot st + 10 := by
      have hsval : srcIdx.val + 1 = dstIdx.val + 2 := by simp [srcIdx, dstIdx]
      rw [hsval] at hpot_eq
      change tr.time + (35 * (dstIdx.val + 2) * qSrc'.size + 4 * qSrc'.pot +
        35 * (dstIdx.val + 1) * qDst'.size + 4 * qDst'.pot + monoPot qDstOpt') ≤ _ at htime_tr
      change (popFrontLe border (st.qOpt srcIdx)).time + monoPot qSrcOpt' ≤ _ at hpop_am
      change sweepPot st1 + _ = _ at hpot_eq
      omega
    omega

/-- Helper: `FullBucketInv` at `a₁` implies `PartialBucketInv` at any `a₂ ≥ a₁`. -/
private lemma fullBucketInv_to_partial {m : ℕ} {B : Breakpoints m}
    {gVal : Fin (m + 1) → ArrVec m → WithTop ℝ} {hatList : List (KeyedVec m)}
    {a₁ a₂ : ℝ} (hle : a₁ ≤ a₂) {st : BucketState m}
    (hfull : FullBucketInv B gVal hatList a₁ st) :
    PartialBucketInv B gVal hatList a₂ m st := by
  obtain ⟨disc, hpart, hdisc⟩ := hfull.exists_discarded
  refine ⟨⟨disc, hpart, fun x hx ↦ (hdisc x hx).trans (by linarith)⟩, ?_,
    fun ℓ _ hgt _ ↦ by have := ℓ.isLt; omega, hfull.mono_inv⟩
  intro ℓ x hx
  have hup := (hfull.in_bounds ℓ x hx).2
  have hle' : (a₁ : WithTop ℝ) ≤ (a₂ : WithTop ℝ) := WithTop.coe_le_coe.mpr hle
  exact hup.trans (add_le_add_right hle' _)

/-- Helper: `initBucketState` satisfies `PartialBucketInv` at any initial offset `a`. -/
private lemma initBucketState_partial {m : ℕ} (B : Breakpoints m)
    (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ) {hatList : List (KeyedVec m)}
    (hhat : hatList.Pairwise (fun a b ↦ a.key ≤ b.key)) (a : ℝ) :
    PartialBucketInv B gVal hatList a m ⟪initBucketState gVal hatList⟫ := by
  obtain ⟨hcat, hempty, hmono, _⟩ := initBucketState_spec gVal hatList hhat
  refine ⟨⟨[], by simpa using hcat, by simp⟩, ?_, fun ℓ _ hgt _ ↦ by have := ℓ.isLt; omega, hmono⟩
  intro ℓ x hx
  by_cases hℓ : ℓ = Fin.last m
  · subst hℓ
    rw [B.upper_eq_top (by simp)]
    simp
  · rw [hempty ℓ hℓ] at hx
    simp at hx

/-- Under `FullBucketInv`, bucket `ℓ` contains precisely the vectors of `VSet inst (t - ν(n)) t ℓ n`
when `a = Ĩ_t(n) - d_t`. -/
theorem FullBucketInv.listInf_eq_VSet_inf {T m : ℕ} (inst : ELSPLInstance T m) {t : ℕ}
    (ht : t < T) {gVal : Fin (m + 1) → ArrVec m → WithTop ℝ} {hatList : List (KeyedVec m)}
    (hhat : IsSortedKeyedList (hatPiPrime T m t) (hatI inst.toELSPCInstance t) hatList)
    {n : ArrVec m} {st : BucketState m}
    (hfull : FullBucketInv inst.breakpoints gVal hatList
      (tildeI inst.toELSPCInstance t n - inst.demand ⟨t, ht⟩) st)
    (ℓ : Fin (m + 1)) :
    listInf Prod.snd (bucketWindow gVal ℓ (st.qHat ℓ)) =
      (VSet inst (t - nu n) t ℓ n).inf (gVal ℓ) := by
  classical
  have hoff : omega inst.breakpoints n - cumDemand inst.demand (t - nu n) (t + 1) =
      tildeI inst.toELSPCInstance t n - inst.demand ⟨t, ht⟩ :=
    borderOffset_eq_tildeI_sub inst.toELSPCInstance ht n
  obtain ⟨disc, hpart, hdisc⟩ := hfull.exists_discarded
  apply le_antisymm
  · refine Finset.le_inf fun N hN ↦ ?_
    have hmem := mem_VSet_border_iff.mp hN
    rw [hoff] at hmem
    have hxin : (⟨hatI inst.toELSPCInstance t N, N⟩ : KeyedVec m) ∈ hatList :=
      hhat.mem_of_mem_set hmem.1
    rw [← hpart, List.mem_append] at hxin
    rcases hxin with hxdisc | hxcat
    · exfalso
      have h1 := hdisc _ hxdisc
      have h2 := hmem.2.1
      have hb0 : inst.breakpoints.val 0 ≤ inst.breakpoints.val ℓ := by
        rcases eq_or_lt_of_le (Fin.zero_le ℓ) with h0 | hlt
        · rw [h0]
        · exact le_of_lt (inst.breakpoints.strictMono hlt)
      linarith
    · obtain ⟨ℓ', hmem'⟩ := (mem_concatBuckets st _).mp hxcat
      have hbnd' := hfull.in_bounds ℓ' _ hmem'
      have hℓeq : ℓ' = ℓ := by
        have hin1 : inst.breakpoints.InPiece ℓ
            (hatI inst.toELSPCInstance t N -
              (tildeI inst.toELSPCInstance t n - inst.demand ⟨t, ht⟩)) := by
          refine ⟨by linarith [hmem.2.1], ?_⟩
          have h2 := hmem.2.2
          cases hu : inst.breakpoints.upper ℓ with
          | top => exact le_top
          | coe b =>
            rw [hu, ← WithTop.coe_add, WithTop.coe_le_coe] at h2
            rw [WithTop.coe_le_coe]; linarith
        have hin2 : inst.breakpoints.InPiece ℓ'
            (hatI inst.toELSPCInstance t N -
              (tildeI inst.toELSPCInstance t n - inst.demand ⟨t, ht⟩)) := by
          refine ⟨by linarith [hbnd'.1], ?_⟩
          have h2 := hbnd'.2
          cases hu : inst.breakpoints.upper ℓ' with
          | top => exact le_top
          | coe b =>
            rw [hu, ← WithTop.coe_add, WithTop.coe_le_coe] at h2
            rw [WithTop.coe_le_coe]; linarith
        exact (inst.breakpoints.pieceOf_eq_of_inPiece hin2).symm.trans
          (inst.breakpoints.pieceOf_eq_of_inPiece hin1)
      subst hℓeq
      have hwin : (hatI inst.toELSPCInstance t N, gVal ℓ' N) ∈
          bucketWindow gVal ℓ' (st.qHat ℓ') :=
        List.mem_map.mpr ⟨⟨hatI inst.toELSPCInstance t N, N⟩, hmem', rfl⟩
      exact listInf_le hwin
  · rw [le_listInf_iff]
    intro w hw
    rcases List.mem_map.mp hw with ⟨x, hx, rfl⟩
    have hxhat : x ∈ hatList := by
      rw [← hpart]
      exact List.mem_append_right _ ((mem_concatBuckets st x).mpr ⟨ℓ, hx⟩)
    have hxkey : x.key = hatI inst.toELSPCInstance t x.vec := hhat.key_eq x hxhat
    have hxvec : x.vec ∈ hatPiPrime T m t :=
      (hhat.mem_vec_iff x.vec).mp (List.mem_map.mpr ⟨x, hxhat, rfl⟩)
    have hbnd := hfull.in_bounds ℓ x hx
    rw [hxkey] at hbnd
    have hV : x.vec ∈ VSet inst (t - nu n) t ℓ n := by
      rw [mem_VSet_border_iff, hoff]
      exact ⟨hxvec, hbnd.1, hbnd.2⟩
    exact Finset.inf_le hV

/-! ### Fixed-`t` Sweep Loop (`sweepFixedT`, Section 5.1) -/

/-- Evaluate the minimum over pieces `ℓ = 0, ..., k - 1` of Eq. (18) for a fixed `(t, n)` using the
current bucket monotone deques, returning `(pieceMin, updatedBucketState)`. -/
noncomputable def evalPiecesAux {T m : ℕ} (inst : ELSPLInstance T m) {t : ℕ} (ht : t < T)
    (delta : ℝ) : (k : ℕ) → k ≤ m + 1 → BucketState m → TimeM ℕ (WithTop ℝ × BucketState m)
  | 0, _, st => pure (⊤, st)
  | k + 1, hk, st => do
      let (acc, st1) ← evalPiecesAux inst ht delta k (by omega) st
      let ℓ : Fin (m + 1) := ⟨k, hk⟩
      let (mVal, qo') ← minValMono (st1.qOpt ℓ)
      TimeM.tick 2
      let term : WithTop ℝ :=
        ((inst.setupCost ⟨t, ht⟩ ℓ + inst.unitCost ⟨t, ht⟩ ℓ * delta : ℝ) : WithTop ℝ) + mVal
      let st2 : BucketState m := ⟨st1.qHat, Function.update st1.qOpt ℓ qo'⟩
      return (min acc term, st2)

/-- Specification and amortized bound (`7 * k`) for `evalPiecesAux`. -/
private theorem evalPiecesAux_spec {T m : ℕ} (inst : ELSPLInstance T m) {t : ℕ} (ht : t < T)
    {gVal : Fin (m + 1) → ArrVec m → WithTop ℝ} {hatList : List (KeyedVec m)}
    (a delta : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m + 1) (st : BucketState m),
      FullBucketInv inst.breakpoints gVal hatList a st →
      ⟪evalPiecesAux inst ht delta k hk st⟫.1 =
        (Finset.univ.filter fun ℓ : Fin (m + 1) ↦ ℓ.val < k).inf (fun ℓ ↦
          ((inst.setupCost ⟨t, ht⟩ ℓ + inst.unitCost ⟨t, ht⟩ ℓ * delta : ℝ) : WithTop ℝ) +
          listInf Prod.snd (bucketWindow gVal ℓ (st.qHat ℓ))) ∧
      ⟪evalPiecesAux inst ht delta k hk st⟫.2.qHat = st.qHat ∧
      FullBucketInv inst.breakpoints gVal hatList a ⟪evalPiecesAux inst ht delta k hk st⟫.2 ∧
      (evalPiecesAux inst ht delta k hk st).time +
        sweepPot ⟪evalPiecesAux inst ht delta k hk st⟫.2 ≤
        sweepPot st + 7 * k := by
  intro k
  induction k with
  | zero =>
    intro hk st hfull
    refine ⟨by simp [evalPiecesAux], rfl, hfull, by simp [evalPiecesAux]⟩
  | succ k ih =>
    intro hk st hfull
    obtain ⟨ih_val, ih_qhat, ih_full, ih_time⟩ := ih (by omega) st hfull
    let st1 := ⟪evalPiecesAux inst ht delta k (by omega) st⟫.2
    let ℓ : Fin (m + 1) := ⟨k, hk⟩
    have hmv := minValMono_spec (ih_full.mono_inv ℓ)
    let mVal := ⟪minValMono (st1.qOpt ℓ)⟫.1
    let qo' := ⟪minValMono (st1.qOpt ℓ)⟫.2
    let st2 : BucketState m := ⟨st1.qHat, Function.update st1.qOpt ℓ qo'⟩
    have hqhat2 : st2.qHat = st.qHat := ih_qhat
    have hfull2 : FullBucketInv inst.breakpoints gVal hatList a st2 := by
      refine ⟨ih_full.exists_discarded, ih_full.in_bounds, fun j ↦ ?_⟩
      by_cases hj : j = ℓ
      · subst hj; simpa [st2, qo'] using hmv.2.1
      · simpa [st2, hj] using ih_full.mono_inv j
    have hpot2 : (minValMono (st1.qOpt ℓ)).time + sweepPot st2 ≤ sweepPot st1 + 5 := by
      have heq := sweepPot_update_one st1 ℓ (st1.qHat ℓ) qo'
      have hst2_eq : ⟨Function.update st1.qHat ℓ (st1.qHat ℓ),
          Function.update st1.qOpt ℓ qo'⟩ = st2 := by
        simp [st2]
      rw [hst2_eq] at heq
      have hmv_am : (minValMono (st1.qOpt ℓ)).time + monoPot qo' ≤ monoPot (st1.qOpt ℓ) + 5 :=
        hmv.2.2
      omega
    refine ⟨?_, hqhat2, hfull2, ?_⟩
    · simp only [evalPiecesAux, ret_bind, ret_pure]
      have hflt : (Finset.univ.filter fun j : Fin (m + 1) ↦ j.val < k + 1) =
          insert ℓ (Finset.univ.filter fun j : Fin (m + 1) ↦ j.val < k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ℓ]
        constructor
        · intro h
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | hlt)
          · simp
          · omega
      rw [hflt, Finset.inf_insert, min_comm, ih_val, hmv.1, ih_qhat]
    · simp only [evalPiecesAux, time_bind, time_tick, time_pure, add_zero, ret_bind, ret_pure]
      have ih_t : (evalPiecesAux inst ht delta k (by omega) st).time + sweepPot st1 ≤
          sweepPot st + 7 * k := ih_time
      change (evalPiecesAux inst ht delta k (by omega) st).time +
        ((minValMono (st1.qOpt ℓ)).time + 2) + sweepPot st2 ≤ sweepPot st + 7 * (k + 1)
      omega

/-- Single step of the Section 5.1 sweep for one prefix vector `x ∈ tildeList`. -/
noncomputable def sweepStep {T m : ℕ} (inst : ELSPLInstance T m) {t : ℕ} (ht : t < T)
    (fBarTbl : ℕ → ℕ → ArrVec m → WithTop ℝ)
    (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ)
    (x : KeyedVec m) (st : BucketState m) (best : ℕ → WithTop ℝ) :
    TimeM ℕ ((ℕ → WithTop ℝ) × BucketState m) := do
  let a := x.key - inst.demand ⟨t, ht⟩
  let st1 ← reborderStep inst.breakpoints gVal a st
  let n := x.vec
  let u := t - nu n
  TimeM.tick (m + 2)
  if u < t ∧ omega inst.breakpoints n < cumDemand inst.demand u T then do
    let delta := cumDemand inst.demand u (t + 1) - omega inst.breakpoints n
    let (pMin, st') ← evalPiecesAux inst ht delta (m + 1) le_rfl st1
    TimeM.tick 2
    let val := fBarTbl u t n + pMin
    return (fun u' ↦ if u' = u then min (best u') val else best u', st')
  else
    return (best, st1)

/-- Main Section 5.1 sweep loop processing a sorted suffix of `tildeList`. -/
noncomputable def sweepLoop {T m : ℕ} (inst : ELSPLInstance T m) {t : ℕ} (ht : t < T)
    (fBarTbl : ℕ → ℕ → ArrVec m → WithTop ℝ)
    (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ) :
    List (KeyedVec m) → BucketState m → (ℕ → WithTop ℝ) →
      TimeM ℕ ((ℕ → WithTop ℝ) × BucketState m)
  | [], st, best => pure (best, st)
  | x :: xs, st, best => do
      let (best1, st2) ← sweepStep inst ht fBarTbl gVal x st best
      sweepLoop inst ht fBarTbl gVal xs st2 best1

/-- Complete Section 5.1 monotonic rebordering sweep for a fixed interior period `t < T`
(`main.tex:472-545`). -/
noncomputable def sweepFixedT {T m : ℕ} (inst : ELSPLInstance T m) {t : ℕ} (ht : t < T)
    (fBarTbl : ℕ → ℕ → ArrVec m → WithTop ℝ)
    (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ)
    (hatList tildeList : List (KeyedVec m))
    (best : ℕ → WithTop ℝ) : TimeM ℕ (ℕ → WithTop ℝ) := do
  let st0 ← initBucketState gVal hatList
  let (best', _) ← sweepLoop inst ht fBarTbl gVal tildeList st0 best
  return best'

/-- Specification and amortized bound (`18 * m + 21`) of a single `sweepStep`. -/
private theorem sweepStep_spec {T m : ℕ} (inst : ELSPLInstance T m) {t : ℕ} (ht : t < T)
    (fBarTbl : ℕ → ℕ → ArrVec m → WithTop ℝ)
    (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ)
    {hatList : List (KeyedVec m)}
    (hhat_pw : hatList.Pairwise (fun a b ↦ a.key ≤ b.key))
    {x : KeyedVec m} {st : BucketState m} (best : ℕ → WithTop ℝ)
    (hx_part : PartialBucketInv inst.breakpoints gVal hatList
      (x.key - inst.demand ⟨t, ht⟩) m st) :
    FullBucketInv inst.breakpoints gVal hatList
      (x.key - inst.demand ⟨t, ht⟩) ⟪sweepStep inst ht fBarTbl gVal x st best⟫.2 ∧
    (sweepStep inst ht fBarTbl gVal x st best).time +
      sweepPot ⟪sweepStep inst ht fBarTbl gVal x st best⟫.2 ≤
      sweepPot st + (18 * m + 21) ∧
    (IsSortedKeyedList (hatPiPrime T m t) (hatI inst.toELSPCInstance t) hatList →
      x.key = tildeI inst.toELSPCInstance t x.vec →
      (∀ u ≤ t, ∀ n : ArrVec m, fBarTbl u t n = fBar inst.toELSPCInstance u t n) →
      (∀ ℓ, ∀ N ∈ hatPiPrime T m t, gVal ℓ N = G_func inst t ℓ N) →
      ∀ u : ℕ, ⟪sweepStep inst ht fBarTbl gVal x st best⟫.1 u =
        if t - nu x.vec = u ∧ u < t ∧
            omega inst.breakpoints x.vec < cumDemand inst.demand u T then
          min (best u) (varphiPos inst u t x.vec)
        else best u) := by
  classical
  let a := x.key - inst.demand ⟨t, ht⟩
  have hreb := reborderDown_spec inst.breakpoints gVal hhat_pw a m le_rfl st hx_part
  let st1 := ⟪reborderStep inst.breakpoints gVal a st⟫
  let n := x.vec
  let u0 := t - nu n
  have hreb_am : (reborderStep inst.breakpoints gVal a st).time + sweepPot st1 ≤
      sweepPot st + 10 * (m + 1) := hreb.2
  by_cases hcond : u0 < t ∧ omega inst.breakpoints n < cumDemand inst.demand u0 T
  · let delta := cumDemand inst.demand u0 (t + 1) - omega inst.breakpoints n
    have hev := evalPiecesAux_spec inst ht a delta (m + 1) le_rfl st1 hreb.1
    let pMin := ⟪evalPiecesAux inst ht delta (m + 1) le_rfl st1⟫.1
    let st' := ⟪evalPiecesAux inst ht delta (m + 1) le_rfl st1⟫.2
    have hev_t : (evalPiecesAux inst ht delta (m + 1) le_rfl st1).time + sweepPot st' ≤
        sweepPot st1 + 7 * (m + 1) := hev.2.2.2
    have hcond' : t - nu x.vec < t ∧
        omega inst.breakpoints x.vec < cumDemand inst.demand (t - nu x.vec) T := hcond
    have hret : ⟪sweepStep inst ht fBarTbl gVal x st best⟫ =
        (fun u' ↦ if u' = u0 then min (best u') (fBarTbl u0 t n + pMin) else best u', st') := by
      unfold sweepStep
      simp only [ret_bind, hcond', and_self, ↓reduceIte, ret_pure]
      rfl
    have htime : (sweepStep inst ht fBarTbl gVal x st best).time =
        (reborderStep inst.breakpoints gVal a st).time +
        ((m + 2) + ((evalPiecesAux inst ht delta (m + 1) le_rfl st1).time + 2)) := by
      unfold sweepStep
      simp only [time_bind, time_tick, time_pure, add_zero, hcond', and_self, ↓reduceIte]
      rfl
    rw [hret, htime]
    refine ⟨hev.2.2.1, by dsimp only; omega, fun hhat hx_key hfBar hgVal u ↦ ?_⟩
    have ha_eq : a = tildeI inst.toELSPCInstance t n - inst.demand ⟨t, ht⟩ := by
      simp [a, n, hx_key]
    have hfull1 : FullBucketInv inst.breakpoints gVal hatList
        (tildeI inst.toELSPCInstance t n - inst.demand ⟨t, ht⟩) st1 := ha_eq ▸ hreb.1
    have hval_eq : fBarTbl u0 t n + pMin = varphiPos inst u0 t n := by
      rw [hfBar u0 (Nat.sub_le t (nu n)) n, varphiPos_eq_min_VSet inst (Nat.sub_le t (nu n)) ht]
      have hpMin : pMin = (Finset.univ : Finset (Fin (m + 1))).inf (fun ℓ ↦
          ((inst.setupCost ⟨t, ht⟩ ℓ + inst.unitCost ⟨t, ht⟩ ℓ * delta : ℝ) : WithTop ℝ) +
            listInf Prod.snd (bucketWindow gVal ℓ (st1.qHat ℓ))) := by
        have hflt : (Finset.univ.filter fun ℓ : Fin (m + 1) ↦ ℓ.val < m + 1) = Finset.univ := by
          ext ℓ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_true_intro ℓ.isLt
        rw [← hflt]
        exact hev.1
      rw [hpMin, withTop_add_inf]
      refine Finset.inf_congr rfl fun ℓ _ ↦ ?_
      rw [← add_assoc]
      congr 1
      rw [hfull1.listInf_eq_VSet_inf inst ht hhat ℓ]
      exact Finset.inf_congr rfl fun N hN ↦ hgVal ℓ N (mem_VSet_border_iff.mp hN).1
    by_cases hu : u = u0
    · subst hu; simp [u0, n, hcond, hval_eq]
    · have hne : ¬ (t - nu x.vec = u ∧ u < t ∧
          omega inst.breakpoints x.vec < cumDemand inst.demand u T) := fun h ↦ hu h.1.symm
      simp [hu, hne]
  · have hcond' : ¬ (t - nu x.vec < t ∧
        omega inst.breakpoints x.vec < cumDemand inst.demand (t - nu x.vec) T) := hcond
    have hret : ⟪sweepStep inst ht fBarTbl gVal x st best⟫ = (best, st1) := by
      unfold sweepStep
      simp only [ret_bind, hcond', ↓reduceIte, ret_pure]
      rfl
    have htime : (sweepStep inst ht fBarTbl gVal x st best).time =
        (reborderStep inst.breakpoints gVal a st).time + (m + 2) := by
      unfold sweepStep
      simp only [time_bind, time_tick, time_pure, add_zero, hcond', ↓reduceIte]
      rfl
    rw [hret, htime]
    refine ⟨hreb.1, by dsimp only; omega, fun _ _ _ _ u ↦ ?_⟩
    have hne : ¬ (t - nu x.vec = u ∧ u < t ∧
        omega inst.breakpoints x.vec < cumDemand inst.demand u T) := by
      rintro ⟨rfl, h1, h2⟩; exact hcond ⟨h1, h2⟩
    simp [hne]

/-- Inductive specification of `sweepLoop`. -/
private theorem sweepLoop_spec {T m : ℕ} (inst : ELSPLInstance T m) {t : ℕ} (ht : t < T)
    (fBarTbl : ℕ → ℕ → ArrVec m → WithTop ℝ)
    (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ)
    {hatList : List (KeyedVec m)}
    (hhat_pw : hatList.Pairwise (fun a b ↦ a.key ≤ b.key)) :
    ∀ (xs : List (KeyedVec m)) (st : BucketState m) (best : ℕ → WithTop ℝ),
      xs.Pairwise (fun x y ↦ x.key ≤ y.key) →
      (∀ x ∈ xs, PartialBucketInv inst.breakpoints gVal hatList
        (x.key - inst.demand ⟨t, ht⟩) m st) →
      (sweepLoop inst ht fBarTbl gVal xs st best).time ≤
        sweepPot st + (18 * m + 21) * xs.length ∧
      (IsSortedKeyedList (hatPiPrime T m t) (hatI inst.toELSPCInstance t) hatList →
        (∀ x ∈ xs, x.vec ∈ tildePiPrime m t ∧ x.key = tildeI inst.toELSPCInstance t x.vec) →
        (∀ u ≤ t, ∀ n : ArrVec m, fBarTbl u t n = fBar inst.toELSPCInstance u t n) →
        (∀ ℓ, ∀ N ∈ hatPiPrime T m t, gVal ℓ N = G_func inst t ℓ N) →
        ∀ u : ℕ, ⟪sweepLoop inst ht fBarTbl gVal xs st best⟫.1 u =
          min (best u)
            ((xs.filter fun x ↦
                decide (t - nu x.vec = u ∧ u < t ∧
                  omega inst.breakpoints x.vec < cumDemand inst.demand u T)).foldr
              (fun x acc ↦ min (varphiPos inst u t x.vec) acc) ⊤)) := by
  classical
  intro xs
  induction xs with
  | nil =>
    intro st best _ _
    refine ⟨by simp [sweepLoop], fun _ _ _ _ u ↦ by simp [sweepLoop]⟩
  | cons x xs ih =>
    intro st best hxs_sorted hst_part
    have hx_part := hst_part x (List.mem_cons_self ..)
    obtain ⟨hfull2, hstep_pot, hbest1⟩ :=
      sweepStep_spec inst ht fBarTbl gVal hhat_pw best hx_part
    let step := sweepStep inst ht fBarTbl gVal x st best
    rw [List.pairwise_cons] at hxs_sorted
    have hst2_part : ∀ y ∈ xs, PartialBucketInv inst.breakpoints gVal hatList
        (y.key - inst.demand ⟨t, ht⟩) m step.ret.2 := fun y hy ↦
      fullBucketInv_to_partial (by linarith [hxs_sorted.1 y hy]) hfull2
    obtain ⟨ih_time, ih_best⟩ := ih step.ret.2 step.ret.1 hxs_sorted.2 hst2_part
    refine ⟨?_, fun hhat hxs_mem hfBar hgVal u ↦ ?_⟩
    · simp only [sweepLoop, time_bind, List.length_cons]
      have hmul : (18 * m + 21) * (xs.length + 1) = (18 * m + 21) * xs.length + (18 * m + 21) := by
        ring
      change step.time + (sweepLoop inst ht fBarTbl gVal xs step.ret.2 step.ret.1).time ≤
        sweepPot st + (18 * m + 21) * (xs.length + 1)
      change step.time + sweepPot step.ret.2 ≤ sweepPot st + (18 * m + 21) at hstep_pot
      omega
    · have hx_mem := hxs_mem x (List.mem_cons_self ..)
      simp only [sweepLoop, ret_bind]
      rw [ih_best hhat (fun y hy ↦ hxs_mem y (List.mem_cons_of_mem x hy)) hfBar hgVal u,
        hbest1 hhat hx_mem.2 hfBar hgVal u]
      by_cases hc : t - nu x.vec = u ∧ u < t ∧
          omega inst.breakpoints x.vec < cumDemand inst.demand u T
      · have hdec : decide (t - nu x.vec = u ∧ u < t ∧
            omega inst.breakpoints x.vec < cumDemand inst.demand u T) = true := decide_eq_true hc
        rw [List.filter_cons, hdec]
        simp only [hc, ↓reduceIte, List.foldr_cons]
        exact min_assoc _ _ _
      · have hdec : decide (t - nu x.vec = u ∧ u < t ∧
            omega inst.breakpoints x.vec < cumDemand inst.demand u T) = false := decide_eq_false hc
        rw [List.filter_cons, hdec]
        simp only [hc, ↓reduceIte, Bool.false_eq_true]

/-- **Section 5.1 Main Correctness Theorem (`main.tex:472-545`)**:
For any `ELSPLInstance T m`, `t < T`, sorted keyed lists `hatList` (of `Π̂'_t` by `Î_t`) and
`tildeList` (of `Π̃'_t` by `Ĩ_t`), `fBarTbl` agreeing with `fBar`, and `gVal` agreeing with `G_func`
on `Π̂'_t`:
- For `u < t`, `⟪sweepFixedT ...⟫ u` equals `min (best u) (inf_{n ∈ Π_{t-u}, ω(n) < D(u,T)}
  varphiPos u t n)`.
- For `t ≤ u`, `⟪sweepFixedT ...⟫ u = best u`. -/
theorem sweepFixedT_correct {T m : ℕ} (inst : ELSPLInstance T m) {t : ℕ} (ht : t < T)
    {fBarTbl : ℕ → ℕ → ArrVec m → WithTop ℝ}
    (hfBar : ∀ u ≤ t, ∀ n : ArrVec m, fBarTbl u t n = fBar inst.toELSPCInstance u t n)
    {gVal : Fin (m + 1) → ArrVec m → WithTop ℝ}
    (hgVal : ∀ ℓ, ∀ N ∈ hatPiPrime T m t, gVal ℓ N = G_func inst t ℓ N)
    {hatList tildeList : List (KeyedVec m)}
    (hhat : IsSortedKeyedList (hatPiPrime T m t) (hatI inst.toELSPCInstance t) hatList)
    (htilde : IsSortedKeyedList (tildePiPrime m t) (tildeI inst.toELSPCInstance t) tildeList)
    (best : ℕ → WithTop ℝ) :
    (∀ u : ℕ, u < t →
      ⟪sweepFixedT inst ht fBarTbl gVal hatList tildeList best⟫ u =
        min (best u) (((PiK m (t - u)).filter fun n ↦
          omega inst.breakpoints n < cumDemand inst.demand u T).inf fun n ↦
            varphiPos inst u t n)) ∧
    (∀ u : ℕ, t ≤ u →
      ⟪sweepFixedT inst ht fBarTbl gVal hatList tildeList best⟫ u = best u) := by
  classical
  have hhat_pw : hatList.Pairwise (fun a b ↦ a.key ≤ b.key) := hhat.sorted_key
  have hloop := (sweepLoop_spec inst ht fBarTbl gVal hhat_pw tildeList
    ⟪initBucketState gVal hatList⟫ best htilde.sorted_key
    (fun x _ ↦ initBucketState_partial inst.breakpoints gVal hhat_pw _)).2 hhat
    (fun x hx ↦ ⟨(htilde.mem_vec_iff x.vec).mp (List.mem_map.mpr ⟨x, hx, rfl⟩),
      htilde.key_eq x hx⟩) hfBar hgVal
  have hfold_eq : ∀ (l : List (KeyedVec m)) (f : KeyedVec m → WithTop ℝ),
      l.foldr (fun x acc ↦ min (f x) acc) ⊤ = listInf f l := by
    intro l f
    induction l with
    | nil => simp
    | cons a as ih => simp [ih]
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have h := hloop u
    simp only [sweepFixedT, ret_bind, ret_pure]
    rw [h, hfold_eq]
    congr 1
    apply le_antisymm
    · refine Finset.le_inf fun n hn ↦ ?_
      have hnPi : n ∈ PiK m (t - u) := (Finset.mem_filter.mp hn).1
      have hnLt : omega inst.breakpoints n < cumDemand inst.demand u T :=
        (Finset.mem_filter.mp hn).2
      have hnu : nu n = t - u := mem_PiK.mp hnPi
      have hn_tilde : n ∈ tildePiPrime m t := by rw [mem_tildePiPrime]; omega
      have hxin : (⟨tildeI inst.toELSPCInstance t n, n⟩ : KeyedVec m) ∈ tildeList :=
        htilde.mem_of_mem_set hn_tilde
      have hmem_flt : (⟨tildeI inst.toELSPCInstance t n, n⟩ : KeyedVec m) ∈
          tildeList.filter fun x ↦ decide (t - nu x.vec = u ∧ u < t ∧
            omega inst.breakpoints x.vec < cumDemand inst.demand u T) := by
        rw [List.mem_filter]
        exact ⟨hxin, by simp [hnu, hu, hnLt, show t - (t - u) = u by omega]⟩
      exact listInf_le hmem_flt
    · rw [le_listInf_iff]
      intro x hx
      rw [List.mem_filter] at hx
      have hcond : t - nu x.vec = u ∧ u < t ∧
          omega inst.breakpoints x.vec < cumDemand inst.demand u T := by
        simpa using hx.2
      have hxtilde : x.vec ∈ tildePiPrime m t :=
        (htilde.mem_vec_iff x.vec).mp (List.mem_map.mpr ⟨x, hx.1, rfl⟩)
      have hnu_le : nu x.vec ≤ t := mem_tildePiPrime.mp hxtilde
      have hnPi : x.vec ∈ PiK m (t - u) := by rw [mem_PiK]; omega
      exact Finset.inf_le (Finset.mem_filter.mpr ⟨hnPi, hcond.2.2⟩)
  · have h := hloop u
    simp only [sweepFixedT, ret_bind, ret_pure]
    rw [h]
    have hnil : (tildeList.filter fun x ↦ decide (t - nu x.vec = u ∧ u < t ∧
        omega inst.breakpoints x.vec < cumDemand inst.demand u T)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x _
      simp [show ¬ u < t by omega]
    rw [hnil]
    simp

/-- **Section 5.1 Main Complexity Bound (`main.tex:535-545`)**:
Total time of `sweepFixedT` is bounded by `60 * (m + 1) * (hatList.length + tildeList.length)`
for any table functions `fBarTbl` and `gVal`. -/
theorem sweepFixedT_time_le {T m : ℕ} (inst : ELSPLInstance T m) {t : ℕ} (ht : t < T)
    (fBarTbl : ℕ → ℕ → ArrVec m → WithTop ℝ)
    (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ)
    {hatList tildeList : List (KeyedVec m)}
    (hhat_pw : hatList.Pairwise (fun a b ↦ a.key ≤ b.key))
    (htilde_pw : tildeList.Pairwise (fun a b ↦ a.key ≤ b.key))
    (best : ℕ → WithTop ℝ) :
    (sweepFixedT inst ht fBarTbl gVal hatList tildeList best).time ≤
      60 * (m + 1) * (hatList.length + tildeList.length) := by
  have hinit := initBucketState_spec gVal hatList hhat_pw
  have hloop := (sweepLoop_spec inst ht fBarTbl gVal hhat_pw tildeList
    ⟪initBucketState gVal hatList⟫ best htilde_pw
    (fun x _ ↦ initBucketState_partial inst.breakpoints gVal hhat_pw _)).1
  simp only [sweepFixedT, time_bind, time_pure, add_zero]
  have h1 := hinit.2.2.2
  have hc1 : 35 * (m + 1) + 25 ≤ 60 * (m + 1) := by omega
  have hc2 : 18 * m + 21 ≤ 60 * (m + 1) := by omega
  calc (initBucketState gVal hatList).time +
        (sweepLoop inst ht fBarTbl gVal tildeList
          ⟪initBucketState gVal hatList⟫ best).time
      ≤ (initBucketState gVal hatList).time +
          (sweepPot ⟪initBucketState gVal hatList⟫ +
            (18 * m + 21) * tildeList.length) := Nat.add_le_add_left hloop _
    _ = ((initBucketState gVal hatList).time +
          sweepPot ⟪initBucketState gVal hatList⟫) +
          (18 * m + 21) * tildeList.length := by ring
    _ ≤ (35 * (m + 1) + 25) * hatList.length + (18 * m + 21) * tildeList.length :=
          Nat.add_le_add_right h1 _
    _ ≤ 60 * (m + 1) * hatList.length + 60 * (m + 1) * tildeList.length :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hc1) (Nat.mul_le_mul_right _ hc2)
    _ = 60 * (m + 1) * (hatList.length + tildeList.length) := by ring

/-- Explicit `O((m + 1) * T^{m+1})` corollary of `sweepFixedT_time_le`. -/
theorem sweepFixedT_time_le_pow {T m : ℕ} (inst : ELSPLInstance T m) {t : ℕ} (ht : t < T)
    (fBarTbl : ℕ → ℕ → ArrVec m → WithTop ℝ)
    (gVal : Fin (m + 1) → ArrVec m → WithTop ℝ)
    {hatList tildeList : List (KeyedVec m)}
    (hhat : IsSortedKeyedList (hatPiPrime T m t) (hatI inst.toELSPCInstance t) hatList)
    (htilde : IsSortedKeyedList (tildePiPrime m t) (tildeI inst.toELSPCInstance t) tildeList)
    (best : ℕ → WithTop ℝ) :
    (sweepFixedT inst ht fBarTbl gVal hatList tildeList best).time ≤
      120 * (m + 1) * (T + 1) ^ (m + 1) := by
  have h1 := sweepFixedT_time_le inst ht fBarTbl gVal hhat.sorted_key htilde.sorted_key best
  have hr : hatList.length ≤ (T + 1) ^ (m + 1) := by
    rw [hhat.length_eq_card]; exact card_hatPiPrime_le T m t
  have hq : tildeList.length ≤ (T + 1) ^ (m + 1) := by
    rw [htilde.length_eq_card]; exact card_tildePiPrime_le (le_of_lt ht)
  calc (sweepFixedT inst ht fBarTbl gVal hatList tildeList best).time
      ≤ 60 * (m + 1) * (hatList.length + tildeList.length) := h1
    _ ≤ 60 * (m + 1) * ((T + 1) ^ (m + 1) + (T + 1) ^ (m + 1)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add hr hq)
    _ = 120 * (m + 1) * (T + 1) ^ (m + 1) := by ring

end Papers.arxiv_2403_16314
