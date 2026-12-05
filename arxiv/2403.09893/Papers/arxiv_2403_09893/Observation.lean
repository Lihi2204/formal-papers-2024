module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Lipták, Francesco Masillo,
   Gonzalo Navarro, "BAT-LZ Out of Hell", arXiv:2403.09893, https://arxiv.org/abs/2403.09893.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.SuffixArray.Kasai
public import CslibFrontier.Algorithms.Lean.SuffixArray.Search
public import Mathlib.Order.WithBot
public import Papers.arxiv_2403_09893.Defs

/-!
# Observation 1, the `D`-Array, and Incremental Greedy BAT-LZ Updates (`arXiv:2403.09893`, §4)

This module formalizes Section 4 (`main.tex:382–459`) of Zsuzsanna Lipták, Francesco Masillo, and
Gonzalo Navarro, *"BAT-LZ Out of Hell"* (`arXiv:2403.09893`), connecting directly to
`Cslib.Algorithms.Lean.SuffixArray` (`IsSuffixArray`, `rankArray`, `search`).

## Main definitions

* `distToC`: the distance `D[s] ∈ ℕ ∪ {∞}` to the earliest forbidden position `s + d` with
  `C[s + d] = c` in the already-parsed prefix (`main.tex:401–404`).
* `distToCBounded`: finite representation of `D[s]` with sentinel `n` for `∞` (`main.tex:447`).
* `DArrayInv`: invariant relating `(D, k')` to `distToCBounded c n C`.
* `updateDStep`: incremental `k'`-pointer update for `D` (`main.tex:433–436`).

## Main results

* `isValidPrefix_mono`: prefix validity is downward-closed in `ℓ` (`main.tex:425–426`).
* `observation_valid_prefix_iff`: **Observation 1 (`main.tex:414–423`)** — a nonempty prefix
  `T[i..i+ℓ-1]` is valid iff there exists `s < i` with `ISA[s] ∈ [sp, ep)` and `ℓ ≤ D[s]`.
* `observation_grid_3d_iff`: 3D orthogonal range emptiness equivalence on `(j, SA[j], D[SA[j]])`
  in `[sp, ep) × [0, i) × [ℓ, n]` (`main.tex:445–450`).
* `updateDStep_preserves_inv`: correctness of the incremental `D`-array update rule and the bound
  of at most `n` total `D`-updates (`main.tex:433–436, 456–458`).
-/

public section

namespace Papers.arxiv_2403_09893

open Cslib.Algorithms.Lean.SuffixArray

variable {α : Type*}

/-! ## The `D`-Array (`main.tex:401–404`) -/

/-- Distance `D[s] ∈ ℕ ∪ {∞}` from `s` to the smallest `d ≥ 0` such that `s + d < C.length` and
`C[s + d] = c`, or `⊤` (`∞`) if no such `d` exists (`main.tex:401–404`). -/
@[expose] def distToC (c : ℕ) (C : List ℕ) (s : ℕ) : WithTop ℕ :=
  let tail := C.drop s
  let idx := tail.findIdx (· == c)
  if idx < tail.length then (idx : WithTop ℕ) else ⊤

/-- Bounded representation of `D[s]` encoding `∞` as `n` (used in the 3D grid query
`[sp, ep) × [0, i) × [ℓ, n]`, `main.tex:447`). -/
@[expose] def distToCBounded (c n : ℕ) (C : List ℕ) (s : ℕ) : ℕ :=
  let tail := C.drop s
  let idx := tail.findIdx (· == c)
  if idx < tail.length then idx else n

/-- Explicit `findIdx` characterization of `distToCBounded`. -/
theorem distToCBounded_eq_findIdx (c n : ℕ) (C : List ℕ) (s : ℕ) :
    distToCBounded c n C s =
      if (C.drop s).findIdx (· == c) < (C.drop s).length then (C.drop s).findIdx (· == c) else n :=
  rfl

/-- For `C` with all entries `≤ c`, `ℓ ≤ distToC c C s` holds iff every parsed position
`s + d < C.length` with `d < ℓ` has `C[s + d] < c`. -/
theorem le_distToC_iff {c : ℕ} {C : List ℕ} (hC : ∀ x ∈ C, x ≤ c) {s ℓ : ℕ} :
    (ℓ : WithTop ℕ) ≤ distToC c C s ↔
      ∀ d < ℓ, ∀ (h : s + d < C.length), C[s + d]'h < c := by
  simp only [distToC]
  set tail := C.drop s
  set idx := tail.findIdx (· == c)
  have hlen : tail.length = C.length - s := List.length_drop
  by_cases hlt : idx < tail.length
  · rw [ite_eq_left hlt]
    have hcoe : (ℓ : WithTop ℕ) ≤ (idx : WithTop ℕ) ↔ ℓ ≤ idx := Nat.cast_le
    rw [hcoe]
    constructor
    · intro hle d hd hsd
      have hd_tail : d < tail.length := by omega
      have hnot := List.not_of_lt_findIdx (xs := tail) (p := (· == c)) (i := d)
        (by change d < idx; omega)
      simp only [beq_eq_false_iff_ne] at hnot
      have hget : tail[d]'hd_tail = C[s + d]'hsd := List.getElem_drop
      rw [hget] at hnot
      have hle_c := hC _ (List.getElem_mem hsd)
      omega
    · intro hall
      by_contra hgt
      have hidx_lt : idx < ℓ := by omega
      have hsd : s + idx < C.length := by omega
      have hlt_c := hall idx hidx_lt hsd
      have heq := List.findIdx_getElem (xs := tail) (p := (· == c)) (w := hlt)
      simp only [beq_iff_eq] at heq
      have hget : tail[idx]'hlt = C[s + idx]'hsd := List.getElem_drop
      rw [hget] at heq
      omega
  · rw [ite_eq_right hlt]
    simp only [le_top, true_iff]
    intro d _ hsd
    have hd_tail : d < tail.length := by omega
    have hge : tail.length ≤ tail.findIdx (· == c) := Nat.not_lt.mp hlt
    have hnot := List.not_of_lt_findIdx (xs := tail) (p := (· == c)) (i := d) (by omega)
    simp only [beq_eq_false_iff_ne] at hnot
    have hget : tail[d]'hd_tail = C[s + d]'hsd := List.getElem_drop
    rw [hget] at hnot
    have hle_c := hC _ (List.getElem_mem hsd)
    omega

/-- When `ℓ ≤ n` and `C.length ≤ n`, the finite sentinel representation `distToCBounded c n C s`
satisfies `ℓ ≤ distToCBounded c n C s ↔ (ℓ : WithTop ℕ) ≤ distToC c C s`. -/
theorem le_distToCBounded_iff {c n : ℕ} {C : List ℕ} {s ℓ : ℕ} (hℓ : ℓ ≤ n) :
    ℓ ≤ distToCBounded c n C s ↔ (ℓ : WithTop ℕ) ≤ distToC c C s := by
  simp only [distToCBounded, distToC]
  split_ifs with hlt
  · exact Nat.cast_le.symm
  · simp [hℓ]

/-- Prefix validity is downward-closed in `ℓ` (`main.tex:425–426`). -/
theorem isValidPrefix_mono {c : ℕ} {T : List α} {C : List ℕ} {ℓ₁ ℓ₂ : ℕ}
    (hle : ℓ₁ ≤ ℓ₂) (h : IsValidPrefix c T C ℓ₂) : IsValidPrefix c T C ℓ₁ := by
  have hbound : C.length + ℓ₂ ≤ T.length := h.1
  refine ⟨by omega, ?_⟩
  rcases Nat.eq_zero_or_pos ℓ₁ with rfl | hpos
  · exact Or.inl rfl
  · rcases h.2 with rfl | ⟨s, hsi, hmatch, hchain⟩
    · omega
    · exact Or.inr ⟨s, hsi, fun l hl => hmatch l (by omega), fun l hl => hchain l (by omega)⟩

/-- Helper: for `s < C.length`, `∀ l < ℓ, C[s + l % (C.length - s)] + 1 ≤ c` is equivalent to
`∀ d < ℓ, s + d < C.length → C[s + d] < c`. -/
theorem chain_bound_iff_forall_lt {c : ℕ} {C : List ℕ} {s ℓ : ℕ} (hsi : s < C.length) :
    (∀ l < ℓ, C.getD (s + l % (C.length - s)) 0 + 1 ≤ c) ↔
      ∀ d < ℓ, ∀ (h : s + d < C.length), C[s + d]'h < c := by
  constructor
  · intro h d hd hsd
    have hlt : d < C.length - s := by omega
    have h1 := h d hd
    rw [Nat.mod_eq_of_lt hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsd,
      Option.getD_some] at h1
    omega
  · intro h l hl
    have hmod : l % (C.length - s) < C.length - s := Nat.mod_lt l (by omega)
    have hmod_le : l % (C.length - s) ≤ l := Nat.mod_le l (C.length - s)
    have hsd : s + l % (C.length - s) < C.length := by omega
    have hlt := h (l % (C.length - s)) (by omega) hsd
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsd, Option.getD_some]
    omega

/-! ## Observation 1 (`main.tex:414–423`) and 3D Grid Equivalence (`main.tex:445–450`) -/

private theorem match_iff_prefix_drop_suffix {T : List α} {i ℓ s : ℕ}
    (hi : i + ℓ ≤ T.length) :
    (∀ l < ℓ, T[i + l]? = T[s + l]?) ↔ (T.drop i).take ℓ <+: T.drop s := by
  rw [List.prefix_iff_eq_take]
  have hlen : ((T.drop i).take ℓ).length = ℓ := by simp; omega
  rw [hlen]
  constructor
  · intro hm
    rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
    · simp
    · have hsle : s + ℓ ≤ T.length := by
        by_contra hgt
        have h1 := hm (ℓ - 1) (by omega)
        have hnone : T[s + (ℓ - 1)]? = none := List.getElem?_eq_none (by omega)
        rw [List.getElem?_eq_getElem (by omega : i + (ℓ - 1) < T.length), hnone] at h1
        cases h1
      refine List.ext_getElem (by simp; omega) fun l hl1 hl2 => ?_
      have hl : l < ℓ := by simp at hl1; omega
      have h1 := hm l hl
      rw [List.getElem?_eq_getElem (by omega : i + l < T.length),
        List.getElem?_eq_getElem (by omega : s + l < T.length)] at h1
      simpa [List.getElem_take, List.getElem_drop] using Option.some.inj h1
  · intro heq l hl
    have hget := congrArg (fun xs => xs[l]?) heq
    simp only [List.getElem?_take_of_lt hl, List.getElem?_drop] at hget
    exact hget

/-- **Observation 1 (`main.tex:414–423`).** Let `T[0..i-1]` be already processed with valid chain
lengths `C` (`C.length = i`, `∀ x ∈ C, x ≤ c`), and let `sa` be the suffix array of `T` with
inverse suffix array `isa = rankArray T.length sa`. For any nonempty prefix `T[i..i+ℓ-1]`
(`0 < ℓ`, `i + ℓ ≤ T.length`) with suffix-array range `(sp, ep) = search T sa ((T.drop i).take ℓ)`,
`T[i..i+ℓ-1]` is valid iff there exists a source `s < T.length` such that:
1. `sp ≤ isa[s]! < ep`,
2. `s < i`, and
3. `ℓ ≤ D[s]` (`(ℓ : WithTop ℕ) ≤ distToC c C s`). -/
theorem observation_valid_prefix_iff [LinearOrder α] {c : ℕ} {T : List α} {sa : List ℕ}
    (hsa : IsSuffixArray T sa) {C : List ℕ} (hC : ∀ x ∈ C, x ≤ c)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hbound : C.length + ℓ ≤ T.length) :
    IsValidPrefix c T C ℓ ↔
      ∃ s < T.length,
        ((search T sa ((T.drop C.length).take ℓ)).1 ≤ (rankArray T.length sa)[s]! ∧
          (rankArray T.length sa)[s]! < (search T sa ((T.drop C.length).take ℓ)).2) ∧
        s < C.length ∧
        (ℓ : WithTop ℕ) ≤ distToC c C s := by
  set p := (T.drop C.length).take ℓ
  set r := search T sa p
  set isa := rankArray T.length sa
  obtain ⟨_, _, hsearch⟩ := search_spec hsa p
  have hsa_len : sa.length = T.length := hsa.length_eq
  have hisa : ∀ (j : ℕ) (hj : j < sa.length), isa[sa[j]]! = j := fun j hj =>
    getElem!_rankArray hsa.nodup (fun s hs => hsa.mem_iff.mp hs) hj
  constructor
  · rintro ⟨_, h0 | ⟨s, hsi, hmatch, hchain⟩⟩
    · omega
    · have hsT : s < T.length := by omega
      obtain ⟨j, hj, hj_eq⟩ := hsa.exists_getElem_eq hsT
      have hisa_s : isa[s]! = j := hj_eq ▸ hisa j hj
      have hpre : p <+: T.drop sa[j] := by
        rw [hj_eq]
        exact (match_iff_prefix_drop_suffix hbound).mp hmatch
      have hr : r.1 ≤ j ∧ j < r.2 := (hsearch j hj).mp hpre
      refine ⟨s, hsT, by rwa [hisa_s], hsi, ?_⟩
      exact (le_distToC_iff hC).mpr ((chain_bound_iff_forall_lt hsi).mp hchain)
  · rintro ⟨s, hsT, hr_s, hsi, hdist⟩
    obtain ⟨j, hj, hj_eq⟩ := hsa.exists_getElem_eq hsT
    have hisa_s : isa[s]! = j := hj_eq ▸ hisa j hj
    rw [hisa_s] at hr_s
    have hpre : p <+: T.drop s := hj_eq ▸ (hsearch j hj).mpr hr_s
    refine ⟨hbound, Or.inr ⟨s, hsi, (match_iff_prefix_drop_suffix hbound).mpr hpre, ?_⟩⟩
    exact (chain_bound_iff_forall_lt hsi).mpr ((le_distToC_iff hC).mp hdist)

/-- **3D orthogonal range emptiness equivalence (`main.tex:445–450`).** Under the hypotheses of
Observation 1, `T[i..i+ℓ-1]` is valid iff the 3D point set `{(j, SA[j], D[SA[j]])}` contains a
point in `[sp, ep) × [0, i) × [ℓ, n]`. -/
theorem observation_grid_3d_iff [LinearOrder α] {c : ℕ} {T : List α} {sa : List ℕ}
    (hsa : IsSuffixArray T sa) {C : List ℕ} (hC : ∀ x ∈ C, x ≤ c)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hbound : C.length + ℓ ≤ T.length) :
    IsValidPrefix c T C ℓ ↔
      ∃ (j : ℕ) (hj : j < sa.length),
        ((search T sa ((T.drop C.length).take ℓ)).1 ≤ j ∧
          j < (search T sa ((T.drop C.length).take ℓ)).2) ∧
        sa[j] < C.length ∧
        ℓ ≤ distToCBounded c T.length C sa[j] := by
  rw [observation_valid_prefix_iff hsa hC hℓ hbound]
  have hisa : ∀ (j : ℕ) (hj : j < sa.length), (rankArray T.length sa)[sa[j]]! = j := fun j hj =>
    getElem!_rankArray hsa.nodup (fun s hs => hsa.mem_iff.mp hs) hj
  constructor
  · rintro ⟨s, hsT, hr, hsi, hdist⟩
    obtain ⟨j, hj, hj_eq⟩ := hsa.exists_getElem_eq hsT
    refine ⟨j, hj, ?_, by omega, ?_⟩
    · have h1 := hisa j hj
      rw [hj_eq] at h1
      rwa [← h1]
    · rw [hj_eq]
      exact (le_distToCBounded_iff (by omega)).mpr hdist
  · rintro ⟨j, hj, hr, hsi, hdist⟩
    refine ⟨sa[j], hsa.getElem_lt hj, ?_, hsi, (le_distToCBounded_iff (by omega)).mp hdist⟩
    rwa [hisa j hj]

/-! ## Incremental `D`-Array Update Rule (`main.tex:433–436, 456–458`) -/

/-- State invariant for the incremental `D`-array maintenance (`main.tex:433–436`):
* `D` has length `n`,
* `D[s] = distToCBounded c n C s` for every `s < n`,
* `k' ≤ C.length`,
* `k'` is the first index where `D[k'] = n` (i.e., `∀ s < k', D[s] < n` and
  `∀ s ≥ k', D[s] = n`). -/
structure DArrayInv (c n : ℕ) (C : List ℕ) (D : List ℕ) (k' : ℕ) : Prop where
  /-- `D` has length `n`. -/
  length_eq : D.length = n
  /-- `C` covers a prefix of length at most `n`. -/
  prefix_le : C.length ≤ n
  /-- `k'` lies within the processed prefix `C`. -/
  k'_le : k' ≤ C.length
  /-- Every entry agrees with `distToCBounded c n C`. -/
  entries_eq : ∀ s (hs : s < n), D[s]'(by omega) = distToCBounded c n C s
  /-- Indices strictly before `k'` already have a finite distance `< n`. -/
  lt_n_of_lt : ∀ s (hs : s < k'), D[s]'(by omega) < n
  /-- Indices from `k'` onward still hold sentinel `n` (`∞`). -/
  eq_n_of_ge : ∀ s, k' ≤ s → ∀ (hsn : s < n), D[s]'(by omega) = n

/-- Initial `D`-array state before any symbols are parsed: all entries equal `n` (`∞`) and
`k' = 0`. -/
theorem dArrayInv_init (c n : ℕ) : DArrayInv c n [] (List.replicate n n) 0 where
  length_eq := List.length_replicate
  prefix_le := Nat.zero_le n
  k'_le := le_rfl
  entries_eq := fun s hs => by
    simp [distToCBounded, List.getElem_replicate]
  lt_n_of_lt := fun _ hs => by omega
  eq_n_of_ge := fun _ _ _ => List.getElem_replicate _

/-- Single-position incremental update of `(D, k')` when appending `C[t] = ct` at position
`t = C.length` (`main.tex:433–436`): if `ct = c`, every `k ∈ [k', t]` is updated once from `n`
to `t - k`, and `k'` advances to `t + 1`. -/
@[expose] def updateDStep (c : ℕ) (D : List ℕ) (k' t ct : ℕ) : List ℕ × ℕ :=
  if ct = c then
    (List.ofFn (fun s : Fin D.length =>
      if k' ≤ s.val ∧ s.val ≤ t then t - s.val else D[s.val]), t + 1)
  else
    (D, k')

/-- When `ct = c`, `updateDStep` updates `D` on `[k', t]` and advances `k'` to `t + 1`. -/
theorem updateDStep_of_eq {c : ℕ} {D : List ℕ} {k' t ct : ℕ} (h : ct = c) :
    updateDStep c D k' t ct =
      (List.ofFn (fun s : Fin D.length =>
        if k' ≤ s.val ∧ s.val ≤ t then t - s.val else D[s.val]), t + 1) := by
  simp [updateDStep, h]

/-- When `ct ≠ c`, `updateDStep` leaves `(D, k')` unchanged. -/
theorem updateDStep_of_ne {c : ℕ} {D : List ℕ} {k' t ct : ℕ} (h : ct ≠ c) :
    updateDStep c D k' t ct = (D, k') := by
  simp [updateDStep, h]

private theorem findIdx_append_singleton {l : List ℕ} {p : ℕ → Bool} {a : ℕ} :
    (l ++ [a]).findIdx p =
      if l.findIdx p < l.length then l.findIdx p
      else if p a then l.length else l.length + 1 := by
  induction l with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.not_lt_zero, ↓reduceIte,
      List.findIdx_cons, List.findIdx_nil, Nat.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append, List.findIdx_cons, List.length_cons]
    cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      split_ifs <;> omega
    · simp

private theorem distToCBounded_append_ne {c n : ℕ} {C : List ℕ} {s ct : ℕ} (hne : ct ≠ c) :
    distToCBounded c n (C ++ [ct]) s = distToCBounded c n C s := by
  unfold distToCBounded
  dsimp only
  by_cases hs : s ≤ C.length
  · rw [List.drop_append_of_le_length hs, findIdx_append_singleton]
    have hbeq : (ct == c) = false := beq_eq_false_iff_ne.mpr hne
    rw [hbeq]
    simp only [List.length_append, List.length_singleton, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega
  · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by omega)]

private theorem distToCBounded_append_eq {c n : ℕ} {C : List ℕ} {s : ℕ}
    (hC : C.length < n) :
    distToCBounded c n (C ++ [c]) s =
      if distToCBounded c n C s < n then distToCBounded c n C s
      else if s ≤ C.length then C.length - s
      else n := by
  unfold distToCBounded
  dsimp only
  by_cases hs : s ≤ C.length
  · rw [List.drop_append_of_le_length hs, findIdx_append_singleton]
    have hbeq : (c == c) = true := beq_iff_eq.mpr rfl
    rw [hbeq]
    have hlen : (C.drop s).length = C.length - s := List.length_drop
    simp only [List.length_append, List.length_singleton, ↓reduceIte, hs, hlen]
    split_ifs <;> omega
  · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by omega)]
    simp [hs]

/-- **Incremental `D`-array update correctness (`main.tex:433–436, 456–458`):**
`updateDStep` preserves `DArrayInv`, and every position `s < n` transitions from `n` (`∞`) to a
value `< n` at most once (yielding at most `n` total `D`-array updates across the parse). -/
theorem updateDStep_preserves_inv {c n : ℕ} {C D : List ℕ} {k' ct : ℕ}
    (hinv : DArrayInv c n C D k') (hC : C.length < n) :
    let res := updateDStep c D k' C.length ct
    DArrayInv c n (C ++ [ct]) res.1 res.2 ∧
    k' ≤ res.2 ∧
    (∀ s (hs : s < n), res.1[s]'(by simp [res, updateDStep]; split_ifs <;>
      simp [hinv.length_eq, hs]) ≠ D[s]'(by rw [hinv.length_eq]; exact hs) →
        k' ≤ s ∧ s < res.2) := by
  intro res
  by_cases hct : ct = c
  · subst hct
    have hres : res = (List.ofFn (fun s : Fin D.length =>
        if k' ≤ s.val ∧ s.val ≤ C.length then C.length - s.val else D[s.val]), C.length + 1) := by
      simp [res, updateDStep]
    have hlen : res.1.length = n := by rw [hres]; simp [hinv.length_eq]
    have hget_res : ∀ s (hs : s < n),
        res.1[s]'(by omega) =
          if k' ≤ s ∧ s ≤ C.length then C.length - s
          else D[s]'(by rw [hinv.length_eq]; exact hs) := fun s hs => by
      simp [hres]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨hlen, by simp; omega, by rw [hres]; simp, ?_, ?_, ?_⟩
      · intro s hs
        rw [distToCBounded_append_eq hC, ← hinv.entries_eq s hs, hget_res s hs]
        by_cases hsk : s < k'
        · have hlt := hinv.lt_n_of_lt s hsk
          rw [ite_eq_right (by omega), ite_eq_left hlt]
        · have heq := hinv.eq_n_of_ge s (by omega) hs
          rw [heq, ite_eq_right (Nat.lt_irrefl n)]
          by_cases hsC : s ≤ C.length
          · rw [ite_eq_left ⟨by omega, hsC⟩, ite_eq_left hsC]
          · rw [ite_eq_right (by omega), ite_eq_right hsC]
      · intro s hs
        rw [hres] at hs
        have hsn : s < n := by dsimp only at hs; omega
        rw [hget_res s hsn]
        by_cases hsk : s < k'
        · rw [ite_eq_right (by omega)]
          exact hinv.lt_n_of_lt s hsk
        · rw [ite_eq_left ⟨by omega, by dsimp only at hs; omega⟩]
          omega
      · intro s hs hsn
        rw [hres] at hs
        rw [hget_res s hsn, ite_eq_right (by dsimp only at hs; omega)]
        exact hinv.eq_n_of_ge s (by dsimp only at hs; have := hinv.k'_le; omega) hsn
    · rw [hres]; have := hinv.k'_le; dsimp only; omega
    · intro s hs hne
      rw [hget_res s hs] at hne
      by_cases hcond : k' ≤ s ∧ s ≤ C.length
      · rw [hres]; dsimp only; omega
      · rw [ite_eq_right hcond] at hne; exact absurd rfl hne
  · have hres : res = (D, k') := by simp [res, updateDStep, hct]
    refine ⟨?_, by rw [hres], fun s hs hne => by simp [hres] at hne⟩
    refine ⟨by rw [hres]; exact hinv.length_eq, by simp; omega,
      by rw [hres]; simp; have := hinv.k'_le; omega, ?_, ?_, ?_⟩
    · intro s hs
      rw [distToCBounded_append_ne hct]
      simpa [hres] using hinv.entries_eq s hs
    · intro s hs
      simpa [hres] using hinv.lt_n_of_lt s (by simpa [hres] using hs)
    · intro s hs hsn
      simpa [hres] using hinv.eq_n_of_ge s (by simpa [hres] using hs) hsn

end Papers.arxiv_2403_09893
