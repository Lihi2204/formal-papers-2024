module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Closed Repeats",
   arXiv:2410.00209, https://arxiv.org/abs/2410.00209. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.KMP.Basic
public import Papers.arxiv_2410_00209.Combinatorics
public import Papers.arxiv_2410_00209.Structures

import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.GCD.Basic

/-!
# Closed Repeats: Application 1 — 2-Period Queries

This module formalizes Section 5, Application 1 (*2-Period Queries*, `main.tex:262-329`,
including Figure 1 `fig:border-self-cover`) of Dmitry Kosolobov, "Closed Repeats"
(`arXiv:2410.00209`).

## Main definitions

* `Papers.arxiv_2410_00209.rightClosedRepeatsAt`: the sorted list of `(t, q)` pairs of all
  right closed repeats starting at position `i` together with their next occurrences `q`.
* `Papers.arxiv_2410_00209.TwoPeriodIndex`: the `O(n log n)`-space static data structure
  storing per-position sorted right closed repeat lists, power-of-two jump pointers `ptrs[i][d]`,
  and a precomputed `logTable`.
* `Papers.arxiv_2410_00209.TwoPeriodIndex.build`: constructs the index for a string `s`.
* `Papers.arxiv_2410_00209.TwoPeriodIndex.query`: `O(1)`-time query in
  `Cslib.Algorithms.Lean.TimeM` deciding whether `s[i .. i + ℓ)` has a period `p` with `2 * p ≤ ℓ`
  and returning the minimal such period `p` if so.

## Main results

* `Papers.arxiv_2410_00209.isPeriod_of_rightClosedRepeat_cover`: a right closed repeat
  `s[i .. i + t)` with next occurrence `q` satisfying `q < i + ℓ ≤ q + t` yields a border
  `s[q .. i + ℓ)` and period `q - i` of `s[i .. i + ℓ)` (`main.tex:272`).
* `Papers.arxiv_2410_00209.cyclicRotation_of_interior_border_occ`: Figure 1
  (`fig:border-self-cover`, `main.tex:272, 321`) — an interior occurrence of the border
  `s[i + p .. i + ℓ)` between `i` and `i + p` implies that `u = s[i .. i + p)` equals a
  non-trivial cyclic rotation of itself and hence factors as `v^m` with `m > 1`.
* `Papers.arxiv_2410_00209.exists_rightClosedRepeat_of_minPeriod_two_mul_le`: partial converse
  (`main.tex:272`) — if the minimal period `p` satisfies `2 * p ≤ ℓ`, then some right closed
  repeat at `i` has next occurrence `i + p` and covers `i + ℓ`.
* `Papers.arxiv_2410_00209.TwoPeriodIndex.wordSpace_build_le`: `O(n log n)` word-space bound.
* `Papers.arxiv_2410_00209.TwoPeriodIndex.query_time_le`: `O(1)` query time (`≤ 6` lookups).
* `Papers.arxiv_2410_00209.TwoPeriodIndex.query_ret_eq`,
  `Papers.arxiv_2410_00209.TwoPeriodIndex.query_isSome_iff`: exact correctness of `query`.
-/

public section

namespace Papers.arxiv_2410_00209

open Cslib.Algorithms.Lean

/-! ## Border, Cyclic-Rotation, and Right Closed Repeat Characterization (`main.tex:272`) -/

section PeriodCharacterization

variable {α : Type*}

/-- Forward direction (`main.tex:272`): if `s[i .. i + t)` has next occurrence `q` with
`q < i + ℓ ≤ q + t`, then `s[q .. i + ℓ)` is a border of `s[i .. i + ℓ)` and `q - i` is a
positive period of `s[i .. i + ℓ)`. -/
theorem isPeriod_of_rightClosedRepeat_cover {s : List α} {i ℓ t q : ℕ}
    (hbound : i + ℓ ≤ s.length) (hnext : IsNextOcc s i t q)
    (hqlt : q < i + ℓ) (hcov : i + ℓ ≤ q + t) :
    KMP.IsProperBorderLen (substring s i ℓ) (i + ℓ - q) ∧
      KMP.IsPeriod (substring s i ℓ) (q - i) := by
  have hwlen : (substring s i ℓ).length = ℓ := length_substring_of_le hbound
  have hiq : i < q := hnext.lt
  have hper : KMP.IsPeriod (substring s i ℓ) (q - i) := by
    intro x hx
    rw [hwlen] at hx
    have hxt : x < t := by omega
    have hchar := (substring_eq_iff hnext.add_le (by have := hnext.left_add_lt; omega)).mp
      hnext.sub_eq x hxt
    rw [getElem_substring, getElem_substring]
    simpa [show q + x = i + (x + (q - i)) by omega] using hchar.symm
  have hborder : KMP.IsProperBorderLen (substring s i ℓ) (i + ℓ - q) := by
    rw [KMP.isProperBorderLen_iff_isPeriod, hwlen]
    exact ⟨by omega, by simpa [show ℓ - (i + ℓ - q) = q - i by omega] using hper⟩
  exact ⟨hborder, hper⟩

/-- Helper: if a list `u` of length `p > 0` is invariant under shifting indices modulo `p` by `r`,
then it is invariant under shifting indices modulo `p` by `Nat.gcd r p`. -/
private theorem getElem_mod_gcd_of_rotate_eq {u : List α} {r : ℕ}
    (hu : 0 < u.length) (hrot : u.rotate r = u) :
    ∀ x (hx : x < u.length),
      u[x]'hx = u[x % Nat.gcd r u.length]'(Nat.lt_of_lt_of_le
        (Nat.mod_lt _ (Nat.gcd_pos_of_pos_right r hu)) (Nat.gcd_le_right r hu)) := by
  set p := u.length
  have hstep : ∀ x (hx : x < p), u[(x + r) % p]'(Nat.mod_lt _ hu) = u[x]'hx := by
    intro x hx
    have hget := congrArg (fun l => l[x]?) hrot
    rw [List.getElem?_eq_getElem (by rw [List.length_rotate]; exact hx),
      List.getElem?_eq_getElem hx, List.getElem_rotate] at hget
    exact Option.some.inj hget
  -- By induction on `m`, `u[(x + m * r) % p] = u[x]`
  have hmul : ∀ m x (hx : x < p), u[(x + m * r) % p]'(Nat.mod_lt _ hu) = u[x]'hx := by
    intro m
    induction m with
    | zero =>
      intro x hx
      simp [Nat.mod_eq_of_lt hx]
    | succ m ih =>
      intro x hx
      have heq : (x + (m + 1) * r) % p = ((x + m * r) % p + r) % p := by
        rw [Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.mod_add_mod]
      calc u[(x + (m + 1) * r) % p]'(Nat.mod_lt _ hu)
          = u[((x + m * r) % p + r) % p]'(Nat.mod_lt _ hu) := by congr 1
        _ = u[(x + m * r) % p]'(Nat.mod_lt _ hu) := hstep _ (Nat.mod_lt _ hu)
        _ = u[x]'hx := ih x hx
  -- Using Bézout's identity, find `m : ℕ` with `(m * r) % p = gcd r p % p`
  set g := Nat.gcd r p
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right r hu
  have hex_m : ∃ m : ℕ, (m * r) % p = g % p := by
    have hbez := Nat.gcd_eq_gcd_ab r p
    set a : ℤ := Nat.gcdA r p
    set mZ : ℤ := a % (p : ℤ)
    have hpZ : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hu
    have hmZ_nonneg : 0 ≤ mZ := Int.emod_nonneg a (ne_of_gt hpZ)
    refine ⟨mZ.toNat, ?_⟩
    have hmZ_cast : (mZ.toNat : ℤ) = mZ := Int.toNat_of_nonneg hmZ_nonneg
    have hmodZ : ((mZ.toNat * r : ℕ) : ℤ) % (p : ℤ) = (g : ℤ) % (p : ℤ) := by
      rw [Nat.cast_mul, hmZ_cast]
      have h1 : (mZ * (r : ℤ)) % (p : ℤ) = (a * (r : ℤ)) % (p : ℤ) := by
        dsimp only [mZ]
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      rw [h1]
      have h2 : (g : ℤ) = a * (r : ℤ) + (p : ℤ) * Nat.gcdB r p := by
        dsimp only [g, a]
        linarith [hbez]
      rw [h2, Int.add_mul_emod_self_left]
    exact_mod_cast hmodZ
  obtain ⟨m, hm⟩ := hex_m
  -- Thus shifting by `g` modulo `p` preserves `u`
  have hg_step : ∀ x (hx : x < p), u[(x + g) % p]'(Nat.mod_lt _ hu) = u[x]'hx := by
    intro x hx
    have heq : (x + g) % p = (x + m * r) % p := by
      rw [Nat.add_mod, ← hm, ← Nat.add_mod]
    calc u[(x + g) % p]'(Nat.mod_lt _ hu)
        = u[(x + m * r) % p]'(Nat.mod_lt _ hu) := by congr 1
      _ = u[x]'hx := hmul m x hx
  -- By induction on `q = x / g`, `u[x] = u[x % g]`
  have hg_mul : ∀ q y (hy : y + q * g < p),
      u[y + q * g]'hy = u[y]'(by omega) := by
    intro q
    induction q with
    | zero => intro y hy; simp
    | succ q ih =>
      intro y hy
      have h1 : y + (q + 1) * g = (y + q * g + g) % p := by
        rw [Nat.mod_eq_of_lt (by rw [Nat.add_mul, one_mul] at hy; omega)]
        rw [Nat.add_mul, one_mul, Nat.add_assoc]
      calc u[y + (q + 1) * g]'hy
          = u[(y + q * g + g) % p]'(Nat.mod_lt _ hu) := by congr 1
        _ = u[y + q * g]'(by rw [Nat.add_mul, one_mul] at hy; omega) :=
            hg_step (y + q * g) (by rw [Nat.add_mul, one_mul] at hy; omega)
        _ = u[y]'(by omega) := ih y (by rw [Nat.add_mul, one_mul] at hy; omega)
  intro x hx
  have hdiv : x % g + (x / g) * g = x := by
    have := Nat.div_add_mod x g
    rw [Nat.mul_comm] at this
    omega
  have hlt : x % g + (x / g) * g < p := hdiv.symm ▸ hx
  have hres := hg_mul (x / g) (x % g) hlt
  simpa [hdiv] using hres

/-- Figure 1 (`fig:border-self-cover`, `main.tex:272, 321`) and Lothaire's primitivity lemma:
if `s[i .. i + ℓ)` has positive period `p` with `2 * p ≤ ℓ` and its border `s[i + p .. i + ℓ)`
occurs at an interior position `k` with `i < k < i + p`, then `u = s[i .. i + p)` equals its
non-trivial cyclic rotation `u.rotate (k - i)` and decomposes as `u = (List.replicate m v).flatten`
for a non-empty word `v` and repetition count `m > 1` (with `v.length ∣ p` and `v.length < p`). -/
theorem cyclicRotation_of_interior_border_occ {s : List α} {i ℓ p k : ℕ}
    (hbound : i + ℓ ≤ s.length) (hp_pos : 0 < p) (h2p : 2 * p ≤ ℓ)
    (hper : KMP.IsPeriod (substring s i ℓ) p)
    (hik : i < k) (hkip : k < i + p)
    (hocc : substring s k (ℓ - p) = substring s i (ℓ - p)) :
    let u := substring s i p
    u.rotate (k - i) = u ∧
      ∃ (v : List α) (m : ℕ), 1 < m ∧ v.length < p ∧ u = (List.replicate m v).flatten := by
  set u := substring s i p
  set r := k - i
  have hulen : u.length = p := length_substring_of_le (by omega)
  have hwlen : (substring s i ℓ).length = ℓ := length_substring_of_le hbound
  have hrot : u.rotate r = u := by
    apply List.ext_getElem
    · rw [List.length_rotate]
    · intro x h1 h2
      have hx : x < p := hulen ▸ h2
      have hsub_char : s[k + x]'(by omega) = s[i + x]'(by omega) :=
        (substring_eq_iff (by omega) (by omega)).mp hocc x (by omega)
      rw [List.getElem_rotate]
      have hmod_eq : (x + r) % u.length = (x + r) % p := congrArg ((x + r) % ·) hulen
      have hgetL : u[(x + r) % u.length]'(Nat.mod_lt _ (by omega)) =
          s[i + (x + r) % p]'(by have := Nat.mod_lt (x + r) hp_pos; omega) := by
        rw [getElem_substring]
        congr 2
      have hgetR : u[x]'h2 = s[i + x]'(by omega) := getElem_substring h2
      rw [hgetL, hgetR]
      by_cases hxr : x + r < p
      · have hmod : (x + r) % p = x + r := Nat.mod_eq_of_lt hxr
        simp only [hmod]
        simpa [show i + (x + r) = k + x by omega] using hsub_char
      · have hmod : (x + r) % p = x + r - p := by
          have h1 : x + r = (x + r - p) + p := by omega
          calc (x + r) % p = ((x + r - p) + p) % p := congrArg (· % p) h1
            _ = (x + r - p) % p := Nat.add_mod_right _ _
            _ = x + r - p := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        have hper_x := hper (x + r - p) (by rw [hwlen]; omega)
        rw [getElem_substring, getElem_substring] at hper_x
        have heq1 : i + (x + r - p + p) = k + x := by omega
        simp only [heq1] at hper_x
        exact hper_x.trans hsub_char
  refine ⟨hrot, ?_⟩
  set g := Nat.gcd r p
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right r hp_pos
  have hg_dvd : g ∣ p := Nat.gcd_dvd_right r p
  have hg_lt : g < p := lt_of_le_of_lt (Nat.gcd_le_left p (by omega)) (by omega)
  set m := p / g
  have hm_mul : m * g = p := Nat.div_mul_cancel hg_dvd
  have hm_gt : 1 < m := by
    by_contra hle
    have : m ≤ 1 := by omega
    nlinarith
  refine ⟨u.take g, m, hm_gt,
    by rw [List.length_take, hulen, Nat.min_eq_left (le_of_lt hg_lt)]; exact hg_lt, ?_⟩
  have hget_mod := getElem_mod_gcd_of_rotate_eq (by rw [hulen]; exact hp_pos) hrot
  have hflat_len : ((List.replicate m (u.take g)).flatten).length = p := by
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
      List.length_take, hulen, Nat.min_eq_left (le_of_lt hg_lt), hm_mul]
  apply List.ext_getElem
  · rw [hulen, hflat_len]
  · intro x h1 h2
    have htake_len : (u.take g).length = g := by
      rw [List.length_take, hulen, Nat.min_eq_left (le_of_lt hg_lt)]
    have hflat_get : ∀ (k : ℕ) (w : List α) (hw : 0 < w.length) (x : ℕ)
        (hx : x < ((List.replicate k w).flatten).length),
        ((List.replicate k w).flatten)[x]'hx = w[x % w.length]'(Nat.mod_lt x hw) := by
      intro k
      induction k with
      | zero => intro w _ x hx; simp at hx
      | succ k ih =>
        intro w hw x hx
        simp only [List.replicate_succ, List.flatten_cons]
        by_cases hxw : x < w.length
        · rw [List.getElem_append_left hxw]
          congr 1
          exact (Nat.mod_eq_of_lt hxw).symm
        · rw [List.getElem_append_right (Nat.le_of_not_lt hxw)]
          rw [ih w hw (x - w.length) (by
            simp only [List.replicate_succ, List.flatten_cons, List.length_append] at hx; omega)]
          congr 1
          have : x = (x - w.length) + w.length := by omega
          conv_rhs => rw [this]
          rw [Nat.add_mod_right]
    rw [hflat_get m (u.take g) (by omega) x h2, List.getElem_take]
    have hmod_g : x % Nat.gcd r u.length = x % (u.take g).length := by
      rw [htake_len, hulen]
    calc u[x]'h1 = u[x % Nat.gcd r u.length]'(Nat.lt_of_lt_of_le
            (Nat.mod_lt _ (Nat.gcd_pos_of_pos_right r (by rw [hulen]; exact hp_pos)))
            (Nat.gcd_le_right r (by rw [hulen]; exact hp_pos))) := hget_mod x h1
      _ = u[x % (u.take g).length]'(by
            rw [htake_len, hulen]; exact lt_trans (Nat.mod_lt x hg_pos) hg_lt) := by
          congr 1

/-- Partial converse (`main.tex:272`): if `w = s[i .. i + ℓ)` has minimal period `p` satisfying
`2 * p ≤ ℓ`, then there is a right closed repeat `s[i .. i + t)` whose next occurrence is `i + p`
and whose right endpoint covers `i + ℓ` (`i + ℓ ≤ i + p + t`). -/
theorem exists_rightClosedRepeat_of_minPeriod_two_mul_le [DecidableEq α]
    {s : List α} {i ℓ : ℕ} (hbound : i + ℓ ≤ s.length) (hℓ : 0 < ℓ)
    (h2p : 2 * KMP.minPeriod (substring s i ℓ) ≤ ℓ) :
    let p := KMP.minPeriod (substring s i ℓ)
    ∃ t, IsRightClosedRepeat s i t ∧ IsNextOcc s i t (i + p) ∧ i + ℓ ≤ i + p + t := by
  set w := substring s i ℓ
  set p := KMP.minPeriod w
  have hwlen : w.length = ℓ := length_substring_of_le hbound
  have hp_pos : 0 < p := KMP.minPeriod_pos (by omega)
  have hp_per : KMP.IsPeriod w p := KMP.isPeriod_minPeriod (by omega)
  have hsub_eq : substring s (i + p) (ℓ - p) = substring s i (ℓ - p) := by
    rw [substring_eq_iff (by omega) (by omega)]
    intro x hx
    have hpx := hp_per x (by omega)
    rw [getElem_substring, getElem_substring] at hpx
    simpa [Nat.add_assoc, Nat.add_comm p x] using hpx.symm
  have hnext : IsNextOcc s i (ℓ - p) (i + p) :=
    ⟨by omega, by omega, by omega, hsub_eq, fun k hik hkip =>
      not_occursAt_between_of_minPeriod hbound h2p hik hkip⟩
  obtain ⟨r, hnext_r, hR_r⟩ := exists_rightClosedRepeat_of_nextOcc hnext
  exact ⟨ℓ - p + r, hR_r, hnext_r, by omega⟩

end PeriodCharacterization

/-! ## Per-Position Sorted Right Closed Repeat Lists -/

section PerPositionLists

variable {α : Type*} [DecidableEq α]

/-- Sorted list of `(t, q)` pairs for all right closed repeats starting at position `i`,
ordered by strictly increasing length `t`. -/
@[expose] def rightClosedRepeatsAt (s : List α) (i : ℕ) : List (ℕ × ℕ) :=
  ((List.range s.length).map (· + 1)).filterMap fun t =>
    if IsRightClosedRepeat s i t then some (t, nextOcc s i t) else none

theorem mem_rightClosedRepeatsAt_iff {s : List α} {i t q : ℕ} :
    (t, q) ∈ rightClosedRepeatsAt s i ↔ IsRightClosedRepeat s i t ∧ IsNextOcc s i t q := by
  simp only [rightClosedRepeatsAt, List.mem_filterMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t', ⟨k, hk, rfl⟩, hif⟩
    by_cases hR : IsRightClosedRepeat s i (k + 1)
    · simp only [hR, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hif
      obtain ⟨rfl, rfl⟩ := hif
      have ⟨q', hq', _⟩ := hR
      rw [nextOcc_eq_of_isNextOcc hq']
      exact ⟨hR, hq'⟩
    · simp only [hR, ↓reduceIte, reduceCtorEq] at hif
  · rintro ⟨hR, hnext⟩
    have ht_pos : 0 < t := hnext.pos_len
    have ht_le : t ≤ s.length := by have := hnext.add_le; omega
    refine ⟨t, ⟨t - 1, by omega, by omega⟩, ?_⟩
    simp only [hR, ↓reduceIte, nextOcc_eq_of_isNextOcc hnext]

theorem pairwise_lt_fst_rightClosedRepeatsAt (s : List α) (i : ℕ) :
    ((rightClosedRepeatsAt s i).map Prod.fst).Pairwise (· < ·) := by
  have hsrc : ((List.range s.length).map (· + 1)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => Nat.succ_lt_succ h
  have hsub : List.Sublist ((rightClosedRepeatsAt s i).map Prod.fst)
      ((List.range s.length).map (· + 1)) := by
    dsimp only [rightClosedRepeatsAt]
    generalize ((List.range s.length).map (· + 1)) = l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.filterMap_cons]
      split_ifs
      · simp only [List.map_cons]
        exact List.Sublist.cons_cons a ih
      · exact List.Sublist.cons a ih
  exact hsrc.sublist hsub

theorem pairwise_lt_snd_rightClosedRepeatsAt (s : List α) (i : ℕ) :
    ((rightClosedRepeatsAt s i).map Prod.snd).Pairwise (· < ·) := by
  have h1 := pairwise_lt_fst_rightClosedRepeatsAt s i
  have hmap : (rightClosedRepeatsAt s i).map Prod.snd =
      ((rightClosedRepeatsAt s i).map Prod.fst).map (nextOcc s i) := by
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨_, hnext⟩ := mem_rightClosedRepeatsAt_iff.mp hp
    exact (nextOcc_eq_of_isNextOcc hnext).symm
  rw [hmap]
  have hnodup : ((rightClosedRepeatsAt s i).map Prod.fst).Nodup := h1.imp ne_of_lt
  have hle : ((rightClosedRepeatsAt s i).map Prod.fst).Pairwise (· ≤ ·) := h1.imp le_of_lt
  have hall : ∀ t ∈ (rightClosedRepeatsAt s i).map Prod.fst, IsRightClosedRepeat s i t := by
    intro t ht
    obtain ⟨⟨t', q'⟩, hmem, rfl⟩ := List.mem_map.mp ht
    exact (mem_rightClosedRepeatsAt_iff.mp hmem).1
  exact (rightClosedRepeats_list_strictMono hnodup hle hall).2

/-- Lemma 2 specialized to `rightClosedRepeatsAt s i`: for any index `x` with `x + 2 < len`,
`q_x + t_x < q_{x + 2}`. -/
theorem rightClosedRepeatsAt_gap {s : List α} {i x : ℕ}
    (hx : x + 2 < (rightClosedRepeatsAt s i).length) :
    ((rightClosedRepeatsAt s i)[x]'(by omega)).2 + ((rightClosedRepeatsAt s i)[x]'(by omega)).1 <
      ((rightClosedRepeatsAt s i)[x + 2]'hx).2 := by
  have h1 := pairwise_lt_fst_rightClosedRepeatsAt s i
  have hall : ∀ t ∈ (rightClosedRepeatsAt s i).map Prod.fst, IsRightClosedRepeat s i t := by
    intro t ht
    obtain ⟨⟨t', q'⟩, hmem, rfl⟩ := List.mem_map.mp ht
    exact (mem_rightClosedRepeatsAt_iff.mp hmem).1
  have hgap := rightClosedRepeats_list_gap h1 hall (x := x) (by simpa using hx)
  simp only [List.getElem_map] at hgap
  have hm0 : IsNextOcc s i ((rightClosedRepeatsAt s i)[x]'(by omega)).1
      ((rightClosedRepeatsAt s i)[x]'(by omega)).2 :=
    (mem_rightClosedRepeatsAt_iff.mp (List.getElem_mem (h := by omega))).2
  have hm2 : IsNextOcc s i ((rightClosedRepeatsAt s i)[x + 2]'hx).1
      ((rightClosedRepeatsAt s i)[x + 2]'hx).2 :=
    (mem_rightClosedRepeatsAt_iff.mp (List.getElem_mem (h := hx))).2
  rw [nextOcc_eq_of_isNextOcc hm0, nextOcc_eq_of_isNextOcc hm2] at hgap
  exact hgap

/-- Total number of entries across all per-position lists `rightClosedRepeatsAt s i` equals
`(rightClosedRepeats s).card`. -/
theorem sum_length_rightClosedRepeatsAt (s : List α) :
    (∑ i ∈ Finset.range s.length, (rightClosedRepeatsAt s i).length) =
      (rightClosedRepeats s).card := by
  have hfiber : ∀ i ∈ Finset.range s.length,
      (rightClosedRepeatsAt s i).length =
        ((rightClosedRepeats s).filter fun p => p.1 = i).card := by
    intro i _
    have hnodup : (rightClosedRepeatsAt s i).Nodup :=
      (pairwise_lt_fst_rightClosedRepeatsAt s i).imp ne_of_lt |>.of_map Prod.fst
        fun _ _ h hab => h (congrArg Prod.fst hab)
    rw [← List.toFinset_card_of_nodup hnodup]
    apply Finset.card_bij (fun p _ => (i, p.1))
    · intro ⟨t, q⟩ hp
      have hmem := mem_rightClosedRepeatsAt_iff.mp (List.mem_toFinset.mp hp)
      exact Finset.mem_filter.mpr ⟨mem_rightClosedRepeats_iff.mpr hmem.1, rfl⟩
    · intro ⟨t₁, q₁⟩ hp₁ ⟨t₂, q₂⟩ hp₂ heq
      have ht : t₁ = t₂ := (Prod.mk.inj heq).2
      subst ht
      have h1 := (mem_rightClosedRepeatsAt_iff.mp (List.mem_toFinset.mp hp₁)).2
      have h2 := (mem_rightClosedRepeatsAt_iff.mp (List.mem_toFinset.mp hp₂)).2
      exact Prod.ext rfl (h1.unique h2)
    · intro ⟨j, t⟩ hp
      obtain ⟨hR, rfl⟩ := Finset.mem_filter.mp hp
      have hR' : IsRightClosedRepeat s j t := mem_rightClosedRepeats_iff.mp hR
      have ⟨q, hq, _⟩ := hR'
      exact ⟨(t, q), List.mem_toFinset.mpr (mem_rightClosedRepeatsAt_iff.mpr ⟨hR', hq⟩), rfl⟩
  rw [Finset.sum_congr rfl hfiber]
  rw [← Finset.card_biUnion]
  · congr 1
    ext ⟨i, t⟩
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨j, _, hmem, rfl⟩; exact hmem
    · intro hmem
      have hR := mem_rightClosedRepeats_iff.mp hmem
      obtain ⟨q, hq, _⟩ := hR
      exact ⟨i, by have := hq.left_add_lt; omega, hmem, rfl⟩
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

end PerPositionLists

/-! ## `TwoPeriodIndex`: `O(n log n)`-Space, `O(1)`-Time 2-Period Query Data Structure -/

section TwoPeriodDataStructure

/-- Static data structure for 2-period queries (`main.tex:324-328`).

Cost model (word RAM in `Cslib.Algorithms.Lean.TimeM ℕ`):
* Each array lookup (`logTable`, `ptrs`, or an entry of `lists[i]`) costs `1` time unit.
* Word space `wordSpace` counts every stored integer entry across `logTable`, `lists`, and `ptrs`.
-/
structure TwoPeriodIndex where
  /-- Length `n` of the indexed string. -/
  len : ℕ
  /-- For each position `i < len`, the array of `(t, q)` pairs of all right closed repeats
  starting at `i`, sorted by increasing length `t`. -/
  lists : Array (Array (ℕ × ℕ))
  /-- For each position `i < len` and `d ≤ Nat.log 2 len`, `ptrs[i][d]` is the count of right
  closed repeats starting at `i` with length `t ≤ 2 ^ d` (equivalently, the 0-based index of the
  first right closed repeat with length `> 2 ^ d`). -/
  ptrs : Array (Array ℕ)
  /-- Precomputed table `logTable[ℓ] = Nat.log 2 (ℓ - 1)` for `0 ≤ ℓ ≤ len`. -/
  logTable : Array ℕ

namespace TwoPeriodIndex

/-- Total number of machine words stored by a `TwoPeriodIndex` (header + pair entries + pointer
table + precomputed log table). -/
@[expose] def wordSpace (idx : TwoPeriodIndex) : ℕ :=
  idx.logTable.size + idx.lists.size +
    idx.lists.foldl (fun acc row => acc + 2 * row.size) 0 +
    idx.ptrs.size +
    idx.ptrs.foldl (fun acc row => acc + row.size) 0

/-- Construct the `TwoPeriodIndex` for a string `s` (`main.tex:324`). -/
@[expose] def build {α : Type*} [DecidableEq α] (s : List α) : TwoPeriodIndex :=
  let n := s.length
  let dCount := Nat.log 2 n + 1
  let lists : Array (Array (ℕ × ℕ)) :=
    Array.ofFn fun i : Fin n => (rightClosedRepeatsAt s i.1).toArray
  let ptrs : Array (Array ℕ) :=
    Array.ofFn fun i : Fin n =>
      let L := rightClosedRepeatsAt s i.1
      Array.ofFn fun d : Fin dCount => L.countP fun p => decide (p.1 ≤ 2 ^ d.1)
  let logTable : Array ℕ :=
    Array.ofFn fun ℓ : Fin (n + 1) => Nat.log 2 (ℓ.1 - 1)
  { len := n, lists := lists, ptrs := ptrs, logTable := logTable }

/-- Probe candidate `row[k]` (if in bounds) and test `i + ℓ ≤ q + t ∧ 2 * (q - i) ≤ ℓ`,
charging `1` lookup tick. -/
@[expose] def probeCandidate (row : Array (ℕ × ℕ)) (i ℓ k : ℕ) : TimeM ℕ (Option ℕ) :=
  ⟨if h : k < row.size then
      let (t, q) := row[k]'h
      if i + ℓ ≤ q + t ∧ 2 * (q - i) ≤ ℓ then some (q - i) else none
    else none,
   1⟩

/-- Probe the 4 consecutive candidates `k, k + 1, k + 2, k + 3` in `row`, returning the first
match and charging at most `4` lookup ticks. -/
@[expose] def probeFour (row : Array (ℕ × ℕ)) (i ℓ k : ℕ) : TimeM ℕ (Option ℕ) := do
  let c0 ← probeCandidate row i ℓ k
  match c0 with
  | some p => pure (some p)
  | none =>
    let c1 ← probeCandidate row i ℓ (k + 1)
    match c1 with
    | some p => pure (some p)
    | none =>
      let c2 ← probeCandidate row i ℓ (k + 2)
      match c2 with
      | some p => pure (some p)
      | none => probeCandidate row i ℓ (k + 3)

private theorem probeFour_time_le (row : Array (ℕ × ℕ)) (i ℓ k : ℕ) :
    (probeFour row i ℓ k).time ≤ 4 := by
  unfold probeFour
  simp only [TimeM.time_bind]
  have ht : ∀ m, (probeCandidate row i ℓ m).time = 1 := fun _ => rfl
  rw [ht]
  cases (probeCandidate row i ℓ k).ret with
  | some _ => simp [TimeM.time_pure]
  | none =>
    simp only [TimeM.time_bind, ht]
    cases (probeCandidate row i ℓ (k + 1)).ret with
    | some _ => simp [TimeM.time_pure]
    | none =>
      simp only [TimeM.time_bind, ht]
      cases (probeCandidate row i ℓ (k + 2)).ret with
      | some _ => simp [TimeM.time_pure]
      | none => simp [ht]

private theorem probeFour_ret (row : Array (ℕ × ℕ)) (i ℓ k : ℕ) :
    (probeFour row i ℓ k).ret =
      match (probeCandidate row i ℓ k).ret with
      | some r => some r
      | none =>
        match (probeCandidate row i ℓ (k + 1)).ret with
        | some r => some r
        | none =>
          match (probeCandidate row i ℓ (k + 2)).ret with
          | some r => some r
          | none => (probeCandidate row i ℓ (k + 3)).ret := by
  unfold probeFour
  simp only [TimeM.ret_bind]
  cases (probeCandidate row i ℓ k).ret with
  | some _ => rfl
  | none =>
    simp only [TimeM.ret_bind]
    cases (probeCandidate row i ℓ (k + 1)).ret with
    | some _ => rfl
    | none =>
      simp only [TimeM.ret_bind]
      cases (probeCandidate row i ℓ (k + 2)).ret with
      | some _ => rfl
      | none => rfl

/-- `O(1)`-time 2-period query on `s[i .. i + ℓ)` (`main.tex:326-328`): checks at most `4`
consecutive right closed repeats starting at `x' = startIdx` and returns `some p` with the minimal
period `p` satisfying `2 * p ≤ ℓ`, or `none` if no such period exists. -/
@[expose] def query (idx : TwoPeriodIndex) (i ℓ : ℕ) : TimeM ℕ (Option ℕ) := do
  if 2 ≤ ℓ ∧ i + ℓ ≤ idx.len then
    -- Step 1: O(1) table lookup for `d = max { d : 2^d < ℓ }` (cost 1)
    let d ← ⟨idx.logTable.getD ℓ 0, 1⟩
    -- Step 2: O(1) pointer lookup for `x' = count { t ≤ 2^(d - 1) }` (cost 1)
    let startIdx ← ⟨if ℓ = 2 then 0 else (idx.ptrs.getD i #[]).getD (d - 1) 0, 1⟩
    let row := idx.lists.getD i #[]
    -- Step 3: Check the 4 consecutive candidates `x'`, `x'+1`, `x'+2`, `x'+3` (cost ≤ 4)
    probeFour row i ℓ startIdx
  else
    ⟨none, 1⟩

/-- `O(1)` worst-case query time (`main.tex:264, 326`): every query performs at most `6`
table/array lookups. -/
theorem query_time_le (idx : TwoPeriodIndex) (i ℓ : ℕ) : (idx.query i ℓ).time ≤ 6 := by
  unfold query
  by_cases hv : 2 ≤ ℓ ∧ i + ℓ ≤ idx.len
  · simp only [hv, and_self, ↓reduceIte, TimeM.time_bind]
    have h4 := probeFour_time_le (idx.lists.getD i #[]) i ℓ
      (if ℓ = 2 then 0 else (idx.ptrs.getD i #[]).getD (idx.logTable.getD ℓ 0 - 1) 0)
    omega
  · simp only [hv, ↓reduceIte]
    decide

private theorem foldl_add_ofFn {n : ℕ} (f : Fin n → ℕ) (init : ℕ) :
    (Array.ofFn f).foldl (fun acc x => acc + x) init =
      init + ∑ i ∈ Finset.range n, if h : i < n then f ⟨i, h⟩ else 0 := by
  rw [← Array.foldl_toList, Array.toList_ofFn]
  have hgen : ∀ (l : List ℕ) (a : ℕ), l.foldl (· + ·) a = a + l.sum := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, List.sum_cons, ih]
      omega
  rw [hgen]
  congr 1
  rw [List.sum_ofFn]
  symm
  refine Finset.sum_bij (fun i hi => ⟨i, Finset.mem_range.mp hi⟩) (fun _ _ => Finset.mem_univ _)
    (fun i₁ _ i₂ _ h => congrArg Fin.val h) (fun i _ => ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩)
    (fun i hi => by simp [Finset.mem_range.mp hi])

private theorem foldl_map_ofFn {β : Type*} {n : ℕ} (f : Fin n → β) (g : β → ℕ) (init : ℕ) :
    (Array.ofFn f).foldl (fun acc x => acc + g x) init =
      init + ∑ i ∈ Finset.range n, if h : i < n then g (f ⟨i, h⟩) else 0 := by
  have h1 : (Array.ofFn f).foldl (fun acc x => acc + g x) init =
      (Array.ofFn (fun i => g (f i))).foldl (fun acc x => acc + x) init := by
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_ofFn, Array.toList_ofFn]
    have hmap : List.ofFn (fun i => g (f i)) = (List.ofFn f).map g := by
      rw [List.map_ofFn]; rfl
    rw [hmap, List.foldl_map]
  rw [h1, foldl_add_ofFn]

/-- `O(n log n)` word-space bound (`main.tex:264, 324`): `TwoPeriodIndex.build s` uses at most
`5 * n * Nat.log 2 n + 4 * n + 1` machine words. -/
theorem wordSpace_build_le {α : Type*} [DecidableEq α] (s : List α) :
    (build s).wordSpace ≤ 5 * s.length * Nat.log 2 s.length + 4 * s.length + 1 := by
  unfold wordSpace build
  dsimp only
  rw [foldl_map_ofFn (g := fun row : Array (ℕ × ℕ) => 2 * row.size),
    foldl_map_ofFn (g := fun row : Array ℕ => row.size)]
  simp only [Array.size_ofFn]
  have hsum1 :
      (∑ i ∈ Finset.range s.length,
        if h : i < s.length then 2 * (rightClosedRepeatsAt s i).toArray.size else 0) =
      2 * (rightClosedRepeats s).card := by
    rw [← sum_length_rightClosedRepeatsAt s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [Finset.mem_range.mp hi]
  have hsum2 :
      (∑ i ∈ Finset.range s.length,
        if h : i < s.length then Nat.log 2 s.length + 1 else 0) =
      s.length * (Nat.log 2 s.length + 1) := by
    have : ∀ i ∈ Finset.range s.length,
        (if h : i < s.length then Nat.log 2 s.length + 1 else 0) = Nat.log 2 s.length + 1 := by
      intro i hi
      simp [Finset.mem_range.mp hi]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hsum1, hsum2]
  have hcard := card_rightClosedRepeats_le s
  have hexp : s.length * (Nat.log 2 s.length + 1) =
      s.length * Nat.log 2 s.length + s.length := by ring
  have h5 : 2 * (2 * s.length * Nat.log 2 s.length) + s.length * Nat.log 2 s.length =
      5 * s.length * Nat.log 2 s.length := by ring
  omega

/-- Helper: on a list whose first components are strictly increasing, `countP (·.1 ≤ B)` is the
exact index separating elements with `.1 ≤ B` from elements with `B < .1`. -/
private theorem countP_split_of_pairwise_lt {L : List (ℕ × ℕ)}
    (hstrict : (L.map Prod.fst).Pairwise (· < ·)) (B : ℕ) :
    let c := L.countP fun p => decide (p.1 ≤ B)
    c ≤ L.length ∧
      (∀ k (hk : k < c), (L[k]'(lt_of_lt_of_le hk List.countP_le_length)).1 ≤ B) ∧
      (∀ k (hk : k < L.length), c ≤ k → B < (L[k]'hk).1) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.pairwise_cons] at hstrict
    obtain ⟨hhead, htail⟩ := hstrict
    obtain ⟨hclen, hlt_c, hge_c⟩ := ih htail
    by_cases ha : a.1 ≤ B
    · have hcp : (a :: L).countP (fun p => decide (p.1 ≤ B)) =
          L.countP (fun p => decide (p.1 ≤ B)) + 1 := by
        simp [ha]
      refine ⟨by simp [hcp]; omega, ?_, ?_⟩
      · intro k hk
        cases k with
        | zero => simpa using ha
        | succ k =>
          simpa using hlt_c k (by omega)
      · intro k hk hge
        cases k with
        | zero => omega
        | succ k =>
          simpa using hge_c k (by simp at hk; omega) (by omega)
    · have hall_gt : ∀ p ∈ L, B < p.1 := by
        intro p hp
        have := hhead p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
        omega
      have hcp0 : L.countP (fun p => decide (p.1 ≤ B)) = 0 := by
        rw [List.countP_eq_zero]
        intro p hp
        simp [Nat.not_le.mpr (hall_gt p hp)]
      have hcp : (a :: L).countP (fun p => decide (p.1 ≤ B)) = 0 := by
        simp [ha, hcp0]
      refine ⟨by simp [hcp], ?_, ?_⟩
      · intro k hk; omega
      · intro k hk _
        cases k with
        | zero => simp; omega
        | succ k =>
          simpa using hall_gt (L[k]'(by simp at hk; omega)) (List.getElem_mem _)

/-- Exact correctness of `TwoPeriodIndex.query` (`main.tex:264, 326-328`): for every valid
substring `s[i .. i + ℓ)` (`i + ℓ ≤ s.length`), `query` returns `some (KMP.minPeriod w)` iff
`0 < ℓ` and `2 * KMP.minPeriod w ≤ ℓ`, and `none` otherwise. -/
theorem query_ret_eq {α : Type*} [DecidableEq α] (s : List α) {i ℓ : ℕ}
    (hbound : i + ℓ ≤ s.length) :
    ((build s).query i ℓ).ret =
      if 0 < ℓ ∧ 2 * KMP.minPeriod (substring s i ℓ) ≤ ℓ then
        some (KMP.minPeriod (substring s i ℓ))
      else none := by
  have hwlen : (substring s i ℓ).length = ℓ := length_substring_of_le hbound
  by_cases hℓ2 : 2 ≤ ℓ
  · have hi_lt : i < s.length := by omega
    have hL_strict_t := pairwise_lt_fst_rightClosedRepeatsAt s i
    have hL_strict_q := pairwise_lt_snd_rightClosedRepeatsAt s i
    have hgetD_log : (build s).logTable.getD ℓ 0 = Nat.log 2 (ℓ - 1) := by
      simp [build, Array.getD, show ℓ < s.length + 1 by omega]
    let d := Nat.log 2 (ℓ - 1)
    let L := rightClosedRepeatsAt s i
    let row := L.toArray
    let startIdx := if ℓ = 2 then 0 else L.countP (fun p => decide (p.1 ≤ 2 ^ (d - 1)))
    have hgetD_ptr : (if ℓ = 2 then 0 else ((build s).ptrs.getD i #[]).getD (d - 1) 0) =
        startIdx := by
      by_cases h2 : ℓ = 2
      · simp [startIdx, h2]
      · have hd_le : d - 1 < Nat.log 2 s.length + 1 := by
          have : Nat.log 2 (ℓ - 1) ≤ Nat.log 2 s.length := Nat.log_mono_right (by omega)
          dsimp only [d]; omega
        simp [startIdx, h2, build, Array.getD, hi_lt, hd_le, L]
    have hgetD_list : (build s).lists.getD i #[] = row := by
      simp [build, Array.getD, hi_lt, row, L]
    -- Key Property 1: Any valid candidate `k` satisfies `startIdx ≤ k`
    have hgood_ge : ∀ k (hk : k < L.length),
        i + ℓ ≤ (L[k]'hk).2 + (L[k]'hk).1 → 2 * ((L[k]'hk).2 - i) ≤ ℓ → startIdx ≤ k := by
      intro k hk hcov h2q
      by_cases h2 : ℓ = 2
      · simp [startIdx, h2]
      · simp only [startIdx, h2, ↓reduceIte]
        have hd_pos : 1 ≤ d := by
          have : 2 ≤ ℓ - 1 := by omega
          exact Nat.le_log_of_pow_le (by omega) (by simpa using this)
        have hpow_lt : 2 ^ d < ℓ := by
          have := Nat.pow_log_le_self 2 (show ℓ - 1 ≠ 0 by omega)
          change 2 ^ Nat.log 2 (ℓ - 1) < ℓ
          omega
        have h2d : 2 * 2 ^ (d - 1) = 2 ^ d := by
          rw [← pow_succ', Nat.sub_add_cancel hd_pos]
        obtain ⟨_, hlt_c, _⟩ := countP_split_of_pairwise_lt hL_strict_t (2 ^ (d - 1))
        by_contra hlt
        push Not at hlt
        have ht_le : (L[k]'hk).1 ≤ 2 ^ (d - 1) := hlt_c k hlt
        omega
    -- Key Property 2: Any valid candidate `k` satisfies `k < startIdx + 4`
    have hgood_lt : ∀ k (hk : k < L.length),
        i + ℓ ≤ (L[k]'hk).2 + (L[k]'hk).1 → 2 * ((L[k]'hk).2 - i) ≤ ℓ → k < startIdx + 4 := by
      intro k hk _ h2q
      by_contra hge
      push Not at hge
      have hq_mono : ∀ a b (ha : a < L.length) (hb : b < L.length),
          a ≤ b → (L[a]'ha).2 ≤ (L[b]'hb).2 := by
        intro a b ha hb hab
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · have hpw := List.pairwise_iff_getElem.mp hL_strict_q
          have := hpw a b (by simpa using ha) (by simpa using hb) hlt
          simp only [List.getElem_map] at this
          exact le_of_lt this
      have h0_lt : startIdx < L.length := by omega
      have h2_lt : startIdx + 2 < L.length := by omega
      have h4_lt : startIdx + 4 < L.length := by omega
      have hq0_gt : i < (L[startIdx]'h0_lt).2 :=
        ((mem_rightClosedRepeatsAt_iff.mp (List.getElem_mem (h := h0_lt))).2).lt
      have ht0_pos : 0 < (L[startIdx]'h0_lt).1 :=
        ((mem_rightClosedRepeatsAt_iff.mp (List.getElem_mem (h := h0_lt))).2).pos_len
      have hgap1 : (L[startIdx]'h0_lt).2 + (L[startIdx]'h0_lt).1 < (L[startIdx + 2]'h2_lt).2 :=
        rightClosedRepeatsAt_gap (s := s) (i := i) (x := startIdx) h2_lt
      have hgap2 : (L[startIdx + 2]'h2_lt).2 + (L[startIdx + 2]'h2_lt).1 <
          (L[startIdx + 4]'h4_lt).2 :=
        rightClosedRepeatsAt_gap (s := s) (i := i) (x := startIdx + 2) h4_lt
      have hq4_le_qk : (L[startIdx + 4]'h4_lt).2 ≤ (L[k]'hk).2 := hq_mono _ _ h4_lt hk hge
      by_cases h2 : ℓ = 2
      · have hq2_le : (L[startIdx + 2]'h2_lt).2 ≤ (L[k]'hk).2 :=
          hq_mono _ _ h2_lt hk (by omega)
        omega
      · have hd_pos : 1 ≤ d := by
          have : 2 ≤ ℓ - 1 := by omega
          exact Nat.le_log_of_pow_le (by omega) (by simpa using this)
        have hℓ_le_pow : ℓ ≤ 2 * 2 ^ d := by
          have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (ℓ - 1)
          rw [pow_succ'] at this
          change ℓ ≤ 2 * 2 ^ Nat.log 2 (ℓ - 1)
          omega
        have h2d : 2 * 2 ^ (d - 1) = 2 ^ d := by
          rw [← pow_succ', Nat.sub_add_cancel hd_pos]
        obtain ⟨_, _, hge_c⟩ := countP_split_of_pairwise_lt hL_strict_t (2 ^ (d - 1))
        have hstart_eq : startIdx = L.countP (fun p => decide (p.1 ≤ 2 ^ (d - 1))) := by
          simp [startIdx, h2]
        have ht0_gt : 2 ^ (d - 1) < (L[startIdx]'h0_lt).1 :=
          hge_c startIdx h0_lt (by change L.countP _ ≤ startIdx; rw [hstart_eq])
        have ht2_gt : 2 ^ (d - 1) < (L[startIdx + 2]'h2_lt).1 :=
          hge_c (startIdx + 2) h2_lt (by change L.countP _ ≤ startIdx + 2; rw [hstart_eq]; omega)
        omega
    -- Key Property 3: Any valid candidate `k` bounds `minPeriod` from above
    have hgood_per : ∀ k (hk : k < L.length),
        i + ℓ ≤ (L[k]'hk).2 + (L[k]'hk).1 → 2 * ((L[k]'hk).2 - i) ≤ ℓ →
        KMP.minPeriod (substring s i ℓ) ≤ (L[k]'hk).2 - i := by
      intro k hk hcov h2q
      have hnext : IsNextOcc s i (L[k]'hk).1 (L[k]'hk).2 :=
        (mem_rightClosedRepeatsAt_iff.mp (List.getElem_mem hk)).2
      have hqlt : (L[k]'hk).2 < i + ℓ := by omega
      have hper := (isPeriod_of_rightClosedRepeat_cover hbound hnext hqlt hcov).2
      exact KMP.minPeriod_le_of_isPeriod (by have := hnext.lt; omega) hper
    -- Helper: relate `probeCandidate row i ℓ k` to `L[k]`
    have hprobe : ∀ k, (probeCandidate row i ℓ k).ret =
        if hk : k < L.length then
          if i + ℓ ≤ (L[k]'hk).2 + (L[k]'hk).1 ∧ 2 * ((L[k]'hk).2 - i) ≤ ℓ then
            some ((L[k]'hk).2 - i)
          else none
        else none := fun k => by simp [probeCandidate, row]
    -- Unfold `query.ret` via `probeFour_ret`
    have hret_eq : ((build s).query i ℓ).ret =
        match (probeCandidate row i ℓ startIdx).ret with
        | some r => some r
        | none =>
          match (probeCandidate row i ℓ (startIdx + 1)).ret with
          | some r => some r
          | none =>
            match (probeCandidate row i ℓ (startIdx + 2)).ret with
            | some r => some r
            | none => (probeCandidate row i ℓ (startIdx + 3)).ret := by
      unfold query
      have hv : 2 ≤ ℓ ∧ i + ℓ ≤ (build s).len := ⟨hℓ2, hbound⟩
      simp only [hv, and_self, ↓reduceIte, TimeM.ret_bind, hgetD_log, hgetD_list]
      rw [show (if ℓ = 2 then 0 else ((build s).ptrs.getD i #[]).getD (d - 1) 0) = startIdx from
        hgetD_ptr]
      exact probeFour_ret row i ℓ startIdx
    rw [hret_eq]
    by_cases h2p : 2 * KMP.minPeriod (substring s i ℓ) ≤ ℓ
    · -- Case A: `2 * minPeriod ≤ ℓ`
      have hcond : 0 < ℓ ∧ 2 * KMP.minPeriod (substring s i ℓ) ≤ ℓ := ⟨by omega, h2p⟩
      simp only [hcond, and_self, ↓reduceIte]
      set p := KMP.minPeriod (substring s i ℓ)
      obtain ⟨tStar, hRStar, hnextStar, hcovStar⟩ :=
        exists_rightClosedRepeat_of_minPeriod_two_mul_le hbound (by omega) h2p
      have hmemStar : (tStar, i + p) ∈ L :=
        mem_rightClosedRepeatsAt_iff.mpr ⟨hRStar, hnextStar⟩
      obtain ⟨kStar, hkStar, hLStar⟩ := List.getElem_of_mem hmemStar
      have hk_ge := hgood_ge kStar hkStar (by rw [hLStar]; exact hcovStar) (by rw [hLStar]; omega)
      have hk_lt := hgood_lt kStar hkStar (by rw [hLStar]; exact hcovStar) (by rw [hLStar]; omega)
      have hval_le : ∀ k (hk : k < L.length), k ≤ kStar →
          i + ℓ ≤ (L[k]'hk).2 + (L[k]'hk).1 → 2 * ((L[k]'hk).2 - i) ≤ ℓ →
          (L[k]'hk).2 - i = p := by
        intro k hk hkle hcov h2q
        have hge_p : p ≤ (L[k]'hk).2 - i := hgood_per k hk hcov h2q
        have hq_le : (L[k]'hk).2 ≤ i + p := by
          rcases eq_or_lt_of_le hkle with rfl | hlt
          · rw [hLStar]
          · have hpw := List.pairwise_iff_getElem.mp hL_strict_q
            have hlt' : (L[k]'hk).2 < (L[kStar]'hkStar).2 := by
              have hmap_lt := hpw k kStar (by simpa using hk) (by simpa using hkStar) hlt
              simp only [List.getElem_map] at hmap_lt
              exact hmap_lt
            rw [hLStar] at hlt'
            omega
        omega
      have hcases : kStar = startIdx ∨ kStar = startIdx + 1 ∨ kStar = startIdx + 2 ∨
          kStar = startIdx + 3 := by omega
      have hprobeStar : (probeCandidate row i ℓ kStar).ret = some p := by
        rw [hprobe kStar]
        have hcov' : i + ℓ ≤ i + p + tStar := hcovStar
        simp only [hkStar, ↓reduceDIte, hLStar, Nat.add_sub_cancel_left, hcov', h2p, and_self,
          ↓reduceIte]
      have hprobe_some : ∀ k ≤ kStar, ∀ r, (probeCandidate row i ℓ k).ret = some r → r = p := by
        intro k hkle r hr
        rw [hprobe k] at hr
        split_ifs at hr with hk hc
        exact (Option.some.inj hr).symm.trans (hval_le k hk hkle hc.1 hc.2)
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [hprobeStar]
      · cases h0 : (probeCandidate row i ℓ startIdx).ret with
        | some r => exact congrArg some (hprobe_some startIdx (by omega) r h0)
        | none => rw [hprobeStar]
      · cases h0 : (probeCandidate row i ℓ startIdx).ret with
        | some r => exact congrArg some (hprobe_some startIdx (by omega) r h0)
        | none =>
          cases h1 : (probeCandidate row i ℓ (startIdx + 1)).ret with
          | some r => exact congrArg some (hprobe_some (startIdx + 1) (by omega) r h1)
          | none => rw [hprobeStar]
      · cases h0 : (probeCandidate row i ℓ startIdx).ret with
        | some r => exact congrArg some (hprobe_some startIdx (by omega) r h0)
        | none =>
          cases h1 : (probeCandidate row i ℓ (startIdx + 1)).ret with
          | some r => exact congrArg some (hprobe_some (startIdx + 1) (by omega) r h1)
          | none =>
            cases h2' : (probeCandidate row i ℓ (startIdx + 2)).ret with
            | some r => exact congrArg some (hprobe_some (startIdx + 2) (by omega) r h2')
            | none => rw [hprobeStar]
    · -- Case B: `¬ 2 * minPeriod ≤ ℓ`
      have hcond : ¬ (0 < ℓ ∧ 2 * KMP.minPeriod (substring s i ℓ) ≤ ℓ) := by tauto
      simp only [hcond, ↓reduceIte]
      have hnone : ∀ k, (probeCandidate row i ℓ k).ret = none := by
        intro k
        rw [hprobe k]
        split_ifs with hk hc
        · exfalso
          have := hgood_per k hk hc.1 hc.2
          omega
        · rfl
        · rfl
      rw [hnone, hnone, hnone, hnone]
  · -- Degenerate case `ℓ < 2`
    have hq_none : ((build s).query i ℓ).ret = none := by
      unfold query
      have hv : ¬ (2 ≤ ℓ ∧ i + ℓ ≤ (build s).len) := by omega
      simp only [hv, ↓reduceIte]
    rw [hq_none]
    have hcond : ¬ (0 < ℓ ∧ 2 * KMP.minPeriod (substring s i ℓ) ≤ ℓ) := by
      rintro ⟨hℓpos, h2p⟩
      have hp_pos : 0 < KMP.minPeriod (substring s i ℓ) := KMP.minPeriod_pos (by omega)
      omega
    simp only [hcond, ↓reduceIte]

/-- Equivalence with the problem specification (`main.tex:263-265`): `query` returns `some p` iff
`s[i .. i + ℓ)` admits a positive period `p'` with `2 * p' ≤ ℓ`, and in that case `p` is the
minimal such period. -/
theorem query_isSome_iff {α : Type*} [DecidableEq α] (s : List α) {i ℓ : ℕ}
    (hbound : i + ℓ ≤ s.length) :
    ((build s).query i ℓ).ret.isSome ↔
      ∃ p, 0 < p ∧ 2 * p ≤ ℓ ∧ KMP.IsPeriod (substring s i ℓ) p := by
  rw [query_ret_eq s hbound]
  constructor
  · intro hsome
    split_ifs at hsome with h
    · refine ⟨KMP.minPeriod (substring s i ℓ), ?_, h.2, ?_⟩
      · exact KMP.minPeriod_pos (by rw [length_substring_of_le hbound]; exact h.1)
      · exact KMP.isPeriod_minPeriod (by rw [length_substring_of_le hbound]; exact h.1)
    · simp at hsome
  · rintro ⟨p', hp'_pos, h2p', hper⟩
    have hℓ_pos : 0 < ℓ := by omega
    have hmin_le : KMP.minPeriod (substring s i ℓ) ≤ p' :=
      KMP.minPeriod_le_of_isPeriod hp'_pos hper
    have hcond : 0 < ℓ ∧ 2 * KMP.minPeriod (substring s i ℓ) ≤ ℓ := ⟨hℓ_pos, by omega⟩
    simp only [hcond, and_self, ↓reduceIte, Option.isSome_some]

end TwoPeriodIndex

/-! ## Concrete Ground Witnesses -/

/-- Ground witness on `s = "banana"`: `s[1 .. 6) = "anana"` has minimal period `2` (`2 * 2 ≤ 5`),
while `s[0 .. 4) = "bana"` has no 2-period (`minPeriod = 3`, `2 * 3 > 4`). -/
theorem banana_twoPeriod_witness :
    ((TwoPeriodIndex.build bananaWord).query 1 5).ret = some 2 ∧
      ((TwoPeriodIndex.build bananaWord).query 0 4).ret = none := by
  constructor <;> decide

end TwoPeriodDataStructure

end Papers.arxiv_2410_00209
