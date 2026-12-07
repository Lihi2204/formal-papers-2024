module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Itzhaki, "Asymptotically Optimal
   Representation of Palindromic Structure", arXiv:2410.09984v3,
   https://arxiv.org/abs/2410.09984v3.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09984.PeriodicRuns
public import Papers.arxiv_2410_09984.RankSelect
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Linear-Space `O(log* n)`-Access Manacher Representation

This module proves **Corollary 5.9** and the **Main Theorem** (`main.tex:533, 625-637`) of
Michael Itzhaki, *"Asymptotically Optimal Representation of Palindromic Structure"*
(`arXiv:2410.09984v3`): for every string `w` of length `n` over an arbitrary alphabet with
decidable equality, the entire Manacher array (all `2 * n + 1` maximal palindrome radii and
lengths) can be represented in `O(n)` bits (`≤ 896 * n + 254` bits, including all scalar headers,
level/scale pointers, and ragged-array offsets) with exact random access in `O(log* n)` worst-case
lookups (`≤ 2 * Nat.logStar (2 * n + 1) + 12`).

## Architecture

Each center `c ≤ 2 * n` is classified by `d = periodicMinPeriod w c`:
* **Case A (`d = 0`, short or non-periodic maximal palindrome)**: `directLen w c = maxPalLen w c` is
  stored in a `CFArray` (`shift = 4`, justified by `shortOrNonPeriodic_cfSeparated`).
* **Case B (`d > 0`, long periodic maximal palindrome with `16 * d ≤ maxPalLen w c`)**: `d` is
  stored in a `CFArray` (`shift = 0`, justified by `periodArray_cfSeparated`), and the unique
  maximal `d`-periodic run `[L, R)` containing `maxPalindrome w c` is indexed at dyadic scale
  `b = Nat.log 2 d` (`D = 2 ^ b ≤ d < 2 * D`, `16 * D ≤ n`):
  - A `RankSelect` bit-vector of length `n / D + 1` marks each scale-`b` run at block
    `u₀ = L / D + 4`. By `distinct_maximalRuns_overlap_lt`, distinct scale-`b` runs overlap in
    `< 4 * D` positions, so their markers are separated by `≥ 12` blocks and `pred1 ((c / 2) / D)`
    recovers `(u₀, r)` unconditionally in `≤ 8` lookups.
  - A compact array `remainders` stores `(L % D, (R - L) % D)` (`2 * b` bits per run) at rank `r`.
  - A `CFArray` (`shift = 1`) stores the block-length quotient `(R - L) / D` at `u₀` (which is
    `CFSeparated 2` because `(R₁ - L₁) / D ≤ (u₀(L₂) - u₀(L₁)) + 4 ≤ 2 * (u₀(L₂) - u₀(L₁))`).
  - Reconstructing `L = (u₀ - 4) * D + remL` and `R = L + q * D + remLen` yields
    `maxPalLen w c = min (c - 2 * L) (2 * R - c)` via `periodic_maxPalindrome_length_eq`.

Summing the `O(n / 2^b + (n / 2^b) * b)` bit cost plus `O((log n)^2)` scale headers/pointers
over all scales `b ≤ log₂(n / 16)` gives `≤ 896 * n + 254` bits overall.

## Main definitions

* `Papers.arxiv_2410_09984.centerScaleRun`, `findScaleRunAt`: scale-`b` maximal run lookup.
* `Papers.arxiv_2410_09984.ScaleTable`, `ScaleTable.build`, `ScaleTable.bitSize`: per-scale index.
* `Papers.arxiv_2410_09984.CompressedManacher`, `CompressedManacher.build`,
  `CompressedManacher.queryLength`, `CompressedManacher.query`, `CompressedManacher.querySteps`,
  `CompressedManacher.bitSize`: full linear-space `O(log* n)`-access Manacher structure.

## Main results

* `Papers.arxiv_2410_09984.CompressedManacher.queryLength_eq`: exact maximal palindrome length
  retrieval at every center `c ≤ 2 * w.length`.
* `Papers.arxiv_2410_09984.CompressedManacher.query_eq_radius`: exact radius retrieval.
* `Papers.arxiv_2410_09984.CompressedManacher.query_manacher_eq`: exact equality with
  `Cslib.Algorithms.Lean.Palindrome.manacher`.
* `Papers.arxiv_2410_09984.CompressedManacher.querySteps_le`: worst-case `O(log* n)` lookups.
* `Papers.arxiv_2410_09984.CompressedManacher.bitSize_le`: unconditional `O(n)` bit space
  (`≤ 896 * w.length + 254`).
* `Papers.arxiv_2410_09984.compressedManacher_main_theorem`: bundled Main Theorem & Corollary 5.9
  (`main.tex:533, 625-637`).
* `Papers.arxiv_2410_09984.compressedManacher_nonPeriodic_witness`,
  `Papers.arxiv_2410_09984.compressedManacher_periodic_witness`: concrete non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2410_09984

open Cslib.Algorithms.Lean.Palindrome

variable {α : Type*}

/-! ## Private arithmetic and list-search helpers -/

private theorem sum_div_two_pow_le_aux (m L : ℕ) :
    ∑ k ∈ Finset.range L, m / 2 ^ k ≤ 2 * m := by
  induction L generalizing m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_le]
  | succ L ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one]
    have hstep : ∑ k ∈ Finset.range L, m / 2 ^ (k + 1) =
        ∑ k ∈ Finset.range L, (m / 2) / 2 ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
    rw [hstep]
    have hih := ih (m / 2)
    omega

private theorem sum_div_two_pow_mul_le_aux (m L : ℕ) :
    ∑ k ∈ Finset.range L, (m / 2 ^ k) * k ≤ 2 * m := by
  induction L generalizing m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_le]
  | succ L ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, Nat.mul_zero, Nat.add_zero]
    have hstep : ∑ k ∈ Finset.range L, (m / 2 ^ (k + 1)) * (k + 1) =
        ∑ k ∈ Finset.range L, ((m / 2) / 2 ^ k) * k +
        ∑ k ∈ Finset.range L, (m / 2) / 2 ^ k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.pow_succ', Nat.div_div_eq_div_mul, Nat.mul_add, Nat.mul_one]
    rw [hstep]
    have h1 := ih (m / 2)
    have h2 := sum_div_two_pow_le_aux (m / 2) L
    omega

private theorem foldl_map_add_aux {β : Type*} (a : Array β) (g : β → ℕ) (init : ℕ) :
    a.foldl (fun acc x ↦ acc + g x) init = init + ∑ i : Fin a.size, g a[i] := by
  have heq : a = Array.ofFn (fun i : Fin a.size ↦ a[i]) := by
    apply Array.ext
    · simp only [Array.size_ofFn]
    · intro i hi₁ hi₂; simp only [Array.getElem_ofFn]; rfl
  conv_lhs => rw [heq]
  rw [← Array.foldl_toList, Array.toList_ofFn]
  have haux : ∀ {n : ℕ} (f : Fin n → β) (z : ℕ),
      (List.ofFn f).foldl (fun acc x ↦ acc + g x) z = z + ∑ i : Fin n, g (f i) := by
    intro n f z
    induction n generalizing z with
    | zero =>
      simp only [List.ofFn_zero, List.foldl_nil, Finset.univ_eq_empty, Finset.sum_empty,
        Nat.add_zero]
    | succ n ih =>
      rw [List.ofFn_succ, List.foldl_cons, ih (fun i ↦ f i.succ) (z + g (f 0)), Fin.sum_univ_succ]
      omega
  exact haux (fun i : Fin a.size ↦ a[i]) init

private theorem findSome?_isSome_of_mem {β γ : Type*} {l : List β} {f : β → Option γ}
    {x : β} {y : γ} (hx : x ∈ l) (hfx : f x = some y) :
    ∃ y', l.findSome? f = some y' := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.findSome?_cons]
    cases hfa : f a with
    | some v => exact ⟨v, rfl⟩
    | none =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · rw [hfa] at hfx; cases hfx
      · exact ih hmem

private theorem mem_of_findSome?_eq_some {β γ : Type*} {l : List β} {f : β → Option γ}
    {y : γ} (h : l.findSome? f = some y) :
    ∃ x ∈ l, f x = some y := by
  induction l with
  | nil => simp only [List.findSome?_nil] at h; cases h
  | cons a as ih =>
    simp only [List.findSome?_cons] at h
    cases hfa : f a with
    | some v =>
      rw [hfa] at h
      cases h
      exact ⟨a, List.mem_cons_self, hfa⟩
    | none =>
      rw [hfa] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

/-! ## Dyadic scale-`b` maximal run indexing -/

/-- For a center `c` whose maximal palindrome has long periodic minimal period
`d = periodicMinPeriod w c ∈ [2^b, 2^(b+1))`, returns its maximal `d`-periodic run `(L, R)`;
otherwise returns `none`. -/
def centerScaleRun [DecidableEq α] (w : List α) (b c : ℕ) : Option (ℕ × ℕ) :=
  let d := periodicMinPeriod w c
  if 0 < d ∧ Nat.log 2 d = b then
    some (maximalRunLeft w d (maxPalLeft w c) (maxPalRight w c),
      maximalRunRight w d (maxPalLeft w c) (maxPalRight w c))
  else none

/-- Searches for the unique scale-`b` maximal run `(L, R)` of `w` whose block marker `L / 2^b + 4`
equals `u`, if one exists. -/
def findScaleRunAt [DecidableEq α] (w : List α) (b u : ℕ) : Option (ℕ × ℕ) :=
  (List.range (2 * w.length + 1)).findSome? fun c ↦
    match centerScaleRun w b c with
    | some (L, R) => if L / 2 ^ b + 4 = u then some (L, R) else none
    | none => none

/-- Indicator bit-vector of length `w.length / 2^b + 1` marking `L / 2^b + 4` for each scale-`b`
maximal run `[L, R)` of `w`. -/
def scaleBitVec [DecidableEq α] (w : List α) (b : ℕ) : Array Bool :=
  Array.ofFn (fun u : Fin (w.length / 2 ^ b + 1) ↦ (findScaleRunAt w b u.val).isSome)

/-- Quotient-length array at scale `b`: stores `(R - L) / 2^b` at each run marker `u = L / 2^b + 4`
and `0` elsewhere. -/
def scaleQArr [DecidableEq α] (w : List α) (b u : ℕ) : ℕ :=
  match findScaleRunAt w b u with
  | some (L, R) => (R - L) / 2 ^ b
  | none => 0

/-- Per-scale index for all long periodic maximal runs with minimal period `d ∈ [2^b, 2^(b+1))`. -/
structure ScaleTable where
  /-- Dyadic scale `b` (`blockStep = 2 ^ b`). -/
  scale : ℕ
  /-- Block step `D = 2 ^ b`. -/
  blockStep : ℕ
  /-- Number of blocks `n_b = n / D + 1`. -/
  len : ℕ
  /-- `O(1)` rank/select index on the `n_b`-bit marker vector. -/
  rs : RankSelect
  /-- Compact array of `(L % D, (R - L) % D)` indexed by 0-based run rank (`2 * b` bits each). -/
  remainders : Array (ℕ × ℕ)
  /-- `CFArray` (`shift = 1`) storing `(R - L) / D` at each marker `u₀ = L / D + 4`. -/
  cfRunLen : CFArray

/-- Construct the scale-`b` index for `w`. -/
def ScaleTable.build [DecidableEq α] (w : List α) (b : ℕ) : ScaleTable :=
  let D := 2 ^ b
  let nb := w.length / D + 1
  let bv := scaleBitVec w b
  let rems := ((specPositions1 bv).map fun u ↦
    match findScaleRunAt w b u with
    | some (L, R) => (L % D, (R - L) % D)
    | none => (0, 0)).toArray
  { scale := b, blockStep := D, len := nb, rs := RankSelect.build bv, remainders := rems,
    cfRunLen := CFArray.build nb 1 nb (scaleQArr w b) }

/-- Bit-space size of a `ScaleTable`: `6` scalar/field headers (`scale`, `blockStep`, `len`,
and pointers to `rs`, `remainders`, `cfRunLen`) + `RankSelect` + `CFArray` + `2 * b` bits per
stored run remainder pair `(L % 2^b, (R - L) % 2^b)`. -/
def ScaleTable.bitSize (st : ScaleTable) : ℕ :=
  6 * Nat.clog 2 (st.len + st.blockStep + st.scale + 2) +
    st.rs.bitSize + st.cfRunLen.bitSize + st.remainders.size * (2 * st.scale)

/-- **Compressed Manacher Representation** (Corollary 5.9 & Main Theorem, `main.tex:533, 625-637`):
stores the entire Manacher array of `w` in `O(n)` bits with `O(log* n)` random access. -/
structure CompressedManacher where
  /-- Length `n = w.length` of the indexed string. -/
  strLen : ℕ
  /-- `CFArray` (`shift = 4`) storing `maxPalLen w c` for short/non-periodic centers (Case A). -/
  cfDirect : CFArray
  /-- `CFArray` (`shift = 0`) storing `periodicMinPeriod w c` for all centers. -/
  cfPeriod : CFArray
  /-- Per-scale maximal-run tables for `b = 0, …, ⌊log₂(n / 16)⌋`. -/
  scales : Array ScaleTable

/-- Build the `CompressedManacher` representation of `w`. -/
def CompressedManacher.build [DecidableEq α] (w : List α) : CompressedManacher :=
  let n := w.length
  let numScales := if n < 16 then 0 else Nat.log 2 (n / 16) + 1
  { strLen := n,
    cfDirect := CFArray.build (2 * n + 1) 4 n (directLen w),
    cfPeriod := CFArray.build (2 * n + 1) 0 n (periodicMinPeriod w),
    scales := Array.ofFn (fun b : Fin numScales ↦ ScaleTable.build w b.val) }

/-- Query the maximal palindrome **length** `maxPalLen w c` at center `c ≤ 2 * n`. -/
def CompressedManacher.queryLength (cm : CompressedManacher) (c : ℕ) : ℕ :=
  let d := cm.cfPeriod.find c
  if d = 0 then
    cm.cfDirect.find c
  else
    let b := Nat.log 2 d
    match cm.scales[b]? with
    | none => 0
    | some st =>
      let u := (c / 2) / st.blockStep
      match st.rs.pred1 u with
      | none => 0
      | some (u₀, r) =>
        let (remL, remLen) := st.remainders.getD r (0, 0)
        let q := st.cfRunLen.find u₀
        let L := (u₀ - 4) * st.blockStep + remL
        let R := L + q * st.blockStep + remLen
        min (c - 2 * L) (2 * R - c)

/-- Query the maximal palindrome **radius** `radius w c` (i.e. `(manacher w)[c]`) at center `c`. -/
def CompressedManacher.query (cm : CompressedManacher) (c : ℕ) : ℕ :=
  cm.queryLength c / 2

/-- Number of primitive array / CF-Array / Rank-Select lookups performed by `query` / `queryLength`
at center `c`. -/
def CompressedManacher.querySteps (cm : CompressedManacher) (c : ℕ) : ℕ :=
  let d := cm.cfPeriod.find c
  let s0 := cm.cfPeriod.findSteps c
  if d = 0 then
    s0 + cm.cfDirect.findSteps c
  else
    let b := Nat.log 2 d
    match cm.scales[b]? with
    | none => s0 + 1
    | some st =>
      let u := (c / 2) / st.blockStep
      let sPred := st.rs.pred1Steps u
      match st.rs.pred1 u with
      | none => s0 + 1 + sPred
      | some (u₀, _) => s0 + 1 + sPred + 1 + st.cfRunLen.findSteps u₀

/-- Exact total bit-space size of `CompressedManacher`, including `O(1)` top-level headers/pointers
(`strLen`, `cfDirect`, `cfPeriod`, `scales`), `O((log n)^2)` per-scale table pointers, both
`CFArray`s, and all `ScaleTable`s. -/
def CompressedManacher.bitSize (cm : CompressedManacher) : ℕ :=
  (4 + cm.scales.size) * Nat.clog 2 (cm.strLen + 2) +
    cm.cfDirect.bitSize + cm.cfPeriod.bitSize +
    cm.scales.foldl (fun acc st ↦ acc + st.bitSize) 0

/-! ## Geometric invariants of scale-`b` maximal runs -/

private structure CenterScaleRunSpec [DecidableEq α] (w : List α) (b c L R : ℕ) : Prop where
  d_pos : 0 < periodicMinPeriod w c
  pow_le_d : 2 ^ b ≤ periodicMinPeriod w c
  d_lt_two_pow : periodicMinPeriod w c < 2 * 2 ^ b
  len_ge : 16 * periodicMinPeriod w c ≤ maxPalLen w c
  left_le : L ≤ maxPalLeft w c
  right_ge : maxPalRight w c ≤ R
  isMaxRun : IsMaximalRun w L R (periodicMinPeriod w c)
  run_len_ge : L + 16 * 2 ^ b ≤ R
  right_le : R ≤ w.length
  marker_lt : L / 2 ^ b + 4 < w.length / 2 ^ b + 1
  marker_le_uc : L / 2 ^ b + 8 ≤ (c / 2) / 2 ^ b
  half_le_right : c / 2 + 8 * 2 ^ b ≤ R
  pal_eq : maxPalLen w c = min (c - 2 * L) (2 * R - c)

private theorem centerScaleRun_spec [DecidableEq α] {w : List α} {b c L R : ℕ}
    (hc : c ≤ 2 * w.length) (h : centerScaleRun w b c = some (L, R)) :
    CenterScaleRunSpec w b c L R := by
  dsimp only [centerScaleRun] at h
  split_ifs at h with hcond
  cases h
  have hd_pos : 0 < periodicMinPeriod w c := hcond.1
  have hlog_eq : Nat.log 2 (periodicMinPeriod w c) = b := hcond.2
  have hD_pos : 0 < 2 ^ b := Nat.pow_pos Nat.two_pos
  have hD_le_d : 2 ^ b ≤ periodicMinPeriod w c := by
    rw [← hlog_eq]
    exact Nat.pow_log_le_self 2 (by omega)
  have hd_lt_2D : periodicMinPeriod w c < 2 * 2 ^ b := by
    have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two (periodicMinPeriod w c)
    rw [hlog_eq, Nat.pow_succ] at hlt
    omega
  have hp := periodicMinPeriod_eq_of_pos hd_pos
  have hmin_eq : minPeriod (maxPalindrome w c) = periodicMinPeriod w c := hp.1.symm
  have h16d : 16 * periodicMinPeriod w c ≤ maxPalLen w c := hp.2
  have hab_sum : maxPalLeft w c + maxPalRight w c = c := maxPalLeft_add_right w c
  have hab_sub : maxPalRight w c - maxPalLeft w c = maxPalLen w c := maxPalRight_sub_left w hc
  have hb'_le : maxPalRight w c ≤ w.length := maxPalRight_le_length w hc
  have hper_ab : IsPeriod (w.extract (maxPalLeft w c) (maxPalRight w c))
      (periodicMinPeriod w c) := by
    rw [← maxPalindrome_eq_extract, ← hmin_eq]
    exact isPeriod_minPeriod (maxPalindrome w c)
  have hmin_ab : minPeriod (w.extract (maxPalLeft w c) (maxPalRight w c)) =
      periodicMinPeriod w c := by
    rw [← maxPalindrome_eq_extract]; exact hmin_eq
  have hrun := isMaximalRun_maximalRunLeft_right w hd_pos
    (by omega : maxPalLeft w c + 2 * periodicMinPeriod w c ≤ maxPalRight w c)
    hb'_le hper_ab hmin_ab
  have hLa := hrun.1
  have hb'R := hrun.2.1
  have hmax := hrun.2.2
  have hRw := hmax.right_le
  have hlen_run : maximalRunLeft w (periodicMinPeriod w c) (maxPalLeft w c) (maxPalRight w c) +
      16 * 2 ^ b ≤
      maximalRunRight w (periodicMinPeriod w c) (maxPalLeft w c) (maxPalRight w c) := by omega
  have hmarker_lt :
      maximalRunLeft w (periodicMinPeriod w c) (maxPalLeft w c) (maxPalRight w c) / 2 ^ b + 4 <
        w.length / 2 ^ b + 1 := by
    have hdiv1 := Nat.add_mul_div_right
      (maximalRunLeft w (periodicMinPeriod w c) (maxPalLeft w c) (maxPalRight w c)) 16 hD_pos
    have hdiv2 :
        (maximalRunLeft w (periodicMinPeriod w c) (maxPalLeft w c) (maxPalRight w c) +
          16 * 2 ^ b) / 2 ^ b ≤ w.length / 2 ^ b :=
      Nat.div_le_div_right (by omega)
    omega
  have hL_le_half :
      maximalRunLeft w (periodicMinPeriod w c) (maxPalLeft w c) (maxPalRight w c) + 8 * 2 ^ b ≤
        c / 2 := by omega
  have hmarker_le_uc :
      maximalRunLeft w (periodicMinPeriod w c) (maxPalLeft w c) (maxPalRight w c) / 2 ^ b + 8 ≤
        (c / 2) / 2 ^ b := by
    have h1 := Nat.add_mul_div_right
      (maximalRunLeft w (periodicMinPeriod w c) (maxPalLeft w c) (maxPalRight w c)) 8 hD_pos
    have h2 := Nat.div_le_div_right (c := 2 ^ b) hL_le_half
    omega
  have hhalf_le_R : c / 2 + 8 * 2 ^ b ≤
      maximalRunRight w (periodicMinPeriod w c) (maxPalLeft w c) (maxPalRight w c) := by omega
  have hpal_eq := periodic_maxPalindrome_length_eq w hc hd_pos (by omega) hLa hb'R hRw
    hmax.isPeriod
  exact ⟨hd_pos, hD_le_d, hd_lt_2D, h16d, hLa, hb'R, hmax, hlen_run, hRw,
    hmarker_lt, hmarker_le_uc, hhalf_le_R, hpal_eq⟩

private theorem scaleRuns_separation [DecidableEq α] {w : List α} {b c₁ c₂ L₁ R₁ L₂ R₂ : ℕ}
    (hc₁ : c₁ ≤ 2 * w.length) (hc₂ : c₂ ≤ 2 * w.length)
    (h1 : centerScaleRun w b c₁ = some (L₁, R₁))
    (h2 : centerScaleRun w b c₂ = some (L₂, R₂))
    (hL : L₁ ≤ L₂) :
    (L₁ = L₂ ∧ R₁ = R₂) ∨
      (R₁ < L₂ + 4 * 2 ^ b ∧
       L₁ / 2 ^ b + 12 ≤ L₂ / 2 ^ b ∧
       (R₁ - L₁) / 2 ^ b ≤ 2 * (L₂ / 2 ^ b - L₁ / 2 ^ b)) := by
  have hs1 := centerScaleRun_spec hc₁ h1
  have hs2 := centerScaleRun_spec hc₂ h2
  have hD_pos : 0 < 2 ^ b := Nat.pow_pos Nat.two_pos
  by_cases hov : periodicMinPeriod w c₁ + periodicMinPeriod w c₂ ≤ min R₁ R₂ - max L₁ L₂
  · have heq := distinct_maximalRuns_overlap_lt hs1.isMaxRun hs2.isMaxRun hov
    exact Or.inl ⟨heq.2.1, heq.2.2⟩
  · right
    have hlt_ov : min R₁ R₂ - max L₁ L₂ < periodicMinPeriod w c₁ + periodicMinPeriod w c₂ :=
      Nat.lt_of_not_ge hov
    rw [Nat.max_eq_right hL] at hlt_ov
    have hR1_lt_R2 : R₁ < R₂ := by
      by_contra hge
      rw [Nat.min_eq_right (Nat.le_of_not_lt hge)] at hlt_ov
      have := hs2.run_len_ge
      have := hs1.d_lt_two_pow
      have := hs2.d_lt_two_pow
      omega
    rw [Nat.min_eq_left (le_of_lt hR1_lt_R2)] at hlt_ov
    have hR1_lt : R₁ < L₂ + 4 * 2 ^ b := by
      have := hs1.d_lt_two_pow
      have := hs2.d_lt_two_pow
      omega
    have hL_gap : L₁ + 12 * 2 ^ b < L₂ := by
      have := hs1.run_len_ge
      omega
    have hdiv_gap : L₁ / 2 ^ b + 12 ≤ L₂ / 2 ^ b := by
      have hadd := Nat.add_mul_div_right L₁ 12 hD_pos
      have hle := Nat.div_le_div_right (c := 2 ^ b) (le_of_lt hL_gap)
      omega
    have hq_le : (R₁ - L₁) / 2 ^ b ≤ 2 * (L₂ / 2 ^ b - L₁ / 2 ^ b) := by
      have hdiv1 := Nat.div_add_mod L₁ (2 ^ b)
      have hdiv2 := Nat.div_add_mod L₂ (2 ^ b)
      have hmod2 : L₂ % 2 ^ b < 2 ^ b := Nat.mod_lt L₂ hD_pos
      have hdiff_lt : R₁ - L₁ < (L₂ / 2 ^ b - L₁ / 2 ^ b + 5) * 2 ^ b := by
        have hmul : (L₂ / 2 ^ b - L₁ / 2 ^ b + 5) * 2 ^ b + (L₁ / 2 ^ b) * 2 ^ b =
            (L₂ / 2 ^ b) * 2 ^ b + 5 * 2 ^ b := by
          rw [Nat.add_mul, Nat.sub_mul, Nat.add_right_comm,
            Nat.sub_add_cancel (Nat.mul_le_mul_right _ (by omega))]
        rw [Nat.mul_comm (2 ^ b) (L₁ / 2 ^ b)] at hdiv1
        rw [Nat.mul_comm (2 ^ b) (L₂ / 2 ^ b)] at hdiv2
        omega
      have hq_lt : (R₁ - L₁) / 2 ^ b < L₂ / 2 ^ b - L₁ / 2 ^ b + 5 :=
        (Nat.div_lt_iff_lt_mul hD_pos).mpr hdiff_lt
      omega
    exact ⟨hR1_lt, hdiv_gap, hq_le⟩

private theorem findScaleRunAt_spec [DecidableEq α] {w : List α} {b u L R : ℕ}
    (h : findScaleRunAt w b u = some (L, R)) :
    ∃ c ≤ 2 * w.length, centerScaleRun w b c = some (L, R) ∧ L / 2 ^ b + 4 = u := by
  dsimp only [findScaleRunAt] at h
  obtain ⟨c, hc_mem, hc_eq⟩ := mem_of_findSome?_eq_some h
  have hc : c ≤ 2 * w.length := by
    have := List.mem_range.mp hc_mem; omega
  cases hcs : centerScaleRun w b c with
  | none => rw [hcs] at hc_eq; cases hc_eq
  | some p =>
    rcases p with ⟨L', R'⟩
    rw [hcs] at hc_eq
    dsimp only at hc_eq
    split_ifs at hc_eq with hu
    cases hc_eq
    exact ⟨c, hc, hcs, hu⟩

private theorem findScaleRunAt_eq_of_centerScaleRun [DecidableEq α] {w : List α} {b c L R : ℕ}
    (hc : c ≤ 2 * w.length) (h : centerScaleRun w b c = some (L, R)) :
    findScaleRunAt w b (L / 2 ^ b + 4) = some (L, R) := by
  have hex : ∃ p, findScaleRunAt w b (L / 2 ^ b + 4) = some p := by
    refine findSome?_isSome_of_mem (x := c) (y := (L, R))
      (List.mem_range.mpr (by omega)) ?_
    rw [h]
    simp only [↓reduceIte]
  obtain ⟨⟨L', R'⟩, hfind⟩ := hex
  obtain ⟨c', hc', hcs', hmark'⟩ := findScaleRunAt_spec hfind
  have heq : L' = L ∧ R' = R := by
    rcases le_total L' L with hle | hge
    · rcases scaleRuns_separation hc' hc hcs' h hle with ⟨hL, hR⟩ | ⟨_, hgap, _⟩
      · exact ⟨hL, hR⟩
      · omega
    · rcases scaleRuns_separation hc hc' h hcs' hge with ⟨hL, hR⟩ | ⟨_, hgap, _⟩
      · exact ⟨hL.symm, hR.symm⟩
      · omega
  rw [hfind, heq.1, heq.2]

private theorem scaleQArr_cfSeparated [DecidableEq α] (w : List α) (b : ℕ) :
    CFSeparated (2 ^ 1) (w.length / 2 ^ b + 1) (scaleQArr w b) := by
  rw [cfSeparated_iff]
  intro u₁ u₂ hu₁ hu₂ hne
  wlog hlt : u₁ < u₂ generalizing u₁ u₂
  · have hgt : u₂ < u₁ := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
    rw [min_comm, Nat.dist_comm]
    exact this u₂ u₁ hu₂ hu₁ hne.symm hgt
  have hdist : Nat.dist u₁ u₂ = u₂ - u₁ := by rw [Nat.dist_eq_max_sub_min]; omega
  rw [hdist, pow_one]
  cases hf1 : findScaleRunAt w b u₁ with
  | none =>
    simp only [scaleQArr, hf1, Nat.zero_min, Nat.zero_le]
  | some p1 =>
    rcases p1 with ⟨L₁, R₁⟩
    cases hf2 : findScaleRunAt w b u₂ with
    | none =>
      simp only [scaleQArr, hf2, Nat.min_zero, Nat.zero_le]
    | some p2 =>
      rcases p2 with ⟨L₂, R₂⟩
      simp only [scaleQArr, hf1, hf2]
      obtain ⟨c₁, hc₁, hcs₁, hm₁⟩ := findScaleRunAt_spec hf1
      obtain ⟨c₂, hc₂, hcs₂, hm₂⟩ := findScaleRunAt_spec hf2
      have hL1_lt_L2 : L₁ ≤ L₂ := by
        by_contra hgt
        have hle : L₂ / 2 ^ b ≤ L₁ / 2 ^ b := Nat.div_le_div_right (Nat.le_of_not_ge hgt)
        omega
      rcases scaleRuns_separation hc₁ hc₂ hcs₁ hcs₂ hL1_lt_L2 with ⟨hL, _⟩ | ⟨_, _, hq⟩
      · subst hL; omega
      · have hmin : min ((R₁ - L₁) / 2 ^ b) ((R₂ - L₂) / 2 ^ b) ≤ (R₁ - L₁) / 2 ^ b :=
          Nat.min_le_left _ _
        omega

private theorem scaleQArr_le [DecidableEq α] (w : List α) (b u : ℕ) :
    scaleQArr w b u ≤ w.length / 2 ^ b + 1 := by
  cases hf : findScaleRunAt w b u with
  | none => simp only [scaleQArr, hf, Nat.zero_le]
  | some p =>
    rcases p with ⟨L, R⟩
    simp only [scaleQArr, hf]
    obtain ⟨c, hc, hcs, _⟩ := findScaleRunAt_spec hf
    have hRw := (centerScaleRun_spec hc hcs).right_le
    have hdiv : (R - L) / 2 ^ b ≤ w.length / 2 ^ b := Nat.div_le_div_right (by omega)
    omega

private theorem scaleBitVec_getD [DecidableEq α] (w : List α) (b u : ℕ) :
    (scaleBitVec w b).getD u false =
      if u < w.length / 2 ^ b + 1 then (findScaleRunAt w b u).isSome else false := by
  simp only [scaleBitVec, Array.getD_eq_getD_getElem?]
  split_ifs with hu
  · rw [Array.getElem?_eq_getElem (by simp only [Array.size_ofFn]; exact hu),
      Option.getD_some, Array.getElem_ofFn]
  · rw [Array.getElem?_eq_none (by simp only [Array.size_ofFn]; omega), Option.getD_none]

private theorem scaleTable_pred1_eq [DecidableEq α] {w : List α} {b c L R : ℕ}
    (hc : c ≤ 2 * w.length) (hcs : centerScaleRun w b c = some (L, R)) :
    (ScaleTable.build w b).rs.pred1 ((c / 2) / 2 ^ b) =
      some (L / 2 ^ b + 4, specRank1 (scaleBitVec w b) (L / 2 ^ b + 4)) ∧
    (ScaleTable.build w b).remainders.getD (specRank1 (scaleBitVec w b) (L / 2 ^ b + 4)) (0, 0) =
      (L % 2 ^ b, (R - L) % 2 ^ b) ∧
    (ScaleTable.build w b).cfRunLen.find (L / 2 ^ b + 4) = (R - L) / 2 ^ b := by
  have hD_pos : 0 < 2 ^ b := Nat.pow_pos Nat.two_pos
  have hs := centerScaleRun_spec hc hcs
  have hu₀_lt : L / 2 ^ b + 4 < w.length / 2 ^ b + 1 := hs.marker_lt
  have hu₀_le_u : L / 2 ^ b + 4 ≤ (c / 2) / 2 ^ b := by have := hs.marker_le_uc; omega
  have hfind_u₀ : findScaleRunAt w b (L / 2 ^ b + 4) = some (L, R) :=
    findScaleRunAt_eq_of_centerScaleRun hc hcs
  have hbv_size : (scaleBitVec w b).size = w.length / 2 ^ b + 1 := by
    simp only [scaleBitVec, Array.size_ofFn]
  have hbv_u₀ : (scaleBitVec w b).getD (L / 2 ^ b + 4) false = true := by
    rw [scaleBitVec_getD]
    simp only [hu₀_lt, ↓reduceIte, hfind_u₀, Option.isSome_some]
  have hrank_pos : 0 < specRank1 (scaleBitVec w b) ((c / 2) / 2 ^ b + 1) :=
    specRank1_pos_of_true (scaleBitVec w b) hu₀_le_u (by omega) hbv_u₀
  obtain ⟨p, r, hpred, hp_le, hp_lt, hp_true, hr_eq, hnone⟩ :=
    RankSelect.pred1_eq (scaleBitVec w b) ((c / 2) / 2 ^ b) hrank_pos
  have hp_eq : p = L / 2 ^ b + 4 := by
    rcases lt_trichotomy p (L / 2 ^ b + 4) with hlt | heq | hgt
    · have hfalse := hnone (L / 2 ^ b + 4) hlt hu₀_le_u
      rw [hbv_u₀] at hfalse
      cases hfalse
    · exact heq
    · exfalso
      rw [scaleBitVec_getD] at hp_true
      split_ifs at hp_true with hp_nb
      cases hfp : findScaleRunAt w b p with
      | none => rw [hfp] at hp_true; cases hp_true
      | some q =>
        rcases q with ⟨L₂, R₂⟩
        obtain ⟨c₂, hc₂, hcs₂, hm₂⟩ := findScaleRunAt_spec hfp
        have hL_lt_L2 : L ≤ L₂ := by
          by_contra hlt2
          have hdiv : L₂ / 2 ^ b ≤ L / 2 ^ b := Nat.div_le_div_right (Nat.le_of_not_ge hlt2)
          omega
        rcases scaleRuns_separation hc hc₂ hcs hcs₂ hL_lt_L2 with ⟨hLeq, _⟩ | ⟨hR1_lt, _, _⟩
        · subst hLeq; omega
        · have hhalf_le_R : c / 2 + 8 * 2 ^ b ≤ R := hs.half_le_right
          have hlt_L2 : c / 2 + 4 * 2 ^ b < L₂ := by omega
          have hadd := Nat.add_mul_div_right (c / 2) 4 hD_pos
          have hdiv_le := Nat.div_le_div_right (c := 2 ^ b) (le_of_lt hlt_L2)
          omega
  subst hp_eq
  subst hr_eq
  refine ⟨hpred, ?_, ?_⟩
  · dsimp only [ScaleTable.build]
    have hget_pos : (specPositions1 (scaleBitVec w b))[specRank1 (scaleBitVec w b)
        (L / 2 ^ b + 4)]? = some (L / 2 ^ b + 4) :=
      specPositions1_getElem?_specRank1 (scaleBitVec w b) (by omega) hbv_u₀
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, hget_pos]
    simp only [Option.map_some, hfind_u₀, Option.getD_some]
  · dsimp only [ScaleTable.build]
    have hcf := CFArray.find_eq (scaleQArr_cfSeparated w b) (fun i _ ↦ scaleQArr_le w b i) hu₀_lt
    rw [hcf]
    simp only [scaleQArr, hfind_u₀]

/-! ## Correctness, `O(log* n)` access time, and `O(n)` bit space -/

private theorem directLen_le_length [DecidableEq α] (w : List α) {i : ℕ}
    (hi : i < 2 * w.length + 1) : directLen w i ≤ w.length :=
  (directLen_le_maxPalLen w i).trans (maxPalLen_le_length w (by omega))

private theorem periodicMinPeriod_le_length [DecidableEq α] (w : List α) {i : ℕ}
    (hi : i < 2 * w.length + 1) : periodicMinPeriod w i ≤ w.length :=
  (periodicMinPeriod_le_maxPalLen w i).trans (maxPalLen_le_length w (by omega))

/-- **Exact maximal palindrome length retrieval**: for every center `c ≤ 2 * w.length`,
`(CompressedManacher.build w).queryLength c = maxPalLen w c`. -/
theorem CompressedManacher.queryLength_eq [DecidableEq α] (w : List α) {c : ℕ}
    (hc : c ≤ 2 * w.length) :
    (CompressedManacher.build w).queryLength c = maxPalLen w c := by
  have hfindP : (CFArray.build (2 * w.length + 1) 0 w.length (periodicMinPeriod w)).find c =
      periodicMinPeriod w c :=
    CFArray.find_eq (shift := 0) (periodArray_cfSeparated w)
      (fun _ hi ↦ periodicMinPeriod_le_length w hi) (by omega)
  have hfindD : (CFArray.build (2 * w.length + 1) 4 w.length (directLen w)).find c =
      directLen w c :=
    CFArray.find_eq (shift := 4) (shortOrNonPeriodic_cfSeparated w)
      (fun _ hi ↦ directLen_le_length w hi) (by omega)
  unfold CompressedManacher.queryLength CompressedManacher.build
  dsimp only
  simp only [hfindP]
  by_cases hd0 : periodicMinPeriod w c = 0
  · simp only [hd0, ↓reduceIte, hfindD]
    exact directLen_eq_of_periodicMinPeriod_eq_zero hd0
  · simp only [hd0, ↓reduceIte]
    set d := periodicMinPeriod w c
    set b := Nat.log 2 d
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have h16d : 16 * d ≤ maxPalLen w c := (periodicMinPeriod_eq_of_pos hd_pos).2
    have hlen_le : maxPalLen w c ≤ w.length := maxPalLen_le_length w hc
    have hn16 : ¬ (w.length < 16) := by omega
    have hd_le_div : d ≤ w.length / 16 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr (by omega)
    have hb_lt : b < if w.length < 16 then 0 else Nat.log 2 (w.length / 16) + 1 := by
      simp only [hn16, ↓reduceIte]
      have hmono : Nat.log 2 d ≤ Nat.log 2 (w.length / 16) := Nat.log_mono_right hd_le_div
      omega
    have hget_scale :
        (Array.ofFn (fun k : Fin (if w.length < 16 then 0 else Nat.log 2 (w.length / 16) + 1) ↦
          ScaleTable.build w k.val))[b]? = some (ScaleTable.build w b) := by
      rw [Array.getElem?_eq_getElem (by simp only [Array.size_ofFn]; exact hb_lt),
        Array.getElem_ofFn]
    rw [hget_scale]
    dsimp only
    set L := maximalRunLeft w d (maxPalLeft w c) (maxPalRight w c)
    set R := maximalRunRight w d (maxPalLeft w c) (maxPalRight w c)
    have hcs : centerScaleRun w b c = some (L, R) := by
      simp only [centerScaleRun, d, b, hd_pos, and_self, ↓reduceIte, L, R]
    have hspec := centerScaleRun_spec hc hcs
    have hst := scaleTable_pred1_eq hc hcs
    have hstep_eq : (ScaleTable.build w b).blockStep = 2 ^ b := rfl
    rw [hstep_eq, hst.1]
    dsimp only
    have hrem := hst.2.1
    dsimp only [Array.getD] at hrem
    rw [hrem, hst.2.2]
    have hL_recon : (L / 2 ^ b + 4 - 4) * 2 ^ b + L % 2 ^ b = L := by
      rw [Nat.add_sub_cancel, Nat.mul_comm, Nat.div_add_mod]
    have hR_recon : L + (R - L) / 2 ^ b * 2 ^ b + (R - L) % 2 ^ b = R := by
      have hRL : L ≤ R := by have := hspec.run_len_ge; omega
      have hdiv := Nat.div_add_mod (R - L) (2 ^ b)
      rw [Nat.mul_comm] at hdiv
      omega
    rw [hL_recon, hR_recon]
    exact hspec.pal_eq.symm

/-- **Exact radius retrieval**: `(CompressedManacher.build w).query c = radius w c` for every
center `c ≤ 2 * w.length`. -/
theorem CompressedManacher.query_eq_radius [DecidableEq α] (w : List α) {c : ℕ}
    (hc : c ≤ 2 * w.length) :
    (CompressedManacher.build w).query c = radius w c := by
  simp only [CompressedManacher.query, CompressedManacher.queryLength_eq w hc, maxPalLen_eq w hc]
  omega

/-- **Agreement with `CslibFrontier` Manacher array**: `(CompressedManacher.build w.toList).query c`
equals `(manacher w)[c]` at every valid center `c < (manacher w).size`. -/
theorem CompressedManacher.query_manacher_eq [DecidableEq α] (w : Array α) {c : ℕ}
    (hc : c < (manacher w).size) :
    (CompressedManacher.build w.toList).query c = (manacher w)[c] := by
  rw [getElem_manacher]
  have hc' : c ≤ 2 * w.toList.length := by
    rw [size_manacher] at hc
    simp only [Array.length_toList]
    omega
  exact CompressedManacher.query_eq_radius w.toList hc'

/-- **Worst-case `O(log* n)` access time** (`main.tex:533, 625-637`): every center `c ≤ 2 * n` is
answered in at most `2 * Nat.logStar (2 * n + 1) + 12` lookups. -/
theorem CompressedManacher.querySteps_le [DecidableEq α] (w : List α) {c : ℕ}
    (hc : c ≤ 2 * w.length) :
    (CompressedManacher.build w).querySteps c ≤ 2 * Nat.logStar (2 * w.length + 1) + 12 := by
  have hfindP : (CFArray.build (2 * w.length + 1) 0 w.length (periodicMinPeriod w)).find c =
      periodicMinPeriod w c :=
    CFArray.find_eq (shift := 0) (periodArray_cfSeparated w)
      (fun _ hi ↦ periodicMinPeriod_le_length w hi) (by omega)
  have hsP : (CFArray.build (2 * w.length + 1) 0 w.length (periodicMinPeriod w)).findSteps c ≤
      Nat.logStar (2 * w.length + 1) + 1 := by
    have h1 := CFArray.findSteps_le (shift := 0) (periodArray_cfSeparated w)
      (fun _ hi ↦ periodicMinPeriod_le_length w hi) (by omega : c < 2 * w.length + 1)
    have h2 : Nat.logStar (periodicMinPeriod w c) ≤ Nat.logStar (2 * w.length + 1) := by
      have hle := periodicMinPeriod_le_length w (by omega : c < 2 * w.length + 1)
      exact Nat.logStar_mono (by omega)
    omega
  unfold CompressedManacher.querySteps CompressedManacher.build
  dsimp only
  simp only [hfindP]
  by_cases hd0 : periodicMinPeriod w c = 0
  · simp only [hd0, ↓reduceIte]
    have hsD : (CFArray.build (2 * w.length + 1) 4 w.length (directLen w)).findSteps c ≤
        Nat.logStar (2 * w.length + 1) + 1 := by
      have h1 := CFArray.findSteps_le (shift := 4) (shortOrNonPeriodic_cfSeparated w)
        (fun _ hi ↦ directLen_le_length w hi) (by omega : c < 2 * w.length + 1)
      have h2 : Nat.logStar (directLen w c) ≤ Nat.logStar (2 * w.length + 1) := by
        have hle := directLen_le_length w (by omega : c < 2 * w.length + 1)
        exact Nat.logStar_mono (by omega)
      omega
    omega
  · simp only [hd0, ↓reduceIte]
    set d := periodicMinPeriod w c
    set b := Nat.log 2 d
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have h16d : 16 * d ≤ maxPalLen w c := (periodicMinPeriod_eq_of_pos hd_pos).2
    have hlen_le : maxPalLen w c ≤ w.length := maxPalLen_le_length w hc
    have hn16 : ¬ (w.length < 16) := by omega
    have hd_le_div : d ≤ w.length / 16 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr (by omega)
    have hb_lt : b < if w.length < 16 then 0 else Nat.log 2 (w.length / 16) + 1 := by
      simp only [hn16, ↓reduceIte]
      have hmono : Nat.log 2 d ≤ Nat.log 2 (w.length / 16) := Nat.log_mono_right hd_le_div
      omega
    have hget_scale :
        (Array.ofFn (fun k : Fin (if w.length < 16 then 0 else Nat.log 2 (w.length / 16) + 1) ↦
          ScaleTable.build w k.val))[b]? = some (ScaleTable.build w b) := by
      rw [Array.getElem?_eq_getElem (by simp only [Array.size_ofFn]; exact hb_lt),
        Array.getElem_ofFn]
    rw [hget_scale]
    dsimp only
    have hsPred :
        (ScaleTable.build w b).rs.pred1Steps ((c / 2) / (ScaleTable.build w b).blockStep) ≤ 8 :=
      RankSelect.pred1Steps_le _ _
    set L := maximalRunLeft w d (maxPalLeft w c) (maxPalRight w c)
    set R := maximalRunRight w d (maxPalLeft w c) (maxPalRight w c)
    have hcs : centerScaleRun w b c = some (L, R) := by
      simp only [centerScaleRun, d, b, hd_pos, and_self, ↓reduceIte, L, R]
    have hspec := centerScaleRun_spec hc hcs
    have hst := scaleTable_pred1_eq hc hcs
    have hstep_eq : (ScaleTable.build w b).blockStep = 2 ^ b := rfl
    rw [hstep_eq] at hsPred ⊢
    rw [hst.1]
    dsimp only
    have hu₀_lt : L / 2 ^ b + 4 < w.length / 2 ^ b + 1 := hspec.marker_lt
    have hsQ : (ScaleTable.build w b).cfRunLen.findSteps (L / 2 ^ b + 4) ≤
        Nat.logStar (2 * w.length + 1) + 1 := by
      dsimp only [ScaleTable.build]
      have h1 := CFArray.findSteps_le (scaleQArr_cfSeparated w b)
        (fun i _ ↦ scaleQArr_le w b i) hu₀_lt
      have hle_val : scaleQArr w b (L / 2 ^ b + 4) ≤ 2 * w.length + 1 := by
        have hq := scaleQArr_le w b (L / 2 ^ b + 4)
        have hdiv : w.length / 2 ^ b ≤ w.length := Nat.div_le_self w.length (2 ^ b)
        omega
      have h2 : Nat.logStar (scaleQArr w b (L / 2 ^ b + 4)) ≤ Nat.logStar (2 * w.length + 1) :=
        Nat.logStar_mono hle_val
      omega
    omega

private theorem sq_add_two_le_five_mul_two_pow_aux (k : ℕ) :
    (k + 2) ^ 2 ≤ 5 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _ | _ | k
    · decide
    · decide
    · have hpow : 5 * 2 ^ (k + 1 + 1 + 1) = 2 * (5 * 2 ^ (k + 1 + 1)) := by
        rw [Nat.pow_succ]; ring
      have hsq : (k + 1 + 1 + 1 + 2) ^ 2 ≤ 2 * (k + 1 + 1 + 2) ^ 2 := by
        have h1 : (k + 1 + 1 + 1 + 2) ^ 2 = k * k + 10 * k + 25 := by ring
        have h2 : (k + 1 + 1 + 2) ^ 2 = k * k + 8 * k + 16 := by ring
        omega
      omega

private theorem log_add_two_sq_le_aux (m : ℕ) : (Nat.log 2 m + 2) ^ 2 ≤ 5 * m + 4 := by
  by_cases hm : m = 0
  · subst hm; decide
  · have hpow : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm
    have h1 := sq_add_two_le_five_mul_two_pow_aux (Nat.log 2 m)
    omega

private theorem clog_add_two_le_aux (m : ℕ) : Nat.clog 2 (m + 2) ≤ Nat.log 2 m + 2 := by
  rw [Nat.clog_le_iff_le_pow Nat.one_lt_two]
  have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two m
  have hpow : 2 ≤ 2 ^ (Nat.log 2 m + 1) := by
    rw [Nat.pow_succ]
    have := Nat.one_le_two_pow (n := Nat.log 2 m)
    omega
  rw [Nat.pow_succ]
  omega

private theorem scaleTable_bitSize_le [DecidableEq α] (w : List α) {b : ℕ}
    (hb : 16 * 2 ^ b ≤ w.length) :
    (ScaleTable.build w b).bitSize ≤
      309 * (w.length / 2 ^ b) + 4 * ((w.length / 2 ^ b) * b) + 6 * (Nat.log 2 w.length + 3) := by
  have hD_pos : 0 < 2 ^ b := Nat.pow_pos Nat.two_pos
  have hdiv_pos : 1 ≤ w.length / 2 ^ b := (Nat.le_div_iff_mul_le hD_pos).mpr (by omega)
  have hnb_le : w.length / 2 ^ b + 1 ≤ 2 * (w.length / 2 ^ b) := by omega
  rw [ScaleTable.bitSize]
  dsimp only [ScaleTable.build]
  have hhdr : Nat.clog 2 ((w.length / 2 ^ b + 1) + 2 ^ b + b + 2) ≤ Nat.log 2 w.length + 3 := by
    have hle1 : w.length / 2 ^ b ≤ w.length := Nat.div_le_self w.length (2 ^ b)
    have hle2 : b < 2 ^ b := Nat.lt_two_pow_self
    have hsum : w.length / 2 ^ b + 1 + 2 ^ b + b + 2 ≤ 4 * (w.length + 1) := by omega
    have hclog_mono : Nat.clog 2 (w.length / 2 ^ b + 1 + 2 ^ b + b + 2) ≤
        Nat.clog 2 (4 * (w.length + 1)) := Nat.clog_mono_right 2 hsum
    have hpow : 4 * (w.length + 1) ≤ 2 ^ (Nat.log 2 w.length + 3) := by
      have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two w.length
      rw [Nat.pow_succ] at hlt
      rw [Nat.pow_add, show (2 : ℕ) ^ 3 = 8 by decide]
      omega
    exact hclog_mono.trans ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hpow)
  have hrs : (RankSelect.build (scaleBitVec w b)).bitSize ≤ 64 * (w.length / 2 ^ b + 1) + 64 := by
    have h := RankSelect.bitSize_le (scaleBitVec w b)
    have hsz : (scaleBitVec w b).size = w.length / 2 ^ b + 1 := by
      simp only [scaleBitVec, Array.size_ofFn]
    omega
  have hcf :
      (CFArray.build (w.length / 2 ^ b + 1) 1 (w.length / 2 ^ b + 1) (scaleQArr w b)).bitSize ≤
        48 * (w.length / 2 ^ b + 1) + 21 := by
    have h := CFArray.bitSize_linear_le (scaleQArr_cfSeparated w b)
      (fun i _ ↦ scaleQArr_le w b i) (by omega : w.length / 2 ^ b + 1 ≤ 2 * (w.length / 2 ^ b + 1))
    omega
  have hrem_sz : ((specPositions1 (scaleBitVec w b)).map fun u ↦
      match findScaleRunAt w b u with
      | some (L, R) => (L % 2 ^ b, (R - L) % 2 ^ b)
      | none => (0, 0)).toArray.size ≤ w.length / 2 ^ b + 1 := by
    simp only [List.size_toArray, List.length_map]
    have hsz : (scaleBitVec w b).size = w.length / 2 ^ b + 1 := by
      simp only [scaleBitVec, Array.size_ofFn]
    exact (specPositions1_length_le (scaleBitVec w b)).trans_eq hsz
  have hrem_bits : ((specPositions1 (scaleBitVec w b)).map fun u ↦
      match findScaleRunAt w b u with
      | some (L, R) => (L % 2 ^ b, (R - L) % 2 ^ b)
      | none => (0, 0)).toArray.size * (2 * b) ≤ 4 * ((w.length / 2 ^ b) * b) := by
    calc
      _ ≤ (w.length / 2 ^ b + 1) * (2 * b) := Nat.mul_le_mul_right (2 * b) hrem_sz
      _ ≤ (2 * (w.length / 2 ^ b)) * (2 * b) := Nat.mul_le_mul_right (2 * b) hnb_le
      _ = 4 * ((w.length / 2 ^ b) * b) := by ring
  omega

/-- **Linear `O(n)` bit-space bound** (`main.tex:533, 625-637`):
`(CompressedManacher.build w).bitSize ≤ 896 * w.length + 254`. -/
theorem CompressedManacher.bitSize_le [DecidableEq α] (w : List α) :
    (CompressedManacher.build w).bitSize ≤ 896 * w.length + 254 := by
  have hD_bits : (CFArray.build (2 * w.length + 1) 4 w.length (directLen w)).bitSize ≤
      108 * w.length + 120 := by
    have h := CFArray.bitSize_linear_le (shift := 4) (shortOrNonPeriodic_cfSeparated w)
      (fun _ hi ↦ directLen_le_length w hi) (by omega : w.length ≤ 2 * (2 * w.length + 1))
    omega
  have hP_bits : (CFArray.build (2 * w.length + 1) 0 w.length (periodicMinPeriod w)).bitSize ≤
      92 * w.length + 64 := by
    have h := CFArray.bitSize_linear_le (shift := 0) (periodArray_cfSeparated w)
      (fun _ hi ↦ periodicMinPeriod_le_length w hi) (by omega : w.length ≤ 2 * (2 * w.length + 1))
    omega
  let numScales := if w.length < 16 then 0 else Nat.log 2 (w.length / 16) + 1
  have hscales_bits :
      (Array.ofFn (fun b : Fin numScales ↦ ScaleTable.build w b.val)).foldl
        (fun acc st ↦ acc + st.bitSize) 0 ≤
        626 * w.length + numScales * (6 * (Nat.log 2 w.length + 3)) := by
    rw [foldl_map_add_aux, Nat.zero_add]
    have hterm : ∀ i : Fin (Array.ofFn (fun b : Fin numScales ↦ ScaleTable.build w b.val)).size,
        (Array.ofFn (fun b : Fin numScales ↦ ScaleTable.build w b.val))[i].bitSize ≤
          309 * (w.length / 2 ^ i.val) + 4 * ((w.length / 2 ^ i.val) * i.val) +
            6 * (Nat.log 2 w.length + 3) := by
      intro i
      simp only [Fin.getElem_fin, Array.getElem_ofFn]
      have hi_lt : i.val < numScales := by simpa only [Array.size_ofFn] using i.isLt
      have h16 : 16 * 2 ^ i.val ≤ w.length := by
        dsimp only [numScales] at hi_lt
        split_ifs at hi_lt with hn16
        · omega
        · have hle_log : i.val ≤ Nat.log 2 (w.length / 16) := by omega
          have hpow : 2 ^ i.val ≤ 2 ^ Nat.log 2 (w.length / 16) :=
            Nat.pow_le_pow_right Nat.two_pos hle_log
          have hdiv_ne : w.length / 16 ≠ 0 := by omega
          have hpow_le : 2 ^ Nat.log 2 (w.length / 16) ≤ w.length / 16 :=
            Nat.pow_log_le_self 2 hdiv_ne
          have hmul : 16 * (w.length / 16) ≤ w.length := Nat.mul_div_le w.length 16
          omega
      exact scaleTable_bitSize_le w h16
    calc
      ∑ i : Fin (Array.ofFn (fun b : Fin numScales ↦ ScaleTable.build w b.val)).size,
          (Array.ofFn (fun b : Fin numScales ↦ ScaleTable.build w b.val))[i].bitSize
        ≤ ∑ i : Fin (Array.ofFn (fun b : Fin numScales ↦ ScaleTable.build w b.val)).size,
            (309 * (w.length / 2 ^ i.val) + 4 * ((w.length / 2 ^ i.val) * i.val) +
              6 * (Nat.log 2 w.length + 3)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ∑ k ∈ Finset.range numScales,
            (309 * (w.length / 2 ^ k) + 4 * ((w.length / 2 ^ k) * k) +
              6 * (Nat.log 2 w.length + 3)) := by
          rw [Fin.sum_univ_eq_sum_range
            (fun k ↦ 309 * (w.length / 2 ^ k) + 4 * ((w.length / 2 ^ k) * k) +
              6 * (Nat.log 2 w.length + 3)), Array.size_ofFn]
      _ = 309 * (∑ k ∈ Finset.range numScales, w.length / 2 ^ k) +
          4 * (∑ k ∈ Finset.range numScales, (w.length / 2 ^ k) * k) +
          numScales * (6 * (Nat.log 2 w.length + 3)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
            Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range]
      _ ≤ 309 * (2 * w.length) + 4 * (2 * w.length) +
            numScales * (6 * (Nat.log 2 w.length + 3)) :=
          Nat.add_le_add_right (Nat.add_le_add
            (Nat.mul_le_mul_left 309 (sum_div_two_pow_le_aux w.length numScales))
            (Nat.mul_le_mul_left 4 (sum_div_two_pow_mul_le_aux w.length numScales))) _
      _ = 626 * w.length + numScales * (6 * (Nat.log 2 w.length + 3)) := by ring
  have hmeta_bits :
      (4 + numScales) * Nat.clog 2 (w.length + 2) +
        numScales * (6 * (Nat.log 2 w.length + 3)) ≤ 70 * w.length + 70 := by
    have hcl : Nat.clog 2 (w.length + 2) ≤ Nat.log 2 w.length + 3 :=
      (clog_add_two_le_aux w.length).trans (by omega)
    have hlog2 : (Nat.log 2 w.length + 3) ^ 2 ≤ 10 * w.length + 10 := by
      have h0 := log_add_two_sq_le_aux w.length
      have hlog_self : Nat.log 2 w.length ≤ w.length := Nat.log_le_self 2 w.length
      have hexp : (Nat.log 2 w.length + 3) ^ 2 =
          (Nat.log 2 w.length + 2) ^ 2 + 2 * (Nat.log 2 w.length + 2) + 1 := by ring
      omega
    have hns : numScales ≤ Nat.log 2 w.length + 1 := by
      dsimp only [numScales]
      split_ifs
      · omega
      · have := Nat.log_mono_right (b := 2) (by omega : w.length / 16 ≤ w.length)
        omega
    calc
      (4 + numScales) * Nat.clog 2 (w.length + 2) +
          numScales * (6 * (Nat.log 2 w.length + 3))
        ≤ (4 + numScales) * (Nat.log 2 w.length + 3) +
            numScales * (6 * (Nat.log 2 w.length + 3)) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hcl) _
      _ = (7 * numScales + 4) * (Nat.log 2 w.length + 3) := by ring
      _ ≤ (7 * (Nat.log 2 w.length + 1) + 4) * (Nat.log 2 w.length + 3) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ 7 * (Nat.log 2 w.length + 3) * (Nat.log 2 w.length + 3) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 7 * (Nat.log 2 w.length + 3) ^ 2 := by ring
      _ ≤ 7 * (10 * w.length + 10) := Nat.mul_le_mul_left 7 hlog2
      _ = 70 * w.length + 70 := by ring
  rw [CompressedManacher.bitSize]
  dsimp only [CompressedManacher.build]
  rw [Array.size_ofFn] at hscales_bits ⊢
  dsimp only [numScales] at hscales_bits hmeta_bits ⊢
  omega

/-- **Main Theorem & Corollary 5.9** (`main.tex:533, 625-637`):
every string `w : List α` of length `n` has a `CompressedManacher` representation occupying
`≤ 896 * n + 254` bits (`O(n)` bits) that answers every maximal palindrome radius and length query
`c ≤ 2 * n` exactly in `≤ 2 * Nat.logStar (2 * n + 1) + 12` lookups (`O(log* n)` time). -/
theorem compressedManacher_main_theorem [DecidableEq α] (w : List α) :
    let cm := CompressedManacher.build w
    cm.bitSize ≤ 896 * w.length + 254 ∧
    (∀ c ≤ 2 * w.length, cm.queryLength c = maxPalLen w c) ∧
    (∀ c ≤ 2 * w.length, cm.query c = radius w c) ∧
    (∀ c ≤ 2 * w.length, cm.querySteps c ≤ 2 * Nat.logStar (2 * w.length + 1) + 12) :=
  ⟨CompressedManacher.bitSize_le w,
   fun _ hc ↦ CompressedManacher.queryLength_eq w hc,
   fun _ hc ↦ CompressedManacher.query_eq_radius w hc,
   fun _ hc ↦ CompressedManacher.querySteps_le w hc⟩

/-! ## Concrete non-degenerate witnesses -/

/-- Non-vacuity witness for Lemma 5.1 (`nonPeriodic_manacher_cfArray`) and `CompressedManacher`
on a non-trivial non-periodic ternary string `[0, 1, 2, 0, 2, 1]`. -/
theorem compressedManacher_nonPeriodic_witness :
    let w : List (Fin 3) := [0, 1, 2, 0, 2, 1]
    (∀ c ≤ 2 * w.length, ¬ IsPeriodic (maxPalindrome w c)) ∧
    (CompressedManacher.build w).bitSize ≤ 896 * w.length + 254 ∧
    (CompressedManacher.build w).queryLength 7 = maxPalLen w 7 := by
  dsimp only
  let w : List (Fin 3) := [0, 1, 2, 0, 2, 1]
  refine ⟨?_, CompressedManacher.bitSize_le w,
    CompressedManacher.queryLength_eq w (by decide)⟩
  intro c hc
  have hc' : c ≤ 12 := by simpa only [w, List.length_cons, List.length_nil] using hc
  interval_cases c <;> decide

/-- Non-vacuity witness exercising Case B (long periodic scale-0 run) and Case A simultaneously
on the length-41 binary string `0^20 ++ [1] ++ 0^20`. -/
theorem compressedManacher_periodic_witness :
    let w : List (Fin 2) := List.replicate 20 0 ++ [1] ++ List.replicate 20 0
    w.length = 41 ∧
    16 ≤ maxPalLen w 20 ∧
    periodicMinPeriod w 20 = 1 ∧
    (CompressedManacher.build w).queryLength 20 = 20 ∧
    (CompressedManacher.build w).queryLength 41 = 41 ∧
    (CompressedManacher.build w).bitSize ≤ 896 * 41 + 254 := by
  dsimp only
  set w : List (Fin 2) := List.replicate 20 0 ++ [1] ++ List.replicate 20 0
  have hlen : w.length = 41 := by decide
  have hq20 : (CompressedManacher.build w).queryLength 20 = maxPalLen w 20 :=
    CompressedManacher.queryLength_eq w (by decide)
  have hq41 : (CompressedManacher.build w).queryLength 41 = maxPalLen w 41 :=
    CompressedManacher.queryLength_eq w (by decide)
  have hbits := CompressedManacher.bitSize_le w
  rw [hlen] at hbits
  have hrad20 : radius w 20 = 10 := by
    apply le_antisymm
    · exact radius_le_half w 20
    · exact (isPalRadius_iff_le_radius (by decide)).mp ⟨by decide, by decide, by decide⟩
  have hrad41 : radius w 41 = 20 := by
    apply le_antisymm
    · exact radius_le_half w 41
    · exact (isPalRadius_iff_le_radius (by decide)).mp ⟨by decide, by decide, by decide⟩
  have hlen20 : maxPalLen w 20 = 20 := by rw [maxPalLen_eq w (by decide), hrad20]
  have hlen41 : maxPalLen w 41 = 41 := by rw [maxPalLen_eq w (by decide), hrad41]
  have hmin20 : minPeriod (maxPalindrome w 20) = 1 := by
    apply le_antisymm
    · apply minPeriod_le_of_isPeriod (by decide)
      rw [maxPalindrome_eq_extract]
      have hsum := maxPalLeft_add_right w 20
      have hsub := maxPalRight_sub_left w (by decide : 20 ≤ 2 * w.length)
      have hL20 : maxPalLeft w 20 = 0 := by omega
      have hR20 : maxPalRight w 20 = 20 := by omega
      rw [hL20, hR20]
      decide
    · exact minPeriod_pos (by rw [length_maxPalindrome_eq w (by decide), hlen20]; decide)
  have hp20 : periodicMinPeriod w 20 = 1 := by
    rw [periodicMinPeriod_eq_of_ge (by omega) (by omega), hmin20]
  refine ⟨hlen, by omega, hp20, by omega, by omega, hbits⟩

end Papers.arxiv_2410_09984
