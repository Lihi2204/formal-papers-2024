module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samanyu Ganesh, Lanxuan Xia, Bole Ying,
   "More results on stack-sorting for set partitions", arXiv:2408.05377 (v1),
   https://arxiv.org/abs/2408.05377v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2408_05377.StackSort

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn

/-!
# Preimage Growth and Fertility Numbers under Deterministic Stack-Sorting

This module formalizes, under standard Lean axioms, the preimage enumeration, exponential
maximum-preimage growth, and fertility number theorems for the deterministic stack-sorting maps
$\phi_{\overline{aba}}$ and $\phi_{aba}$ on set partitions in Ganesh, Xia, and Ying
(`arXiv:2408.05377v1`).

## Main declarations

- `Papers.arxiv_2408_05377.card_preimageFinset_stdMap_phiConsAba`,
  `Papers.arxiv_2408_05377.card_preimageFinset_stdMap_phiAba`: bijection between standardized set
  partition preimages under `stdMap` and word-level multiset-permutation preimages of any
  standardized target sequence.
- `Papers.arxiv_2408_05377.consExpTarget`,
  `Papers.arxiv_2408_05377.isStandardized_consExpTarget`,
  `Papers.arxiv_2408_05377.mem_standardizedSeqs_consExpTarget`: canonical witness family
  $0 \, 1 \cdots (m-1) \, m^k$ of length $m + k$.
- `Papers.arxiv_2408_05377.card_preimage_consExpTarget_two_two`,
  `Papers.arxiv_2408_05377.card_preimage_consExpTarget_two_two_ne_choose`: exact preimage count
  at $(m, k) = (2, 2)$ under $\phi_{\overline{aba}}$, witnessing the overcount in the intermediate
  binomial expression $\binom{k+m-1}{k-1}$.
- `Papers.arxiv_2408_05377.two_pow_le_card_preimage_consExpTarget`,
  `Papers.arxiv_2408_05377.two_pow_le_maxPreimages_phiConsAba`,
  `Papers.arxiv_2408_05377.exists_exp_lower_bound_maxPreimages_phiConsAba`: constructive
  $2^{k-1}$ preimage family and exponential growth of maximum preimage counts under
  $\phi_{\overline{aba}}$.
- `Papers.arxiv_2408_05377.card_preimage_phiAba_consExpTarget`,
  `Papers.arxiv_2408_05377.choose_le_maxPreimages_phiAba`,
  `Papers.arxiv_2408_05377.two_pow_le_maxPreimages_phiAba`,
  `Papers.arxiv_2408_05377.exists_exp_lower_bound_maxPreimages_phiAba`: exact binomial preimage
  count $\binom{k+m-1}{k-1}$ on `consExpTarget m k` and exponential growth of maximum preimage
  counts under $\phi_{aba}$.
- `Papers.arxiv_2408_05377.fertConsTarget`,
  `Papers.arxiv_2408_05377.mem_standardizedSeqs_fertConsTarget`,
  `Papers.arxiv_2408_05377.card_preimage_fertConsTarget`,
  `Papers.arxiv_2408_05377.exists_card_preimage_phiConsAba_eq`,
  `Papers.arxiv_2408_05377.isFertilityNumber_phiConsAba`: every positive integer $f$ is a
  fertility number under $\phi_{\overline{aba}}$, realized in every length $n \ge f + 1$.
- `Papers.arxiv_2408_05377.fertAbaTarget`,
  `Papers.arxiv_2408_05377.mem_standardizedSeqs_fertAbaTarget`,
  `Papers.arxiv_2408_05377.card_preimage_fertAbaTarget`,
  `Papers.arxiv_2408_05377.exists_card_preimage_phiAba_eq`,
  `Papers.arxiv_2408_05377.isFertilityNumber_phiAba`: every positive integer $f$ is a fertility
  number under $\phi_{aba}$, realized in every length $n \ge f + 1$.

## Source correspondence

Source file: `proofs2.tex`:

- `\label{pconsimg_exp}` (`proofs2.tex:4-12`): `two_pow_le_card_preimage_consExpTarget`,
  `two_pow_le_maxPreimages_phiConsAba`, `exists_exp_lower_bound_maxPreimages_phiConsAba`.
- `\label{pimg_exp}` (`proofs2.tex:14-20`): `card_preimage_phiAba_consExpTarget`,
  `choose_le_maxPreimages_phiAba`, `two_pow_le_maxPreimages_phiAba`,
  `exists_exp_lower_bound_maxPreimages_phiAba`.
- `\label{fert_aba_cons}` (`proofs2.tex:24-36`): `card_preimage_fertConsTarget`,
  `exists_card_preimage_phiConsAba_eq`, `isFertilityNumber_phiConsAba`.
- `\label{fert_aba}` (`proofs2.tex:40-51`): `card_preimage_fertAbaTarget`,
  `exists_card_preimage_phiAba_eq`, `isFertilityNumber_phiAba`.

## Formalization Notes

In the proof of `\label{pconsimg_exp}` (`proofs2.tex:9-11` in
`arXiv:2408.05377v1`), the intermediate step claims that $p^* = a_1 a_2 \cdots a_n a_{n+1}^k$ has
$\binom{k+n-1}{k-1}$ preimages under $\phi_{\overline{aba}}$. Under consecutive pattern avoidance,
placing two or more distinct singletons into the same gap between adjacent copies of $a_{n+1}$
does not sandwich them consecutively: at $n = 2, k = 2$, $p^* = 0122$ has $2$ preimages rather than
$\binom{3}{1} = 3$ (`card_preimage_consExpTarget_two_two`,
`card_preimage_consExpTarget_two_two_ne_choose`), because `phiConsAba [2, 0, 1, 2] = [2, 1, 0, 2]`.
Restricting each of the $k - 1$ gaps between copies of $a_{n+1}$ to hold at most one singleton
yields $2^{k-1}$ genuine preimages whenever $k - 1 \le n$
(`two_pow_le_card_preimage_consExpTarget`), establishing the theorem statement
`\label{pconsimg_exp}` (`two_pow_le_maxPreimages_phiConsAba`,
`exists_exp_lower_bound_maxPreimages_phiConsAba`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2408_05377

open scoped List

/-! ### 1. Word-Permutation to Standardized-Preimage Bijection -/

/-- Whenever two natural-number sock sequences have the same standardization, there is a map
injective on `{x | x ∈ u}` carrying `u` to `v`. -/
private lemma exists_injOn_map_eq_of_standardize_eq {u v : List ℕ}
    (h : standardize u = standardize v) :
    ∃ f : ℕ → ℕ, Set.InjOn f {x | x ∈ u} ∧ u.map f = v := by
  obtain ⟨hlen, heq⟩ := standardize_eq_iff.1 h
  let f : ℕ → ℕ := fun x ↦ if hx : u.idxOf x < u.length then v[u.idxOf x]'(hlen ▸ hx) else 0
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx_lt : u.idxOf x < u.length := List.idxOf_lt_length_of_mem hx
    have hy_lt : u.idxOf y < u.length := List.idxOf_lt_length_of_mem hy
    have hfx : f x = v[u.idxOf x]'(hlen ▸ hx_lt) := dite_eq_left hx_lt
    have hfy : f y = v[u.idxOf y]'(hlen ▸ hy_lt) := dite_eq_left hy_lt
    rw [hfx, hfy] at hxy
    have hu := (heq (u.idxOf x) (u.idxOf y) hx_lt hy_lt _ _).2 hxy
    rwa [List.getElem_idxOf hx_lt, List.getElem_idxOf hy_lt] at hu
  · refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
    have hi_u : i < u.length := by simpa using hi₁
    have hx_lt : u.idxOf (u[i]'hi_u) < u.length :=
      List.idxOf_lt_length_of_mem (List.getElem_mem hi_u)
    have hfx : f (u[i]'hi_u) = v[u.idxOf (u[i]'hi_u)]'(hlen ▸ hx_lt) := dite_eq_left hx_lt
    have hueq : u[u.idxOf (u[i]'hi_u)]'hx_lt = u[i]'hi_u := List.getElem_idxOf hx_lt
    have hveq : v[u.idxOf (u[i]'hi_u)]'(hlen ▸ hx_lt) = v[i]'hi₂ :=
      (heq _ _ hx_lt hi_u _ hi₂).1 hueq
    simpa [hfx] using hveq

/-- General counting bridge for any multiset-preserving, `InjOn`-equivariant map `φ` on sock
sequences: for any standardized target `q`, `standardize` restricts to a bijection from
`{w ∈ q.permutations.toFinset | φ w = q}` onto `preimageFinset (stdMap φ) q`. -/
private lemma card_preimageFinset_stdMap_eq_card_perm_filter
    {φ : List ℕ → List ℕ}
    (hperm : ∀ w, φ w ~ w)
    (hmap : ∀ {f : ℕ → ℕ} {w : List ℕ}, Set.InjOn f {x | x ∈ w} → φ (w.map f) = (φ w).map f)
    (hstd : ∀ w, standardize (φ (standardize w)) = standardize (φ w))
    {q : List ℕ} (hq : IsStandardized q) :
    (preimageFinset (stdMap φ) q).card =
      (q.permutations.toFinset.filter (fun w ↦ φ w = q)).card := by
  symm
  refine Finset.card_bij (fun w _ ↦ standardize w) (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ hEq ↦ ?_)
    (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at hw
    rw [mem_preimageFinset]
    refine ⟨(length_standardize w).trans hw.1.length_eq, isStandardized_standardize w, ?_⟩
    rw [stdMap_def, hstd w, hw.2, isStandardized_def.1 hq]
  · simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at hw₁ hw₂
    obtain ⟨f, hf_inj, hmap_w⟩ := exists_injOn_map_eq_of_standardize_eq hEq
    have hq_map : q.map f = q := by
      calc
        q.map f = (φ w₁).map f := by rw [hw₁.2]
        _ = φ (w₁.map f) := (hmap hf_inj).symm
        _ = φ w₂ := by rw [hmap_w]
        _ = q := hw₂.2
    have hfix_q : ∀ x ∈ q, f x = x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hgi := congrArg (fun l ↦ l[i]?) hq_map
      rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hgi
      exact hgi
    have hw_id : w₁.map f = w₁ :=
      (List.map_congr_left fun x hx ↦ hfix_q x (hw₁.1.mem_iff.1 hx)).trans (List.map_id w₁)
    exact hw_id.symm.trans hmap_w
  · obtain ⟨_, hp_std, hp_eq⟩ := mem_preimageFinset.1 hp
    have hstd_rq : standardize (φ p) = standardize q := by
      rw [stdMap_def] at hp_eq
      exact hp_eq.trans (isStandardized_def.1 hq).symm
    obtain ⟨f, hf_inj, hmap_r⟩ := exists_injOn_map_eq_of_standardize_eq hstd_rq
    have hf_p : Set.InjOn f {x | x ∈ p} := fun x hx y hy hxy ↦
      hf_inj ((hperm p).mem_iff.2 hx) ((hperm p).mem_iff.2 hy) hxy
    refine ⟨p.map f, ?_, ?_⟩
    · simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
      have hphi_w : φ (p.map f) = q := (hmap hf_p).trans hmap_r
      exact ⟨(hperm (p.map f)).symm.trans (hphi_w ▸ List.Perm.refl q), hphi_w⟩
    · rw [standardize_map_of_injOn hf_p, isStandardized_def.1 hp_std]

/-- For any standardized sock sequence `q`, the standardized set-partition preimages of `q` under
`stdMap phiConsAba` are in bijection with the multiset permutations `w` of `q` satisfying
`phiConsAba w = q`. -/
theorem card_preimageFinset_stdMap_phiConsAba {q : List ℕ} (hq : IsStandardized q) :
    (preimageFinset (stdMap phiConsAba) q).card =
      (q.permutations.toFinset.filter (fun w ↦ phiConsAba w = q)).card :=
  card_preimageFinset_stdMap_eq_card_perm_filter phiConsAba_perm
    (fun hf ↦ phiConsAba_map_of_injOn hf) standardize_phiConsAba_standardize hq

/-- For any standardized sock sequence `q`, the standardized set-partition preimages of `q` under
`stdMap phiAba` are in bijection with the multiset permutations `w` of `q` satisfying
`phiAba w = q`. -/
theorem card_preimageFinset_stdMap_phiAba {q : List ℕ} (hq : IsStandardized q) :
    (preimageFinset (stdMap phiAba) q).card =
      (q.permutations.toFinset.filter (fun w ↦ phiAba w = q)).card :=
  card_preimageFinset_stdMap_eq_card_perm_filter phiAba_perm
    (fun hf ↦ phiAba_map_of_injOn hf) standardize_phiAba_standardize hq

/-! ### 2. Exponential Preimage Growth under $\phi_{\overline{aba}}$ -/

/-- Canonical exponential-preimage witness target $0 \, 1 \cdots (m-1) \, m^k$ of length $m + k$. -/
def consExpTarget (m k : ℕ) : List ℕ :=
  List.range m ++ List.replicate k m

theorem consExpTarget_def (m k : ℕ) :
    consExpTarget m k = List.range m ++ List.replicate k m := rfl

@[simp, grind =]
theorem length_consExpTarget (m k : ℕ) :
    (consExpTarget m k).length = m + k := by
  simp [consExpTarget]

private lemma getElem_eq_of_getElem? {α : Type*} {l : List α} {i : ℕ} {hi : i < l.length} {a : α}
    (h : l[i]? = some a) : l[i]'hi = a :=
  Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)

/-- For all `m, k : ℕ`, `consExpTarget m k` is standardized. -/
theorem isStandardized_consExpTarget (m k : ℕ) : IsStandardized (consExpTarget m k) := by
  rw [isStandardized_iff_rgf]
  intro i hi x hx
  have hrange : ∀ y < m, (consExpTarget m k)[y]? = some y := fun y hy ↦ by
    rw [consExpTarget_def, List.getElem?_append_left (by simpa using hy),
      List.getElem?_eq_getElem (by simpa using hy), List.getElem_range]
  by_cases him : i < m
  · have hgi : (consExpTarget m k)[i]'hi = i := getElem_eq_of_getElem? (hrange i him)
    rw [hgi] at hx
    exact ⟨x, hx, getElem_eq_of_getElem? (hrange x (lt_trans hx him))⟩
  · have hmi : m ≤ i := not_lt.1 him
    have hgi : (consExpTarget m k)[i]'hi = m := getElem_eq_of_getElem? <| by
      have hi_len := hi; rw [length_consExpTarget] at hi_len
      rw [consExpTarget_def, List.getElem?_append_right (by simpa using hmi),
        List.getElem?_replicate]
      exact ite_eq_left (by simp; omega)
    rw [hgi] at hx
    exact ⟨x, lt_of_lt_of_le hx hmi, getElem_eq_of_getElem? (hrange x hx)⟩

/-- `consExpTarget m k` belongs to `standardizedSeqs (m + k)` for all `m` and `k`. -/
theorem mem_standardizedSeqs_consExpTarget (m k : ℕ) :
    consExpTarget m k ∈ standardizedSeqs (m + k) :=
  mem_standardizedSeqs.2 ⟨length_consExpTarget m k, isStandardized_consExpTarget m k⟩

/-- Structural-fuel evaluation of `sandwichRun` for finite kernel reduction on small benchmarks. -/
private def sandwichFuel : ℕ → List ℕ → List ℕ × List ℕ
  | 0, p => ([], p)
  | fuel + 1, p =>
    match premierSandwichedIdx? p with
    | none => ([], p)
    | some j =>
      let res := sandwichFuel fuel (p.eraseIdx (j + 1))
      (p.getD (j + 1) 0 :: res.1, res.2)

private lemma sandwichRun_eq_sandwichFuel :
    ∀ (fuel : ℕ) (p : List ℕ), p.length ≤ fuel → sandwichRun p = sandwichFuel fuel p
  | 0, p, h => by
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h); simp [sandwichFuel]
  | fuel + 1, p, h => by
    cases hp : premierSandwichedIdx? p with
    | none => simp [sandwichFuel, hp, sandwichRun_none hp]
    | some j =>
      have hj : j + 2 < p.length := (premierSandwichedIdx?_eq_some_iff.1 hp).1.1
      have hlt : j + 1 < p.length := by omega
      have her_le : (p.eraseIdx (j + 1)).length ≤ fuel := by
        rw [List.length_eraseIdx_of_lt hlt]; omega
      simp only [sandwichFuel, hp]
      rw [sandwichRun_some hp, sandwichRun_eq_sandwichFuel fuel _ her_le,
        List.getD_eq_getElem _ 0 hlt]

/-- At `(m, k) = (2, 2)`, `consExpTarget 2 2 = [0, 1, 2, 2]` has exact preimage count `2` under
`stdMap phiConsAba`. -/
theorem card_preimage_consExpTarget_two_two :
    (preimageFinset (stdMap phiConsAba) (consExpTarget 2 2)).card = 2 := by
  rw [card_preimageFinset_stdMap_phiConsAba (isStandardized_consExpTarget 2 2)]
  let q : List ℕ := [0, 1, 2, 2]
  let words3_4 : List (List ℕ) :=
    [0, 1, 2].flatMap fun a ↦ [0, 1, 2].flatMap fun b ↦
      [0, 1, 2].flatMap fun c ↦ [0, 1, 2].map fun d ↦ [a, b, c, d]
  let f : List ℕ → Bool := fun w ↦
    decide ((sandwichFuel 4 w).1 ++ (sandwichFuel 4 w).2.reverse = q)
  have hfilt : words3_4.filter f = [[2, 0, 2, 1], [2, 2, 1, 0]] := by decide
  have hset : (consExpTarget 2 2).permutations.toFinset.filter
      (fun w ↦ phiConsAba w = consExpTarget 2 2) = {[2, 0, 2, 1], [2, 2, 1, 0]} := by
    have hq : consExpTarget 2 2 = q := rfl
    rw [hq]; ext w
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hw_perm, hphi⟩
      have hlen : w.length = 4 := hw_perm.length_eq
      have hmem3 : ∀ x ∈ w, x ∈ ([0, 1, 2] : List ℕ) := fun x hx ↦ by
        have hxq : x ∈ q := hw_perm.mem_iff.1 hx
        simp only [q, List.mem_cons, List.not_mem_nil, or_false] at hxq ⊢
        rcases hxq with rfl | rfl | rfl | rfl <;> simp
      have hw_in : w ∈ words3_4 := by
        rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hlen
        simp only [words3_4, List.mem_flatMap, List.mem_map]
        exact ⟨a, hmem3 a (by simp), b, hmem3 b (by simp), c, hmem3 c (by simp),
          d, hmem3 d (by simp), rfl⟩
      have hfw : f w = true := by
        simp [f, ← sandwichRun_eq_sandwichFuel 4 w (by omega),
          ← phiConsAba_eq_sandwich_append_reverse, hphi]
      have hw_f : w ∈ words3_4.filter f := List.mem_filter.2 ⟨hw_in, hfw⟩
      rw [hfilt] at hw_f; simpa using hw_f
    · intro hw_pair
      have hw_f : w ∈ words3_4.filter f := by rw [hfilt]; rcases hw_pair with rfl | rfl <;> simp
      have hlen4 : w.length ≤ 4 := by rcases hw_pair with rfl | rfl <;> decide
      have hphi : phiConsAba w = q := by
        rw [phiConsAba_eq_sandwich_append_reverse, sandwichRun_eq_sandwichFuel 4 w hlen4]
        simpa [f] using (List.mem_filter.1 hw_f).2
      exact ⟨(phiConsAba_perm _).symm.trans (hphi ▸ List.Perm.refl q), hphi⟩
  rw [hset, Finset.card_pair (by decide)]

/-- Counterexample witnessing that the intermediate expression $\binom{k+m-1}{k-1}$ overcounts
preimages of `consExpTarget m k` under $\phi_{\overline{aba}}$ already at `(m, k) = (2, 2)`
(`2 ≠ 3`). -/
theorem card_preimage_consExpTarget_two_two_ne_choose :
    (preimageFinset (stdMap phiConsAba) (consExpTarget 2 2)).card ≠
      Nat.choose (2 + 2 - 1) (2 - 1) := by
  rw [card_preimage_consExpTarget_two_two]
  decide

/-- Prefix builder placing at most one singleton in each of the `bs.length` gaps between
`bs.length + 1` copies of `m`. -/
private def consGapPrefix (m : ℕ) : List Bool → ℕ → List ℕ
  | [], _ => [m]
  | false :: bs, cur => m :: consGapPrefix m bs cur
  | true :: bs, cur => m :: cur :: consGapPrefix m bs (cur + 1)

private lemma consGapPrefix_head (m : ℕ) (bs : List Bool) (cur : ℕ) :
    ∃ rest, consGapPrefix m bs cur = m :: rest := by
  cases bs with
  | nil => exact ⟨[], rfl⟩
  | cons b _ => cases b <;> exact ⟨_, rfl⟩

/-- Prepending a duplicate copy of the head sock `m` leaves the sandwich sequence unchanged and
prepends `m` to the reduced sequence. -/
private lemma sandwichRun_cons_dup {α : Type*} [DecidableEq α] (m : α) (u : List α) :
    sandwichRun (m :: m :: u) = ((sandwichRun (m :: u)).1, m :: (sandwichRun (m :: u)).2) := by
  have haux : ∀ n : ℕ, ∀ u : List α, u.length = n →
      sandwichRun (m :: m :: u) = ((sandwichRun (m :: u)).1, m :: (sandwichRun (m :: u)).2) := by
    intro n
    refine Nat.strong_induction_on n fun n ih u hn ↦ ?_
    have hnot0 : ¬ IsSandwichedPos (m :: m :: u) 0 := fun ⟨_, _, hne⟩ ↦ hne rfl
    have hshift : ∀ j, IsSandwichedPos (m :: m :: u) (j + 1) ↔ IsSandwichedPos (m :: u) j :=
      fun j ↦ ⟨fun ⟨hj, h1, h2⟩ ↦ ⟨by simpa using hj, by simpa using h1, by simpa using h2⟩,
        fun ⟨hj, h1, h2⟩ ↦ ⟨by simpa using hj, by simpa using h1, by simpa using h2⟩⟩
    cases h : premierSandwichedIdx? (m :: u) with
    | none =>
      have hnone' : premierSandwichedIdx? (m :: m :: u) = none := by
        rw [premierSandwichedIdx?_eq_none_iff]
        rintro (_ | j)
        · exact hnot0
        · exact (hshift j).not.2 ((premierSandwichedIdx?_eq_none_iff.1 h) j)
      rw [sandwichRun_none hnone', sandwichRun_none h]
    | some j =>
      obtain ⟨hj_sand, hj_min⟩ := premierSandwichedIdx?_eq_some_iff.1 h
      have hsome' : premierSandwichedIdx? (m :: m :: u) = some (j + 1) := by
        rw [premierSandwichedIdx?_eq_some_iff]
        refine ⟨(hshift j).2 hj_sand, ?_⟩
        rintro (_ | i') hi
        · exact hnot0
        · exact (hshift i').not.2 (hj_min i' (Nat.lt_of_succ_lt_succ hi))
      have hj_lt : j < u.length := by
        rcases hj_sand with ⟨hj_len, _⟩
        simp only [List.length_cons] at hj_len
        omega
      have hlen_lt : (u.eraseIdx j).length < n := by
        rw [List.length_eraseIdx_of_lt hj_lt, hn]; omega
      rw [sandwichRun_some hsome', sandwichRun_some h]
      change ((m :: m :: u)[j + 2]'(by simp; omega) ::
          (sandwichRun (m :: m :: u.eraseIdx j)).1, (sandwichRun (m :: m :: u.eraseIdx j)).2) =
        ((m :: u)[j + 1]'(by simp; omega) ::
          (sandwichRun (m :: u.eraseIdx j)).1, m :: (sandwichRun (m :: u.eraseIdx j)).2)
      rw [ih _ hlen_lt (u.eraseIdx j) rfl]
      rfl
  exact haux u.length u rfl

private lemma range_succ_cons_map (c : ℕ) :
    0 :: (List.range c).map (· + 1) = List.range (c + 1) := by
  refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
  cases i <;> simp

private lemma range_split_append (j m : ℕ) (hjm : j ≤ m) :
    List.range j ++ (List.range (m - j)).map (· + j) = List.range m := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ _ ↦ ?_
  by_cases hij : i < j
  · rw [List.getElem_append_left (by simpa using hij), List.getElem_range, List.getElem_range]
  · have hji : j ≤ i := not_lt.1 hij
    rw [List.getElem_append_right (by simpa using hji)]
    simp only [List.length_range, List.getElem_map, List.getElem_range]
    omega

/-- Evaluating `sandwichRun` on `consGapPrefix m bs cur ++ tail` when `cur + bs.count true ≤ m` and
`tail` is duplicate-free with all entries `< m`. -/
private lemma sandwichRun_consGapPrefix_append (m : ℕ) (bs : List Bool) (cur : ℕ)
    (hcur : cur + bs.count true ≤ m) (tail : List ℕ) (htail_nodup : tail.Nodup)
    (htail_lt : ∀ x ∈ tail, x < m) :
    sandwichRun (consGapPrefix m bs cur ++ tail) =
      ((List.range (bs.count true)).map (· + cur),
        List.replicate (bs.length + 1) m ++ tail) := by
  induction bs generalizing cur with
  | nil =>
    simp only [consGapPrefix, List.count_nil, List.range_zero, List.map_nil, List.length_nil,
      Nat.zero_add, List.replicate_one, List.singleton_append]
    refine sandwichRun_none (premierSandwichedIdx?_eq_none_iff.2 fun j ⟨hj_len, h1, _⟩ ↦ ?_)
    cases j with
    | zero =>
      have ht1 : 1 < tail.length := by simp at hj_len; omega
      have hlt := htail_lt _ (List.getElem_mem ht1)
      have hm_eq : m = tail[1]'ht1 := by simpa using h1
      omega
    | succ j' =>
      have h1' : tail[j']'(by simp at hj_len; omega) =
          tail[j' + 2]'(by simp at hj_len; omega) := by simpa using h1
      have hinj := (List.Nodup.getElem_inj_iff htail_nodup).1 h1'
      omega
  | cons b bs ih =>
    obtain ⟨rest, hhead⟩ := consGapPrefix_head m bs (if b then cur + 1 else cur)
    cases b with
    | false =>
      have hcur' : cur + bs.count true ≤ m := by simpa using hcur
      have hhead' : consGapPrefix m bs cur ++ tail = m :: (rest ++ tail) := by
        simpa [consGapPrefix] using congrArg (· ++ tail) hhead
      calc
        sandwichRun (m :: (consGapPrefix m bs cur ++ tail))
            = sandwichRun (m :: m :: (rest ++ tail)) := by rw [hhead']
        _ = ((sandwichRun (m :: (rest ++ tail))).1, m :: (sandwichRun (m :: (rest ++ tail))).2) :=
            sandwichRun_cons_dup m (rest ++ tail)
        _ = ((sandwichRun (consGapPrefix m bs cur ++ tail)).1,
              m :: (sandwichRun (consGapPrefix m bs cur ++ tail)).2) := by rw [← hhead']
        _ = ((List.range (bs.count true)).map (· + cur),
              List.replicate (bs.length + 2) m ++ tail) := by
            rw [ih cur hcur']
            simp [List.replicate_succ]
    | true =>
      have hcnt : (true :: bs).count true = bs.count true + 1 := by simp
      have hcur_lt : cur < m := by omega
      have hcur' : (cur + 1) + bs.count true ≤ m := by omega
      have hhead' : consGapPrefix m bs (cur + 1) ++ tail = m :: (rest ++ tail) := by
        simpa using congrArg (· ++ tail) hhead
      let w := m :: cur :: m :: (rest ++ tail)
      have hsand0 : IsSandwichedPos w 0 := ⟨by simp [w], rfl, by dsimp [w]; omega⟩
      have hprem0 : premierSandwichedIdx? w = some 0 :=
        premierSandwichedIdx?_eq_some_iff.2 ⟨hsand0, fun _ hi ↦ by omega⟩
      have herase0 : w.eraseIdx 1 = m :: m :: (rest ++ tail) := rfl
      calc
        sandwichRun (m :: cur :: (consGapPrefix m bs (cur + 1) ++ tail))
            = sandwichRun w := by simp [w, hhead']
        _ = (cur :: (sandwichRun (m :: m :: (rest ++ tail))).1,
              (sandwichRun (m :: m :: (rest ++ tail))).2) := by
            rw [sandwichRun_some hprem0, herase0]; rfl
        _ = (cur :: (sandwichRun (consGapPrefix m bs (cur + 1) ++ tail)).1,
              m :: (sandwichRun (consGapPrefix m bs (cur + 1) ++ tail)).2) := by
            rw [sandwichRun_cons_dup, ← hhead']
        _ = (cur :: (List.range (bs.count true)).map (· + (cur + 1)),
              m :: (List.replicate (bs.length + 1) m ++ tail)) := by
            rw [ih (cur + 1) hcur']
        _ = ((List.range ((true :: bs).count true)).map (· + cur),
              List.replicate ((true :: bs).length + 1) m ++ tail) := by
            ext1
            · rw [hcnt, ← range_succ_cons_map, List.map_cons, List.map_map]
              simp only [Nat.zero_add]
              congr 1
              exact List.map_congr_left fun _ _ ↦ by dsimp; omega
            · simp [List.replicate_succ]

/-- Injective recovery of `bs` from `consGapPrefix m bs cur ++ tail` when `cur + count true ≤ m`. -/
private lemma consGapPrefix_append_inj {m : ℕ} {bs₁ bs₂ : List Bool} {cur : ℕ} {t₁ t₂ : List ℕ}
    (hlen : bs₁.length = bs₂.length)
    (hcur₁ : cur + bs₁.count true ≤ m) (hcur₂ : cur + bs₂.count true ≤ m)
    (heq : consGapPrefix m bs₁ cur ++ t₁ = consGapPrefix m bs₂ cur ++ t₂) :
    bs₁ = bs₂ := by
  induction bs₁ generalizing bs₂ cur with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b₁ bs₁ ih =>
    cases bs₂ with
    | nil => simp at hlen
    | cons b₂ bs₂ =>
      have hlen' : bs₁.length = bs₂.length := by simpa using hlen
      cases b₁ <;> cases b₂
      · simp only [consGapPrefix, List.cons_append, List.cons.injEq] at heq
        exact congrArg (false :: ·) (ih hlen' (by simpa using hcur₁) (by simpa using hcur₂) heq.2)
      · obtain ⟨r₁, hr₁⟩ := consGapPrefix_head m bs₁ cur
        have hcur_lt : cur < m := by simp at hcur₂; omega
        simp only [consGapPrefix, hr₁, List.cons_append, List.cons.injEq] at heq
        exact absurd heq.2.1 (by omega)
      · obtain ⟨r₂, hr₂⟩ := consGapPrefix_head m bs₂ cur
        have hcur_lt : cur < m := by simp at hcur₁; omega
        simp only [consGapPrefix, hr₂, List.cons_append, List.cons.injEq] at heq
        exact absurd heq.2.1 (by omega)
      · simp only [consGapPrefix, List.cons_append, List.cons.injEq] at heq
        have hcnt₁ : (cur + 1) + bs₁.count true ≤ m := by simp at hcur₁; omega
        have hcnt₂ : (cur + 1) + bs₂.count true ≤ m := by simp at hcur₂; omega
        exact congrArg (true :: ·) (ih hlen' hcnt₁ hcnt₂ heq.2.2)

/-- Full word witness associated to a boolean gap vector `bs` for `consExpTarget m k`. -/
private def consWitnessWord (m : ℕ) (bs : List Bool) : List ℕ :=
  let j := bs.count true
  consGapPrefix m bs 0 ++ ((List.range (m - j)).map (· + j)).reverse

/-- Whenever `1 ≤ k` and `k - 1 ≤ m`, `consExpTarget m k` has at least `2 ^ (k - 1)` distinct
preimages under `stdMap phiConsAba`. -/
theorem two_pow_le_card_preimage_consExpTarget {m k : ℕ} (hk : 1 ≤ k) (hmk : k - 1 ≤ m) :
    2 ^ (k - 1) ≤ (preimageFinset (stdMap phiConsAba) (consExpTarget m k)).card := by
  rw [card_preimageFinset_stdMap_phiConsAba (isStandardized_consExpTarget m k)]
  let S : Finset (Fin (k - 1) → Bool) := Finset.univ
  have hS_card : S.card = 2 ^ (k - 1) := by simp [S]
  rw [← hS_card]
  refine Finset.card_le_card_of_injOn (fun f ↦ consWitnessWord m (List.ofFn f))
    (fun f _ ↦ ?_) (fun f₁ _ f₂ _ hEq ↦ ?_)
  · set bs := List.ofFn f
    set j := bs.count true
    have hbs_len : bs.length = k - 1 := List.length_ofFn
    have hj_le : j ≤ m := le_trans List.count_le_length (hbs_len ▸ hmk)
    let tail := ((List.range (m - j)).map (· + j)).reverse
    have htail_nodup : tail.Nodup :=
      List.nodup_reverse.2 (List.Nodup.map (fun _ _ h ↦ by omega) List.nodup_range)
    have htail_lt : ∀ x ∈ tail, x < m := by
      intro x hx
      simp only [tail, List.mem_reverse, List.mem_map, List.mem_range] at hx
      obtain ⟨y, _, rfl⟩ := hx
      omega
    have hsand := sandwichRun_consGapPrefix_append m bs 0 (by simpa using hj_le)
      tail htail_nodup htail_lt
    have hphi : phiConsAba (consWitnessWord m bs) = consExpTarget m k := by
      rw [phiConsAba_eq_sandwich_append_reverse]
      change (sandwichRun (consGapPrefix m bs 0 ++ tail)).1 ++
        (sandwichRun (consGapPrefix m bs 0 ++ tail)).2.reverse = consExpTarget m k
      rw [hsand]
      have hid : (List.range (bs.count true)).map (· + 0) = List.range j := by simp [j]
      rw [hid, List.reverse_append, List.reverse_replicate, hbs_len,
        show k - 1 + 1 = k by omega]
      dsimp only [tail]
      rw [List.reverse_reverse, ← List.append_assoc, range_split_append j m hj_le]
      rfl
    simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
    exact ⟨(phiConsAba_perm _).symm.trans (hphi ▸ List.Perm.refl _), hphi⟩
  · have hlen : (List.ofFn f₁).length = (List.ofFn f₂).length := by simp
    have hc₁ : 0 + (List.ofFn f₁).count true ≤ m := by
      rw [Nat.zero_add]; exact le_trans List.count_le_length (List.length_ofFn ▸ hmk)
    have hc₂ : 0 + (List.ofFn f₂).count true ≤ m := by
      rw [Nat.zero_add]; exact le_trans List.count_le_length (List.length_ofFn ▸ hmk)
    exact List.ofFn_injective (consGapPrefix_append_inj hlen hc₁ hc₂ hEq)

/-- For every length `n ≥ 1`, the maximum number of preimages of a set partition of `[n]` under
`stdMap phiConsAba` is at least `2 ^ ((n - 1) / 2)`. -/
theorem two_pow_le_maxPreimages_phiConsAba {n : ℕ} (hn : 1 ≤ n) :
    2 ^ ((n - 1) / 2) ≤ maxPreimages (stdMap phiConsAba) n := by
  let k := (n + 1) / 2
  let m := n - k
  have hk : 1 ≤ k := by omega
  have hmk : k - 1 ≤ m := by omega
  have hmk_eq : m + k = n := by omega
  have hk_div : k - 1 = (n - 1) / 2 := by omega
  have hmem : consExpTarget m k ∈ standardizedSeqs n :=
    hmk_eq ▸ mem_standardizedSeqs_consExpTarget m k
  calc
    2 ^ ((n - 1) / 2) = 2 ^ (k - 1) := by rw [hk_div]
    _ ≤ (preimageFinset (stdMap phiConsAba) (consExpTarget m k)).card :=
        two_pow_le_card_preimage_consExpTarget hk hmk
    _ ≤ maxPreimages (stdMap phiConsAba) n :=
        Finset.le_sup (f := fun q ↦ (preimageFinset (stdMap phiConsAba) q).card) hmem

/-- Sharp real inequality `(1 / 2) * (√2)^n ≤ 2 ^ ((n - 1) / 2)` for all `n ≥ 1`. -/
private lemma half_mul_sqrt_two_pow_le_two_pow {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * (Real.sqrt 2) ^ n ≤ ((2 ^ ((n - 1) / 2) : ℕ) : ℝ) := by
  have haux : ∀ m : ℕ, 1 ≤ m →
      (1 / 2 : ℝ) * (Real.sqrt 2) ^ m ≤ ((2 ^ ((m - 1) / 2) : ℕ) : ℝ) := by
    intro m
    refine Nat.strong_induction_on m fun m ih hm ↦ ?_
    rcases m with _ | _ | _ | m'
    · omega
    · simp only [Nat.sub_self, Nat.zero_div, pow_zero, Nat.zero_add, pow_one, Nat.cast_one]
      have hsq : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff.2 (by norm_num))
      linarith
    · change (1 / 2 : ℝ) * (Real.sqrt 2) ^ 2 ≤ ((2 ^ 0 : ℕ) : ℝ)
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · have hm' : 1 ≤ m' + 1 := Nat.succ_pos m'
      have hprev := ih (m' + 1) (by omega) hm'
      have hdiv : (m' + 3 - 1) / 2 = (m' + 1 - 1) / 2 + 1 := by omega
      have hpow : (Real.sqrt 2) ^ (m' + 3) = (Real.sqrt 2) ^ (m' + 1) * (Real.sqrt 2) ^ 2 := by
        ring
      rw [hpow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hdiv]
      push_cast at hprev ⊢
      rw [pow_succ (2 : ℝ)]
      linarith
  exact haux n hn

/-- The maximum number of preimages of a set partition of `[n]` under `stdMap phiConsAba` grows at
least exponentially with `n`. -/
theorem exists_exp_lower_bound_maxPreimages_phiConsAba :
    ∃ C > (0 : ℝ), ∃ r > (1 : ℝ), ∀ n ≥ 1,
      C * r ^ n ≤ (maxPreimages (stdMap phiConsAba) n : ℝ) := by
  refine ⟨1 / 2, by norm_num, Real.sqrt 2, ?_, fun n hn ↦ ?_⟩
  · rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · exact (half_mul_sqrt_two_pow_le_two_pow hn).trans
      (Nat.cast_le.2 (two_pow_le_maxPreimages_phiConsAba hn))

/-! ### 3. Exact Binomial Count and Exponential Preimage Growth under $\phi_{aba}$ -/

/-- Any duplicate-free list is a sorted sock sequence. -/
private lemma isSortedSockSeq_of_nodup {α : Type*} {p : List α} (hp : p.Nodup) :
    IsSortedSockSeq p := by
  rw [isSortedSockSeq_def]
  intro i j k hi hj hk hik
  have hinj := (List.Nodup.getElem_inj_iff hp).1 hik
  omega

/-- Split a list containing `m` at the leftmost occurrence of `m`. -/
private lemma exists_split_first_mem {α : Type*} {m : α} {xs : List α}
    (hm : m ∈ xs) : ∃ s rest : List α, m ∉ s ∧ xs = s ++ m :: rest := by
  classical
  induction xs with
  | nil => cases hm
  | cons a as ih =>
    by_cases ham : a = m
    · subst ham
      exact ⟨[], as, by simp, rfl⟩
    · obtain ⟨s, rest, hms, rfl⟩ := ih ((List.mem_cons.1 hm).resolve_left (Ne.symm ham))
      refine ⟨a :: s, rest, fun h ↦ ?_, rfl⟩
      rcases List.mem_cons.1 h with rfl | hs
      · exact ham rfl
      · exact hms hs

/-- Uniqueness of splitting at the leftmost occurrence of `m`. -/
private lemma split_first_mem_unique {α : Type*} {m : α} {s₁ r₁ s₂ r₂ : List α}
    (h₁ : m ∉ s₁) (h₂ : m ∉ s₂) (heq : s₁ ++ m :: r₁ = s₂ ++ m :: r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  induction s₁ generalizing s₂ with
  | nil =>
    cases s₂ with
    | nil => simpa using heq
    | cons b bs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact False.elim (h₂ (heq.1 ▸ List.mem_cons_self))
  | cons a as ih =>
    cases s₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact False.elim (h₁ (heq.1.symm ▸ List.mem_cons_self))
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, heq'⟩ := heq
      exact ⟨congrArg (a :: ·)
        (ih (fun h ↦ h₁ (List.mem_cons_of_mem _ h))
          (fun h ↦ h₂ (List.mem_cons_of_mem _ h)) heq').1,
        (ih (fun h ↦ h₁ (List.mem_cons_of_mem _ h))
          (fun h ↦ h₂ (List.mem_cons_of_mem _ h)) heq').2⟩

private lemma replicate_append_singleton {α : Type*} (n : ℕ) (x : α) :
    List.replicate n x ++ [x] = List.replicate (n + 1) x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Decompose any list starting with `x` into `x`-free blocks separated by positive powers of `x`
with an `x`-free tail `sLast`. -/
private lemma decompose_blocks_tail {α : Type*} (x : α) (rest : List α) :
    ∃ (l₁ : ℕ) (blocks : List (List α × ℕ)) (sLast : List α),
      0 < l₁ ∧ x ∉ sLast ∧ (∀ b ∈ blocks, x ∉ b.1 ∧ 0 < b.2) ∧
      x :: rest = List.replicate l₁ x ++
        blocks.foldr (fun b acc ↦ b.1 ++ List.replicate b.2 x ++ acc) sLast := by
  classical
  have haux : ∀ n : ℕ, ∀ rest : List α, rest.length = n →
      ∃ (l₁ : ℕ) (blocks : List (List α × ℕ)) (sLast : List α),
        0 < l₁ ∧ x ∉ sLast ∧ (∀ b ∈ blocks, x ∉ b.1 ∧ 0 < b.2) ∧
        x :: rest = List.replicate l₁ x ++
          blocks.foldr (fun b acc ↦ b.1 ++ List.replicate b.2 x ++ acc) sLast := by
    intro n
    refine Nat.strong_induction_on n fun n ih rest hn ↦ ?_
    by_cases hx : x ∈ rest
    · obtain ⟨s₀, rest', hs₀, rfl⟩ := exists_split_first_mem hx
      obtain ⟨l₁, blocks, sLast, hl₁, hsLast, hblocks, heq⟩ :=
        ih rest'.length (by simp [← hn]; omega) rest' rfl
      refine ⟨1, (s₀, l₁) :: blocks, sLast, Nat.zero_lt_one, hsLast, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | hb'
        · exact ⟨hs₀, hl₁⟩
        · exact hblocks b hb'
      · simp only [List.replicate_one, List.foldr_cons, List.singleton_append]
        rw [List.append_assoc, ← heq]
    · exact ⟨1, [], rest, Nat.zero_lt_one, hx, by simp, by simp⟩
  exact haux rest.length rest rfl

/-- First-block recurrence for `phiAba`: whenever `x ∉ s`,
`phiAba (x :: (s ++ x :: rest)) = phiAba s ++ phiAba (x :: rest) ++ [x]`. -/
private lemma phiAba_cons_append_cons {α : Type*} [DecidableEq α]
    (x : α) {s : List α} (hs : x ∉ s) (rest : List α) :
    phiAba (x :: (s ++ x :: rest)) = phiAba s ++ phiAba (x :: rest) ++ [x] := by
  obtain ⟨l₁, blocks, sLast, hl₁, hsLast, hblocks, heq⟩ := decompose_blocks_tail x rest
  have hb' : ∀ b ∈ (s, l₁) :: blocks, x ∉ b.1 ∧ 0 < b.2 := by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact ⟨hs, hl₁⟩
    · exact hblocks b hb'
  have h1 := phiAba_block_split_tail x l₁ hl₁ blocks sLast hsLast hblocks
  have h2 := phiAba_block_split_tail x 1 Nat.zero_lt_one ((s, l₁) :: blocks) sLast hsLast hb'
  dsimp only at h1 h2
  have hlhs : x :: (s ++ x :: rest) = List.replicate 1 x ++
      ((s, l₁) :: blocks).foldr (fun b acc ↦ b.1 ++ List.replicate b.2 x ++ acc) sLast := by
    simp only [List.replicate_one, List.foldr_cons, List.singleton_append]
    rw [List.append_assoc, ← heq]
  rw [hlhs, h2, heq, h1]
  simp only [List.map_cons, List.flatten_cons, List.sum_cons, List.append_assoc]
  rw [show 1 + (l₁ + (blocks.map Prod.snd).sum) = l₁ + (blocks.map Prod.snd).sum + 1 by omega,
    ← replicate_append_singleton]

/-- For every nonempty sequence `x :: xs`, `phiAba (x :: xs)` ends with `x`. -/
private lemma phiAba_cons_exists_append_singleton {α : Type*} [DecidableEq α]
    (x : α) (xs : List α) : ∃ v : List α, phiAba (x :: xs) = v ++ [x] := by
  by_cases hx : x ∈ xs
  · obtain ⟨s, rest, hs, rfl⟩ := exists_split_first_mem hx
    exact ⟨phiAba s ++ phiAba (x :: rest), phiAba_cons_append_cons x hs rest⟩
  · refine ⟨phiAba xs, ?_⟩
    simpa using phiAba_single_block x 1 Nat.zero_lt_one xs hx 0

/-- Singleton-tail peeling for `phiAba`: if `z ∉ q₀`, then `phiAba w = q₀ ++ [z]` if and only if
`w = z :: u` for some `u` with `z ∉ u` and `phiAba u = q₀`. -/
private lemma phiAba_eq_append_singleton_iff {q₀ : List ℕ} {z : ℕ} (hz : z ∉ q₀) {w : List ℕ} :
    phiAba w = q₀ ++ [z] ↔ ∃ u : List ℕ, z ∉ u ∧ w = z :: u ∧ phiAba u = q₀ := by
  constructor
  · intro hw
    cases w with
    | nil => simp at hw
    | cons x u =>
      obtain ⟨v, hv⟩ := phiAba_cons_exists_append_singleton x u
      rw [hv] at hw
      obtain ⟨hvq, hxz⟩ := List.append_inj' hw rfl
      obtain rfl := List.singleton_injective hxz
      have hcnt_w : (x :: u).count x = 1 := by
        rw [← (phiAba_perm (x :: u)).count_eq, hv, hvq, List.count_append,
          List.count_eq_zero.2 hz]; simp
      have hxu : x ∉ u := by
        rw [← List.count_eq_zero]; simp only [List.count_cons_self] at hcnt_w; omega
      have hphi_xu : phiAba (x :: u) = phiAba u ++ [x] := by
        simpa using phiAba_single_block x 1 Nat.zero_lt_one u hxu 0
      rw [hphi_xu] at hv
      exact ⟨u, hxu, rfl, (List.append_inj_left' hv rfl).trans hvq⟩
  · rintro ⟨u, hzu, rfl, rfl⟩
    simpa using phiAba_single_block z 1 Nat.zero_lt_one u hzu 0

/-- Word-level preimage Finset for `q₀ ++ List.replicate k m` under `phiAba`. -/
private def abaWordPreimages (q₀ : List ℕ) (m k : ℕ) : Finset (List ℕ) :=
  (q₀ ++ List.replicate k m).permutations.toFinset.filter
    fun w ↦ phiAba w = q₀ ++ List.replicate k m

private lemma hockey_stick_choose (k' L : ℕ) :
    ∑ j ∈ Finset.range (L + 1), Nat.choose (k' + j) k' = Nat.choose (k' + L + 1) (k' + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_comm (Nat.choose _ _),
      show k' + (L + 1) + 1 = (k' + (L + 1)) + 1 by omega]
    exact (Nat.choose_succ_succ (k' + (L + 1)) k').symm

/-- Exact stars-and-bars enumeration of word-level `phiAba` preimages of
`q₀ ++ List.replicate k m` whenever `m ∉ q₀`, `q₀.Nodup`, and `1 ≤ k`. -/
private lemma card_abaWordPreimages {q₀ : List ℕ} {m k : ℕ}
    (hm : m ∉ q₀) (hnodup : q₀.Nodup) (hk : 1 ≤ k) :
    (abaWordPreimages q₀ m k).card = Nat.choose (k + q₀.length - 1) (k - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hk) with ⟨k₀, rfl⟩
  induction k₀ generalizing q₀ with
  | zero =>
    have heq : abaWordPreimages q₀ m 1 = {m :: q₀.reverse} := by
      ext w
      simp only [abaWordPreimages, Finset.mem_filter, List.mem_toFinset, List.mem_permutations,
        List.replicate_one, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hphi⟩
        obtain ⟨u, _, rfl, hu⟩ := (phiAba_eq_append_singleton_iff hm).1 hphi
        have hu_perm : u ~ q₀ := (phiAba_perm u).symm.trans (hu ▸ List.Perm.refl q₀)
        rw [phiAba_of_isSortedSockSeq (isSortedSockSeq_of_nodup (hu_perm.nodup_iff.2 hnodup))] at hu
        exact congrArg (m :: ·) (by simpa using congrArg List.reverse hu)
      · rintro rfl
        have hmr : m ∉ q₀.reverse := by simpa using hm
        have hr_sort := isSortedSockSeq_of_nodup (List.nodup_reverse.2 hnodup)
        have hphi : phiAba (m :: q₀.reverse) = q₀ ++ [m] :=
          (phiAba_eq_append_singleton_iff hm).2 ⟨q₀.reverse, hmr, rfl,
            (phiAba_of_isSortedSockSeq hr_sort).trans (List.reverse_reverse q₀)⟩
        exact ⟨(phiAba_perm _).symm.trans (hphi ▸ List.Perm.refl _), hphi⟩
    rw [heq, Finset.card_singleton, Nat.sub_self, Nat.choose_zero_right]
  | succ k' ih =>
    let stepPiece : ℕ → Finset (List ℕ) := fun i ↦
      (abaWordPreimages (q₀.drop i) m (k' + 1)).image fun v ↦ m :: ((q₀.take i).reverse ++ v)
    have hdecomp : abaWordPreimages q₀ m (k' + 2) =
        (Finset.range (q₀.length + 1)).biUnion stepPiece := by
      ext w
      simp only [abaWordPreimages, Finset.mem_filter, List.mem_toFinset, List.mem_permutations,
        Finset.mem_biUnion, Finset.mem_range, stepPiece, Finset.mem_image]
      constructor
      · rintro ⟨hw_perm, hphi⟩
        cases w with
        | nil => simp at hphi
        | cons x xs =>
          obtain ⟨v0, hv0⟩ := phiAba_cons_exists_append_singleton x xs
          have hrep_split : q₀ ++ List.replicate (k' + 2) m =
              (q₀ ++ List.replicate (k' + 1) m) ++ [m] := by
            rw [← replicate_append_singleton (k' + 1) m, List.append_assoc]
          rw [hv0, hrep_split] at hphi
          obtain ⟨hv0_eq, hxm⟩ := List.append_inj' hphi rfl
          obtain rfl := List.singleton_injective hxm
          have hm_xs : x ∈ xs := by
            by_contra hm_not
            have hcnt := hw_perm.count_eq x
            simp only [List.count_cons_self, List.count_eq_zero.2 hm_not, List.count_append,
              List.count_eq_zero.2 hm, List.count_replicate_self] at hcnt
            omega
          obtain ⟨s, rest, hms, rfl⟩ := exists_split_first_mem hm_xs
          rw [phiAba_cons_append_cons x hms rest] at hv0
          have hphi_sum : phiAba s ++ phiAba (x :: rest) = q₀ ++ List.replicate (k' + 1) x :=
            (List.append_inj_left' hv0 rfl).trans hv0_eq
          have hs_sub_q : ∀ a ∈ s, a ∈ q₀ := fun a ha ↦ by
            have ham : a ≠ x := fun h ↦ hms (h ▸ ha)
            rcases List.mem_append.1
              (hw_perm.mem_iff.1 (List.mem_cons_of_mem _ (List.mem_append_left _ ha))) with hq | hr
            · exact hq
            · exact absurd (List.eq_of_mem_replicate hr) ham
          have hs_nodup : s.Nodup := List.nodup_iff_count_le_one.2 fun a ↦ by
            by_cases ha : a ∈ s
            · have ham : a ≠ x := fun h ↦ hms (h ▸ ha)
              have hsub : s <+ x :: (s ++ x :: rest) :=
                (List.sublist_append_left s (x :: rest)).trans (List.sublist_cons_self _ _)
              calc
                s.count a ≤ (x :: (s ++ x :: rest)).count a := hsub.count_le a
                _ = (q₀ ++ List.replicate (k' + 2) x).count a := hw_perm.count_eq a
                _ = q₀.count a := by simp [List.count_append, List.count_replicate, ham.symm]
                _ ≤ 1 := List.nodup_iff_count_le_one.1 hnodup a
            · rw [List.count_eq_zero.2 ha]; omega
          have hs_len_le : s.length ≤ q₀.length := by
            have hcard := Finset.card_le_card (s := s.toFinset) (t := q₀.toFinset) fun a ha ↦
              List.mem_toFinset.2 (hs_sub_q a (List.mem_toFinset.1 ha))
            rwa [List.toFinset_card_of_nodup hs_nodup, List.toFinset_card_of_nodup hnodup] at hcard
          rw [phiAba_of_isSortedSockSeq (isSortedSockSeq_of_nodup hs_nodup)] at hphi_sum
          have htake_eq := congrArg (List.take s.length) hphi_sum
          rw [List.take_left' (by simp), List.take_append_of_le_length hs_len_le] at htake_eq
          have hs_eq : s = (q₀.take s.length).reverse := by
            simpa using congrArg List.reverse htake_eq
          have hdrop_eq := congrArg (List.drop s.length) hphi_sum
          rw [List.drop_left' (by simp), List.drop_append_of_le_length hs_len_le] at hdrop_eq
          refine ⟨s.length, Nat.lt_succ_of_le hs_len_le, x :: rest, ?_,
            by conv_rhs => rw [hs_eq]⟩
          exact ⟨(phiAba_perm _).symm.trans (hdrop_eq ▸ List.Perm.refl _), hdrop_eq⟩
      · rintro ⟨i, _, v, ⟨_, hv_phi⟩, rfl⟩
        cases v with
        | nil => simp at hv_phi
        | cons x rest =>
          obtain ⟨v0, hv0⟩ := phiAba_cons_exists_append_singleton x rest
          have hv_phi' : v0 ++ [x] = (q₀.drop i ++ List.replicate k' m) ++ [m] := by
            rw [← hv0, hv_phi, ← replicate_append_singleton k' m, List.append_assoc]
          obtain rfl := List.singleton_injective (List.append_inj_right' hv_phi' rfl)
          let s := (q₀.take i).reverse
          have hms : x ∉ s := fun h ↦ hm (List.mem_of_mem_take (List.mem_reverse.1 h))
          have hs_nodup : s.Nodup :=
            List.nodup_reverse.2 ((List.take_sublist i q₀).nodup hnodup)
          have hphi_w : phiAba (x :: (s ++ x :: rest)) = q₀ ++ List.replicate (k' + 2) x := by
            rw [phiAba_cons_append_cons x hms rest,
              phiAba_of_isSortedSockSeq (isSortedSockSeq_of_nodup hs_nodup),
              List.reverse_reverse, hv_phi, ← List.append_assoc, List.take_append_drop,
              List.append_assoc, replicate_append_singleton]
          exact ⟨(phiAba_perm _).symm.trans (hphi_w ▸ List.Perm.refl _), hphi_w⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (q₀.length + 1))) stepPiece := by
      intro i₁ hi₁ i₂ hi₂ hne
      refine Finset.disjoint_left.2 fun w hw₁ hw₂ ↦ ?_
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.1 hw₁
      obtain ⟨v₂, hv₂, heq⟩ := Finset.mem_image.1 hw₂
      have hv₁_phi := (Finset.mem_filter.1 hv₁).2
      have hv₂_phi := (Finset.mem_filter.1 hv₂).2
      cases v₁ with
      | nil => simp at hv₁_phi
      | cons x₁ r₁ =>
        cases v₂ with
        | nil => simp at hv₂_phi
        | cons x₂ r₂ =>
          obtain ⟨u₁, hu₁⟩ := phiAba_cons_exists_append_singleton x₁ r₁
          obtain ⟨u₂, hu₂⟩ := phiAba_cons_exists_append_singleton x₂ r₂
          have hv₁_eq : u₁ ++ [x₁] = (q₀.drop i₁ ++ List.replicate k' m) ++ [m] := by
            rw [← hu₁, hv₁_phi, ← replicate_append_singleton k' m, List.append_assoc]
          have hv₂_eq : u₂ ++ [x₂] = (q₀.drop i₂ ++ List.replicate k' m) ++ [m] := by
            rw [← hu₂, hv₂_phi, ← replicate_append_singleton k' m, List.append_assoc]
          have hx₁ : x₁ = m := List.singleton_injective (List.append_inj_right' hv₁_eq rfl)
          have hx₂ : x₂ = m := List.singleton_injective (List.append_inj_right' hv₂_eq rfl)
          rw [hx₁, hx₂] at heq
          have hm₁ : m ∉ (q₀.take i₁).reverse :=
            fun h ↦ hm (List.mem_of_mem_take (List.mem_reverse.1 h))
          have hm₂ : m ∉ (q₀.take i₂).reverse :=
            fun h ↦ hm (List.mem_of_mem_take (List.mem_reverse.1 h))
          obtain ⟨hs_eq, _⟩ := split_first_mem_unique hm₁ hm₂ (List.cons.inj heq).2.symm
          have hlen_eq := congrArg List.length hs_eq
          have hi₁_le : i₁ ≤ q₀.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi₁)
          have hi₂_le : i₂ ≤ q₀.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi₂)
          simp only [List.length_reverse, List.length_take, Nat.min_eq_left hi₁_le,
            Nat.min_eq_left hi₂_le] at hlen_eq
          exact hne hlen_eq
    rw [hdecomp, Finset.card_biUnion hdisj]
    have hpiece_card : ∀ i ∈ Finset.range (q₀.length + 1),
        (stepPiece i).card = Nat.choose (k' + (q₀.length - i)) k' := by
      intro i _
      dsimp [stepPiece]
      rw [Finset.card_image_of_injective _ fun _ _ h ↦
        List.append_cancel_left (List.cons.inj h).2]
      have hm_drop : m ∉ q₀.drop i := fun h ↦ hm (List.mem_of_mem_drop h)
      have hnodup_drop : (q₀.drop i).Nodup := (List.drop_sublist i q₀).nodup hnodup
      rw [ih hm_drop hnodup_drop (Nat.succ_pos k'), List.length_drop]
      congr 1; omega
    rw [Finset.sum_congr rfl hpiece_card, ← Finset.sum_range_reflect]
    have hrefl : ∑ j ∈ Finset.range (q₀.length + 1),
        Nat.choose (k' + (q₀.length - (q₀.length + 1 - 1 - j))) k' =
        ∑ j ∈ Finset.range (q₀.length + 1), Nat.choose (k' + j) k' :=
      Finset.sum_congr rfl fun j hj ↦ by have := Finset.mem_range.1 hj; congr 2; omega
    rw [hrefl, hockey_stick_choose]
    congr 1; omega

/-- Exact binomial preimage count on `consExpTarget m k` (`1 ≤ k`) under `stdMap phiAba`. -/
theorem card_preimage_phiAba_consExpTarget (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (preimageFinset (stdMap phiAba) (consExpTarget m k)).card =
      Nat.choose (k + m - 1) (k - 1) := by
  rw [card_preimageFinset_stdMap_phiAba (isStandardized_consExpTarget m k)]
  have h := card_abaWordPreimages (q₀ := List.range m) (m := m) (k := k)
    (by simp) List.nodup_range hk
  rwa [List.length_range] at h

/-- For every `n ≥ 2`, the maximum number of preimages of a set partition of `[n]` under
`stdMap phiAba` is at least `Nat.choose (n - 1) (n / 2 - 1)`. -/
theorem choose_le_maxPreimages_phiAba {n : ℕ} (hn : 2 ≤ n) :
    Nat.choose (n - 1) (n / 2 - 1) ≤ maxPreimages (stdMap phiAba) n := by
  let k := n / 2
  let m := n - k
  have hk : 1 ≤ k := by omega
  have hmk_eq : m + k = n := by omega
  have hmem : consExpTarget m k ∈ standardizedSeqs n :=
    hmk_eq ▸ mem_standardizedSeqs_consExpTarget m k
  have hcard : (preimageFinset (stdMap phiAba) (consExpTarget m k)).card =
      Nat.choose (n - 1) (n / 2 - 1) := by
    rw [card_preimage_phiAba_consExpTarget m hk]
    congr 1; omega
  rw [← hcard]
  exact Finset.le_sup (f := fun q ↦ (preimageFinset (stdMap phiAba) q).card) hmem

private lemma two_pow_le_central_choose (N : ℕ) :
    2 ^ (N / 2) ≤ Nat.choose N (N / 2) := by
  have hcentral : ∀ q : ℕ, 2 ^ q ≤ Nat.choose (2 * q) q := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      have h1 : Nat.choose (2 * q) q ≤ Nat.choose (2 * q + 1) q :=
        Nat.choose_le_succ (2 * q) q
      have h2 : Nat.choose (2 * q + 1) (q + 1) = Nat.choose (2 * q + 1) q := by
        rw [← Nat.choose_symm (by omega : q + 1 ≤ 2 * q + 1)]
        congr 1; omega
      have hsum : Nat.choose (2 * (q + 1)) (q + 1) =
          Nat.choose (2 * q + 1) q + Nat.choose (2 * q + 1) (q + 1) := by
        rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega]
        exact Nat.choose_succ_succ (2 * q + 1) q
      rw [pow_succ, hsum, h2]
      omega
  rcases Nat.even_or_odd' N with ⟨q, rfl | rfl⟩
  · simpa [Nat.mul_div_right q (by decide : 0 < 2)] using hcentral q
  · rw [show (2 * q + 1) / 2 = q by omega]
    exact (hcentral q).trans (Nat.choose_le_succ (2 * q) q)

/-- For every `n ≥ 1`, the maximum number of preimages of a set partition of `[n]` under
`stdMap phiAba` is at least `2 ^ ((n - 1) / 2)`. -/
theorem two_pow_le_maxPreimages_phiAba {n : ℕ} (hn : 1 ≤ n) :
    2 ^ ((n - 1) / 2) ≤ maxPreimages (stdMap phiAba) n := by
  let k := (n + 1) / 2
  let m := n - k
  have hk : 1 ≤ k := by omega
  have hmk_eq : m + k = n := by omega
  have hmem : consExpTarget m k ∈ standardizedSeqs n :=
    hmk_eq ▸ mem_standardizedSeqs_consExpTarget m k
  calc
    2 ^ ((n - 1) / 2) ≤ Nat.choose (n - 1) ((n - 1) / 2) := two_pow_le_central_choose (n - 1)
    _ = Nat.choose (k + m - 1) (k - 1) := by congr 1 <;> omega
    _ = (preimageFinset (stdMap phiAba) (consExpTarget m k)).card :=
        (card_preimage_phiAba_consExpTarget m hk).symm
    _ ≤ maxPreimages (stdMap phiAba) n :=
        Finset.le_sup (f := fun q ↦ (preimageFinset (stdMap phiAba) q).card) hmem

/-- The maximum number of preimages of a set partition of `[n]` under `stdMap phiAba` grows at
least exponentially with `n`. -/
theorem exists_exp_lower_bound_maxPreimages_phiAba :
    ∃ C > (0 : ℝ), ∃ r > (1 : ℝ), ∀ n ≥ 1,
      C * r ^ n ≤ (maxPreimages (stdMap phiAba) n : ℝ) := by
  refine ⟨1 / 2, by norm_num, Real.sqrt 2, ?_, fun n hn ↦ ?_⟩
  · rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · exact (half_mul_sqrt_two_pow_le_two_pow hn).trans
      (Nat.cast_le.2 (two_pow_le_maxPreimages_phiAba hn))

/-! ### 4. Fertility Numbers of $\phi_{\overline{aba}}$ -/

/-- Canonical standardized target $0 \, 1^f \, 2 \, 3 \cdots (n - f)$ of length `n` with exact
preimage count `f` under `stdMap phiConsAba` when `1 ≤ f` and `f + 1 ≤ n`. -/
def fertConsTarget (f n : ℕ) : List ℕ :=
  0 :: List.replicate f 1 ++ (List.range (n - f - 1)).map (· + 2)

theorem fertConsTarget_def (f n : ℕ) :
    fertConsTarget f n = 0 :: List.replicate f 1 ++ (List.range (n - f - 1)).map (· + 2) := rfl

@[simp, grind =]
theorem length_fertConsTarget {f n : ℕ} (hn : f + 1 ≤ n) :
    (fertConsTarget f n).length = n := by
  simp [fertConsTarget]
  omega

/-- Whenever `1 ≤ f` and `f + 1 ≤ n`, `fertConsTarget f n` belongs to `standardizedSeqs n`. -/
theorem mem_standardizedSeqs_fertConsTarget {f n : ℕ} (hf : 1 ≤ f) (hn : f + 1 ≤ n) :
    fertConsTarget f n ∈ standardizedSeqs n := by
  rw [mem_standardizedSeqs]
  refine ⟨length_fertConsTarget hn, isStandardized_iff_rgf.2 fun i hi m hm ↦ ?_⟩
  have hlen : (fertConsTarget f n).length = n := length_fertConsTarget hn
  have hget0 : (fertConsTarget f n)[0]? = some 0 := by simp [fertConsTarget]
  have hget1 : ∀ k < f, (fertConsTarget f n)[k + 1]? = some 1 := fun k hk ↦ by
    rw [fertConsTarget_def, List.cons_append, List.getElem?_cons_succ,
      List.getElem?_append_left (by simpa using hk), List.getElem?_replicate]
    exact ite_eq_left hk
  have hget2 : ∀ d < n - f - 1, (fertConsTarget f n)[f + 1 + d]? = some (d + 2) := fun d hd ↦ by
    rw [fertConsTarget_def, List.cons_append,
      show f + 1 + d = (f + d) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (by simpa using hd), List.getElem_map, List.getElem_range]
  rcases i with _ | i'
  · rw [getElem_eq_of_getElem? hget0] at hm; omega
  · by_cases hi' : i' < f
    · rw [getElem_eq_of_getElem? (hget1 i' hi')] at hm
      obtain rfl : m = 0 := by omega
      exact ⟨0, Nat.succ_pos i', getElem_eq_of_getElem? hget0⟩
    · have hfi' : f ≤ i' := not_lt.1 hi'
      have hd_lt : i' - f < n - f - 1 := by omega
      have hidx_eq : i' + 1 = f + 1 + (i' - f) := by omega
      have hgi : (fertConsTarget f n)[i' + 1]'hi = (i' - f) + 2 :=
        getElem_eq_of_getElem? (hidx_eq ▸ hget2 (i' - f) hd_lt)
      rw [hgi] at hm
      rcases m with _ | _ | m'
      · exact ⟨0, Nat.succ_pos i', getElem_eq_of_getElem? hget0⟩
      · exact ⟨1, by omega, getElem_eq_of_getElem? (hget1 0 hf)⟩
      · exact ⟨f + 1 + m', by omega, getElem_eq_of_getElem? (hget2 m' (by omega))⟩

/-- Every sock emitted into `(sandwichRun w).1` was sandwiched between two occurrences of a
distinct sock `a` satisfying `2 ≤ w.count a`. -/
private lemma exists_ne_count_ge_two_of_mem_sandwichRun_fst {α : Type*} [DecidableEq α]
    (w : List α) {η : α} (hη : η ∈ (sandwichRun w).1) :
    ∃ a : α, a ≠ η ∧ 2 ≤ w.count a := by
  have haux : ∀ n : ℕ, ∀ w : List α, w.length = n → ∀ η ∈ (sandwichRun w).1,
      ∃ a : α, a ≠ η ∧ 2 ≤ w.count a := by
    intro n
    refine Nat.strong_induction_on n fun n ih w hn η hη ↦ ?_
    cases h : premierSandwichedIdx? w with
    | none => rw [sandwichRun_none h] at hη; cases hη
    | some j =>
      obtain ⟨⟨hj_len, hj_eq, hj_ne⟩, _⟩ := premierSandwichedIdx?_eq_some_iff.1 h
      rw [sandwichRun_some h] at hη
      rcases List.mem_cons.1 hη with rfl | hη'
      · refine ⟨w[j]'(by omega), hj_ne, ?_⟩
        let a := w[j]'(by omega)
        have hsplit1 : w = w.take (j + 2) ++ w[j + 2]'hj_len :: w.drop (j + 3) := by
          have h1 := List.take_succ_eq_append_getElem hj_len
          have h2 := (List.take_append_drop (j + 3) w).symm
          rwa [h1, List.append_assoc] at h2
        have hmem_take : a ∈ w.take (j + 2) := List.mem_iff_getElem.2
          ⟨j, by simp [Nat.min_eq_left (by omega : j + 2 ≤ w.length)], by simp [a]⟩
        have hcnt_take : 1 ≤ (w.take (j + 2)).count a := List.count_pos_iff.2 hmem_take
        have hcnt_w : w.count a = (w.take (j + 2)).count a +
            (w[j + 2]'hj_len :: w.drop (j + 3)).count a := by
          conv_lhs => rw [hsplit1, List.count_append]
        rw [hcnt_w, hj_eq.symm, List.count_cons_self]; omega
      · have hlen_lt : (w.eraseIdx (j + 1)).length < n := by
          rw [List.length_eraseIdx_of_lt (by omega), hn]; omega
        obtain ⟨a, hane, hcnt⟩ := ih _ hlen_lt (w.eraseIdx (j + 1)) rfl η hη'
        exact ⟨a, hane, hcnt.trans ((List.eraseIdx_sublist w (j + 1)).count_le a)⟩
  exact haux w.length w rfl η hη

private lemma take_append_add_left {α : Type*} (u v : List α) (k : ℕ) :
    (u ++ v).take (u.length + k) = u ++ v.take k := by
  induction u with
  | nil => simp
  | cons _ _ ih => simp [Nat.succ_add, ih]

private lemma drop_append_add_left {α : Type*} (u v : List α) (k : ℕ) :
    (u ++ v).drop (u.length + k) = v.drop k := by
  induction u with
  | nil => simp
  | cons _ _ ih => simp [Nat.succ_add, ih]

/-- Word witness `i < f` for `fertConsTarget f n`. -/
private def fertConsWord (f n i : ℕ) : List ℕ :=
  ((List.range (n - f - 1)).map (· + 2)).reverse ++
    List.replicate (i + 1) 1 ++ [0] ++ List.replicate (f - 1 - i) 1

/-- No sandwiched sock occurs in `u ++ List.replicate m 1 ++ rest` when `u` is `Nodup` with all
entries `≥ 2` and `rest` is `[]` or `[0]`. -/
private lemma no_sandwiched_prefix_ones {u : List ℕ} (hu_nodup : u.Nodup)
    (hu_ge : ∀ x ∈ u, 2 ≤ x) (m : ℕ) (rest : List ℕ) (hrest : rest = [] ∨ rest = [0]) :
    premierSandwichedIdx? (u ++ List.replicate m 1 ++ rest) = none := by
  rw [premierSandwichedIdx?_eq_none_iff]
  intro j ⟨hj_len, h1, h2⟩
  have hget_1_iff : ∀ k (hk : k < (u ++ List.replicate m 1 ++ rest).length),
      (u ++ List.replicate m 1 ++ rest)[k]'hk = 1 ↔ u.length ≤ k ∧ k < u.length + m := by
    intro k hk
    by_cases hku : k < u.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hku]
      have hge := hu_ge _ (List.getElem_mem hku)
      exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
    · by_cases hkm : k < u.length + m
      · rw [List.getElem_append_left (by simpa using hkm),
          List.getElem_append_right (not_lt.1 hku), List.getElem_replicate]
        exact ⟨fun _ ↦ ⟨not_lt.1 hku, hkm⟩, fun _ ↦ rfl⟩
      · rw [List.getElem_append_right (by simpa using not_lt.1 hkm)]
        rcases hrest with rfl | rfl
        · simp at hk; omega
        · simp only [List.length_append, List.length_replicate, List.length_singleton] at hk
          simp [show k - (u.length + m) = 0 by omega, hkm]
  by_cases hju : j < u.length
  · have hju_val : (u ++ List.replicate m 1 ++ rest)[j]'(by omega) = u[j]'hju := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hju]
    have hge2 : 2 ≤ (u ++ List.replicate m 1 ++ rest)[j]'(by omega) :=
      hju_val ▸ hu_ge _ (List.getElem_mem hju)
    by_cases hj2u : j + 2 < u.length
    · have hj2_val : (u ++ List.replicate m 1 ++ rest)[j + 2]'hj_len = u[j + 2]'hj2u := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj2u]
      rw [hju_val, hj2_val] at h1
      have := (List.Nodup.getElem_inj_iff hu_nodup).1 h1; omega
    · have hpj2_le1 : (u ++ List.replicate m 1 ++ rest)[j + 2]'hj_len ≤ 1 := by
        by_cases hj2m : j + 2 < u.length + m
        · rw [List.getElem_append_left (by simpa using hj2m),
            List.getElem_append_right (not_lt.1 hj2u)]; simp
        · rw [List.getElem_append_right (by simpa using not_lt.1 hj2m)]
          rcases hrest with rfl | rfl
          · simp at hj_len; omega
          · simp only [List.length_append, List.length_replicate, List.length_singleton] at hj_len
            simp [show j + 2 - (u.length + m) = 0 by omega]
      omega
  · by_cases hjm : j < u.length + m
    · have hpj1 : (u ++ List.replicate m 1 ++ rest)[j]'(by omega) = 1 :=
        (hget_1_iff j (by omega)).2 ⟨not_lt.1 hju, hjm⟩
      obtain ⟨_, hj2_lt⟩ := (hget_1_iff (j + 2) hj_len).1 (h1 ▸ hpj1)
      have hpj1_1 : (u ++ List.replicate m 1 ++ rest)[j + 1]'(by omega) = 1 :=
        (hget_1_iff (j + 1) (by omega)).2 ⟨by omega, by omega⟩
      exact h2 (hpj1.trans hpj1_1.symm)
    · rcases hrest with rfl | rfl <;> (simp at hj_len; omega)

/-- Exact preimage count `(preimageFinset (stdMap phiConsAba) (fertConsTarget f n)).card = f` for
all `1 ≤ f` and `f + 1 ≤ n`. -/
theorem card_preimage_fertConsTarget {f n : ℕ} (hf : 1 ≤ f) (hn : f + 1 ≤ n) :
    (preimageFinset (stdMap phiConsAba) (fertConsTarget f n)).card = f := by
  have hstd := (mem_standardizedSeqs.1 (mem_standardizedSeqs_fertConsTarget hf hn)).2
  rw [card_preimageFinset_stdMap_phiConsAba hstd]
  let u := ((List.range (n - f - 1)).map (· + 2)).reverse
  have hu_nodup : u.Nodup :=
    List.nodup_reverse.2 (List.Nodup.map (fun _ _ h ↦ by omega) List.nodup_range)
  have hu_ge : ∀ x ∈ u, 2 ≤ x := fun x hx ↦ by
    simp only [u, List.mem_reverse, List.mem_map, List.mem_range] at hx
    obtain ⟨_, _, rfl⟩ := hx; omega
  refine (Finset.card_bij (fun i _ ↦ fertConsWord f n i) (fun i hi ↦ ?_)
    (fun i₁ _ i₂ _ hEq ↦ ?_) (fun w hw ↦ ?_)).symm.trans (Finset.card_range f)
  · have hi_lt : i < f := Finset.mem_range.1 hi
    have hphi : phiConsAba (fertConsWord f n i) = fertConsTarget f n := by
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi_lt) with hi_lt' | hi_eq
      · let j₀ := u.length + i
        have hw_opt0 : (fertConsWord f n i)[j₀]? = some 1 := by
          change (u ++ List.replicate (i + 1) 1 ++ [0] ++ List.replicate (f - 1 - i) 1)[j₀]? = _
          rw [List.getElem?_append_left (by simp [j₀]),
            List.getElem?_append_left (by simp [j₀]),
            List.getElem?_append_right (by simp [j₀]), List.getElem?_replicate]
          exact ite_eq_left (by omega)
        have hw_opt1 : (fertConsWord f n i)[j₀ + 1]? = some 0 := by
          change
            (u ++ List.replicate (i + 1) 1 ++ [0] ++ List.replicate (f - 1 - i) 1)[j₀ + 1]? = _
          rw [List.getElem?_append_left (by simp [j₀]; omega),
            List.getElem?_append_right (by simp [j₀]; omega)]
          have hsub : j₀ + 1 - (u ++ List.replicate (i + 1) 1).length = 0 := by
            simp only [j₀, List.length_append, List.length_replicate]; omega
          rw [hsub]; rfl
        have hw_opt2 : (fertConsWord f n i)[j₀ + 2]? = some 1 := by
          change
            (u ++ List.replicate (i + 1) 1 ++ [0] ++ List.replicate (f - 1 - i) 1)[j₀ + 2]? = _
          rw [List.getElem?_append_right (by simp [j₀]; omega), List.getElem?_replicate]
          exact ite_eq_left (by simp [j₀]; omega)
        have hj0_len : j₀ + 2 < (fertConsWord f n i).length := by simp [fertConsWord, u, j₀]; omega
        have hw_get0 : (fertConsWord f n i)[j₀]'(by omega) = 1 := getElem_eq_of_getElem? hw_opt0
        have hw_get1 : (fertConsWord f n i)[j₀ + 1]'(by omega) = 0 := getElem_eq_of_getElem? hw_opt1
        have hw_get2 : (fertConsWord f n i)[j₀ + 2]'hj0_len = 1 := getElem_eq_of_getElem? hw_opt2
        have hsand_j0 : IsSandwichedPos (fertConsWord f n i) j₀ :=
          ⟨hj0_len, hw_get0.trans hw_get2.symm, by rw [hw_get0, hw_get1]; decide⟩
        have hmin_j0 : ∀ k < j₀, ¬ IsSandwichedPos (fertConsWord f n i) k := by
          intro k hk ⟨_, hk1, hk2⟩
          let pref := u ++ List.replicate (i + 1) 1 ++ [0]
          have hnone_pref := no_sandwiched_prefix_ones hu_nodup hu_ge (i + 1) [0] (Or.inr rfl)
          have hk2_pref : k + 2 < pref.length := by simp [pref, j₀] at hk ⊢; omega
          have hget_eq : ∀ r (hr : r < pref.length) (hrw : r < (fertConsWord f n i).length),
              (fertConsWord f n i)[r]'hrw = pref[r]'hr := fun _ hr _ ↦ List.getElem_append_left hr
          rw [hget_eq k (by omega) _, hget_eq (k + 2) hk2_pref _] at hk1
          rw [hget_eq k (by omega) _, hget_eq (k + 1) (by omega) _] at hk2
          exact (premierSandwichedIdx?_eq_none_iff.1 hnone_pref) k ⟨hk2_pref, hk1, hk2⟩
        have hprem := premierSandwichedIdx?_eq_some_iff.2 ⟨hsand_j0, hmin_j0⟩
        have herase : (fertConsWord f n i).eraseIdx (j₀ + 1) = u ++ List.replicate f 1 := by
          rw [fertConsWord, List.append_assoc (u ++ List.replicate (i + 1) 1) [0],
            List.singleton_append]
          have hlen_ur : (u ++ List.replicate (i + 1) 1).length = j₀ + 1 := by simp [j₀]; omega
          rw [List.eraseIdx_append_of_length_le (by omega), hlen_ur, Nat.sub_self,
            List.eraseIdx_zero, List.tail_cons, List.append_assoc, ← List.replicate_add,
            show i + 1 + (f - 1 - i) = f by omega]
        have hnone_er := no_sandwiched_prefix_ones hu_nodup hu_ge f [] (Or.inl rfl)
        simp only [List.append_nil] at hnone_er
        rw [phiConsAba_eq_sandwich_append_reverse, sandwichRun_some hprem, hw_get1, herase,
          sandwichRun_none hnone_er]
        simp [u, fertConsTarget, List.reverse_append]
      · have hw_eq : fertConsWord f n i = u ++ List.replicate f 1 ++ [0] := by
          simp [fertConsWord, u, show i + 1 = f from hi_eq, show f - 1 - i = 0 by omega]
        have hnone := no_sandwiched_prefix_ones hu_nodup hu_ge f [0] (Or.inr rfl)
        rw [hw_eq, phiConsAba_eq_sandwich_append_reverse, sandwichRun_none hnone]
        simp [u, fertConsTarget, List.reverse_append]
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
    exact ⟨(phiConsAba_perm _).symm.trans (hphi ▸ List.Perm.refl _), hphi⟩
  · have h0_not_p : ∀ k, 0 ∉ u ++ List.replicate (k + 1) 1 := fun k h0 ↦
      (List.mem_append.1 h0).elim (fun hu0 ↦ by have := hu_ge 0 hu0; omega)
        (fun hr0 ↦ by have := List.eq_of_mem_replicate hr0; omega)
    have hidx : ∀ k, (fertConsWord f n k).idxOf 0 = u.length + (k + 1) := fun k ↦ by
      change (u ++ List.replicate (k + 1) 1 ++ [0] ++ List.replicate (f - 1 - k) 1).idxOf 0 = _
      rw [List.append_assoc (u ++ List.replicate (k + 1) 1) [0], List.singleton_append,
        List.idxOf_append_of_notMem (h0_not_p k), List.idxOf_cons_self]
      simp
    have hidx_eq := congrArg (List.idxOf 0) hEq
    rw [hidx i₁, hidx i₂] at hidx_eq; omega
  · simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at hw
    obtain ⟨hw_perm, hphi⟩ := hw
    let Q := (sandwichRun w).1
    let p' := (sandwichRun w).2
    have hqp : Q ++ p'.reverse = 0 :: List.replicate f 1 ++ (List.range (n - f - 1)).map (· + 2) :=
      (phiConsAba_eq_sandwich_append_reverse w).symm.trans hphi
    have h1_not_Q : 1 ∉ Q := fun h1Q ↦ by
      obtain ⟨a, ha1, hcnt_a⟩ := exists_ne_count_ge_two_of_mem_sandwichRun_fst w h1Q
      rw [hw_perm.count_eq] at hcnt_a
      have hq_cnt : (fertConsTarget f n).count a ≤ 1 := by
        rw [fertConsTarget_def]
        by_cases ha0 : a = 0
        · subst ha0
          simp [List.count_append, List.count_replicate,
            List.count_eq_zero.2 (by simp : 0 ∉ (List.range (n - f - 1)).map (· + 2))]
        · have hrep0 : (List.replicate f 1).count a = 0 :=
            List.count_eq_zero.2 fun h ↦ ha1 (List.eq_of_mem_replicate h)
          rw [List.cons_append, List.count_cons_of_ne (Ne.symm ha0), List.count_append, hrep0,
            Nat.zero_add]
          exact List.nodup_iff_count_le_one.1
            (List.Nodup.map (fun _ _ h ↦ by omega) List.nodup_range) a
      omega
    cases hQ : Q with
    | nil =>
      cases hp : premierSandwichedIdx? w with
      | none =>
        have hw_p' : w = p' := by dsimp [p']; rw [sandwichRun_none hp]
        rw [hQ, List.nil_append] at hqp
        have hp'_eq : p' = u ++ List.replicate f 1 ++ [0] := by
          simpa [u, List.append_assoc] using congrArg List.reverse hqp
        refine ⟨f - 1, Finset.mem_range.2 (by omega), ?_⟩
        simp [fertConsWord, u, show f - 1 + 1 = f by omega, hw_p', hp'_eq]
      | some j => dsimp [Q] at hQ; rw [sandwichRun_some hp] at hQ; simp at hQ
    | cons η Q' =>
      cases Q' with
      | cons η₂ _ =>
        have h1_eq : η₂ = 1 := by
          rw [hQ] at hqp
          rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hf) with ⟨f', rfl⟩
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hqp
          exact hqp.2.1
        exact absurd (hQ ▸ List.mem_cons_of_mem η (h1_eq ▸ List.mem_cons_self)) h1_not_Q
      | nil =>
        rw [hQ, List.singleton_append, List.cons_append, List.cons.injEq] at hqp
        obtain ⟨rfl, hp'_rev⟩ := hqp
        have hp'_eq : p' = u ++ List.replicate f 1 := by
          simpa [u] using congrArg List.reverse hp'_rev
        cases hp : premierSandwichedIdx? w with
        | none => dsimp [Q] at hQ; rw [sandwichRun_none hp] at hQ; simp at hQ
        | some j =>
          obtain ⟨⟨hj_len, hj_eq, _⟩, _⟩ := premierSandwichedIdx?_eq_some_iff.1 hp
          have hsand_eq := sandwichRun_some hp
          have hfst_eq : [0] = w[j + 1]'(by omega) :: (sandwichRun (w.eraseIdx (j + 1))).1 := by
            have := (congrArg Prod.fst hsand_eq : (sandwichRun w).1 = _)
            change Q = _ at this; rwa [hQ] at this
          have hQ_tail : (sandwichRun (w.eraseIdx (j + 1))).1 = [] :=
            (List.cons.inj hfst_eq).2.symm
          have hw_j1 : w[j + 1]'(by omega) = 0 := (List.cons.inj hfst_eq).1.symm
          have herase_none : premierSandwichedIdx? (w.eraseIdx (j + 1)) = none := by
            cases h2 : premierSandwichedIdx? (w.eraseIdx (j + 1)) with
            | none => rfl
            | some _ => rw [sandwichRun_some h2] at hQ_tail; simp at hQ_tail
          have herase_eq : w.eraseIdx (j + 1) = u ++ List.replicate f 1 := by
            have hp'2 : p' = (sandwichRun (w.eraseIdx (j + 1))).2 :=
              (congrArg Prod.snd hsand_eq : (sandwichRun w).2 = _)
            rw [sandwichRun_none herase_none] at hp'2
            exact hp'2.symm.trans hp'_eq
          have hj1_er : j + 1 < (w.eraseIdx (j + 1)).length := by
            rw [List.length_eraseIdx_of_lt (by omega)]; omega
          have her_j : (w.eraseIdx (j + 1))[j]'(by omega) = w[j]'(by omega) :=
            List.getElem_eraseIdx_of_lt (by omega) (by omega)
          have her_j1 : (w.eraseIdx (j + 1))[j + 1]'hj1_er = w[j + 2]'hj_len :=
            List.getElem_eraseIdx_of_ge (by omega) (by omega)
          have hp'_adj : (u ++ List.replicate f 1)[j]'(herase_eq ▸ by omega) =
              (u ++ List.replicate f 1)[j + 1]'(herase_eq ▸ hj1_er) := by
            simpa [herase_eq] using (her_j.trans hj_eq).trans her_j1.symm
          have hu_le_j : u.length ≤ j := by
            by_contra hlt
            have hju : j < u.length := lt_of_not_ge hlt
            have hge2 : 2 ≤ (u ++ List.replicate f 1)[j]'(herase_eq ▸ by omega) := by
              rw [List.getElem_append_left hju]; exact hu_ge _ (List.getElem_mem hju)
            by_cases hj1u : j + 1 < u.length
            · rw [List.getElem_append_left hju, List.getElem_append_left hj1u] at hp'_adj
              have := (List.Nodup.getElem_inj_iff hu_nodup).1 hp'_adj; omega
            · rw [List.getElem_append_right (not_lt.1 hj1u), List.getElem_replicate] at hp'_adj
              omega
          have hj_bound : j + 1 < u.length + f := by simpa [herase_eq] using hj1_er
          let i := j - u.length
          refine ⟨i, Finset.mem_range.2 (by omega), ?_⟩
          have htake_er : (w.eraseIdx (j + 1)).take (j + 1) = w.take (j + 1) := by
            rw [List.eraseIdx_eq_take_drop_succ,
              List.take_append_of_le_length (by rw [List.length_take_of_le (by omega)]),
              List.take_take, Nat.min_self]
          have hdrop_er : (w.eraseIdx (j + 1)).drop (j + 1) = w.drop (j + 2) := by
            rw [List.eraseIdx_eq_take_drop_succ]
            simp [List.length_take_of_le (by omega : j + 1 ≤ w.length)]
          have hw_split : w = (w.eraseIdx (j + 1)).take (j + 1) ++ [0] ++
              (w.eraseIdx (j + 1)).drop (j + 1) := by
            rw [htake_er, hdrop_er, ← hw_j1]
            have h1 := List.take_succ_eq_append_getElem (by omega : j + 1 < w.length)
            have h2 := (List.take_append_drop (j + 2) w).symm
            rw [h1, List.append_assoc] at h2
            exact h2.trans (List.append_assoc _ _ _).symm
          rw [hw_split, herase_eq, show j + 1 = u.length + (i + 1) by omega,
            take_append_add_left, List.take_replicate, Nat.min_eq_left (by omega),
            drop_append_add_left, List.drop_replicate, show f - (i + 1) = f - 1 - i by omega]
          rfl

/-- For every positive integer `f` and every length `n ≥ f + 1`, there exists a standardized sock
sequence (set partition of `[n]`) with exact preimage count `f` under `stdMap phiConsAba`. -/
theorem exists_card_preimage_phiConsAba_eq {f n : ℕ} (hf : 0 < f) (hn : f + 1 ≤ n) :
    ∃ q ∈ standardizedSeqs n, (preimageFinset (stdMap phiConsAba) q).card = f :=
  ⟨fertConsTarget f n, mem_standardizedSeqs_fertConsTarget hf hn,
    card_preimage_fertConsTarget hf hn⟩

/-- Every positive integer `f` is a fertility number under `stdMap phiConsAba`. -/
theorem isFertilityNumber_phiConsAba {f : ℕ} (hf : 0 < f) :
    IsFertilityNumber (stdMap phiConsAba) f := by
  rw [isFertilityNumber_def]
  exact ⟨hf, fertConsTarget f (f + 1),
    (mem_standardizedSeqs.1 (mem_standardizedSeqs_fertConsTarget hf (le_refl _))).2,
    card_preimage_fertConsTarget hf (le_refl _)⟩

/-! ### 5. Fertility Numbers of $\phi_{aba}$ -/

/-- Canonical standardized target $0 \, 1 \cdots (f - 2) \, (f - 1)^2 \, f \cdots (n - 2)$ of
length `n` with exact preimage count `f` under `stdMap phiAba` when `1 ≤ f` and `f + 1 ≤ n`. -/
def fertAbaTarget (f n : ℕ) : List ℕ :=
  List.range (f - 1) ++ [f - 1, f - 1] ++ (List.range (n - f - 1)).map (· + f)

theorem fertAbaTarget_def (f n : ℕ) :
    fertAbaTarget f n =
      List.range (f - 1) ++ [f - 1, f - 1] ++ (List.range (n - f - 1)).map (· + f) := rfl

@[simp, grind =]
theorem length_fertAbaTarget {f n : ℕ} (hf : 1 ≤ f) (hn : f + 1 ≤ n) :
    (fertAbaTarget f n).length = n := by
  simp [fertAbaTarget]
  omega

private lemma fertAbaTarget_eq_consExpTarget_append (f n : ℕ) :
    fertAbaTarget f n = consExpTarget (f - 1) 2 ++ (List.range (n - f - 1)).map (· + f) := rfl

/-- Whenever `1 ≤ f` and `f + 1 ≤ n`, `fertAbaTarget f n` belongs to `standardizedSeqs n`. -/
theorem mem_standardizedSeqs_fertAbaTarget {f n : ℕ} (hf : 1 ≤ f) (hn : f + 1 ≤ n) :
    fertAbaTarget f n ∈ standardizedSeqs n := by
  rw [mem_standardizedSeqs]
  refine ⟨length_fertAbaTarget hf hn, isStandardized_iff_rgf.2 fun i hi m hm ↦ ?_⟩
  let p₀ := consExpTarget (f - 1) 2
  have hp₀_len : p₀.length = f + 1 := by simp [p₀]; omega
  have hlen : (fertAbaTarget f n).length = n := length_fertAbaTarget hf hn
  have hget_left : ∀ k (hk : k < p₀.length), (fertAbaTarget f n)[k]? = some (p₀[k]'hk) :=
    fun k hk ↦ by
      rw [fertAbaTarget_eq_consExpTarget_append, List.getElem?_append_left hk,
        List.getElem?_eq_getElem hk]
  have hget_right : ∀ d < n - f - 1, (fertAbaTarget f n)[f + 1 + d]? = some (d + f) :=
    fun d hd ↦ by
      rw [fertAbaTarget_eq_consExpTarget_append,
        List.getElem?_append_right (by rw [hp₀_len]; omega), hp₀_len, Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem (by simpa using hd), List.getElem_map, List.getElem_range]
  by_cases hip₀ : i < f + 1
  · have hip₀' : i < p₀.length := hp₀_len ▸ hip₀
    rw [getElem_eq_of_getElem? (hget_left i hip₀')] at hm
    obtain ⟨j, hj, hjp⟩ := isStandardized_iff_rgf.1 (isStandardized_consExpTarget (f - 1) 2)
      i hip₀' m hm
    exact ⟨j, hj, (getElem_eq_of_getElem? (hget_left j (lt_trans hj hip₀'))).trans hjp⟩
  · have hfi : f + 1 ≤ i := not_lt.1 hip₀
    have hd_lt : i - (f + 1) < n - f - 1 := by omega
    have hgi_opt : (fertAbaTarget f n)[i]? = some ((i - (f + 1)) + f) := by
      have h := hget_right (i - (f + 1)) hd_lt
      rwa [show f + 1 + (i - (f + 1)) = i by omega] at h
    rw [getElem_eq_of_getElem? hgi_opt] at hm
    by_cases hmf1 : m < f - 1
    · refine ⟨m, by omega, getElem_eq_of_getElem? ?_⟩
      rw [fertAbaTarget_eq_consExpTarget_append, consExpTarget_def, List.append_assoc,
        List.getElem?_append_left (by simpa using hmf1),
        List.getElem?_eq_getElem (by simpa using hmf1), List.getElem_range]
    · by_cases hmf : m = f - 1
      · subst hmf
        refine ⟨f - 1, by omega, getElem_eq_of_getElem? ?_⟩
        rw [fertAbaTarget_eq_consExpTarget_append,
          List.getElem?_append_left (by rw [hp₀_len]; omega), consExpTarget_def,
          List.getElem?_append_right (by simp), List.getElem?_replicate]
        exact ite_eq_left (by simp)
      · exact ⟨f + 1 + (m - f), by omega,
          (getElem_eq_of_getElem? (hget_right (m - f) (by omega))).trans (by omega)⟩

/-- Iterated singleton-tail peeling for `phiAba`: appending a `Nodup` tail disjoint from `q₀`
preserves the cardinality of word-level `phiAba` preimages. -/
private lemma card_perm_filter_phiAba_append_nodup {q₀ tail : List ℕ}
    (htail_nodup : tail.Nodup) (hdisj : ∀ z ∈ tail, z ∉ q₀) :
    ((q₀ ++ tail).permutations.toFinset.filter (fun w ↦ phiAba w = q₀ ++ tail)).card =
      (q₀.permutations.toFinset.filter (fun u ↦ phiAba u = q₀)).card := by
  induction tail using List.reverseRecOn with
  | nil => simp
  | append_singleton ts z ih =>
    have hts_nodup : ts.Nodup := (List.nodup_append.1 htail_nodup).1
    have hz_ts : z ∉ ts := fun hzt ↦
      (List.nodup_append.1 htail_nodup).2.2 z hzt z (List.mem_singleton_self z) rfl
    have hz_q0 : z ∉ q₀ := hdisj z (List.mem_append_right _ (List.mem_singleton_self z))
    have hz_q' : z ∉ q₀ ++ ts := fun h ↦ (List.mem_append.1 h).elim hz_q0 hz_ts
    have hstep :
        (((q₀ ++ ts) ++ [z]).permutations.toFinset.filter
            (fun w ↦ phiAba w = (q₀ ++ ts) ++ [z])).card =
          ((q₀ ++ ts).permutations.toFinset.filter (fun u ↦ phiAba u = q₀ ++ ts)).card := by
      symm
      refine Finset.card_bij (fun u _ ↦ z :: u) (fun u hu ↦ ?_)
        (fun _ _ _ _ hEq ↦ (List.cons.inj hEq).2) (fun w hw ↦ ?_)
      · simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at hu ⊢
        have hzu : z ∉ u := fun h ↦ hz_q' (hu.1.mem_iff.1 h)
        have hphi : phiAba (z :: u) = (q₀ ++ ts) ++ [z] :=
          (phiAba_eq_append_singleton_iff hz_q').2 ⟨u, hzu, rfl, hu.2⟩
        exact ⟨(phiAba_perm _).symm.trans (hphi ▸ List.Perm.refl _), hphi⟩
      · simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at hw
        obtain ⟨u, _, rfl, hu_phi⟩ := (phiAba_eq_append_singleton_iff hz_q').1 hw.2
        refine ⟨u, ?_, rfl⟩
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
        exact ⟨(phiAba_perm u).symm.trans (hu_phi ▸ List.Perm.refl _), hu_phi⟩
    rw [← List.append_assoc, hstep]
    exact ih hts_nodup fun y hy ↦ hdisj y (List.mem_append_left _ hy)

/-- Exact preimage count `(preimageFinset (stdMap phiAba) (fertAbaTarget f n)).card = f` for all
`1 ≤ f` and `f + 1 ≤ n`. -/
theorem card_preimage_fertAbaTarget {f n : ℕ} (hf : 1 ≤ f) (hn : f + 1 ≤ n) :
    (preimageFinset (stdMap phiAba) (fertAbaTarget f n)).card = f := by
  have hstd := (mem_standardizedSeqs.1 (mem_standardizedSeqs_fertAbaTarget hf hn)).2
  rw [card_preimageFinset_stdMap_phiAba hstd, fertAbaTarget_eq_consExpTarget_append]
  have hnodup : ((List.range (n - f - 1)).map (· + f)).Nodup :=
    List.Nodup.map (fun _ _ h ↦ by omega) List.nodup_range
  have hdisj : ∀ z ∈ (List.range (n - f - 1)).map (· + f), z ∉ consExpTarget (f - 1) 2 := by
    intro z hz hmem
    simp only [List.mem_map, List.mem_range] at hz
    obtain ⟨_, _, rfl⟩ := hz
    simp only [consExpTarget, List.mem_append, List.mem_range, List.mem_replicate] at hmem
    rcases hmem with h1 | ⟨_, h2⟩ <;> omega
  rw [card_perm_filter_phiAba_append_nodup hnodup hdisj,
    ← card_preimageFinset_stdMap_phiAba (isStandardized_consExpTarget (f - 1) 2),
    card_preimage_phiAba_consExpTarget (f - 1) (by decide : 1 ≤ 2),
    show 2 + (f - 1) - 1 = f by omega, show 2 - 1 = 1 by rfl, Nat.choose_one_right]

/-- For every positive integer `f` and every length `n ≥ f + 1`, there exists a standardized sock
sequence (set partition of `[n]`) with exact preimage count `f` under `stdMap phiAba`. -/
theorem exists_card_preimage_phiAba_eq {f n : ℕ} (hf : 0 < f) (hn : f + 1 ≤ n) :
    ∃ q ∈ standardizedSeqs n, (preimageFinset (stdMap phiAba) q).card = f :=
  ⟨fertAbaTarget f n, mem_standardizedSeqs_fertAbaTarget hf hn,
    card_preimage_fertAbaTarget hf hn⟩

/-- Every positive integer `f` is a fertility number under `stdMap phiAba`. -/
theorem isFertilityNumber_phiAba {f : ℕ} (hf : 0 < f) :
    IsFertilityNumber (stdMap phiAba) f := by
  rw [isFertilityNumber_def]
  exact ⟨hf, fertAbaTarget f (f + 1),
    (mem_standardizedSeqs.1 (mem_standardizedSeqs_fertAbaTarget hf (le_refl _))).2,
    card_preimage_fertAbaTarget hf (le_refl _)⟩

end Papers.arxiv_2408_05377
