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

public import Papers.arxiv_2408_05377.ImageAlg

import Mathlib.Data.List.TakeDrop

/-!
# Image Characterization Algorithm for $\phi_{aba}$

This module proves, under standard Lean axioms, an exact structural characterization of the image
of $\phi_{aba}$, develops canonical trailing-run uniqueness and minimum $\mathrm{img}(\phi_{aba})$
factor counts, implements a polynomial-time ($O(n^3)$) bottom-up dynamic-programming decision
algorithm for membership in $\mathrm{img}(\phi_{aba})$ with exact soundness/completeness proofs
and an explicit cubic step-count bound (`≤ 3 * n^3 + 15 * n^2 + 9 * n + 8`) for an operationally
coupled step-counted runner, and formalizes executable counterexamples to the literal proof
heuristics in Section 3 of Ganesh, Xia, and Ying (`arXiv:2408.05377v1`).

## Main declarations

- `Papers.arxiv_2408_05377.mem_image_phiAba_iff`,
  `Papers.arxiv_2408_05377.trailingRunSplit?` (`trailingRunSplit?_def`,
  `trailingRunSplit?_eq_some_iff`),
  `Papers.arxiv_2408_05377.mem_image_phiAba_of_trailingRun_iff`: exact recursive characterization
  of $\mathrm{img}(\phi_{aba})$ and uniqueness of the canonical trailing-run split
  `s = u ++ List.replicate L x`.
- `Papers.arxiv_2408_05377.MinImgFactors`, `Papers.arxiv_2408_05377.abaFactorTable`:
  decomposition into nonempty $\mathrm{img}(\phi_{aba})$ factors and the $O(n^3)$ bottom-up DP
  factor-count table.
- `Papers.arxiv_2408_05377.isInImageAba`, `Papers.arxiv_2408_05377.isInImageAbaTimed`,
  `Papers.arxiv_2408_05377.isInImageAbaTimed_fst`, `Papers.arxiv_2408_05377.isInImageAbaSteps`,
  `Papers.arxiv_2408_05377.isInImageAbaSteps_le`: $O(n^3)$ DP decision algorithm for membership
  in $\mathrm{img}(\phi_{aba})$, its operationally coupled step-counted runner, and its explicit
  cubic step-count bound.
- `Papers.arxiv_2408_05377.isInImageAba_iff_exists_preimage` and
  `Papers.arxiv_2408_05377.isInImageAba_iff_mem_imageFinset`: soundness and completeness of
  `isInImageAba` on general and standardized sock sequences.
- `Papers.arxiv_2408_05377.literalAbaDividerGamma` and
  `Papers.arxiv_2408_05377.literalConsAbaHeuristic`: literal formalizations of the divider-merging
  and greedy consecutive-pair procedures from `proofs1.tex`, together with compiling standardized
  counterexamples.

## Source correspondence

Source file: `proofs1.tex`:

- Theorem 3.2 (`proofs1.tex:32-91`): `mem_image_phiAba_iff`,
  `mem_image_phiAba_of_trailingRun_iff`, `abaFactorTable`, `isInImageAba`, `isInImageAbaTimed`,
  `isInImageAbaTimed_fst`, `isInImageAbaSteps`, `isInImageAbaSteps_le`,
  `isInImageAba_iff_exists_preimage`, `isInImageAba_iff_mem_imageFinset`.

## Formalization Notes

See `README.md#formalization-notes`:
- `literalAbaDividerGamma` (`proofs1.tex:37-74`): agrees with both table examples in
  `proofs1.tex:61-74` (`literalAbaDividerGamma_example_pos`, `literalAbaDividerGamma_example_neg`),
  but produces a false negative on `[0, 1, 0, 2, 2, 1, 0, 3, 3] ∈ standardizedSeqs 9`
  (`literalAbaDividerGamma_counterexample`), whereas Theorem 3.2 holds via `isInImageAba`.
- `literalConsAbaHeuristic` (`proofs1.tex:13-20`): produces both a false negative on
  `[0, 1, 2, 0] ∈ standardizedSeqs 4` (`literalConsAbaHeuristic_false_negative`) and a false
  positive on `[0, 1, 2, 1, 3, 3, 3, 0] ∈ standardizedSeqs 8`
  (`literalConsAbaHeuristic_false_positive`), whereas Theorem 3.1 holds via
  `isInImageConsAba` in `Papers.arxiv_2408_05377.ImageAlg`.
-/

public section

namespace Papers.arxiv_2408_05377

/-! ### 1. Exact Factor-Decomposition Characterization of $\mathrm{img}(\phi_{aba})$ -/

private lemma mem_takeWhile_eq_true {α : Type*} (p : α → Bool) :
    ∀ (l : List α) {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: as, x, h => by
    simp only [List.takeWhile_cons] at h; split_ifs at h with ha
    · rcases List.mem_cons.1 h with rfl | hx
      · exact ha
      · exact mem_takeWhile_eq_true p as hx
    · simp at h

private lemma head_dropWhile_eq_false {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (y : α) (ys : List α), l.dropWhile p = y :: ys → p y = false
  | [], _, _, h => by simp at h
  | a :: as, y, ys, h => by
    simp only [List.dropWhile_cons] at h; split_ifs at h with ha
    · exact head_dropWhile_eq_false p as y ys h
    · obtain ⟨rfl, _⟩ := List.cons.inj h; exact Bool.eq_false_iff.2 ha

/-- Every nonempty sequence `p` maps under `phiAba` to `fs.flatten ++ List.replicate L x`,
where `L ≥ 1`, `fs` has length at most `L`, and each `f ∈ fs` is nonempty, avoids `x`, and lies
in `img(phiAba)`. -/
private lemma phiAba_nonempty_decomp {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (p : List α), p.length = n → p ≠ [] →
      ∃ (x : α) (L : ℕ) (fs : List (List α)),
        0 < L ∧ fs.length ≤ L ∧
        (∀ f ∈ fs, f ≠ [] ∧ x ∉ f ∧ ∃ pf : List α, phiAba pf = f) ∧
        phiAba p = fs.flatten ++ List.replicate L x := by
  intro n; refine Nat.strong_induction_on n fun n ih p hp hne ↦ ?_
  have h0 : 0 < p.length := List.length_pos_of_ne_nil hne
  let x := p[0]'h0
  have hdecomp : ∀ (m : ℕ) (q : List α), q.length = m → ∀ (hqne : q ≠ []),
      q[0]'(List.length_pos_of_ne_nil hqne) = x →
      ∃ (l₁ : ℕ) (blocks : List (List α × ℕ)) (last : Option (List α)),
        0 < l₁ ∧
        (∀ b ∈ blocks, b.1 ≠ [] ∧ x ∉ b.1 ∧ 0 < b.2) ∧
        (∀ s, last = some s → s ≠ [] ∧ x ∉ s) ∧
        q = List.replicate l₁ x ++
          blocks.foldr (fun b acc ↦ b.1 ++ List.replicate b.2 x ++ acc)
            (match last with | none => [] | some s => s) := by
    intro m; refine Nat.strong_induction_on m fun m ihm q hqm hqne hq0 ↦ ?_
    let l₁ := (q.takeWhile (· == x)).length
    have hl₁ : 0 < l₁ := by
      cases q with
      | nil => exact False.elim (hqne rfl)
      | cons y ys => simp only [List.getElem_cons_zero] at hq0; subst hq0; simp [l₁]
    have htake : q.takeWhile (· == x) = List.replicate l₁ x :=
      List.eq_replicate_iff.2 ⟨rfl, fun y hy ↦ by simpa using mem_takeWhile_eq_true (· == x) q hy⟩
    let rest := q.dropWhile (· == x)
    have hsplit : q = List.replicate l₁ x ++ rest := by
      rw [← htake]; exact List.takeWhile_append_dropWhile.symm
    by_cases hrest : rest = []
    · refine ⟨l₁, [], none, hl₁, fun _ hb ↦ False.elim (List.not_mem_nil hb),
        fun _ hs ↦ by simp at hs, by simpa [hrest] using hsplit⟩
    · obtain ⟨ry, rys, hrest_eq⟩ := List.exists_cons_of_ne_nil hrest
      have hry_ne : ry ≠ x := by simpa using head_dropWhile_eq_false (· == x) q ry rys hrest_eq
      let s := rest.takeWhile (· != x)
      let tail := rest.dropWhile (· != x)
      have hs_ne : s ≠ [] := by simp [s, hrest_eq, hry_ne]
      have hs_free : x ∉ s := fun hx ↦ by
        have := mem_takeWhile_eq_true (· != x) rest hx; simp at this
      have hrest_split : rest = s ++ tail := List.takeWhile_append_dropWhile.symm
      by_cases htail : tail = []
      · refine ⟨l₁, [], some s, hl₁, fun _ hb ↦ False.elim (List.not_mem_nil hb),
          fun s' hs' ↦ by obtain rfl := Option.some.inj hs'; exact ⟨hs_ne, hs_free⟩, ?_⟩
        rw [hsplit, hrest_split, htail, List.append_nil]; rfl
      · obtain ⟨ty, tys, htail_eq⟩ := List.exists_cons_of_ne_nil htail
        have htail_head : tail[0]'(List.length_pos_of_ne_nil htail) = x := by
          have hfalse := head_dropWhile_eq_false (· != x) rest ty tys htail_eq
          simp only [htail_eq, List.getElem_cons_zero]; simpa using hfalse
        have htail_len : tail.length < m := by
          have hs_pos : 0 < s.length := List.length_pos_of_ne_nil hs_ne
          have h1 : q.length = l₁ + s.length + tail.length := by
            rw [hsplit, hrest_split, List.length_append, List.length_append, List.length_replicate]
            omega
          omega
        obtain ⟨l₂, blocks', last', hl₂, hblocks', hlast', hq_tail⟩ :=
          ihm tail.length htail_len tail rfl htail htail_head
        refine ⟨l₁, (s, l₂) :: blocks', last', hl₁, ?_, hlast', ?_⟩
        · intro b hb; rcases List.mem_cons.1 hb with rfl | hb'
          · exact ⟨hs_ne, hs_free, hl₂⟩
          · exact hblocks' b hb'
        · rw [hsplit, hrest_split, hq_tail]; simp [List.foldr_cons, List.append_assoc]
  obtain ⟨l₁, blocks, last, hl₁, hblocks, hlast, hp_eq⟩ := hdecomp n p hp hne rfl
  have hsum_ge : ∀ bs : List (List α × ℕ),
      (∀ b ∈ bs, b.1 ≠ [] ∧ x ∉ b.1 ∧ 0 < b.2) → bs.length ≤ (bs.map Prod.snd).sum := by
    intro bs hbs; induction bs with
    | nil => simp
    | cons b bs ihb =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hb2 : 1 ≤ b.2 := (hbs b List.mem_cons_self).2.2
      have ihb' := ihb (fun b' hb' ↦ hbs b' (List.mem_cons_of_mem _ hb'))
      omega
  cases last with
  | none =>
    have hsplit := phiAba_block_split x l₁ hl₁ blocks 0 (fun b hb ↦
      ⟨(hblocks b hb).2.1, (hblocks b hb).2.2⟩)
    simp only [List.replicate_zero] at hsplit; rw [← hp_eq] at hsplit
    refine ⟨x, l₁ + (blocks.map Prod.snd).sum, blocks.map (fun b ↦ phiAba b.1),
      by omega, by simpa using (hsum_ge blocks hblocks).trans (Nat.le_add_left _ _), ?_,
      by simpa using hsplit⟩
    intro f hf; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
    obtain ⟨hb_ne, hb_free, _⟩ := hblocks b hb
    exact ⟨fun hnil ↦ hb_ne (by simpa [length_phiAba] using congrArg List.length hnil),
      fun hx ↦ hb_free ((phiAba_perm b.1).mem_iff.1 hx), b.1, rfl⟩
  | some sLast =>
    obtain ⟨hs_ne, hs_free⟩ := hlast sLast rfl
    have hsplit := phiAba_block_split_tail x l₁ hl₁ blocks sLast hs_free (fun b hb ↦
      ⟨(hblocks b hb).2.1, (hblocks b hb).2.2⟩)
    rw [← hp_eq] at hsplit
    refine ⟨x, l₁ + (blocks.map Prod.snd).sum, blocks.map (fun b ↦ phiAba b.1) ++ [phiAba sLast],
      by omega, ?_, ?_, by simpa [List.append_assoc] using hsplit⟩
    · have hle := hsum_ge blocks hblocks
      simp only [List.length_append, List.length_map, List.length_singleton]; omega
    · intro f hf; rcases List.mem_append.1 hf with hf' | hf'
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf'
        obtain ⟨hb_ne, hb_free, _⟩ := hblocks b hb
        exact ⟨fun hnil ↦ hb_ne (by simpa [length_phiAba] using congrArg List.length hnil),
          fun hx ↦ hb_free ((phiAba_perm b.1).mem_iff.1 hx), b.1, rfl⟩
      · obtain rfl := List.mem_singleton.1 hf'
        exact ⟨fun hnil ↦ hs_ne (by simpa [length_phiAba] using congrArg List.length hnil),
          fun hx ↦ hs_free ((phiAba_perm sLast).mem_iff.1 hx), sLast, rfl⟩

/-- Exact structural characterization of the image of $\phi_{aba}$: a nonempty sequence `q` belongs
to `img(phiAba)` iff there exist `x`, `L ≥ 1`, and a list `fs` of `≤ L` nonempty `x`-free sequences
in `img(phiAba)` such that `q = fs.flatten ++ List.replicate L x`.
Furthermore, `x` and `L` are uniquely determined as the last element of `q` and the length of
the trailing run of `x` in `q` (since `x` does not appear in `fs.flatten`). -/
theorem mem_image_phiAba_iff {α : Type*} [DecidableEq α] {q : List α} (hq : q ≠ []) :
    (∃ p : List α, phiAba p = q) ↔
      ∃ (x : α) (L : ℕ) (fs : List (List α)),
        0 < L ∧ fs.length ≤ L ∧
        (∀ f ∈ fs, f ≠ [] ∧ x ∉ f ∧ ∃ pf : List α, phiAba pf = f) ∧
        q = fs.flatten ++ List.replicate L x := by
  constructor
  · rintro ⟨p, rfl⟩
    have hp_ne : p ≠ [] := by
      intro hnil
      simp [hnil] at hq
    exact phiAba_nonempty_decomp p.length p rfl hp_ne
  · rintro ⟨x, L, fs, hL, hlen, hfs, rfl⟩
    have hpre : ∀ (l : List (List α)),
        (∀ f ∈ l, f ≠ [] ∧ x ∉ f ∧ ∃ pf : List α, phiAba pf = f) →
        ∃ ps : List (List α), ps.length = l.length ∧
          (∀ pf ∈ ps, x ∉ pf) ∧ ps.map phiAba = l := by
      intro l hl
      induction l with
      | nil => exact ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
      | cons f fs' ih =>
        obtain ⟨_, hfx, pf, rfl⟩ := hl f List.mem_cons_self
        have hpf_x : x ∉ pf := fun hx ↦ hfx ((phiAba_perm pf).mem_iff.2 hx)
        obtain ⟨ps', hlen', hps', hmap'⟩ := ih (fun f' hf' ↦ hl f' (List.mem_cons_of_mem _ hf'))
        refine ⟨pf :: ps', by simp [hlen'], fun q' hq' ↦ ?_, by simp [hmap']⟩
        rcases List.mem_cons.1 hq' with rfl | hq''
        · exact hpf_x
        · exact hps' q' hq''
    obtain ⟨ps, hps_len, hps_free, hps_map⟩ := hpre fs hfs
    cases hrev : ps.reverse with
    | nil =>
      have hps_nil : ps = [] := List.reverse_eq_nil_iff.1 hrev
      have hfs_nil : fs = [] := by rw [← hps_map, hps_nil]; rfl
      subst hfs_nil
      exact ⟨List.replicate L x, by simp⟩
    | cons pLast psInitRev =>
      let psInit := psInitRev.reverse
      have hps_eq : ps = psInit ++ [pLast] := by
        have := congrArg List.reverse hrev
        simpa [psInit] using this
      have hblocks_len : psInit.length = fs.length - 1 := by
        have := congrArg List.length hps_eq
        simp [hps_len] at this; omega
      let blocks := psInit.map (fun s ↦ (s, 1))
      let l₁ := L - (fs.length - 1)
      have hl₁ : 0 < l₁ := by omega
      have hblocks : ∀ b ∈ blocks, x ∉ b.1 ∧ 0 < b.2 := by
        intro b hb; obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hb
        exact ⟨hps_free s (by rw [hps_eq]; simp [hs]), Nat.zero_lt_one⟩
      have hpLast_free : x ∉ pLast := hps_free pLast (by rw [hps_eq]; simp)
      refine ⟨List.replicate l₁ x ++
          blocks.foldr (fun b acc ↦ b.1 ++ List.replicate b.2 x ++ acc) pLast, ?_⟩
      rw [phiAba_block_split_tail x l₁ hl₁ blocks pLast hpLast_free hblocks]
      have hsum : (blocks.map Prod.snd).sum = psInit.length := by simp [blocks, Function.comp_def]
      have hL_eq : l₁ + (blocks.map Prod.snd).sum = L := by rw [hsum, hblocks_len]; omega
      have hmap_blocks :
          (blocks.map (fun b ↦ phiAba b.1)).flatten ++ phiAba pLast = fs.flatten := by
        have hfs_eq : fs = psInit.map phiAba ++ [phiAba pLast] := by
          rw [← hps_map, hps_eq, List.map_append, List.map_singleton]
        rw [hfs_eq, List.flatten_append, List.flatten_singleton]; simp [blocks, Function.comp_def]
      rw [hL_eq, hmap_blocks]

/-! ### 2. Trailing-Run Uniqueness and Minimum $\mathrm{img}(\phi_{aba})$ Factor Count -/

/-- Canonical trailing-run split of a sock sequence `s`: when `s.reverse = x :: rest`, returns
`some ((rest.dropWhile (· == x)).reverse, x, (rest.takeWhile (· == x)).length + 1)`, and returns
`none` when `s = []`. -/
def trailingRunSplit? {α : Type*} [DecidableEq α] (s : List α) : Option (List α × α × ℕ) :=
  match s.reverse with
  | [] => none
  | x :: rest =>
    some ((rest.dropWhile (· == x)).reverse, x, (rest.takeWhile (· == x)).length + 1)

theorem trailingRunSplit?_def {α : Type*} [DecidableEq α] (s : List α) :
    trailingRunSplit? s =
      match s.reverse with
      | [] => none
      | x :: rest =>
        some ((rest.dropWhile (· == x)).reverse, x,
          (rest.takeWhile (· == x)).length + 1) := by rfl

theorem trailingRunSplit?_eq_none_iff {α : Type*} [DecidableEq α] {s : List α} :
    trailingRunSplit? s = none ↔ s = [] := by
  rw [trailingRunSplit?_def]
  cases hrev : s.reverse with
  | nil => simp [List.reverse_eq_nil_iff.1 hrev]
  | cons _ _ => simp [show s ≠ [] from fun h ↦ by simp [h] at hrev]

@[simp, grind =]
theorem trailingRunSplit?_nil {α : Type*} [DecidableEq α] :
    trailingRunSplit? (@List.nil α) = Option.none :=
  trailingRunSplit?_eq_none_iff.2 rfl

/-- Every nonempty sequence admits a `trailingRunSplit?` decomposition. -/
theorem exists_trailingRunSplit?_of_ne_nil {α : Type*} [DecidableEq α] {s : List α}
    (hs : s ≠ []) : ∃ u x L, trailingRunSplit? s = some (u, x, L) := by
  rw [trailingRunSplit?_def]
  cases hrev : s.reverse with
  | nil => exact False.elim (hs (List.reverse_eq_nil_iff.1 hrev))
  | cons x rest => exact ⟨_, _, _, rfl⟩

private lemma takeWhile_beq_replicate_append {α : Type*} [DecidableEq α]
    (x : α) (k : ℕ) (r : List α) (hr : ∀ z zs, r = z :: zs → z ≠ x) :
    (List.replicate k x ++ r).takeWhile (· == x) = List.replicate k x := by
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    cases r with
    | nil => rfl
    | cons z zs =>
      have hzx : (z == x) = false := beq_false_of_ne (hr z zs rfl)
      simp [hzx]
  | succ k ih =>
    simp [List.replicate_succ, ih]

private lemma dropWhile_beq_replicate_append {α : Type*} [DecidableEq α]
    (x : α) (k : ℕ) (r : List α) (hr : ∀ z zs, r = z :: zs → z ≠ x) :
    (List.replicate k x ++ r).dropWhile (· == x) = r := by
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    cases r with
    | nil => rfl
    | cons z zs =>
      have hzx : (z == x) = false := beq_false_of_ne (hr z zs rfl)
      simp [hzx]
  | succ k ih =>
    simp [List.replicate_succ, ih]

/-- Exact existence and uniqueness characterization of `trailingRunSplit?`:
`trailingRunSplit? s = some (u, x, L)` if and only if `0 < L`, `u` does not end in `x`, and
`s = u ++ List.replicate L x`. -/
theorem trailingRunSplit?_eq_some_iff {α : Type*} [DecidableEq α]
    {s u : List α} {x : α} {L : ℕ} :
    trailingRunSplit? s = some (u, x, L) ↔
      0 < L ∧ (∀ v : List α, u ≠ v ++ [x]) ∧ s = u ++ List.replicate L x := by
  rw [trailingRunSplit?_def]
  constructor
  · cases hrev : s.reverse with
    | nil => simp
    | cons y rest =>
      simp only [Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl, rfl⟩
      refine ⟨Nat.succ_pos _, ?_, ?_⟩
      · intro v hv
        have hd : rest.dropWhile (· == y) = y :: v.reverse := by
          have := congrArg List.reverse hv
          simpa using this
        have hfalse := head_dropWhile_eq_false (· == y) rest y v.reverse hd
        simp at hfalse
      · let k := (rest.takeWhile (· == y)).length
        have htake : rest.takeWhile (· == y) = List.replicate k y :=
          List.eq_replicate_iff.2 ⟨rfl, fun z hz ↦ by
            simpa using mem_takeWhile_eq_true (· == y) rest hz⟩
        have hrest : rest = List.replicate k y ++ rest.dropWhile (· == y) :=
          calc
            rest = rest.takeWhile (· == y) ++ rest.dropWhile (· == y) :=
              List.takeWhile_append_dropWhile.symm
            _ = List.replicate k y ++ rest.dropWhile (· == y) := by rw [htake]
        have hs_rev : s.reverse = List.replicate (k + 1) y ++ rest.dropWhile (· == y) :=
          calc
            s.reverse = y :: rest := hrev
            _ = y :: (List.replicate k y ++ rest.dropWhile (· == y)) := congrArg (y :: ·) hrest
            _ = List.replicate (k + 1) y ++ rest.dropWhile (· == y) := by
              rw [List.replicate_succ, List.cons_append]
        have hs_eq := congrArg List.reverse hs_rev
        rw [List.reverse_reverse, List.reverse_append, List.reverse_replicate] at hs_eq
        exact hs_eq
  · rintro ⟨hL, hu, rfl⟩
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hL) with ⟨k, rfl⟩
    have hr : ∀ z zs, u.reverse = z :: zs → z ≠ x := by
      intro z zs hz hzx
      subst hzx
      have hu_eq : u = zs.reverse ++ [z] := by
        have := congrArg List.reverse hz
        simpa using this
      exact hu zs.reverse hu_eq
    have hrev : (u ++ List.replicate (k + 1) x).reverse =
        x :: (List.replicate k x ++ u.reverse) := by
      rw [List.reverse_append, List.reverse_replicate, List.replicate_succ, List.cons_append]
    rw [hrev]
    simp [dropWhile_beq_replicate_append x k u.reverse hr,
      takeWhile_beq_replicate_append x k u.reverse hr]

/-- Canonical trailing-run uniqueness corollary for $\mathrm{img}(\phi_{aba})$: if
`s = u ++ List.replicate L x` with `0 < L` and `u` does not end in `x`, then `s` lies in
$\mathrm{img}(\phi_{aba})$ if and only if `x ∉ u` and `u` decomposes into at most `L` nonempty
sequences in $\mathrm{img}(\phi_{aba})$. -/
theorem mem_image_phiAba_of_trailingRun_iff {α : Type*} [DecidableEq α]
    {s u : List α} {x : α} {L : ℕ}
    (hs : s = u ++ List.replicate L x) (hL : 0 < L) (hu : ∀ v : List α, u ≠ v ++ [x]) :
    (∃ p : List α, phiAba p = s) ↔
      x ∉ u ∧ ∃ fs : List (List α),
        fs.length ≤ L ∧ (∀ f ∈ fs, f ≠ [] ∧ ∃ pf : List α, phiAba pf = f) ∧ fs.flatten = u := by
  have hs_ne : s ≠ [] := by
    intro hnil
    have hlen := congrArg List.length (hs.symm.trans hnil)
    simp at hlen
    omega
  rw [mem_image_phiAba_iff hs_ne]
  have hsplit_u : trailingRunSplit? s = some (u, x, L) :=
    trailingRunSplit?_eq_some_iff.2 ⟨hL, hu, hs⟩
  constructor
  · rintro ⟨x', L', fs', hL', hlen', hfs', hs'⟩
    have hx'_not : x' ∉ fs'.flatten := by
      rw [List.mem_flatten]
      rintro ⟨f, hf, hxf⟩
      exact (hfs' f hf).2.1 hxf
    have hu' : ∀ v : List α, fs'.flatten ≠ v ++ [x'] := by
      intro v hv
      exact hx'_not (by rw [hv]; simp)
    have hsplit' : trailingRunSplit? s = some (fs'.flatten, x', L') :=
      trailingRunSplit?_eq_some_iff.2 ⟨hL', hu', hs'⟩
    have heq : (u, x, L) = (fs'.flatten, x', L') := Option.some.inj (hsplit_u.symm.trans hsplit')
    rcases Prod.mk.inj heq with ⟨rfl, hxx'⟩
    rcases Prod.mk.inj hxx' with ⟨rfl, rfl⟩
    exact ⟨hx'_not, fs', hlen', fun f hf ↦ ⟨(hfs' f hf).1, (hfs' f hf).2.2⟩, rfl⟩
  · rintro ⟨hxu, fs, hlen, hfs, rfl⟩
    refine ⟨x, L, fs, hL, hlen, fun f hf ↦ ⟨(hfs f hf).1, ?_, (hfs f hf).2⟩, hs⟩
    intro hxf
    exact hxu (List.mem_flatten.2 ⟨f, hf, hxf⟩)

/-- Predicate stating that `s` decomposes as a concatenation of `m` nonempty sequences in
$\mathrm{img}(\phi_{aba})$. -/
def MinImgFactors {α : Type*} [DecidableEq α] (s : List α) (m : ℕ) : Prop :=
  ∃ fs : List (List α), fs.length = m ∧
    (∀ f ∈ fs, f ≠ [] ∧ ∃ pf : List α, phiAba pf = f) ∧ fs.flatten = s

theorem minImgFactors_def {α : Type*} [DecidableEq α] {s : List α} {m : ℕ} :
    MinImgFactors s m ↔
      ∃ fs : List (List α), fs.length = m ∧
        (∀ f ∈ fs, f ≠ [] ∧ ∃ pf : List α, phiAba pf = f) ∧ fs.flatten = s := Iff.rfl

@[simp, grind =]
theorem minImgFactors_nil_iff {α : Type*} [DecidableEq α] {m : ℕ} :
    MinImgFactors ([] : List α) m ↔ m = 0 := by
  rw [minImgFactors_def]
  constructor
  · rintro ⟨fs, rfl, hfs, hflat⟩
    cases fs with
    | nil => rfl
    | cons f fs' =>
      have hf_ne : f ≠ [] := (hfs f List.mem_cons_self).1
      simp only [List.flatten_cons, List.append_eq_nil_iff] at hflat
      exact False.elim (hf_ne hflat.1)
  · rintro rfl
    exact ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩

@[simp, grind =]
theorem minImgFactors_zero_iff {α : Type*} [DecidableEq α] {s : List α} :
    MinImgFactors s 0 ↔ s = [] := by
  rw [minImgFactors_def]
  constructor
  · rintro ⟨fs, hlen, _, rfl⟩
    rw [List.length_eq_zero_iff.1 hlen]
    rfl
  · rintro rfl
    exact ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩

/-- A nonempty sequence `s` has a `1`-factor decomposition iff `s` lies in
$\mathrm{img}(\phi_{aba})$. -/
theorem minImgFactors_one_iff {α : Type*} [DecidableEq α] {s : List α} (hs : s ≠ []) :
    MinImgFactors s 1 ↔ ∃ p : List α, phiAba p = s := by
  rw [minImgFactors_def]
  constructor
  · rintro ⟨fs, hlen, hfs, rfl⟩
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.1 hlen
    simpa using (hfs f List.mem_cons_self).2
  · rintro ⟨p, hp⟩
    refine ⟨[s], rfl, fun f hf ↦ ?_, by simp⟩
    obtain rfl := List.mem_singleton.1 hf
    exact ⟨hs, p, hp⟩

/-- Every sequence `s` decomposes into `s.length` singleton factors in
$\mathrm{img}(\phi_{aba})$. -/
theorem minImgFactors_length {α : Type*} [DecidableEq α] (s : List α) :
    MinImgFactors s s.length := by
  refine ⟨s.map fun c ↦ [c], by simp, fun f hf ↦ ?_, ?_⟩
  · obtain ⟨c, _, rfl⟩ := List.mem_map.1 hf
    exact ⟨by simp, [c], by simpa using phiAba_replicate 1 c⟩
  · induction s with
    | nil => rfl
    | cons c cs ih => simpa using congrArg (c :: ·) ih

/-- Concatenating `m₁`-factor and `m₂`-factor sequences yields an `(m₁ + m₂)`-factor sequence. -/
theorem MinImgFactors.append {α : Type*} [DecidableEq α] {s₁ s₂ : List α} {m₁ m₂ : ℕ}
    (h₁ : MinImgFactors s₁ m₁) (h₂ : MinImgFactors s₂ m₂) :
    MinImgFactors (s₁ ++ s₂) (m₁ + m₂) := by
  obtain ⟨fs₁, rfl, hfs₁, rfl⟩ := h₁
  obtain ⟨fs₂, rfl, hfs₂, rfl⟩ := h₂
  refine ⟨fs₁ ++ fs₂, by simp, fun f hf ↦ ?_, by simp⟩
  rcases List.mem_append.1 hf with hf₁ | hf₂
  · exact hfs₁ f hf₁
  · exact hfs₂ f hf₂

private lemma minImgFactors_split_of_ge_two {α : Type*} [DecidableEq α]
    {s : List α} {m : ℕ} (h : MinImgFactors s m) (hm : 2 ≤ m) :
    ∃ k : ℕ, k + 1 < s.length ∧
      MinImgFactors (s.take (k + 1)) 1 ∧ MinImgFactors (s.drop (k + 1)) (m - 1) := by
  obtain ⟨fs, rfl, hfs, rfl⟩ := h
  rcases fs with _ | ⟨f₁, _ | ⟨f₂, rest⟩⟩
  · simp at hm
  · simp at hm
  · obtain ⟨hf₁_ne, pf₁, hpf₁⟩ := hfs f₁ List.mem_cons_self
    have hf₂_ne : f₂ ≠ [] := (hfs f₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have hf₁_pos : 0 < f₁.length := List.length_pos_of_ne_nil hf₁_ne
    have hf₂_pos : 0 < f₂.length := List.length_pos_of_ne_nil hf₂_ne
    let k := f₁.length - 1
    have hk_eq : k + 1 = f₁.length := by omega
    have hflat_eq : (f₁ :: f₂ :: rest).flatten = f₁ ++ (f₂ :: rest).flatten := rfl
    refine ⟨k, ?_, ?_, ?_⟩
    · rw [hflat_eq, List.length_append, List.flatten_cons, List.length_append]
      omega
    · rw [hflat_eq, hk_eq, List.take_left]
      exact (minImgFactors_one_iff hf₁_ne).2 ⟨pf₁, hpf₁⟩
    · rw [hflat_eq, hk_eq, List.drop_left]
      exact ⟨f₂ :: rest, by simp, fun f hf ↦ hfs f (List.mem_cons_of_mem _ hf), rfl⟩

/-! ### 3. $O(n^3)$ Bottom-Up Dynamic Programming Algorithm for $\mathrm{img}(\phi_{aba})$ -/

/-- Direct `O(1)` 2D `Array` lookup with an explicit out-of-bounds fallback. -/
def lookupTable (table : Array (Array ℕ)) (r c fallback : ℕ) : ℕ :=
  if hr : r < table.size then
    if hc : c < table[r].size then table[r][c] else fallback
  else fallback

private lemma lookupTable_eq {table : Array (Array ℕ)} {r c fallback : ℕ}
    (hr : r < table.size) (hc : c < (table[r]'hr).size) :
    lookupTable table r c fallback = (table[r]'hr)[c]'hc := by
  simp [lookupTable, hr, hc]

/-- Compute the minimum $\mathrm{img}(\phi_{aba})$ factor count for a nonempty substring `sub` of
length `len` starting at index `i`, given previously computed DP rows `table` for lengths
`< len`. -/
def abaFactorCell {α : Type*} [DecidableEq α]
    (table : Array (Array ℕ)) (len i : ℕ) (sub : List α) : ℕ :=
  match trailingRunSplit? sub with
  | none => 0
  | some (u, x, L) =>
    let uMin := lookupTable table u.length i len
    if !u.contains x && decide (uMin ≤ L) then
      1
    else
      (List.range (len - 1)).foldl
        (fun acc k ↦
          min acc (lookupTable table (k + 1) i len +
            lookupTable table (len - 1 - k) (i + k + 1) len))
        len

/-- Compute the entries of DP row `len` across `rem` consecutive suffixes starting at `i`. -/
def abaFactorRowList {α : Type*} [DecidableEq α]
    (table : Array (Array ℕ)) (len i : ℕ) : ℕ → List α → List ℕ
  | 0, _ => []
  | rem + 1, sfx =>
    abaFactorCell table len i (sfx.take len) ::
      abaFactorRowList table len (i + 1) rem sfx.tail

/-- Iteratively append DP rows `len, ..., len + rem - 1` onto `table`. -/
def abaFactorTableAux {α : Type*} [DecidableEq α]
    (q : List α) (len rem : ℕ) (table : Array (Array ℕ)) : Array (Array ℕ) :=
  match rem with
  | 0 => table
  | rem' + 1 =>
    let row := (abaFactorRowList table len 0 (q.length + 1 - len) q).toArray
    abaFactorTableAux q (len + 1) rem' (table.push row)

/-- Bottom-up dynamic-programming factor table for `q`: an `Array (Array ℕ)` of `q.length + 1`
rows (`len = 0, ..., q.length`), where row `len` has size `q.length + 1 - len` and entry
`(abaFactorTable q)[len][i]` equals the minimum number of nonempty $\mathrm{img}(\phi_{aba})$
factors whose concatenation is `(q.drop i).take len`. -/
def abaFactorTable {α : Type*} [DecidableEq α] (q : List α) : Array (Array ℕ) :=
  abaFactorTableAux q 1 q.length #[Array.replicate (q.length + 1) 0]

/-- $O(n^3)$ bottom-up dynamic-programming decision algorithm for membership in
$\mathrm{img}(\phi_{aba})$. -/
def isInImageAba {α : Type*} [DecidableEq α] (q : List α) : Bool :=
  match q with
  | [] => true
  | _ :: _ => lookupTable (abaFactorTable q) q.length 0 0 == 1

private lemma length_abaFactorRowList {α : Type*} [DecidableEq α]
    (table : Array (Array ℕ)) (len i k : ℕ) (sfx : List α) :
    (abaFactorRowList table len i k sfx).length = k := by
  induction k generalizing i sfx with
  | zero => rfl
  | succ k ih => simp [abaFactorRowList, ih]

private def lengthAbaTimed {α : Type*} : List α → ℕ × ℕ
  | [] => (0, 1)
  | _ :: xs => let r := lengthAbaTimed xs; (r.1 + 1, r.2 + 1)

private lemma lengthAbaTimed_spec {α : Type*} (l : List α) :
    lengthAbaTimed l = (l.length, l.length + 1) := by
  induction l with | nil => rfl | cons _ _ ih => simp [lengthAbaTimed, ih]

private def takeAbaTimed {α : Type*} : ℕ → List α → List α × ℕ
  | 0, _ => ([], 1)
  | _ + 1, [] => ([], 1)
  | n + 1, x :: xs => let r := takeAbaTimed n xs; (x :: r.1, r.2 + 1)

private lemma takeAbaTimed_spec {α : Type*} (n : ℕ) (l : List α) :
    (takeAbaTimed n l).1 = l.take n ∧
      (takeAbaTimed n l).2 ≤ n + 1 ∧ (takeAbaTimed n l).2 ≤ l.length + 1 := by
  induction n generalizing l with
  | zero => simp [takeAbaTimed]
  | succ n ih =>
    cases l with
    | nil => simp [takeAbaTimed]
    | cons x xs =>
      obtain ⟨h1, h2, h3⟩ := ih xs
      exact ⟨congrArg (x :: ·) h1, Nat.succ_le_succ h2, Nat.succ_le_succ h3⟩

private def revAuxAbaTimed {α : Type*} : List α → List α → List α × ℕ
  | [], acc => (acc, 1)
  | x :: xs, acc => let r := revAuxAbaTimed xs (x :: acc); (r.1, r.2 + 1)

private lemma revAuxAbaTimed_spec {α : Type*} (l acc : List α) :
    revAuxAbaTimed l acc = (l.reverse ++ acc, l.length + 1) := by
  induction l generalizing acc with
  | nil => simp [revAuxAbaTimed]
  | cons x xs ih => simp [revAuxAbaTimed, ih, List.reverse_cons, List.append_assoc]

private def reverseAbaTimed {α : Type*} (l : List α) : List α × ℕ := revAuxAbaTimed l []

private lemma reverseAbaTimed_spec {α : Type*} (l : List α) :
    reverseAbaTimed l = (l.reverse, l.length + 1) := by
  simp [reverseAbaTimed, revAuxAbaTimed_spec]

private def takeWhileEqAbaTimed {α : Type*} [DecidableEq α] (x : α) : List α → List α × ℕ
  | [] => ([], 1)
  | y :: ys => if y == x then let r := takeWhileEqAbaTimed x ys; (y :: r.1, r.2 + 1) else ([], 1)

private lemma takeWhileEqAbaTimed_spec {α : Type*} [DecidableEq α] (x : α) (l : List α) :
    (takeWhileEqAbaTimed x l).1 = l.takeWhile (· == x) ∧
      (takeWhileEqAbaTimed x l).2 ≤ l.length + 1 := by
  induction l with
  | nil => simp [takeWhileEqAbaTimed]
  | cons y ys ih =>
    simp only [takeWhileEqAbaTimed, List.takeWhile_cons, List.length_cons]; split_ifs with hy
    · exact ⟨congrArg (y :: ·) ih.1, Nat.succ_le_succ ih.2⟩
    · exact ⟨rfl, by omega⟩

private def dropWhileEqAbaTimed {α : Type*} [DecidableEq α] (x : α) : List α → List α × ℕ
  | [] => ([], 1)
  | y :: ys =>
    if y == x then let r := dropWhileEqAbaTimed x ys; (r.1, r.2 + 1) else (y :: ys, 1)

private lemma dropWhileEqAbaTimed_spec {α : Type*} [DecidableEq α] (x : α) (l : List α) :
    (dropWhileEqAbaTimed x l).1 = l.dropWhile (· == x) ∧
      (dropWhileEqAbaTimed x l).2 ≤ l.length + 1 := by
  induction l with
  | nil => simp [dropWhileEqAbaTimed]
  | cons y ys ih =>
    simp only [dropWhileEqAbaTimed, List.dropWhile_cons, List.length_cons]; split_ifs with hy
    · exact ⟨ih.1, Nat.succ_le_succ ih.2⟩
    · exact ⟨rfl, by omega⟩

private def containsAbaTimed {α : Type*} [DecidableEq α] (x : α) : List α → Bool × ℕ
  | [] => (false, 1)
  | y :: ys => if x == y then (true, 1) else let r := containsAbaTimed x ys; (r.1, r.2 + 1)

private lemma containsAbaTimed_spec {α : Type*} [DecidableEq α] (x : α) (l : List α) :
    (containsAbaTimed x l).1 = l.contains x ∧ (containsAbaTimed x l).2 ≤ l.length + 1 := by
  induction l with
  | nil => simp [containsAbaTimed]
  | cons y ys ih =>
    simp only [containsAbaTimed, List.length_cons]; by_cases hxy : x = y
    · subst hxy; simp
    · simp only [beq_false_of_ne hxy]
      exact ⟨Bool.eq_iff_iff.2 (by simp [ih.1, hxy]), Nat.succ_le_succ ih.2⟩

private def toArrayAuxAbaTimed {α : Type*} : List α → Array α → Array α × ℕ
  | [], arr => (arr, 1)
  | x :: xs, arr => let r := toArrayAuxAbaTimed xs (arr.push x); (r.1, r.2 + 1)

private lemma toArrayAuxAbaTimed_spec {α : Type*} (l : List α) (arr : Array α) :
    (toArrayAuxAbaTimed l arr).1.toList = arr.toList ++ l ∧
      (toArrayAuxAbaTimed l arr).2 = l.length + 1 := by
  induction l generalizing arr with
  | nil => simp [toArrayAuxAbaTimed]
  | cons x xs ih => obtain ⟨h1, h2⟩ := ih (arr.push x); simp [toArrayAuxAbaTimed, h1, h2]

private def toArrayAbaTimed {α : Type*} (l : List α) : Array α × ℕ := toArrayAuxAbaTimed l #[]

private lemma toArrayAbaTimed_spec {α : Type*} (l : List α) :
    toArrayAbaTimed l = (l.toArray, l.length + 1) := by
  dsimp only [toArrayAbaTimed]; obtain ⟨h1, h2⟩ := toArrayAuxAbaTimed_spec l #[]
  exact Prod.ext (Array.toList_inj.1 (by simpa using h1)) h2

private def replicateZeroAuxAbaTimed : ℕ → Array ℕ → Array ℕ × ℕ
  | 0, arr => (arr, 1)
  | k + 1, arr => let r := replicateZeroAuxAbaTimed k (arr.push 0); (r.1, r.2 + 1)

private lemma replicateZeroAuxAbaTimed_spec (k : ℕ) (arr : Array ℕ) :
    (replicateZeroAuxAbaTimed k arr).1.toList = arr.toList ++ List.replicate k 0 ∧
      (replicateZeroAuxAbaTimed k arr).2 = k + 1 := by
  induction k generalizing arr with
  | zero => simp [replicateZeroAuxAbaTimed]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (arr.push 0); simp [replicateZeroAuxAbaTimed, h1, h2, List.replicate_succ]

private def replicateZeroArrayTimed (k : ℕ) : Array ℕ × ℕ := replicateZeroAuxAbaTimed k #[]

private lemma replicateZeroArrayTimed_spec (k : ℕ) :
    replicateZeroArrayTimed k = (Array.replicate k 0, k + 1) := by
  dsimp only [replicateZeroArrayTimed]; obtain ⟨h1, h2⟩ := replicateZeroAuxAbaTimed_spec k #[]
  exact Prod.ext (Array.toList_inj.1 (by simpa using h1)) h2

private def lookupTableAbaTimed (table : Array (Array ℕ)) (r c fallback : ℕ) : ℕ × ℕ :=
  (lookupTable table r c fallback, 1)

/-- Operational step-counted runner for `trailingRunSplit?`, returning both the canonical
trailing-run split and the exact count of elementary list operations executed. -/
def trailingRunSplitTimed {α : Type*} [DecidableEq α] (s : List α) :
    Option (List α × α × ℕ) × ℕ :=
  let rRev := reverseAbaTimed s
  match rRev.1 with
  | [] => (none, rRev.2 + 1)
  | x :: rest =>
    let rDrop := dropWhileEqAbaTimed x rest
    let rU := reverseAbaTimed rDrop.1
    let rTake := takeWhileEqAbaTimed x rest
    let rLen := lengthAbaTimed rTake.1
    (some (rU.1, x, rLen.1 + 1), rRev.2 + rDrop.2 + rU.2 + rTake.2 + rLen.2 + 1)

/-- The output of `trailingRunSplitTimed` equals `trailingRunSplit?`. -/
theorem trailingRunSplitTimed_fst {α : Type*} [DecidableEq α] (s : List α) :
    (trailingRunSplitTimed s).1 = trailingRunSplit? s := by
  dsimp only [trailingRunSplitTimed, trailingRunSplit?]; rw [reverseAbaTimed_spec]
  cases s.reverse with
  | nil => rfl
  | cons x rest =>
    simp [(dropWhileEqAbaTimed_spec x rest).1, (takeWhileEqAbaTimed_spec x rest).1,
      reverseAbaTimed_spec, lengthAbaTimed_spec]

private lemma trailingRunSplitTimed_snd_le {α : Type*} [DecidableEq α] (s : List α) :
    (trailingRunSplitTimed s).2 ≤ 4 * s.length + 3 := by
  dsimp only [trailingRunSplitTimed]; rw [reverseAbaTimed_spec]
  cases hrev : s.reverse with
  | nil => simp; omega
  | cons x rest =>
    have hrest_len : rest.length + 1 = s.length := by simpa using (congrArg List.length hrev).symm
    obtain ⟨hd1, hd2⟩ := dropWhileEqAbaTimed_spec x rest
    obtain ⟨ht1, ht2⟩ := takeWhileEqAbaTimed_spec x rest
    have htd : (rest.takeWhile (· == x)).length + (rest.dropWhile (· == x)).length =
        rest.length := by rw [← List.length_append, List.takeWhile_append_dropWhile]
    simp only [hd1, ht1, reverseAbaTimed_spec, lengthAbaTimed_spec]; omega

private def abaMinSplitLoopTimed (table : Array (Array ℕ)) (len i k : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, acc => (acc, 1)
  | rem + 1, acc =>
    let r1 := lookupTableAbaTimed table (k + 1) i len
    let r2 := lookupTableAbaTimed table (len - 1 - k) (i + k + 1) len
    let rRest := abaMinSplitLoopTimed table len i (k + 1) rem (min acc (r1.1 + r2.1))
    (rRest.1, r1.2 + r2.2 + rRest.2 + 1)

private lemma abaMinSplitLoopTimed_range' (table : Array (Array ℕ)) (len i k rem acc : ℕ) :
    (abaMinSplitLoopTimed table len i k rem acc).1 =
      (List.range' k rem).foldl (fun acc x ↦ min acc
        (lookupTable table (x + 1) i len + lookupTable table (len - 1 - x) (i + x + 1) len)) acc ∧
      (abaMinSplitLoopTimed table len i k rem acc).2 = 3 * rem + 1 := by
  induction rem generalizing k acc with
  | zero => simp [abaMinSplitLoopTimed]
  | succ rem ih =>
    obtain ⟨h1, h2⟩ := ih (k + 1) (min acc (lookupTable table (k + 1) i len +
      lookupTable table (len - 1 - k) (i + k + 1) len))
    simp only [abaMinSplitLoopTimed, lookupTableAbaTimed, List.range'_succ, List.foldl_cons]
    exact ⟨h1, by omega⟩

/-- Operational step-counted runner for `abaFactorCell`, returning both the minimum factor count
for `sub` and the count of elementary list/array operations executed. -/
def abaFactorCellTimed {α : Type*} [DecidableEq α]
    (table : Array (Array ℕ)) (len i : ℕ) (sub : List α) : ℕ × ℕ :=
  let rSplit := trailingRunSplitTimed sub
  match rSplit.1 with
  | none => (0, rSplit.2 + 1)
  | some (u, x, L) =>
    let rULen := lengthAbaTimed u
    let rUMin := lookupTableAbaTimed table rULen.1 i len
    let rCont := containsAbaTimed x u
    if !rCont.1 && decide (rUMin.1 ≤ L) then
      (1, rSplit.2 + rULen.2 + rUMin.2 + rCont.2 + 1)
    else
      let rLoop := abaMinSplitLoopTimed table len i 0 (len - 1) len
      (rLoop.1, rSplit.2 + rULen.2 + rUMin.2 + rCont.2 + rLoop.2 + 1)

/-- The output of `abaFactorCellTimed` equals `abaFactorCell`. -/
theorem abaFactorCellTimed_fst {α : Type*} [DecidableEq α]
    (table : Array (Array ℕ)) (len i : ℕ) (sub : List α) :
    (abaFactorCellTimed table len i sub).1 = abaFactorCell table len i sub := by
  dsimp only [abaFactorCellTimed, abaFactorCell]; rw [trailingRunSplitTimed_fst]
  cases trailingRunSplit? sub with
  | none => rfl
  | some val =>
    rcases val with ⟨u, x, L⟩
    obtain ⟨hl1, _⟩ := abaMinSplitLoopTimed_range' table len i 0 (len - 1) len
    rw [← List.range_eq_range'] at hl1
    simp only [lengthAbaTimed_spec, lookupTableAbaTimed, (containsAbaTimed_spec x u).1]
    split_ifs <;> simp [hl1]

private lemma abaFactorCellTimed_snd_le {α : Type*} [DecidableEq α]
    (table : Array (Array ℕ)) (len i : ℕ) (sub : List α) :
    (abaFactorCellTimed table len i sub).2 ≤ 6 * sub.length + 3 * len + 6 := by
  dsimp only [abaFactorCellTimed]
  have hsp_le := trailingRunSplitTimed_snd_le sub
  cases hsp : (trailingRunSplitTimed sub).1 with
  | none => simp; omega
  | some val =>
    rcases val with ⟨u, x, L⟩
    obtain ⟨hL_pos, _, hsub_eq⟩ :=
      trailingRunSplit?_eq_some_iff.1 ((trailingRunSplitTimed_fst sub).symm.trans hsp)
    have hu_len : u.length + 1 ≤ sub.length := by
      have := congrArg List.length hsub_eq; simp at this; omega
    have hc2 := (containsAbaTimed_spec x u).2
    have hl2 := (abaMinSplitLoopTimed_range' table len i 0 (len - 1) len).2
    simp only [lengthAbaTimed_spec, lookupTableAbaTimed]; split_ifs <;> simp <;> omega

/-- Operational step-counted runner for `abaFactorRowList`, computing `rem` consecutive entries of
DP row `len` starting at index `i` together with the elementary operation count. -/
def abaFactorRowListTimed {α : Type*} [DecidableEq α]
    (table : Array (Array ℕ)) (len i : ℕ) : ℕ → List α → List ℕ × ℕ
  | 0, _ => ([], 1)
  | rem + 1, sfx =>
    let rSub := takeAbaTimed len sfx
    let rCell := abaFactorCellTimed table len i rSub.1
    let rRest := abaFactorRowListTimed table len (i + 1) rem sfx.tail
    (rCell.1 :: rRest.1, rSub.2 + rCell.2 + rRest.2 + 1)

/-- The output of `abaFactorRowListTimed` equals `abaFactorRowList`. -/
theorem abaFactorRowListTimed_fst {α : Type*} [DecidableEq α]
    (table : Array (Array ℕ)) (len i rem : ℕ) (sfx : List α) :
    (abaFactorRowListTimed table len i rem sfx).1 = abaFactorRowList table len i rem sfx := by
  induction rem generalizing i sfx with
  | zero => rfl
  | succ rem ih =>
    simp [abaFactorRowListTimed, abaFactorRowList, (takeAbaTimed_spec len sfx).1,
      abaFactorCellTimed_fst, ih]

private lemma abaFactorRowListTimed_snd_le {α : Type*} [DecidableEq α]
    (table : Array (Array ℕ)) (len i rem : ℕ) (sfx : List α) :
    (abaFactorRowListTimed table len i rem sfx).2 ≤ rem * (10 * len + 8) + 1 := by
  induction rem generalizing i sfx with
  | zero => simp [abaFactorRowListTimed]
  | succ rem ih =>
    obtain ⟨ht1, ht2, _⟩ := takeAbaTimed_spec len sfx
    have hsub_len : (takeAbaTimed len sfx).1.length ≤ len := ht1 ▸ List.length_take_le len sfx
    have hcell := abaFactorCellTimed_snd_le table len i (takeAbaTimed len sfx).1
    have hrest := ih (i + 1) sfx.tail
    simp only [abaFactorRowListTimed]; nlinarith

/-- Operational step-counted helper for `abaFactorTableAux`, appending `rem` DP rows starting at
length `len` for a sequence `q` of precomputed length `n`. -/
def abaFactorTableAuxTimed {α : Type*} [DecidableEq α]
    (q : List α) (n len rem : ℕ) (table : Array (Array ℕ)) : Array (Array ℕ) × ℕ :=
  match rem with
  | 0 => (table, 1)
  | rem' + 1 =>
    let rRowList := abaFactorRowListTimed table len 0 (n + 1 - len) q
    let rRowArr := toArrayAbaTimed rRowList.1
    let rRest := abaFactorTableAuxTimed q n (len + 1) rem' (table.push rRowArr.1)
    (rRest.1, rRowList.2 + rRowArr.2 + rRest.2 + 1)

private lemma abaFactorTableAuxTimed_fst {α : Type*} [DecidableEq α]
    (q : List α) (len rem : ℕ) (table : Array (Array ℕ)) :
    (abaFactorTableAuxTimed q q.length len rem table).1 = abaFactorTableAux q len rem table := by
  induction rem generalizing len table with
  | zero => rfl
  | succ rem' ih =>
    simp [abaFactorTableAuxTimed, abaFactorTableAux, abaFactorRowListTimed_fst,
      toArrayAbaTimed_spec, ih]

private lemma abaFactorTableAuxTimed_snd_le {α : Type*} [DecidableEq α]
    (q : List α) (n len rem : ℕ) (table : Array (Array ℕ))
    (hlen_pos : 1 ≤ len) (hsum : len + rem ≤ n + 1) :
    (abaFactorTableAuxTimed q n len rem table).2 ≤ rem * (3 * n ^ 2 + 15 * n + 6) + 1 := by
  induction rem generalizing len table with
  | zero => simp [abaFactorTableAuxTimed]
  | succ rem' ih =>
    have hrow := abaFactorRowListTimed_snd_le table len 0 (n + 1 - len) q
    have hrow_len : (abaFactorRowListTimed table len 0 (n + 1 - len) q).1.length = n + 1 - len := by
      rw [abaFactorRowListTimed_fst, length_abaFactorRowList]
    have hamgm : 4 * ((n + 1 - len) * len) ≤ (n + 1) ^ 2 := by
      clear hrow hrow_len ih; have hadd : (n + 1 - len) + len = n + 1 := by omega
      rcases le_total (n + 1 - len) len with h | h <;>
        · obtain ⟨d, hd⟩ := le_iff_exists_add.1 h; nlinarith
    have hstep : (n + 1 - len) * (10 * len + 9) + 3 ≤ 3 * n ^ 2 + 15 * n + 6 := by
      have : (n + 1 - len) * (10 * len + 9) =
          10 * ((n + 1 - len) * len) + 9 * (n + 1 - len) := by ring
      have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      omega
    have hrest := ih (len + 1)
      (table.push (abaFactorRowListTimed table len 0 (n + 1 - len) q).1.toArray)
      (by omega) (by omega)
    simp only [abaFactorTableAuxTimed, toArrayAbaTimed_spec, hrow_len]
    have : (n + 1 - len) * (10 * len + 8) + (n + 1 - len) = (n + 1 - len) * (10 * len + 9) := by
      ring
    have : (rem' + 1) * (3 * n ^ 2 + 15 * n + 6) =
        (3 * n ^ 2 + 15 * n + 6) + rem' * (3 * n ^ 2 + 15 * n + 6) := by ring
    omega

/-- Operational step-counted runner for `abaFactorTable`, returning both the full bottom-up DP
factor table and the count of elementary list/array operations executed. -/
def abaFactorTableTimed {α : Type*} [DecidableEq α] (q : List α) : Array (Array ℕ) × ℕ :=
  let rLen := lengthAbaTimed q
  let rRow0 := replicateZeroArrayTimed (rLen.1 + 1)
  let rTbl := abaFactorTableAuxTimed q rLen.1 1 rLen.1 (#[].push rRow0.1)
  (rTbl.1, rLen.2 + rRow0.2 + rTbl.2 + 1)

/-- The output of `abaFactorTableTimed` equals `abaFactorTable`. -/
theorem abaFactorTableTimed_fst {α : Type*} [DecidableEq α] (q : List α) :
    (abaFactorTableTimed q).1 = abaFactorTable q := by
  simp [abaFactorTableTimed, abaFactorTable, lengthAbaTimed_spec, replicateZeroArrayTimed_spec,
    abaFactorTableAuxTimed_fst]

private lemma abaFactorTableTimed_snd_le {α : Type*} [DecidableEq α] (q : List α) :
    (abaFactorTableTimed q).2 ≤ 3 * q.length ^ 3 + 15 * q.length ^ 2 + 8 * q.length + 5 := by
  have haux := abaFactorTableAuxTimed_snd_le q q.length 1 q.length
    (#[].push (Array.replicate (q.length + 1) 0)) (le_refl 1) (by omega)
  simp only [abaFactorTableTimed, lengthAbaTimed_spec, replicateZeroArrayTimed_spec]
  have : q.length * (3 * q.length ^ 2 + 15 * q.length + 6) =
      3 * q.length ^ 3 + 15 * q.length ^ 2 + 6 * q.length := by ring
  omega

/-- Operational step-counted runner for `isInImageAba`, returning both the membership decision in
$\mathrm{img}(\phi_{aba})$ and the exact count of elementary list/array operations executed. -/
def isInImageAbaTimed {α : Type*} [DecidableEq α] (q : List α) : Bool × ℕ :=
  match q with
  | [] => (true, 1)
  | _ :: _ =>
    let rLen := lengthAbaTimed q
    let rTbl := abaFactorTableTimed q
    let rLook := lookupTableAbaTimed rTbl.1 rLen.1 0 0
    (rLook.1 == 1, rLen.2 + rTbl.2 + rLook.2 + 1)

/-- The boolean decision returned by `isInImageAbaTimed` equals `isInImageAba`. -/
theorem isInImageAbaTimed_fst {α : Type*} [DecidableEq α] (q : List α) :
    (isInImageAbaTimed q).1 = isInImageAba q := by
  cases q with
  | nil => rfl
  | cons x xs =>
    simp [isInImageAbaTimed, isInImageAba, lengthAbaTimed_spec, abaFactorTableTimed_fst,
      lookupTableAbaTimed]

/-- Operational elementary step count for `isInImageAba q`, defined as the second projection of
the coupled runner `isInImageAbaTimed q`. -/
def isInImageAbaSteps {α : Type*} [DecidableEq α] (q : List α) : ℕ := (isInImageAbaTimed q).2

/-- Unfolding lemma for `isInImageAbaSteps`. -/
theorem isInImageAbaSteps_def {α : Type*} [DecidableEq α] (q : List α) :
    isInImageAbaSteps q = (isInImageAbaTimed q).2 := by rfl

/-- Explicit cubic time complexity bound for `isInImageAba`: the coupled runner
`isInImageAbaTimed q` executes at most
`3 * q.length ^ 3 + 15 * q.length ^ 2 + 9 * q.length + 8` elementary list/array operations. -/
theorem isInImageAbaSteps_le {α : Type*} [DecidableEq α] (q : List α) :
    isInImageAbaSteps q ≤ 3 * q.length ^ 3 + 15 * q.length ^ 2 + 9 * q.length + 8 := by
  rw [isInImageAbaSteps_def]
  cases q with
  | nil => simp [isInImageAbaTimed]
  | cons x xs =>
    have htbl := abaFactorTableTimed_snd_le (x :: xs)
    simp only [isInImageAbaTimed, lengthAbaTimed_spec, lookupTableAbaTimed]; omega

private lemma getElem_abaFactorRowList {α : Type*} [DecidableEq α]
    (table : Array (Array ℕ)) (len i k : ℕ) (sfx : List α) {d : ℕ} (hd : d < k) :
    (abaFactorRowList table len i k sfx)[d]'(by simpa [length_abaFactorRowList] using hd) =
      abaFactorCell table len (i + d) ((sfx.drop d).take len) := by
  induction k generalizing i sfx d with
  | zero => omega
  | succ k ih =>
    cases d with
    | zero => simp [abaFactorRowList]
    | succ d' =>
      simp only [abaFactorRowList, List.getElem_cons_succ]
      rw [ih (i + 1) sfx.tail (Nat.lt_of_succ_lt_succ hd)]
      have hidx : i + 1 + d' = i + (d' + 1) := by omega
      have hdrop : sfx.tail.drop d' = sfx.drop (d' + 1) := by
        rw [← List.drop_one, List.drop_drop, Nat.add_comm]
      rw [hidx, hdrop]

private lemma foldl_min_prop (P : ℕ → Prop) (f : ℕ → ℕ) (l : List ℕ) (init : ℕ)
    (hinit : P init) (hl : ∀ k ∈ l, P (f k)) :
    P (l.foldl (fun acc k ↦ min acc (f k)) init) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons k ks ih =>
    simp only [List.foldl_cons]
    refine ih (min init (f k)) ?_ (fun k' hk' ↦ hl k' (List.mem_cons_of_mem _ hk'))
    by_cases hle : init ≤ f k
    · rw [Nat.min_eq_left hle]; exact hinit
    · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]; exact hl k List.mem_cons_self

private lemma foldl_min_le_init (f : ℕ → ℕ) (l : List ℕ) (init : ℕ) :
    l.foldl (fun acc k ↦ min acc (f k)) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons k ks ih =>
    simp only [List.foldl_cons]
    exact (ih (min init (f k))).trans (Nat.min_le_left _ _)

private lemma foldl_min_le_of_mem (f : ℕ → ℕ) (l : List ℕ) (init : ℕ)
    {k : ℕ} (hk : k ∈ l) :
    l.foldl (fun acc x ↦ min acc (f x)) init ≤ f k := by
  induction l generalizing init with
  | nil => cases hk
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hk with rfl | hxs
    · exact (foldl_min_le_init f xs (min init (f k))).trans (Nat.min_le_right _ _)
    · exact ih (min init (f x)) hxs

private lemma abaFactorCell_spec {α : Type*} [DecidableEq α]
    (q : List α) (table : Array (Array ℕ)) (len i : ℕ)
    (hlen_pos : 1 ≤ len) (hi_len : i + len ≤ q.length)
    (ht_size : table.size = len)
    (ht_row_size : ∀ r (hr : r < table.size), (table[r]'hr).size = q.length + 1 - r)
    (ht_spec : ∀ r (hr : r < table.size) j (hj : j + r ≤ q.length),
      let v := (table[r]'hr)[j]'(by rw [ht_row_size r hr]; omega)
      MinImgFactors ((q.drop j).take r) v ∧
        ∀ m, MinImgFactors ((q.drop j).take r) m → v ≤ m) :
    let sub := (q.drop i).take len
    let v := abaFactorCell table len i sub
    MinImgFactors sub v ∧ ∀ m, MinImgFactors sub m → v ≤ m := by
  intro sub v
  have hsub_len : sub.length = len := by
    simp only [sub, List.length_take, List.length_drop]
    omega
  have hsub_ne : sub ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨u, x, L, hsplit⟩ := exists_trailingRunSplit?_of_ne_nil hsub_ne
  obtain ⟨hL_pos, hu_end, hsub_eq⟩ := trailingRunSplit?_eq_some_iff.1 hsplit
  have hu_len_add : u.length + L = len := by
    have := congrArg List.length hsub_eq
    simp only [List.length_append, List.length_replicate, hsub_len] at this
    omega
  have hu_lt : u.length < table.size := by omega
  have hu_i_lt : i < (table[u.length]'hu_lt).size := by
    rw [ht_row_size u.length hu_lt]; omega
  have hu_sub_eq : u = (q.drop i).take u.length :=
    calc
      u = sub.take u.length := by rw [hsub_eq, List.take_left]
      _ = ((q.drop i).take len).take u.length := rfl
      _ = (q.drop i).take u.length := by rw [List.take_take, Nat.min_eq_left (by omega)]
  have hu_spec := ht_spec u.length hu_lt i (by omega)
  rw [← hu_sub_eq] at hu_spec
  let uMin := (table[u.length]'hu_lt)[i]'hu_i_lt
  have hlookup_u : lookupTable table u.length i len = uMin :=
    lookupTable_eq hu_lt hu_i_lt
  dsimp only [v, abaFactorCell]
  rw [hsplit]
  dsimp only
  rw [hlookup_u]
  have hcontains_iff : (!u.contains x) = true ↔ x ∉ u := by
    simp
  split_ifs with hcond
  · simp only [Bool.and_eq_true, hcontains_iff, decide_eq_true_eq] at hcond
    obtain ⟨hxu, huMin_le⟩ := hcond
    obtain ⟨fs_u, hfs_len, hfs_u, hflat_u⟩ := hu_spec.1
    have himg : ∃ p : List α, phiAba p = sub :=
      (mem_image_phiAba_of_trailingRun_iff hsub_eq hL_pos hu_end).2
        ⟨hxu, fs_u, by omega, hfs_u, hflat_u⟩
    refine ⟨(minImgFactors_one_iff hsub_ne).2 himg, fun m hm ↦ ?_⟩
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hsub_ne (minImgFactors_zero_iff.1 hm)
    omega
  · have hnot_img : ¬ ∃ p : List α, phiAba p = sub := by
      intro himg
      obtain ⟨hxu, fs_u, hfs_le, hfs_u, hflat_u⟩ :=
        (mem_image_phiAba_of_trailingRun_iff hsub_eq hL_pos hu_end).1 himg
      have huMin_le : uMin ≤ fs_u.length :=
        hu_spec.2 fs_u.length ⟨fs_u, rfl, hfs_u, hflat_u⟩
      refine hcond ?_
      simp only [Bool.and_eq_true, hcontains_iff, decide_eq_true_eq]
      exact ⟨hxu, le_trans huMin_le hfs_le⟩
    let f : ℕ → ℕ := fun k ↦
      lookupTable table (k + 1) i len +
        lookupTable table (len - 1 - k) (i + k + 1) len
    change MinImgFactors sub ((List.range (len - 1)).foldl (fun acc k ↦ min acc (f k)) len) ∧
      ∀ m, MinImgFactors sub m →
        (List.range (len - 1)).foldl (fun acc k ↦ min acc (f k)) len ≤ m
    have hk_sub : ∀ k, k < len - 1 →
        sub.take (k + 1) = (q.drop i).take (k + 1) ∧
        sub.drop (k + 1) = (q.drop (i + k + 1)).take (len - 1 - k) := by
      intro k hk
      refine ⟨?_, ?_⟩
      · dsimp only [sub]
        rw [List.take_take, Nat.min_eq_left (by omega)]
      · simp only [sub, List.drop_take, List.drop_drop]
        have hidx : i + (k + 1) = i + k + 1 := by omega
        have hrem : len - (k + 1) = len - 1 - k := by omega
        rw [hidx, hrem]
    refine ⟨?_, ?_⟩
    · refine foldl_min_prop (MinImgFactors sub) f (List.range (len - 1)) len
        (hsub_len ▸ minImgFactors_length sub) fun k hk_mem ↦ ?_
      have hk : k < len - 1 := List.mem_range.1 hk_mem
      have h1_lt : k + 1 < table.size := by omega
      have h1_i : i < (table[k + 1]'h1_lt).size := by
        rw [ht_row_size (k + 1) h1_lt]; omega
      have h2_lt : len - 1 - k < table.size := by omega
      have h2_i : i + k + 1 < (table[len - 1 - k]'h2_lt).size := by
        rw [ht_row_size (len - 1 - k) h2_lt]; omega
      have hf_eq : f k = (table[k + 1]'h1_lt)[i]'h1_i +
          (table[len - 1 - k]'h2_lt)[i + k + 1]'h2_i := by
        simp only [f, lookupTable_eq h1_lt h1_i, lookupTable_eq h2_lt h2_i]
      rw [hf_eq]
      obtain ⟨htake_eq, hdrop_eq⟩ := hk_sub k hk
      have hs1 := (ht_spec (k + 1) h1_lt i (by omega)).1
      have hs2 := (ht_spec (len - 1 - k) h2_lt (i + k + 1) (by omega)).1
      rw [← htake_eq] at hs1
      rw [← hdrop_eq] at hs2
      simpa [List.take_append_drop] using hs1.append hs2
    · intro m hm
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact hsub_ne (minImgFactors_zero_iff.1 hm)
      have hm1 : m ≠ 1 := by
        rintro rfl
        exact hnot_img ((minImgFactors_one_iff hsub_ne).1 hm)
      obtain ⟨k, hk_lt, hm_left, hm_right⟩ := minImgFactors_split_of_ge_two hm (by omega)
      have hk : k < len - 1 := by omega
      have h1_lt : k + 1 < table.size := by omega
      have h1_i : i < (table[k + 1]'h1_lt).size := by
        rw [ht_row_size (k + 1) h1_lt]; omega
      have h2_lt : len - 1 - k < table.size := by omega
      have h2_i : i + k + 1 < (table[len - 1 - k]'h2_lt).size := by
        rw [ht_row_size (len - 1 - k) h2_lt]; omega
      obtain ⟨htake_eq, hdrop_eq⟩ := hk_sub k hk
      rw [htake_eq] at hm_left
      rw [hdrop_eq] at hm_right
      have hle1 : (table[k + 1]'h1_lt)[i]'h1_i ≤ 1 :=
        (ht_spec (k + 1) h1_lt i (by omega)).2 1 hm_left
      have hle2 : (table[len - 1 - k]'h2_lt)[i + k + 1]'h2_i ≤ m - 1 :=
        (ht_spec (len - 1 - k) h2_lt (i + k + 1) (by omega)).2 (m - 1) hm_right
      have hfk_le : f k ≤ m := by
        simp only [f, lookupTable_eq h1_lt h1_i, lookupTable_eq h2_lt h2_i]
        omega
      exact (foldl_min_le_of_mem f (List.range (len - 1)) len (List.mem_range.2 hk)).trans hfk_le

private lemma abaFactorTableAux_invariant {α : Type*} [DecidableEq α]
    (q : List α) (len rem : ℕ) (table : Array (Array ℕ))
    (hlen_pos : 1 ≤ len) (hsum : len + rem = q.length + 1)
    (ht_size : table.size = len)
    (ht_row_size : ∀ r (hr : r < table.size), (table[r]'hr).size = q.length + 1 - r)
    (ht_spec : ∀ r (hr : r < table.size) j (hj : j + r ≤ q.length),
      let v := (table[r]'hr)[j]'(by rw [ht_row_size r hr]; omega)
      MinImgFactors ((q.drop j).take r) v ∧
        ∀ m, MinImgFactors ((q.drop j).take r) m → v ≤ m) :
    (abaFactorTableAux q len rem table).size = q.length + 1 ∧
      ∃ hrow_sz : ∀ r (hr : r < (abaFactorTableAux q len rem table).size),
          ((abaFactorTableAux q len rem table)[r]'hr).size = q.length + 1 - r,
        ∀ r (hr : r < (abaFactorTableAux q len rem table).size) j (hj : j + r ≤ q.length),
          let v := ((abaFactorTableAux q len rem table)[r]'hr)[j]'(by
            rw [hrow_sz r hr]; omega)
          MinImgFactors ((q.drop j).take r) v ∧
            ∀ m, MinImgFactors ((q.drop j).take r) m → v ≤ m := by
  induction rem generalizing len table with
  | zero =>
    dsimp only [abaFactorTableAux]
    exact ⟨by omega, ht_row_size, ht_spec⟩
  | succ rem' ih =>
    dsimp only [abaFactorTableAux]
    let row := (abaFactorRowList table len 0 (q.length + 1 - len) q).toArray
    have hrow_len : row.size = q.length + 1 - len := by
      simp [row, length_abaFactorRowList]
    have ht'_size : (table.push row).size = len + 1 := by simp [ht_size]
    have ht'_row_size : ∀ r (hr : r < (table.push row).size),
        ((table.push row)[r]'hr).size = q.length + 1 - r := by
      intro r hr
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (ht'_size ▸ hr)) with hlt | hr_eq
      · have hlt' : r < table.size := ht_size ▸ hlt
        rw [Array.getElem_push_lt hlt']
        exact ht_row_size r hlt'
      · subst r
        have hlen_eq : len = table.size := ht_size.symm
        have heq : (table.push row)[len]'hr = row := by simp [hlen_eq]
        rw [heq, hrow_len]
    refine ih (len + 1) (table.push row) (by omega) (by omega) ht'_size ht'_row_size ?_
    intro r hr j hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (ht'_size ▸ hr)) with hlt | hr_eq
    · have hlt' : r < table.size := ht_size ▸ hlt
      have helem : ((table.push row)[r]'hr)[j]'(by rw [ht'_row_size r hr]; omega) =
          (table[r]'hlt')[j]'(by rw [ht_row_size r hlt']; omega) := by
        simp [Array.getElem_push_lt hlt']
      rw [helem]
      exact ht_spec r hlt' j hj
    · subst r
      have hlen_eq : len = table.size := ht_size.symm
      have heq_row : (table.push row)[len]'hr = row := by simp [hlen_eq]
      have hj_lt : j < q.length + 1 - len := by omega
      have helem : ((table.push row)[len]'hr)[j]'(by rw [ht'_row_size len hr]; omega) =
          abaFactorCell table len j ((q.drop j).take len) := by
        simp only [heq_row, row]
        simpa using getElem_abaFactorRowList table len 0 (q.length + 1 - len) q hj_lt
      rw [helem]
      exact abaFactorCell_spec q table len j hlen_pos hj ht_size ht_row_size ht_spec

/-- Exact specification of `abaFactorTable`: it has `q.length + 1` rows, row `len` has size
`q.length + 1 - len`, and for every `len ≤ q.length` and `i + len ≤ q.length`, entry
`(abaFactorTable q)[len][i]` achieves the minimum number of nonempty $\mathrm{img}(\phi_{aba})$
factors of `(q.drop i).take len`. -/
theorem abaFactorTable_spec {α : Type*} [DecidableEq α] (q : List α) :
    (abaFactorTable q).size = q.length + 1 ∧
      ∃ hrow_sz : ∀ len (hlen : len < (abaFactorTable q).size),
          ((abaFactorTable q)[len]'hlen).size = q.length + 1 - len,
        ∀ len (hlen : len < (abaFactorTable q).size) i (hi : i + len ≤ q.length),
          let v := ((abaFactorTable q)[len]'hlen)[i]'(by rw [hrow_sz len hlen]; omega)
          MinImgFactors ((q.drop i).take len) v ∧
            ∀ m, MinImgFactors ((q.drop i).take len) m → v ≤ m := by
  dsimp only [abaFactorTable]
  refine abaFactorTableAux_invariant q 1 q.length #[Array.replicate (q.length + 1) 0]
    (le_refl 1) (by omega) (by simp) ?_ ?_
  · intro r hr
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    simp
  · intro r hr j hj
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    simp

/-- Soundness and completeness of the $O(n^3)$ $\phi_{aba}$ image decision algorithm:
`isInImageAba q = true` if and only if there exists a sock sequence `p` with `phiAba p = q`. -/
theorem isInImageAba_iff_exists_preimage {α : Type*} [DecidableEq α] (q : List α) :
    isInImageAba q = true ↔ ∃ p : List α, phiAba p = q := by
  cases q with
  | nil =>
    simp only [isInImageAba, true_iff]
    exact ⟨[], phiAba_nil⟩
  | cons x xs =>
    have hq_ne : x :: xs ≠ [] := List.cons_ne_nil x xs
    obtain ⟨ht_sz, hrow_sz, hspec⟩ := abaFactorTable_spec (x :: xs)
    have hlen_lt : (x :: xs).length < (abaFactorTable (x :: xs)).size := by omega
    have h0_lt : 0 < ((abaFactorTable (x :: xs))[(x :: xs).length]'hlen_lt).size := by
      rw [hrow_sz (x :: xs).length hlen_lt]; omega
    have hq_spec := hspec (x :: xs).length hlen_lt 0 (by omega)
    simp only [List.drop_zero, List.take_length] at hq_spec
    dsimp only [isInImageAba]
    rw [lookupTable_eq hlen_lt h0_lt, beq_iff_eq, ← minImgFactors_one_iff hq_ne]
    constructor
    · intro hv
      exact hv ▸ hq_spec.1
    · intro h1
      have hv_le := hq_spec.2 1 h1
      have hv_ne0 : ((abaFactorTable (x :: xs))[(x :: xs).length]'hlen_lt)[0]'h0_lt ≠ 0 := by
        intro hv0
        exact hq_ne (minImgFactors_zero_iff.1 (hv0 ▸ hq_spec.1))
      omega

/-- Deciding membership in the image of $\phi_{aba}$ on standardized set partitions: for any
standardized sequence `q` of length `n`, `isInImageAba q = true` if and only if `q` lies in
`imageFinset (stdMap phiAba) n`. -/
theorem isInImageAba_iff_mem_imageFinset {n : ℕ} {q : List ℕ}
    (hq : q ∈ standardizedSeqs n) :
    isInImageAba q = true ↔ q ∈ imageFinset (stdMap phiAba) n := by
  have hq_len : q.length = n := (mem_standardizedSeqs.1 hq).1
  have hq_std : IsStandardized q := (mem_standardizedSeqs.1 hq).2
  rw [isInImageAba_iff_exists_preimage, mem_imageFinset]
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨standardize p, ?_, ?_⟩
    · rw [mem_standardizedSeqs]
      exact ⟨by simpa [length_phiAba] using hq_len, isStandardized_standardize p⟩
    · rw [stdMap_def, standardize_phiAba_standardize, isStandardized_def.1 hq_std]
  · rintro ⟨p, _, hp_eq⟩
    set r := phiAba p
    have hstd_rq : standardize r = q := by
      simpa [stdMap_def, isStandardized_def.1 hq_std] using hp_eq
    have hiff := standardize_eq_iff.1 (hstd_rq.trans (isStandardized_def.1 hq_std).symm)
    obtain ⟨hlen_rq, heq_rq⟩ := hiff
    let f : ℕ → ℕ := fun x ↦ if h : r.idxOf x < r.length then q[r.idxOf x]'(hlen_rq ▸ h) else 0
    have hf_inj : Set.InjOn f {x | x ∈ r} := by
      intro x hx y hy hxy
      have hx_lt : r.idxOf x < r.length := List.idxOf_lt_length_of_mem hx
      have hy_lt : r.idxOf y < r.length := List.idxOf_lt_length_of_mem hy
      have hfx : f x = q[r.idxOf x]'(hlen_rq ▸ hx_lt) := dite_eq_left hx_lt
      have hfy : f y = q[r.idxOf y]'(hlen_rq ▸ hy_lt) := dite_eq_left hy_lt
      rw [hfx, hfy] at hxy
      have hr := (heq_rq (r.idxOf x) (r.idxOf y) hx_lt hy_lt _ _).2 hxy
      rwa [List.getElem_idxOf hx_lt, List.getElem_idxOf hy_lt] at hr
    have hinj_p : Set.InjOn f {x | x ∈ p} := fun x hx y hy hxy ↦
      hf_inj ((phiAba_perm p).mem_iff.2 hx) ((phiAba_perm p).mem_iff.2 hy) hxy
    have hmap_r : r.map f = q := by
      refine List.ext_getElem (by simp [hlen_rq]) fun i hi₁ hi₂ ↦ ?_
      have hi_r : i < r.length := by simpa using hi₁
      have hx_mem : r[i]'hi_r ∈ r := List.getElem_mem hi_r
      have hx_lt : r.idxOf (r[i]'hi_r) < r.length := List.idxOf_lt_length_of_mem hx_mem
      have hfx : f (r[i]'hi_r) = q[r.idxOf (r[i]'hi_r)]'(hlen_rq ▸ hx_lt) :=
        dite_eq_left hx_lt
      have hreq : r[r.idxOf (r[i]'hi_r)]'hx_lt = r[i]'hi_r := List.getElem_idxOf hx_lt
      have hqeq : q[r.idxOf (r[i]'hi_r)]'(hlen_rq ▸ hx_lt) = q[i]'hi₂ :=
        (heq_rq _ _ hx_lt hi_r _ hi₂).1 hreq
      simpa [hfx] using hqeq
    refine ⟨p.map f, ?_⟩
    rw [phiAba_map_of_injOn hinj_p]
    exact hmap_r

/-! ### 4. Executable Formalizations and Counterexamples to Literal Proof Heuristics -/

/-- Auxiliary left-to-right scan placing initial dividers before the second `a` of each earliest
`aba` pattern following the most recently placed divider. -/
def initialAbaDividersAux : ℕ → List ℕ → List ℕ → List ℕ → List ℕ
  | _, _, divs, [] => divs
  | idx, curBlock, divs, x :: xs =>
    if curBlock.contains x && curBlock.getLast? != some x then
      initialAbaDividersAux (idx + 1) [x] (divs ++ [idx]) xs
    else
      initialAbaDividersAux (idx + 1) (curBlock ++ [x]) divs xs

/-- Initial divider positions for `literalAbaDividerGamma`. -/
def initialAbaDividers (q : List ℕ) : List ℕ :=
  initialAbaDividersAux 0 [] [] q

/-- Structural accumulator extracting maximal contiguous runs `(startIdx, sock, runLen)`. -/
def sockRunsRevAux : ℕ → List ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | _, [], acc => acc
  | idx, x :: xs, [] => sockRunsRevAux (idx + 1) xs [(idx, x, 1)]
  | idx, x :: xs, (startIdx, a, l) :: rest =>
    if x == a then
      sockRunsRevAux (idx + 1) xs ((startIdx, a, l + 1) :: rest)
    else
      sockRunsRevAux (idx + 1) xs ((idx, x, 1) :: (startIdx, a, l) :: rest)

/-- Maximal contiguous runs `(startIdx, sock, runLen)` of `q` from left to right. -/
def sockRuns (q : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (sockRunsRevAux 0 q []).reverse

/-- 1-indexed block number containing sock position `pos` under current divider list `divs`. -/
def blockOfPos (divs : List ℕ) (pos : ℕ) : ℕ :=
  (divs.filter (fun d ↦ Nat.ble d pos)).length + 1

/-- Find the rightmost index `< bound` in `q` equal to `a`, if any. -/
def lastOccBeforeAux (a bound : ℕ) : ℕ → List ℕ → Option ℕ → Option ℕ
  | _, [], best => best
  | idx, x :: xs, best =>
    if Nat.ble bound idx then
      best
    else
      lastOccBeforeAux a bound (idx + 1) xs (if x == a then some idx else best)

/-- Boolean comparison `x ≤ y` on `ℤ` directly by constructor matching. -/
def intLeBool : ℤ → ℤ → Bool
  | .ofNat a, .ofNat b => Nat.ble a b
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc a, .negSucc b => Nat.ble b a

/-- Single run-transition step of `literalAbaDividerGamma` updating `(γ, divs)`. -/
def abaDividerStep (q : List ℕ) : ℤ × List ℕ → ℕ × ℕ × ℕ → ℤ × List ℕ
  | (γ, divs), (startIdx, a, l) =>
    let γ₁ : ℤ := if divs.contains startIdx then γ - 1 else γ
    let j : ℕ := blockOfPos divs startIdx
    let m : ℕ :=
      match lastOccBeforeAux a startIdx 0 q none with
      | none => 0
      | some prevPos => blockOfPos divs prevPos
    let k₁ : ℤ := Int.ofNat l - 1
    let k₂ : ℤ := Int.ofNat j - Int.ofNat m - 1
    let k : ℤ := if intLeBool k₁ k₂ then k₁ else k₂
    match k with
    | .ofNat 0 => (γ₁, divs)
    | .ofNat (kPos + 1) =>
      let leftDivs := divs.filter (fun d ↦ Nat.ble d startIdx)
      let rightDivs := divs.filter (fun d ↦ Nat.blt startIdx d)
      (γ₁ + Int.ofNat (kPos + 1), leftDivs.take (leftDivs.length - (kPos + 1)) ++ rightDivs)
    | .negSucc kNeg =>
      (γ₁ + Int.negSucc kNeg,
        divs.filter (fun d ↦ Nat.blt d startIdx) ++ [startIdx] ++
          divs.filter (fun d ↦ Nat.blt startIdx d))

/-- Literal divider-merging $\gamma$-invariant procedure for $\phi_{aba}$: places initial dividers
left-to-right before the second `a` of each earliest `aba` pattern after the last divider, then
scans maximal contiguous sock runs left-to-right updating `(γ, divs)` via
`k = min(l - 1, j - m - 1)`. -/
def literalAbaDividerGamma (q : List ℕ) : ℤ :=
  ((sockRuns q).foldl (abaDividerStep q) (0, initialAbaDividers q)).1

/-- Agreement of `literalAbaDividerGamma` with the positive benchmark example `bcbabccdd`
(`[0, 1, 0, 2, 0, 1, 1, 3, 3]`), yielding `γ = 0`. -/
theorem literalAbaDividerGamma_example_pos :
    literalAbaDividerGamma [0, 1, 0, 2, 0, 1, 1, 3, 3] = 0 := by rfl

/-- Agreement of `literalAbaDividerGamma` with the negative benchmark example `bcbcbaabcccdd`
(`[0, 1, 0, 1, 0, 2, 2, 0, 1, 1, 1, 3, 3]`), yielding `γ = -1`. -/
theorem literalAbaDividerGamma_example_neg :
    literalAbaDividerGamma [0, 1, 0, 1, 0, 2, 2, 0, 1, 1, 1, 3, 3] = -1 := by rfl

/-- Standardized length-`9` false-negative counterexample to `literalAbaDividerGamma`:
`[0, 1, 0, 2, 2, 1, 0, 3, 3]` belongs to `standardizedSeqs 9` and lies in the image of `phiAba`
(with exact preimage `[3, 2, 0, 2, 0, 1, 3, 0, 1]` and standardized preimage
`[0, 1, 2, 1, 2, 3, 0, 2, 3]`), so `isInImageAba` returns `true`, whereas `literalAbaDividerGamma`
evaluates to `-1 < 0`. -/
theorem literalAbaDividerGamma_counterexample :
    [0, 1, 0, 2, 2, 1, 0, 3, 3] ∈ standardizedSeqs 9 ∧
      [0, 1, 2, 1, 2, 3, 0, 2, 3] ∈ standardizedSeqs 9 ∧
      phiAba [3, 2, 0, 2, 0, 1, 3, 0, 1] = [0, 1, 0, 2, 2, 1, 0, 3, 3] ∧
      stdMap phiAba [0, 1, 2, 1, 2, 3, 0, 2, 3] = [0, 1, 0, 2, 2, 1, 0, 3, 3] ∧
      isInImageAba [0, 1, 0, 2, 2, 1, 0, 3, 3] = true ∧
      literalAbaDividerGamma [0, 1, 0, 2, 2, 1, 0, 3, 3] = -1 := by
  have hphi0 : phiAba [0] = [0] := phiAba_replicate 1 0
  have hphi01 : phiAba [0, 1] = [1, 0] := phiAba_of_isSortedSockSeq (isSortedSockSeq_pair 0 1)
  have hphi5 : phiAba [2, 0, 2, 0, 1] = [0, 1, 0, 2, 2] := by
    have h := phiAba_block_split_tail 2 1 Nat.zero_lt_one [([0], 1)] [0, 1] (by decide) (by decide)
    simpa [hphi0, hphi01] using h
  have hphi9 : phiAba [3, 2, 0, 2, 0, 1, 3, 0, 1] = [0, 1, 0, 2, 2, 1, 0, 3, 3] := by
    have h := phiAba_block_split_tail 3 1 Nat.zero_lt_one [([2, 0, 2, 0, 1], 1)] [0, 1]
      (by decide) (by decide)
    simpa [hphi5, hphi01] using h
  have hstd_p : standardize [3, 2, 0, 2, 0, 1, 3, 0, 1] = [0, 1, 2, 1, 2, 3, 0, 2, 3] := by decide
  have hstd_phi : stdMap phiAba [0, 1, 2, 1, 2, 3, 0, 2, 3] = [0, 1, 0, 2, 2, 1, 0, 3, 3] := by
    rw [← hstd_p, stdMap_def, standardize_phiAba_standardize, hphi9]
    decide
  have himg : isInImageAba [0, 1, 0, 2, 2, 1, 0, 3, 3] = true :=
    (isInImageAba_iff_exists_preimage _).2 ⟨_, hphi9⟩
  refine ⟨?_, ?_, hphi9, hstd_phi, himg, by decide⟩
  · rw [mem_standardizedSeqs]; decide
  · rw [mem_standardizedSeqs]; decide

/-- Greedily find the first consecutive equal pair `≠ η` in `rem`, returning the suffix starting at
the second element of the matched pair. -/
def findGreedyPair {α : Type*} [DecidableEq α] (η : α) : List α → Option (List α)
  | x :: y :: rest =>
    if x == y && x != η then
      some (y :: rest)
    else
      findGreedyPair η (y :: rest)
  | _ => none

/-- Greedily match each sock in `left` against advancing consecutive equal pairs in `rem`. -/
def matchGreedyPairs {α : Type*} [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | η :: ηs, rem =>
    match findGreedyPair η rem with
    | none => false
    | some rem' => matchGreedyPairs ηs rem'

/-- Literal greedy split and consecutive-pair procedure for $\phi_{\overline{aba}}$: iterates over
splits `split ∈ {0, ..., q.length}` where `q.drop split` is sorted (`IsSortedSockSeq`) and
greedily matches each sock `η` of `q.take split` against consecutive equal pairs `≠ η` while
scanning `(q.drop split).reverse` from left to right. -/
def literalConsAbaHeuristic (q : List ℕ) : Bool :=
  (List.range (q.length + 1)).any fun split ↦
    decide (IsSortedSockSeq (q.drop split)) &&
      matchGreedyPairs (q.take split) (q.drop split).reverse

/-- Standardized length-`4` false-negative counterexample to `literalConsAbaHeuristic`:
`phiConsAba [0, 2, 1, 0] = [0, 1, 2, 0]` (`isInImageConsAba [0, 1, 2, 0] = true`), yet
`literalConsAbaHeuristic [0, 1, 2, 0] = false`. -/
theorem literalConsAbaHeuristic_false_negative :
    [0, 1, 2, 0] ∈ standardizedSeqs 4 ∧
      phiConsAba [0, 2, 1, 0] = [0, 1, 2, 0] ∧
      stdMap phiConsAba [0, 1, 2, 0] = [0, 1, 2, 0] ∧
      isInImageConsAba [0, 1, 2, 0] = true ∧
      literalConsAbaHeuristic [0, 1, 2, 0] = false := by
  have hphi : phiConsAba [0, 2, 1, 0] = [0, 1, 2, 0] := by
    have hnone : premierSandwichedIdx? [0, 2, 1, 0] = none := by decide
    rw [phiConsAba_eq_sandwich_append_reverse, sandwichRun_none hnone]
    rfl
  have hstd_p : standardize [0, 2, 1, 0] = [0, 1, 2, 0] := by decide
  have hstd_phi : stdMap phiConsAba [0, 1, 2, 0] = [0, 1, 2, 0] := by
    rw [← hstd_p, stdMap_def, standardize_phiConsAba_standardize, hphi]
    decide
  refine ⟨?_, hphi, hstd_phi, by decide, by decide⟩
  rw [mem_standardizedSeqs]
  decide

/-- Standardized length-`8` false-positive counterexample to `literalConsAbaHeuristic`:
`literalConsAbaHeuristic [0, 1, 2, 1, 3, 3, 3, 0] = true`, yet `[0, 1, 2, 1, 3, 3, 3, 0]` has no
preimage under `phiConsAba` (`isInImageConsAba [0, 1, 2, 1, 3, 3, 3, 0] = false`). -/
theorem literalConsAbaHeuristic_false_positive :
    [0, 1, 2, 1, 3, 3, 3, 0] ∈ standardizedSeqs 8 ∧
      literalConsAbaHeuristic [0, 1, 2, 1, 3, 3, 3, 0] = true ∧
      isInImageConsAba [0, 1, 2, 1, 3, 3, 3, 0] = false ∧
      ¬ ∃ p : List ℕ, phiConsAba p = [0, 1, 2, 1, 3, 3, 3, 0] := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · rw [mem_standardizedSeqs]
    decide
  · rw [← isInImageConsAba_iff_exists_preimage]
    decide

end Papers.arxiv_2408_05377
