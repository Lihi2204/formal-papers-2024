module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Dutta, Arnab Bhattacharya, "RSVP:
   Beyond Weisfeiler Lehman Graph Isomorphism Test", arXiv:2409.20157,
   https://arxiv.org/abs/2409.20157. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Papers.arxiv_2409_20157.TimedAggregate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_20157.DetourBound

/-!
# Runtime Complexity Analysis of RSVP (`arXiv:2409.20157`, Section 2.3, Theorem 2)

This module completes the executable timed implementation of all five algorithmic stages of RSVP
in `Cslib.Algorithms.Lean.TimeM ℕ` (`main.tex`, lines 164–272 and
365–400):

- **Step 4 (`avpdQM`, `pairSigQM`, `rsvpGraphCertM`)**: Evaluates exact rational `AvPD(pl)` by
  summing pairwise distances from the Step 1 distance matrix, evaluates prime powers `P(h)^c`,
  multiplies across all active hops, and sorts each vertex's `n`-element signature via
  `Cslib.Algorithms.Lean.TimeM.mergeSort` (`O(n log n)` comparisons). Using the unique-predecessor
  detour bound from `DetourBound.lean`, Step 4 runs in `O(m n^2 + n^3)` ticks across all vertices.
- **Step 5 (`rsvpCompareM`, `rsvpAlgoM`)**: Matches the two multisets of `n` sorted vertex
  signatures one-by-one (`main.tex:268-272`) in `O(n^3)` ticks.
- **End-to-end correctness (`rsvpAlgoM_ret_iff`)**: `(rsvpAlgoM A₁ A₂ P).ret = true` if and only
  if `rsvpEquivalent G₁ G₂ P` (`rsvpCertificate G₁ P = rsvpCertificate G₂ P`).
- **Theorem 2 (`\label{th:run}`, `theorem_2_rsvp_runtime_bound`)**: For all `n ≥ 1`, all simple
  graphs `G₁, G₂ : SimpleGraph (Fin n)` with `m` edges, all adjacency-list representations
  `A₁ : AdjListGraph G₁`, `A₂ : AdjListGraph G₂`, and any prime encoding `P : ℕ → ℕ`,
  `(rsvpAlgoM A₁ A₂ P).time ≤ 112 * (m ^ 2 + m * n ^ 2 + n ^ 3)` (with `≤ 112 * (m^2 + m*n^2 +
  n^3 + 1)` unconditionally for all `n : ℕ`, including `n = 0`).

## Main definitions

- `Papers.arxiv_2409_20157.avpdQM`
- `Papers.arxiv_2409_20157.pairSigQM`
- `Papers.arxiv_2409_20157.rsvpGraphCertM`
- `Papers.arxiv_2409_20157.rsvpCompareM`
- `Papers.arxiv_2409_20157.rsvpAlgoM`

## Main results

- `Papers.arxiv_2409_20157.rsvpAlgoM_ret_iff`
- `Papers.arxiv_2409_20157.theorem_2_rsvp_runtime_bound`
- `Papers.arxiv_2409_20157.theorem_2_rsvp_runtime_bound_all`
- `Papers.arxiv_2409_20157.theorem_2_nonvacuity_witness`
-/

public section

namespace Papers.arxiv_2409_20157

open Cslib.Algorithms.Lean Finset

/-! ### Step 4: Timed `AvPD`, prime-power signature evaluation, and merge sort -/

/-- Sum `dist p q` over `q ∈ qs` for a fixed `p`, charging `1` tick per distance lookup. -/
def sumDistRowM {n : ℕ} (dist : Fin n → Fin n → ℕ) (p : Fin n) :
    List (Fin n) → TimeM ℕ ℚ
  | [] => pure 0
  | q :: qs => do
    TimeM.tick 1
    let rest ← sumDistRowM dist p qs
    pure ((dist p q : ℚ) + rest)

private theorem ret_sumDistRowM {n : ℕ} (dist : Fin n → Fin n → ℕ) (p : Fin n)
    (qs : List (Fin n)) :
    (sumDistRowM dist p qs).ret = (qs.map fun q ↦ (dist p q : ℚ)).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [sumDistRowM, TimeM.ret_bind, TimeM.ret_pure, List.map_cons, List.sum_cons, ih]

private theorem time_sumDistRowM {n : ℕ} (dist : Fin n → Fin n → ℕ) (p : Fin n)
    (qs : List (Fin n)) :
    (sumDistRowM dist p qs).time = qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [sumDistRowM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      List.length_cons, ih]
    omega

/-- Sum `dist p q` over all `p ∈ ps`, `q ∈ qs`, charging `1` tick per `(p, q)` lookup. -/
def sumDistPairsM {n : ℕ} (dist : Fin n → Fin n → ℕ) (qs : List (Fin n)) :
    List (Fin n) → TimeM ℕ ℚ
  | [] => pure 0
  | p :: ps => do
    let row ← sumDistRowM dist p qs
    let rest ← sumDistPairsM dist qs ps
    pure (row + rest)

private theorem ret_sumDistPairsM {n : ℕ} (dist : Fin n → Fin n → ℕ) (qs ps : List (Fin n)) :
    (sumDistPairsM dist qs ps).ret =
      (ps.map fun p ↦ (qs.map fun q ↦ (dist p q : ℚ)).sum).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [sumDistPairsM, TimeM.ret_bind, TimeM.ret_pure, ret_sumDistRowM, List.map_cons,
      List.sum_cons, ih]

private theorem time_sumDistPairsM {n : ℕ} (dist : Fin n → Fin n → ℕ) (qs ps : List (Fin n)) :
    (sumDistPairsM dist qs ps).time = ps.length * qs.length := by
  induction ps with
  | nil =>
    simp only [sumDistPairsM, TimeM.time_pure, List.length_nil, zero_mul]
  | cons p ps ih =>
    simp only [sumDistPairsM, TimeM.time_bind, TimeM.time_pure, add_zero, time_sumDistRowM,
      List.length_cons, ih]
    ring

/-- Timed computation of exact rational `AvPD(pl)` (`main.tex:242`) from a precomputed all-pairs
distance matrix `dist`, charging `|pl|² + 1` ticks when `|pl| ≥ 2` and `1` tick when `|pl| ≤ 1`. -/
def avpdQM {n : ℕ} (dist : Fin n → Fin n → ℕ) (pl : List (Fin n)) : TimeM ℕ ℚ := do
  TimeM.tick 1
  match pl with
  | [] => pure 0
  | [_] => pure 1
  | _ :: _ :: _ =>
    let total ← sumDistPairsM dist pl pl
    pure (total / ((pl.length * (pl.length - 1) : ℕ) : ℚ))

private theorem ret_avpdQM {n : ℕ} {G : SimpleGraph (Fin n)} {dist : Fin n → Fin n → ℕ}
    (hdist : ∀ u v, dist u v = G.dist u v) {pl : List (Fin n)} (hnd : pl.Nodup) :
    (avpdQM dist pl).ret = avpdQ G pl.toFinset := by
  have hcard : pl.toFinset.card = pl.length := List.toFinset_card_of_nodup hnd
  cases pl with
  | nil =>
    simp only [avpdQM, TimeM.ret_bind, TimeM.ret_pure, List.toFinset_nil, avpdQ_empty]
  | cons a rest =>
    cases rest with
    | nil =>
      have hsing : [a].toFinset = {a} := by
        ext x
        simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
      simp only [avpdQM, TimeM.ret_bind, TimeM.ret_pure, hsing, avpdQ_singleton]
    | cons b tl =>
      have h2 : 2 ≤ (a :: b :: tl).toFinset.card := by
        rw [hcard]
        simp only [List.length_cons]
        omega
      dsimp only [avpdQM, TimeM.ret_bind, TimeM.ret_pure]
      rw [avpdQ_of_two_le G h2, ret_sumDistPairsM, hcard]
      congr 1
      set l := a :: b :: tl
      have hsum_outer :
          (l.map fun p ↦ (l.map fun q ↦ (dist p q : ℚ)).sum).sum =
            ∑ p ∈ l.toFinset, (l.map fun q ↦ (dist p q : ℚ)).sum :=
        (List.sum_toFinset _ hnd).symm
      rw [hsum_outer]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [(List.sum_toFinset _ hnd).symm]
      congr 1
      funext q
      rw [hdist p q]

private theorem time_avpdQM_le {n : ℕ} (dist : Fin n → Fin n → ℕ) (pl : List (Fin n)) :
    (avpdQM dist pl).time ≤ pl.length ^ 2 + 1 := by
  cases pl with
  | nil =>
    simp only [avpdQM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, List.length_nil]
    omega
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [avpdQM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
        List.length_cons, List.length_nil]
      omega
    | cons b tl =>
      dsimp only [avpdQM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      rw [add_zero, time_sumDistPairsM, sq]
      omega

/-- Timed natural-number power `base ^ exp` in `ℚ`, charging `exp + 1` ticks. -/
def powNatM (base : ℚ) : ℕ → TimeM ℕ ℚ
  | 0 => do
    TimeM.tick 1
    pure 1
  | k + 1 => do
    TimeM.tick 1
    let rest ← powNatM base k
    pure (base * rest)

private theorem ret_powNatM (base : ℚ) (k : ℕ) : (powNatM base k).ret = base ^ k := by
  induction k with
  | zero => simp only [powNatM, TimeM.ret_bind, TimeM.ret_pure, pow_zero]
  | succ k ih =>
    simp only [powNatM, TimeM.ret_bind, TimeM.ret_pure, pow_succ', ih]

private theorem time_powNatM (base : ℚ) (k : ℕ) : (powNatM base k).time = k + 1 := by
  induction k with
  | zero => simp only [powNatM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  | succ k ih =>
    simp only [powNatM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, ih]
    omega

/-- Fold the multiplicative Eq. (2) signature product across a list of `(hop, parentList)` entries
(`main.tex:237-240`). -/
def pairSigProdM {n : ℕ} (dist : Fin n → Fin n → ℕ) (P : ℕ → ℕ) :
    List (ℕ × List (Fin n)) → TimeM ℕ ℚ
  | [] => pure 1
  | (h, pl) :: rest => do
    let av ← avpdQM dist pl
    let pp ← powNatM (P h : ℚ) pl.length
    TimeM.tick 2
    let tail ← pairSigProdM dist P rest
    pure ((av * pp) * tail)

private theorem ret_pairSigProdM {n : ℕ} (dist : Fin n → Fin n → ℕ) (P : ℕ → ℕ)
    (entries : List (ℕ × List (Fin n))) :
    (pairSigProdM dist P entries).ret =
      (entries.map fun e ↦ (avpdQM dist e.2).ret * ((P e.1 : ℚ) ^ e.2.length)).prod := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨h, pl⟩
    simp only [pairSigProdM, TimeM.ret_bind, TimeM.ret_pure, ret_powNatM, List.map_cons,
      List.prod_cons, ih]

private theorem time_pairSigProdM_le {n : ℕ} (dist : Fin n → Fin n → ℕ) (P : ℕ → ℕ)
    (entries : List (ℕ × List (Fin n))) :
    (pairSigProdM dist P entries).time ≤
      (entries.map fun e ↦ e.2.length ^ 2 + e.2.length + 4).sum := by
  induction entries with
  | nil =>
    simp only [pairSigProdM, TimeM.time_pure, List.map_nil, List.sum_nil, le_refl]
  | cons e rest ih =>
    rcases e with ⟨h, pl⟩
    dsimp only [pairSigProdM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
    have hav := time_avpdQM_le dist pl
    have hpow := time_powNatM (P h : ℚ) pl.length
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Timed evaluation of the pair signature element `S(v₁ → vₜ)` (`main.tex:216, 237-240`) from an
aggregated `(hop, parentList)` table for `vₜ`. -/
def pairSigQM {n : ℕ} (dist : Fin n → Fin n → ℕ) (P : ℕ → ℕ)
    (entries : List (ℕ × List (Fin n))) : TimeM ℕ ℚ := do
  TimeM.tick 1
  match entries with
  | [] => pure 0
  | _ :: _ => pairSigProdM dist P entries

private theorem ret_pairSigQM {n : ℕ} {G : SimpleGraph (Fin n)} {dist : Fin n → Fin n → ℕ}
    (hdist : ∀ u v, dist u v = G.dist u v) (P : ℕ → ℕ) {v₁ vₜ : Fin n}
    {entries : List (ℕ × List (Fin n))}
    (hkeys_nd : (entries.map Prod.fst).Nodup)
    (hkeys_mem : ∀ h, h ∈ entries.map Prod.fst ↔ h ∈ rsvpActiveHops G v₁ vₜ)
    (hpl_spec : ∀ h pl, (h, pl) ∈ entries → pl.Nodup ∧ pl.toFinset = rsvpParentSet G v₁ vₜ h) :
    (pairSigQM dist P entries).ret = rsvpPairSigQ G P v₁ vₜ := by
  cases entries with
  | nil =>
    have hempty : rsvpActiveHops G v₁ vₜ = ∅ := by
      ext h
      rw [← hkeys_mem h]
      simp only [List.map_nil, List.not_mem_nil, Finset.notMem_empty]
    simp only [pairSigQM, TimeM.ret_bind, TimeM.ret_pure, rsvpPairSigQ_of_activeHops_empty hempty]
  | cons e rest =>
    set l := e :: rest
    have hne : (rsvpActiveHops G v₁ vₜ).Nonempty :=
      ⟨e.1, (hkeys_mem e.1).mp (List.mem_map.mpr ⟨e, List.mem_cons_self, rfl⟩)⟩
    dsimp only [pairSigQM, TimeM.ret_bind]
    rw [ret_pairSigProdM, rsvpPairSigQ_of_activeHops_nonempty hne]
    have hfinset : (l.map Prod.fst).toFinset = rsvpActiveHops G v₁ vₜ := by
      ext h
      rw [List.mem_toFinset, hkeys_mem h]
    rw [← hfinset,
      List.prod_toFinset (fun k ↦ avpdQ G (rsvpParentSet G v₁ vₜ k) *
        ((P k : ℚ) ^ (rsvpParentSet G v₁ vₜ k).card)) hkeys_nd,
      List.map_map]
    congr 1
    refine List.map_congr_left fun x hx ↦ ?_
    rcases x with ⟨h, pl⟩
    obtain ⟨hnd, hset⟩ := hpl_spec h pl hx
    have hcard : pl.length = (rsvpParentSet G v₁ vₜ h).card := by
      rw [← hset, List.toFinset_card_of_nodup hnd]
    simp only [Function.comp_apply, ret_avpdQM hdist hnd, hset, hcard]

private theorem time_pairSigQM_le {n : ℕ} {G : SimpleGraph (Fin n)} (dist : Fin n → Fin n → ℕ)
    (P : ℕ → ℕ) {v₁ vₜ : Fin n} {entries : List (ℕ × List (Fin n))}
    (hkeys_nd : (entries.map Prod.fst).Nodup)
    (hkeys_mem : ∀ h, h ∈ entries.map Prod.fst ↔ h ∈ rsvpActiveHops G v₁ vₜ)
    (hpl_spec : ∀ h pl, (h, pl) ∈ entries → pl.Nodup ∧ pl.toFinset = rsvpParentSet G v₁ vₜ h) :
    (pairSigQM dist P entries).time ≤
      1 + ∑ h ∈ rsvpActiveHops G v₁ vₜ,
        ((rsvpParentSet G v₁ vₜ h).card ^ 2 + (rsvpParentSet G v₁ vₜ h).card + 4) := by
  have hsum_eq :
      (entries.map fun e ↦ e.2.length ^ 2 + e.2.length + 4).sum =
        ∑ h ∈ rsvpActiveHops G v₁ vₜ,
          ((rsvpParentSet G v₁ vₜ h).card ^ 2 + (rsvpParentSet G v₁ vₜ h).card + 4) := by
    have hfinset : (entries.map Prod.fst).toFinset = rsvpActiveHops G v₁ vₜ := by
      ext h
      rw [List.mem_toFinset, hkeys_mem h]
    rw [← hfinset,
      List.sum_toFinset (fun h ↦
        (rsvpParentSet G v₁ vₜ h).card ^ 2 + (rsvpParentSet G v₁ vₜ h).card + 4) hkeys_nd,
      List.map_map]
    congr 1
    refine List.map_congr_left fun x hx ↦ ?_
    rcases x with ⟨h, pl⟩
    obtain ⟨hnd, hset⟩ := hpl_spec h pl hx
    have hcard : pl.length = (rsvpParentSet G v₁ vₜ h).card := by
      rw [← hset, List.toFinset_card_of_nodup hnd]
    simp only [Function.comp_apply, hcard]
  cases entries with
  | nil =>
    simp only [pairSigQM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    omega
  | cons e rest =>
    dsimp only [pairSigQM, TimeM.time_bind, TimeM.time_tick]
    have hp := time_pairSigProdM_le dist P (e :: rest)
    rw [hsum_eq] at hp
    omega

/-- Helper: `Nat.clog 2 n ≤ n` for every natural number `n`. -/
private theorem clog_two_le (n : ℕ) : Nat.clog 2 n ≤ n := by
  by_cases h0 : n = 0
  · subst h0; simp only [Nat.clog_zero_right, le_refl]
  · rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
    exact Nat.le_of_lt (Nat.lt_two_pow_self (n := n))

/-- **Steps 1–4 combined (`rsvpGraphCertM`)**: Computes the list of `n` sorted rational RSVP vertex
signatures for `G` using `allPairsBfsM`, `multiSourceReachM`, `aggregateHopParentM`, `pairSigQM`,
and `Cslib.Algorithms.Lean.TimeM.mergeSort`. -/
def rsvpGraphCertM {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjListGraph G) (P : ℕ → ℕ) :
    TimeM ℕ (List (List ℚ)) := do
  let dist ← allPairsBfsM A
  mapTimeM (fun v₁ : Fin n ↦ do
    let raw ← multiSourceReachM A v₁
    let tbl ← aggregateHopParentM raw
    let unsorted ← mapTimeM (fun vₜ : Fin n ↦ pairSigQM dist P (tbl vₜ)) (List.finRange n)
    TimeM.mergeSort unsorted) (List.finRange n)

/-- Exact functional correctness of `rsvpGraphCertM`: its output list of sorted vertex signatures
matches `rsvpVertexSigQ G P` on every vertex `v₁ : Fin n`. -/
theorem rsvpGraphCertM_ret {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjListGraph G) (P : ℕ → ℕ) :
    (rsvpGraphCertM A P).ret = (List.finRange n).map (rsvpVertexSigQ G P) := by
  classical
  dsimp only [rsvpGraphCertM, TimeM.ret_bind]
  rw [ret_mapTimeM]
  refine List.map_congr_left fun v₁ _ ↦ ?_
  dsimp only [TimeM.ret_bind]
  have hdist : ∀ u v, (allPairsBfsM A).ret u v = G.dist u v := allPairsBfsM_ret A
  have hspec := aggregateHopParentM_spec A v₁
  have hunsorted :
      (mapTimeM (fun vₜ : Fin n ↦
        pairSigQM (allPairsBfsM A).ret P
          ((aggregateHopParentM (multiSourceReachM A v₁).ret).ret vₜ)) (List.finRange n)).ret =
        (List.finRange n).map (rsvpPairSigQ G P v₁) := by
    rw [ret_mapTimeM]
    refine List.map_congr_left fun vₜ _ ↦ ?_
    obtain ⟨hnd, hmem, hpl⟩ := hspec vₜ
    exact ret_pairSigQM hdist P hnd hmem hpl
  rw [hunsorted]
  set xs := (List.finRange n).map (rsvpPairSigQ G P v₁)
  obtain ⟨hsorted, hperm⟩ := TimeM.mergeSort_correct xs
  have hcoe : (xs : Multiset ℚ) = (Finset.univ : Finset (Fin n)).val.map (rsvpPairSigQ G P v₁) := by
    change ((List.finRange n).map (rsvpPairSigQ G P v₁) : Multiset ℚ) = _
    rw [← Multiset.map_coe]
    rfl
  have hperm_sig : (TimeM.mergeSort xs).ret.Perm (rsvpVertexSigQ G P v₁) := by
    rw [← Multiset.coe_eq_coe]
    calc
      ((TimeM.mergeSort xs).ret : Multiset ℚ) = (xs : Multiset ℚ) := Multiset.coe_eq_coe.mpr hperm
      _ = (Finset.univ : Finset (Fin n)).val.map (rsvpPairSigQ G P v₁) := hcoe
      _ = (rsvpVertexSigQ G P v₁ : Multiset ℚ) := (rsvpVertexSigQ_coe_multiset G P v₁).symm
  exact hperm_sig.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂) hsorted
    (rsvpVertexSigQ_sorted G P v₁)

/-- Tight polynomial time bound for Steps 1–4 on a single graph `G` with `n` vertices and `m`
edges (`main.tex:373-392`). -/
theorem rsvpGraphCertM_time_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjListGraph G) (P : ℕ → ℕ) :
    (rsvpGraphCertM A P).time ≤
      44 * G.edgeFinset.card ^ 2 + 8 * G.edgeFinset.card * n ^ 2 +
        48 * G.edgeFinset.card * n + n ^ 3 + 10 * n ^ 2 + 4 * n := by
  set m := G.edgeFinset.card
  have hstep1 : (allPairsBfsM A).time ≤ n * (2 * m + 3 * n) := allPairsBfsM_time_le A
  have hper_v : ∀ v₁ : Fin n,
      (multiSourceReachM A v₁).time +
      (aggregateHopParentM (multiSourceReachM A v₁).ret).time +
      ((List.finRange n).map fun vₜ : Fin n ↦
        (pairSigQM (allPairsBfsM A).ret P
          ((aggregateHopParentM (multiSourceReachM A v₁).ret).ret vₜ)).time).sum +
      (TimeM.mergeSort
        (mapTimeM (fun vₜ : Fin n ↦
          pairSigQM (allPairsBfsM A).ret P
            ((aggregateHopParentM (multiSourceReachM A v₁).ret).ret vₜ))
          (List.finRange n)).ret).time ≤
        (A.adj v₁).length * (22 * m + 3 * n) + 7 * n + 4 + n ^ 2 +
          ∑ vₜ : Fin n, ∑ h ∈ rsvpActiveHops G v₁ vₜ,
            ((rsvpParentSet G v₁ vₜ h).card ^ 2 + (rsvpParentSet G v₁ vₜ h).card + 4) := by
    intro v₁
    have h2 := multiSourceReachM_time_le A v₁
    have hraw_len := multiSourceReachM_length_le A v₁
    have hraw_bound : ∀ e ∈ (multiSourceReachM A v₁).ret, e.2.1 < n + 2 := by
      rintro ⟨w, h, p⟩ he
      have hp := (multiSourceReachM_mem_iff A v₁ w p h).mp he
      have hlt := lt_card_add_two_of_mem_rsvpParentSet hp
      simpa only [Fintype.card_fin] using hlt
    have h3 := aggregateHopParentM_time_le (multiSourceReachM A v₁).ret hraw_bound
    have hspec := aggregateHopParentM_spec A v₁
    have h4_pairs :
        ((List.finRange n).map fun vₜ : Fin n ↦
          (pairSigQM (allPairsBfsM A).ret P
            ((aggregateHopParentM (multiSourceReachM A v₁).ret).ret vₜ)).time).sum ≤
          n + ∑ vₜ : Fin n, ∑ h ∈ rsvpActiveHops G v₁ vₜ,
            ((rsvpParentSet G v₁ vₜ h).card ^ 2 + (rsvpParentSet G v₁ vₜ h).card + 4) := by
      rw [← Fin.sum_univ_def]
      calc
        ∑ vₜ : Fin n,
            (pairSigQM (allPairsBfsM A).ret P
              ((aggregateHopParentM (multiSourceReachM A v₁).ret).ret vₜ)).time
            ≤ ∑ vₜ : Fin n, (1 + ∑ h ∈ rsvpActiveHops G v₁ vₜ,
                ((rsvpParentSet G v₁ vₜ h).card ^ 2 + (rsvpParentSet G v₁ vₜ h).card + 4)) := by
              refine Finset.sum_le_sum fun vₜ _ ↦ ?_
              obtain ⟨hnd, hmem, hpl⟩ := hspec vₜ
              exact time_pairSigQM_le (allPairsBfsM A).ret P hnd hmem hpl
        _ = (∑ _vₜ : Fin n, 1) + ∑ vₜ : Fin n, ∑ h ∈ rsvpActiveHops G v₁ vₜ,
              ((rsvpParentSet G v₁ vₜ h).card ^ 2 + (rsvpParentSet G v₁ vₜ h).card + 4) :=
              Finset.sum_add_distrib
        _ = n + ∑ vₜ : Fin n, ∑ h ∈ rsvpActiveHops G v₁ vₜ,
              ((rsvpParentSet G v₁ vₜ h).card ^ 2 + (rsvpParentSet G v₁ vₜ h).card + 4) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hsort_len :
        (mapTimeM (fun vₜ : Fin n ↦
          pairSigQM (allPairsBfsM A).ret P
            ((aggregateHopParentM (multiSourceReachM A v₁).ret).ret vₜ))
          (List.finRange n)).ret.length = n := by
      rw [ret_mapTimeM, List.length_map, List.length_finRange]
    have hsort_time :
        (TimeM.mergeSort
          (mapTimeM (fun vₜ : Fin n ↦
            pairSigQM (allPairsBfsM A).ret P
              ((aggregateHopParentM (multiSourceReachM A v₁).ret).ret vₜ))
            (List.finRange n)).ret).time ≤ n ^ 2 := by
      calc
        _ ≤ _ * Nat.clog 2 _ := TimeM.mergeSort_time _
        _ = n * Nat.clog 2 n := by rw [hsort_len]
        _ ≤ n * n := Nat.mul_le_mul_left n (clog_two_le n)
        _ = n ^ 2 := (sq n).symm
    have h2' : (multiSourceReachM A v₁).time ≤ (A.adj v₁).length * (4 * m + 3 * n) := h2
    have hraw' : (multiSourceReachM A v₁).ret.length ≤ (A.adj v₁).length * (2 * m) := hraw_len
    have hmul : (A.adj v₁).length * (4 * m + 3 * n) + 9 * ((A.adj v₁).length * (2 * m)) =
        (A.adj v₁).length * (22 * m + 3 * n) := by ring
    linarith [h2', hraw', h3, h4_pairs, hsort_time, hmul]
  -- Sum over all `v₁ : Fin n`.
  have hsum_deg : ∑ v₁ : Fin n, (A.adj v₁).length * (22 * m + 3 * n) =
      44 * m ^ 2 + 6 * m * n := by
    rw [← Finset.sum_mul, A.sum_adj_length_eq]
    ring
  have hsum_detour :
      ∑ v₁ : Fin n, ∑ vₜ : Fin n, ∑ h ∈ rsvpActiveHops G v₁ vₜ,
        ((rsvpParentSet G v₁ vₜ h).card ^ 2 + (rsvpParentSet G v₁ vₜ h).card + 4) ≤
        8 * m * n ^ 2 + 40 * m * n := by
    have h1 : ∑ v₁ : Fin n, ∑ vₜ : Fin n, ∑ h ∈ rsvpActiveHops G v₁ vₜ,
        (rsvpParentSet G v₁ vₜ h).card ^ 2 ≤ 8 * m * n ^ 2 := by
      simpa only [Fintype.card_fin] using sum_rsvpParentSet_card_sq_le G
    have h2 : ∑ v₁ : Fin n, ∑ vₜ : Fin n, ∑ h ∈ rsvpActiveHops G v₁ vₜ,
        (rsvpParentSet G v₁ vₜ h).card ≤ 8 * m * n := by
      simpa only [Fintype.card_fin] using sum_rsvpParentSet_card_le G
    have h3 : ∑ v₁ : Fin n, ∑ vₜ : Fin n, (rsvpActiveHops G v₁ vₜ).card ≤ 8 * m * n := by
      simpa only [Fintype.card_fin] using sum_rsvpActiveHops_card_le G
    have hdecomp :
        ∑ v₁ : Fin n, ∑ vₜ : Fin n, ∑ h ∈ rsvpActiveHops G v₁ vₜ,
          ((rsvpParentSet G v₁ vₜ h).card ^ 2 + (rsvpParentSet G v₁ vₜ h).card + 4) =
        (∑ v₁ : Fin n, ∑ vₜ : Fin n, ∑ h ∈ rsvpActiveHops G v₁ vₜ,
          (rsvpParentSet G v₁ vₜ h).card ^ 2) +
        (∑ v₁ : Fin n, ∑ vₜ : Fin n, ∑ h ∈ rsvpActiveHops G v₁ vₜ,
          (rsvpParentSet G v₁ vₜ h).card) +
        4 * ∑ v₁ : Fin n, ∑ vₜ : Fin n, (rsvpActiveHops G v₁ vₜ).card := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun vₜ _ ↦ by ring
    rw [hdecomp]
    linarith [h1, h2, h3]
  have hloop_time :
      (rsvpGraphCertM A P).time ≤
        (allPairsBfsM A).time +
          ∑ v₁ : Fin n,
            ((A.adj v₁).length * (22 * m + 3 * n) + 7 * n + 4 + n ^ 2 +
              ∑ vₜ : Fin n, ∑ h ∈ rsvpActiveHops G v₁ vₜ,
                ((rsvpParentSet G v₁ vₜ h).card ^ 2 + (rsvpParentSet G v₁ vₜ h).card + 4)) := by
    dsimp only [rsvpGraphCertM, TimeM.time_bind]
    rw [time_mapTimeM, ← Fin.sum_univ_def]
    refine Nat.add_le_add_left (Finset.sum_le_sum fun v₁ _ ↦ ?_) _
    dsimp only [TimeM.time_bind]
    rw [time_mapTimeM]
    have hv := hper_v v₁
    omega
  have hsum_const :
      ∑ v₁ : Fin n, ((A.adj v₁).length * (22 * m + 3 * n) + 7 * n + 4 + n ^ 2 +
        ∑ vₜ : Fin n, ∑ h ∈ rsvpActiveHops G v₁ vₜ,
          ((rsvpParentSet G v₁ vₜ h).card ^ 2 + (rsvpParentSet G v₁ vₜ h).card + 4)) =
      (∑ v₁ : Fin n, (A.adj v₁).length * (22 * m + 3 * n)) +
      (7 * n ^ 2 + 4 * n + n ^ 3) +
      ∑ v₁ : Fin n, ∑ vₜ : Fin n, ∑ h ∈ rsvpActiveHops G v₁ vₜ,
        ((rsvpParentSet G v₁ vₜ h).card ^ 2 + (rsvpParentSet G v₁ vₜ h).card + 4) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    ring
  rw [hsum_const, hsum_deg] at hloop_time
  have hstep1' : (allPairsBfsM A).time ≤ 2 * m * n + 3 * n ^ 2 := by
    have : n * (2 * m + 3 * n) = 2 * m * n + 3 * n ^ 2 := by ring
    omega
  linarith [hloop_time, hstep1', hsum_detour]

/-! ### Step 5: Timed certificate comparison (`rsvpCompareM`) and end-to-end `rsvpAlgoM` -/

/-- Timed element-wise equality check for two rational signature lists, charging `1` tick per
element comparison plus `1` tick for termination. -/
def listEqM : List ℚ → List ℚ → TimeM ℕ Bool
  | [], [] => do TimeM.tick 1; pure true
  | [], _ :: _ => do TimeM.tick 1; pure false
  | _ :: _, [] => do TimeM.tick 1; pure false
  | x :: xs, y :: ys => do
    TimeM.tick 1
    if x = y then listEqM xs ys else pure false

private theorem ret_listEqM (xs ys : List ℚ) :
    (listEqM xs ys).ret = decide (xs = ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp only [listEqM, TimeM.ret_bind, TimeM.ret_pure, decide_true, decide_false,
      reduceCtorEq]
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [listEqM, TimeM.ret_bind, TimeM.ret_pure, reduceCtorEq, decide_false]
    | cons y ys =>
      dsimp only [listEqM, TimeM.ret_bind]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, ih ys, List.cons.injEq, true_and]
      · simp only [hxy, ↓reduceIte, TimeM.ret_pure, List.cons.injEq, false_and, decide_false]

private theorem time_listEqM_le (xs ys : List ℚ) :
    (listEqM xs ys).time ≤ xs.length + 1 := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp only [listEqM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      List.length_nil, le_refl]
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [listEqM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
        List.length_cons]
      omega
    | cons y ys =>
      dsimp only [listEqM, TimeM.time_bind, TimeM.time_tick]
      split_ifs
      · have := ih ys
        simp only [List.length_cons]
        omega
      · simp only [TimeM.time_pure, List.length_cons]
        omega

/-- Search `rem` for a matching vertex signature `target`, removing the first match (`main.tex:
269-272`). -/
def removeFirstMatchM (target : List ℚ) :
    List (List ℚ) → TimeM ℕ (Option (List (List ℚ)))
  | [] => do TimeM.tick 1; pure none
  | s :: ss => do
    let eq ← listEqM target s
    if eq then
      pure (some ss)
    else
      let res ← removeFirstMatchM target ss
      pure (res.map (s :: ·))

private theorem removeFirstMatchM_spec (target : List ℚ) (rem : List (List ℚ)) :
    (∀ rem', (removeFirstMatchM target rem).ret = some rem' →
      rem.Perm (target :: rem') ∧ rem'.length + 1 = rem.length) ∧
    ((removeFirstMatchM target rem).ret = none ↔ target ∉ rem) ∧
    (removeFirstMatchM target rem).time ≤ rem.length * (target.length + 1) + 1 := by
  induction rem with
  | nil =>
    refine ⟨fun _ h ↦ by simp only [removeFirstMatchM, TimeM.ret_bind, TimeM.ret_pure,
        reduceCtorEq] at h,
      by simp only [removeFirstMatchM, TimeM.ret_bind, TimeM.ret_pure, List.not_mem_nil,
        not_false_eq_true],
      by simp only [removeFirstMatchM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
        List.length_nil, zero_mul, le_refl]⟩
  | cons s ss ih =>
    obtain ⟨ih_some, ih_none, ih_time⟩ := ih
    dsimp only [removeFirstMatchM, TimeM.ret_bind, TimeM.time_bind]
    rw [ret_listEqM]
    have hcmp := time_listEqM_le target s
    by_cases hts : target = s
    · subst hts
      simp only [decide_true, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, add_zero,
        Option.some.injEq, reduceCtorEq, List.mem_cons, true_or, not_true_eq_false]
      refine ⟨fun rem' h ↦ ⟨by rw [h], by rw [h, List.length_cons]⟩, trivial, ?_⟩
      simp only [List.length_cons]
      have : (ss.length + 1) * (target.length + 1) =
          ss.length * (target.length + 1) + (target.length + 1) := by ring
      omega
    · simp only [decide_eq_false hts, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind,
        TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, add_zero]
      refine ⟨?_, ?_, ?_⟩
      · intro rem' hrem'
        cases hres : (removeFirstMatchM target ss).ret with
        | none =>
          rw [hres, Option.map_none] at hrem'
          cases hrem'
        | some ss' =>
          rw [hres, Option.map_some, Option.some.injEq] at hrem'
          subst hrem'
          obtain ⟨hperm, hlen⟩ := ih_some ss' hres
          refine ⟨(hperm.cons s).trans (List.Perm.swap target s ss'), ?_⟩
          simp only [List.length_cons] at hlen ⊢
          omega
      · rw [Option.map_eq_none_iff, ih_none, List.mem_cons]
        simp only [hts, false_or]
      · simp only [List.length_cons]
        have : (ss.length + 1) * (target.length + 1) =
            ss.length * (target.length + 1) + (target.length + 1) := by ring
        omega

/-- **Step 5 (`main.tex:268-272, 394-395`)**: Matches every vertex signature in `sigs₁` against an
unmatched vertex signature in `sigs₂`, returning `true` iff they form a bijection (same multiset
when lengths match). -/
def rsvpCompareM : List (List ℚ) → List (List ℚ) → TimeM ℕ Bool
  | [], rem => do
    TimeM.tick 1
    pure rem.isEmpty
  | s :: ss, rem => do
    let res ← removeFirstMatchM s rem
    match res with
    | none => pure false
    | some rem' => rsvpCompareM ss rem'

private theorem rsvpCompareM_spec (n : ℕ) (sigs₁ sigs₂ : List (List ℚ))
    (hlen₁ : ∀ s ∈ sigs₁, s.length = n) :
    ((rsvpCompareM sigs₁ sigs₂).ret = true ↔ sigs₁.Perm sigs₂) ∧
    (rsvpCompareM sigs₁ sigs₂).time ≤ sigs₁.length * (sigs₂.length * (n + 1) + 1) + 1 := by
  induction sigs₁ generalizing sigs₂ with
  | nil =>
    refine ⟨?_, by simp only [rsvpCompareM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      add_zero, List.length_nil, zero_mul, le_refl]⟩
    cases sigs₂ <;> simp only [rsvpCompareM, TimeM.ret_bind, TimeM.ret_pure, List.isEmpty_nil,
      List.isEmpty_cons, List.nil_perm, reduceCtorEq, Bool.false_eq_true]
  | cons s ss ih =>
    have hs_len : s.length = n := hlen₁ s List.mem_cons_self
    have hss_len : ∀ s' ∈ ss, s'.length = n := fun s' hs' ↦ hlen₁ s' (List.mem_cons_of_mem s hs')
    obtain ⟨hmatch_some, hmatch_none, hmatch_time⟩ := removeFirstMatchM_spec s sigs₂
    rw [hs_len] at hmatch_time
    dsimp only [rsvpCompareM, TimeM.ret_bind, TimeM.time_bind]
    cases hres : (removeFirstMatchM s sigs₂).ret with
    | none =>
      have hs_not : s ∉ sigs₂ := hmatch_none.mp hres
      simp only [TimeM.ret_pure, TimeM.time_pure, add_zero, Bool.false_eq_true, false_iff]
      refine ⟨fun hperm ↦ hs_not (hperm.subset List.mem_cons_self), ?_⟩
      simp only [List.length_cons]
      have : (ss.length + 1) * (sigs₂.length * (n + 1) + 1) =
          ss.length * (sigs₂.length * (n + 1) + 1) + (sigs₂.length * (n + 1) + 1) := by ring
      omega
    | some rem' =>
      obtain ⟨hperm_rem, hlen_rem⟩ := hmatch_some rem' hres
      obtain ⟨ih_ret, ih_time⟩ := ih rem' hss_len
      refine ⟨?_, ?_⟩
      · rw [ih_ret]
        constructor
        · intro hperm
          exact (hperm.cons s).trans hperm_rem.symm
        · intro hperm
          exact (List.perm_cons s).mp (hperm.trans hperm_rem)
      · have hle_rem : rem'.length ≤ sigs₂.length := by omega
        have hmul_le : ss.length * (rem'.length * (n + 1) + 1) ≤
            ss.length * (sigs₂.length * (n + 1) + 1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hle_rem) 1)
        simp only [List.length_cons]
        have : (ss.length + 1) * (sigs₂.length * (n + 1) + 1) =
            ss.length * (sigs₂.length * (n + 1) + 1) + (sigs₂.length * (n + 1) + 1) := by ring
        omega

/-- **End-to-end executable timed RSVP isomorphism test (`main.tex:164-272`)**: runs Steps 1–4 on
`G₁` and `G₂` and compares their certificates via Step 5 (`rsvpCompareM`). -/
def rsvpAlgoM {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    (A₁ : AdjListGraph G₁) (A₂ : AdjListGraph G₂) (P : ℕ → ℕ) : TimeM ℕ Bool := do
  let cert₁ ← rsvpGraphCertM A₁ P
  let cert₂ ← rsvpGraphCertM A₂ P
  rsvpCompareM cert₁ cert₂

/-- **End-to-end functional correctness of `rsvpAlgoM`**: the executable timed algorithm returns
`true` if and only if `G₁` and `G₂` have equivalent RSVP certificates (`rsvpEquivalent G₁ G₂ P`). -/
theorem rsvpAlgoM_ret_iff {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    (A₁ : AdjListGraph G₁) (A₂ : AdjListGraph G₂) (P : ℕ → ℕ) :
    (rsvpAlgoM A₁ A₂ P).ret = true ↔ rsvpEquivalent G₁ G₂ P := by
  dsimp only [rsvpAlgoM, TimeM.ret_bind]
  rw [rsvpGraphCertM_ret, rsvpGraphCertM_ret]
  have hlen₁ : ∀ s ∈ (List.finRange n).map (rsvpVertexSigQ G₁ P), s.length = n := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨v, _, rfl⟩
    simpa only [Fintype.card_fin] using rsvpVertexSigQ_length G₁ P v
  rw [(rsvpCompareM_spec n _ _ hlen₁).1, ← Multiset.coe_eq_coe, rsvpEquivalent_iff,
    rsvpCertificate_eq_iff_q, rsvpCertificateQ_eq_map, rsvpCertificateQ_eq_map]
  rfl

/-- **Theorem 2 (`\label{th:run}`, `main.tex:365-400`)**: On any non-empty input graphs
(`1 ≤ n`) with `n` vertices and `m` edges, the RSVP runtime complexity is bounded by
`O(m ^ 2 + m * n ^ 2 + n ^ 3)` (explicitly `≤ 112 * (m ^ 2 + m * n ^ 2 + n ^ 3)` ticks). -/
theorem theorem_2_rsvp_runtime_bound {n m : ℕ} (hn : 1 ≤ n) {G₁ G₂ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hm₁ : G₁.edgeFinset.card = m) (hm₂ : G₂.edgeFinset.card = m)
    (A₁ : AdjListGraph G₁) (A₂ : AdjListGraph G₂) (P : ℕ → ℕ) :
    (rsvpAlgoM A₁ A₂ P).time ≤ 112 * (m ^ 2 + m * n ^ 2 + n ^ 3) := by
  have ht₁ := rsvpGraphCertM_time_le A₁ P
  have ht₂ := rsvpGraphCertM_time_le A₂ P
  rw [hm₁] at ht₁
  rw [hm₂] at ht₂
  have hlen₁ : ∀ s ∈ (rsvpGraphCertM A₁ P).ret, s.length = n := by
    rw [rsvpGraphCertM_ret]
    intro s hs
    rcases List.mem_map.mp hs with ⟨v, _, rfl⟩
    simpa only [Fintype.card_fin] using rsvpVertexSigQ_length G₁ P v
  have hcmp := (rsvpCompareM_spec n (rsvpGraphCertM A₁ P).ret (rsvpGraphCertM A₂ P).ret hlen₁).2
  have hc₁ : (rsvpGraphCertM A₁ P).ret.length = n := by
    rw [rsvpGraphCertM_ret, List.length_map, List.length_finRange]
  have hc₂ : (rsvpGraphCertM A₂ P).ret.length = n := by
    rw [rsvpGraphCertM_ret, List.length_map, List.length_finRange]
  rw [hc₁, hc₂] at hcmp
  have htime_eq : (rsvpAlgoM A₁ A₂ P).time =
      (rsvpGraphCertM A₁ P).time + ((rsvpGraphCertM A₂ P).time +
        (rsvpCompareM (rsvpGraphCertM A₁ P).ret (rsvpGraphCertM A₂ P).ret).time) := rfl
  rw [htime_eq]
  have hn_le_n2 : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right n hn
  have hn2_le_n3 : n ^ 2 ≤ n ^ 3 := by
    have : n ^ 3 = n ^ 2 * n := by ring
    rw [this]
    exact Nat.le_mul_of_pos_right _ hn
  have h1_le_n3 : 1 ≤ n ^ 3 := le_trans hn (le_trans hn_le_n2 hn2_le_n3)
  have hmn_le : m * n ≤ m * n ^ 2 := Nat.mul_le_mul_left m hn_le_n2
  have hcmp_exp : n * (n * (n + 1) + 1) + 1 = n ^ 3 + n ^ 2 + n + 1 := by ring
  rw [hcmp_exp] at hcmp
  simp only [mul_assoc] at ht₁ ht₂ ⊢
  omega

/-- **Theorem 2 (`\label{th:run}`, `main.tex:365-400`) — Unconditional polynomial-time bound**:
For all `n : ℕ` (including `n = 0`), all finite simple graphs `G₁, G₂` on `Fin n` with `m` edges,
all adjacency-list representations `A₁, A₂`, and any prime encoding `P : ℕ → ℕ`, the RSVP
isomorphism test terminates within `112 * (m ^ 2 + m * n ^ 2 + n ^ 3 + 1)` ticks. -/
theorem theorem_2_rsvp_runtime_bound_all {n m : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hm₁ : G₁.edgeFinset.card = m) (hm₂ : G₂.edgeFinset.card = m)
    (A₁ : AdjListGraph G₁) (A₂ : AdjListGraph G₂) (P : ℕ → ℕ) :
    (rsvpAlgoM A₁ A₂ P).time ≤ 112 * (m ^ 2 + m * n ^ 2 + n ^ 3 + 1) := by
  rcases n with _ | n'
  · have ht₁ := rsvpGraphCertM_time_le A₁ P
    have ht₂ := rsvpGraphCertM_time_le A₂ P
    rw [hm₁] at ht₁
    rw [hm₂] at ht₂
    have hlen₁ : ∀ s ∈ (rsvpGraphCertM A₁ P).ret, s.length = 0 := by
      rw [rsvpGraphCertM_ret]
      intro s hs
      rcases List.mem_map.mp hs with ⟨v, _, rfl⟩
      exact Fin.elim0 v
    have hcmp := (rsvpCompareM_spec 0 (rsvpGraphCertM A₁ P).ret (rsvpGraphCertM A₂ P).ret hlen₁).2
    have hc₁ : (rsvpGraphCertM A₁ P).ret.length = 0 := by
      rw [rsvpGraphCertM_ret, List.length_map, List.length_finRange]
    rw [hc₁] at hcmp
    have htime_eq : (rsvpAlgoM A₁ A₂ P).time =
        (rsvpGraphCertM A₁ P).time + ((rsvpGraphCertM A₂ P).time +
          (rsvpCompareM (rsvpGraphCertM A₁ P).ret (rsvpGraphCertM A₂ P).ret).time) := rfl
    rw [htime_eq]
    simp only [Nat.zero_pow (by omega : 0 < 2), Nat.zero_pow (by omega : 0 < 3), mul_zero,
      zero_mul, add_zero, zero_add] at ht₁ ht₂ hcmp ⊢
    omega
  · exact (theorem_2_rsvp_runtime_bound (Nat.succ_pos n') hm₁ hm₂ A₁ A₂ P).trans
      (Nat.mul_le_mul_left 112 (Nat.le_succ _))

/-- **Non-vacuity witness for Theorem 2**: on the complete graph `K₄` (`n = 4`, `m = 6`) with its
canonical adjacency-list representation `AdjListGraph.ofSimpleGraph`, all hypotheses of Theorem 2
hold jointly, `rsvpAlgoM` returns `true`, and its runtime satisfies the `O(m² + mn² + n³)` bound. -/
theorem theorem_2_nonvacuity_witness :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (A : AdjListGraph G),
      G.edgeFinset.card = 6 ∧
      (rsvpAlgoM A A rsvpPrime).ret = true ∧
      (rsvpAlgoM A A rsvpPrime).time ≤ 112 * (6 ^ 2 + 6 * 4 ^ 2 + 4 ^ 3) := by
  let G : SimpleGraph (Fin 4) := ⊤
  let A : AdjListGraph G := AdjListGraph.ofSimpleGraph G
  have hm : G.edgeFinset.card = 6 := by decide
  refine ⟨G, inferInstance, A, hm, ?_, ?_⟩
  · rw [rsvpAlgoM_ret_iff, rsvpEquivalent_iff]
  · exact theorem_2_rsvp_runtime_bound (by omega : 1 ≤ 4) hm hm A A rsvpPrime

end Papers.arxiv_2409_20157
