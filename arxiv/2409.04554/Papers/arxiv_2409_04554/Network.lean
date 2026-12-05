module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nagisa Sugishita, Margarida Carvalho, Ribal
   Atallah, "The Strength of Flow Refueling Location Problem Formulations and an Extension to
   Cyclic Routing", arXiv:2409.04554, https://arxiv.org/abs/2409.04554v2, DOI:
   https://doi.org/10.1007/s10288-026-00617-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04554.Formulations

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Node Cuts, Half-Battery Equivalence, and Cut-Family Aggregation

Cut-family characterization of periodic EV traversability, Arslan–Yıldız–Karaşan half-battery
equivalence for symmetric round trips, and Lemma 2 cut aggregation for `arXiv:2409.04554v2`
(*The Strength of Flow Refueling Location Problem Formulations and an Extension to Cyclic Routing*)
under standard Lean axioms. All declarations reside in `namespace Papers.arxiv_2409_04554`.

## Main declarations

- `cyclicVert_roundTripArrowWalk_le`, `cyclicVert_roundTripArrowWalk_add`,
  `cyclicStepLen_roundTripArrowWalk_lt`, `cyclicStepLen_roundTripArrowWalk_add_lt`: periodic vertex
  and arc-length evaluations along symmetric round-trip walks.
- `DigraphNetwork.isCycleTraversable_iff_forall_cycleCutFamily`,
  `DigraphNetwork.isCycleTraversable_stationSupport_iff`,
  `Network.isWalkTraversable_iff_forall_walkCutFamily`,
  `Network.isWalkTraversable_stationSupport_iff`: characterization of periodic traversability by
  node-cut families.
- `Network.isWalkTraversable_iff_isWalkHalfBatteryTraversable`,
  `Network.isWalkHalfBatteryTraversable_stationSupport_iff`: equivalence of symmetric round-trip
  traversability and one-way 50%-battery traversability.
- `FRLPDemand.isServed_iff_forall_aggCutFamily`, `FRLPDemand.isServed_stationSupport_iff`,
  `CyclicDemand.isServed_iff_forall_aggCutFamily`, `CyclicDemand.isServed_stationSupport_iff`,
  `FRLPDemand.aggCutFamily_singleton`, `CyclicDemand.aggCutFamily_singleton`,
  `card_aggCutFamilyOf_le_prod`: Lemma 2 cut-aggregation equivalence and cardinality bound.

## Source correspondence

Formalizes node-cut and aggregation results from `main.tex`
(`arXiv:2409.04554v2`):

- Section 2: Capar et al. (2013) cut characterization,
  Lemma 2, singleton coincidence (`main.tex:405`),
  and cut cardinality bound (`main.tex:446`).
- Section 4: directed cyclic cut characterization (`main.tex:1192-1197`)
  and half-battery symmetric path characterization (`main.tex:1258`).

## Formalization Notes

See `README.md#formalization-notes` for the strict cut cardinality inequality `10 < 12`
proved in `PathCutsAndExamples.lean`.
-/

@[expose] public section

open TauCeti

namespace Papers.arxiv_2409_04554

/-! ### Periodic indexing along symmetric round-trip walks -/

section RoundTripPeriodic

/-- Vertex at index `k ≤ p.length` in `net.walkToArrowWalk p` equals `p.getVert k`. -/
theorem Network.walkToArrowWalk_vertices_getElem {V : Type*} (net : Network V) {u v : V}
    (p : net.graph.Walk u v) {k : ℕ} (hk : k ≤ p.length)
    (hbound : k < (net.walkToArrowWalk p).vertices.length) :
    (net.walkToArrowWalk p).vertices[k]'hbound = p.getVert k := by
  have hsup : k < p.support.length := by
    rw [SimpleGraph.Walk.length_support]; exact Nat.lt_succ_of_le hk
  have hv : (net.walkToArrowWalk p).vertices[k]'hbound = p.support[k]'hsup := by
    simp [net.walkToArrowWalk_vertices p]
  exact hv.trans (p.getVert_eq_support_getElem hk).symm

/-- Forward half of a symmetric round-trip walk agrees with `w.getVert`. -/
theorem Network.roundTripWalk_getVert_le {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) {k : ℕ} (hk : k ≤ w.length) :
    (net.roundTripWalk w).getVert k = w.getVert k := by
  rw [net.roundTripWalk_def, SimpleGraph.Walk.getVert_append]
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  · simp [hlt]

/-- Return half of a symmetric round-trip walk traverses `w` in reverse. -/
theorem Network.roundTripWalk_getVert_add {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) {k : ℕ} (hk : k ≤ w.length) :
    (net.roundTripWalk w).getVert (w.length + k) = w.getVert (w.length - k) := by
  rw [net.roundTripWalk_def, SimpleGraph.Walk.getVert_append]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  · simp [show ¬(w.length + k < w.length) by omega, SimpleGraph.Walk.getVert_reverse]

private lemma cyclicVert_roundTripArrowWalk_of_le {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) {n : ℕ} (hn : n ≤ 2 * w.length) :
    cyclicVert (net.roundTripArrowWalk w) n = (net.roundTripWalk w).getVert n := by
  have hle_len : n ≤ (net.roundTripArrowWalk w).length := by
    rw [net.roundTripArrowWalk_length]; exact hn
  have hbound : n < (net.roundTripArrowWalk w).vertices.length := by
    rw [net.roundTripArrowWalk_vertices, SimpleGraph.Walk.length_support,
      show (w.append w.reverse).length = 2 * w.length from by
        simpa [net.roundTripWalk_def] using net.roundTripWalk_length w]
    omega
  have hlen_rt : n ≤ (net.roundTripWalk w).length := by rw [net.roundTripWalk_length]; exact hn
  have h2 : (net.roundTripArrowWalk w).vertices[n]'hbound = (net.roundTripWalk w).getVert n := by
    simpa [net.roundTripArrowWalk_def] using
      net.walkToArrowWalk_vertices_getElem (net.roundTripWalk w) hlen_rt
        (by simpa [net.roundTripArrowWalk_def] using hbound)
  exact (cyclicVert_eq_getElem_of_le (net.roundTripArrowWalk w) hle_len hbound).trans h2

/-- Periodic vertex along `roundTripArrowWalk w` at forward index `k ≤ w.length`. -/
theorem cyclicVert_roundTripArrowWalk_le {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) {k : ℕ} (hk : k ≤ w.length) :
    cyclicVert (net.roundTripArrowWalk w) k = w.getVert k :=
  (cyclicVert_roundTripArrowWalk_of_le net w (by omega)).trans (net.roundTripWalk_getVert_le w hk)

/-- Periodic vertex along `roundTripArrowWalk w` at return index `w.length + k` (`k ≤ w.length`).
-/
theorem cyclicVert_roundTripArrowWalk_add {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) {k : ℕ} (hk : k ≤ w.length) :
    cyclicVert (net.roundTripArrowWalk w) (w.length + k) = w.getVert (w.length - k) :=
  (cyclicVert_roundTripArrowWalk_of_le net w (by omega)).trans (net.roundTripWalk_getVert_add w hk)

/-- Forward step length along `roundTripArrowWalk w` at index `k < w.length`. -/
theorem cyclicStepLen_roundTripArrowWalk_lt {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) {k : ℕ} (hk : k < w.length) :
    cyclicStepLen net.toDigraphNetwork (net.roundTripArrowWalk w) k =
      net.edgeLen (w.getVert k) (w.getVert (k + 1)) := by
  have hpos : 0 < (net.roundTripArrowWalk w).length := by
    rw [net.roundTripArrowWalk_length]; omega
  simp only [cyclicStepLen_def, hpos, ↓reduceIte, net.toDigraphNetwork_arcLen]
  rw [cyclicVert_roundTripArrowWalk_le net w hk.le,
    cyclicVert_roundTripArrowWalk_le net w (Nat.succ_le_of_lt hk)]

/-- Return step length along `roundTripArrowWalk w` at index `w.length + k` (`k < w.length`). -/
theorem cyclicStepLen_roundTripArrowWalk_add_lt {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) {k : ℕ} (hk : k < w.length) :
    cyclicStepLen net.toDigraphNetwork (net.roundTripArrowWalk w) (w.length + k) =
      net.edgeLen (w.getVert (w.length - k - 1)) (w.getVert (w.length - k)) := by
  have hpos : 0 < (net.roundTripArrowWalk w).length := by
    rw [net.roundTripArrowWalk_length]; omega
  simp only [cyclicStepLen_def, hpos, ↓reduceIte, net.toDigraphNetwork_arcLen]
  rw [cyclicVert_roundTripArrowWalk_add net w hk.le,
    show w.length + k + 1 = w.length + (k + 1) by omega,
    cyclicVert_roundTripArrowWalk_add net w (Nat.succ_le_of_lt hk),
    show w.length - (k + 1) = w.length - k - 1 by omega, net.edgeLen_symm]

end RoundTripPeriodic

/-! ### Cut-family characterizations for cycle and walk traversability -/

section CutEquivalence

private lemma cyclicSegLen_add_split {V : Type*} (dnet : DigraphNetwork V) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) :
    cyclicSegLen dnet c a m + cyclicSegLen dnet c m b = cyclicSegLen dnet c a b := by
  rw [cyclicSegLen_def, cyclicSegLen_def, cyclicSegLen_def]
  exact Finset.sum_Ico_consecutive _ ham hmb

private lemma cyclicSegLen_add_length_eq {V : Type*} (dnet : DigraphNetwork V) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) {a b : ℕ} (hab : a ≤ b) :
    cyclicSegLen dnet c (a + c.length) (b + c.length) = cyclicSegLen dnet c a b := by
  have h1 := cyclicSegLen_congr_mod dnet c (Nat.add_mod_right a c.length) (b - a)
  simpa [show a + c.length + (b - a) = b + c.length by omega,
    show a + (b - a) = b by omega] using h1

private lemma exists_vert_eq_cyclicVert_of_mem {V : Type*} {Q : V → V → Type*} {o : V}
    {c : ArrowWalk Q o o} {v : V} (hv : v ∈ c.vertices) (hc : 0 < c.length) :
    ∃ r < c.length, cyclicVert c r = v := by
  obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp hv
  have hlenv : c.vertices.length = c.length + 1 := by
    rw [ArrowWalk.vertices, @Quiver.Path.vertices_length V ⟨Q⟩]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (hlenv ▸ hk)) with hlt | heq
  · exact ⟨k, hlt, by rw [cyclicVert_eq_getElem_of_lt c hlt hk, hvk]⟩
  · have hck : cyclicVert c c.length = c.vertices[k]'hk := by
      rw [cyclicVert_eq_getElem_of_le c le_rfl (by omega)]; simp [heq]
    have hc0 : cyclicVert c 0 = v := by
      calc cyclicVert c 0 = cyclicVert c (0 + c.length) := (cyclicVert_add_length c 0).symm
        _ = v := by simpa using hck.trans hvk
    exact ⟨0, hc, hc0⟩

private lemma b_trace_sub_eq_cyclicSegLen {V : Type*} (dnet : DigraphNetwork V) {o : V}
    {d : ℝ} {S : Set V} {c : ArrowWalk dnet.digraph.AdjHom o o} {b : ℕ → ℝ}
    (hstep : ∀ n,
      (cyclicVert c n ∈ S ∧ b (n + 1) = d - cyclicStepLen dnet c n) ∨
      (cyclicVert c n ∉ S ∧ b (n + 1) = b n - cyclicStepLen dnet c n))
    {r₀ s : ℕ} (hr₀s : r₀ ≤ s) (hr₀_mem : cyclicVert c r₀ ∈ S)
    (hno : ∀ k, r₀ < k → k ≤ s → cyclicVert c k ∉ S) :
    b (s + 1) = d - cyclicSegLen dnet c r₀ (s + 1) := by
  have hdiff : ∀ t, r₀ ≤ t → t ≤ s → b (t + 1) = d - cyclicSegLen dnet c r₀ (t + 1) := by
    intro t hrt hts
    induction t, hrt using Nat.le_induction with
    | base =>
      rcases hstep r₀ with ⟨_, hbr⟩ | ⟨hnot, _⟩
      · rw [hbr, cyclicSegLen_eq_add_succ dnet c le_rfl, cyclicSegLen_self, zero_add]
      · exact absurd hr₀_mem hnot
    | succ t hrt ih =>
      have ht_mem : cyclicVert c (t + 1) ∉ S := hno (t + 1) (by omega) hts
      rcases hstep (t + 1) with ⟨hmem, _⟩ | ⟨_, hbr⟩
      · exact absurd hmem ht_mem
      · rw [hbr, ih (by omega), cyclicSegLen_eq_add_succ dnet c (by omega : r₀ ≤ t + 1)]
        ring
  exact hdiff s hr₀s le_rfl

private lemma exists_last_station_backward {V : Type*} {dnet : DigraphNetwork V} {o : V}
    {S : Set V} {c : ArrowWalk dnet.digraph.AdjHom o o} (hc : 0 < c.length)
    (hne : ∃ v ∈ c.vertices, v ∈ S) (i : Fin c.length) :
    ∃ m < c.length,
      cyclicVert c (c.length + i.1 - m) ∈ S ∧
      ∀ k < m, cyclicVert c (c.length + i.1 - k) ∉ S := by
  classical
  obtain ⟨v, hv, hvS⟩ := hne
  obtain ⟨r, hr, rfl⟩ := exists_vert_eq_cyclicVert_of_mem hv hc
  let idx : ℕ := if r ≤ i.1 then i.1 - r else c.length + i.1 - r
  have hidx_lt : idx < c.length := by dsimp [idx]; split_ifs <;> omega
  have hidx_mem : cyclicVert c (c.length + i.1 - idx) ∈ S := by
    have hmod : (c.length + i.1 - idx) % c.length = r := by
      dsimp [idx]
      split_ifs with hri
      · rw [show c.length + i.1 - (i.1 - r) = r + c.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hr]
      · rw [show c.length + i.1 - (c.length + i.1 - r) = r by omega, Nat.mod_eq_of_lt hr]
    rwa [← cyclicVert_mod_length c (c.length + i.1 - idx), hmod]
  let good : Finset ℕ := (Finset.range c.length).filter
    fun k ↦ cyclicVert c (c.length + i.1 - k) ∈ S
  have hgood_ne : good.Nonempty :=
    ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx_lt, hidx_mem⟩⟩
  refine ⟨good.min' hgood_ne,
    Finset.mem_range.mp (Finset.mem_filter.mp (good.min'_mem hgood_ne)).1,
    (Finset.mem_filter.mp (good.min'_mem hgood_ne)).2, fun k hk hkS ↦ ?_⟩
  have hk_mem : k ∈ good := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_trans hk (Finset.mem_range.mp
      (Finset.mem_filter.mp (good.min'_mem hgood_ne)).1)), hkS⟩
  exact Nat.not_lt_of_ge (good.min'_le k hk_mem) hk

private noncomputable def periodicTraceFrom {V : Type*} (dnet : DigraphNetwork V) (d : ℝ)
    (S : Set V) {o : V} (c : ArrowWalk dnet.digraph.AdjHom o o) (n₀ : ℕ) : ℕ → ℝ
  | 0 => d
  | k + 1 => by
    classical
    exact (if cyclicVert c (n₀ + k) ∈ S then d else periodicTraceFrom dnet d S c n₀ k) -
      cyclicStepLen dnet c (n₀ + k)

private lemma periodicTraceFrom_succ_station {V : Type*} (dnet : DigraphNetwork V) (d : ℝ)
    (S : Set V) {o : V} (c : ArrowWalk dnet.digraph.AdjHom o o) (n₀ k : ℕ)
    (hmem : cyclicVert c (n₀ + k) ∈ S) :
    periodicTraceFrom dnet d S c n₀ (k + 1) = d - cyclicStepLen dnet c (n₀ + k) := by
  classical
  simp [periodicTraceFrom, hmem]

private lemma periodicTraceFrom_succ_nonstation {V : Type*} (dnet : DigraphNetwork V) (d : ℝ)
    (S : Set V) {o : V} (c : ArrowWalk dnet.digraph.AdjHom o o) (n₀ k : ℕ)
    (hnot : cyclicVert c (n₀ + k) ∉ S) :
    periodicTraceFrom dnet d S c n₀ (k + 1) =
      periodicTraceFrom dnet d S c n₀ k - cyclicStepLen dnet c (n₀ + k) := by
  classical
  simp [periodicTraceFrom, hnot]

private lemma periodicTraceFrom_add_length {V : Type*} (dnet : DigraphNetwork V) (d : ℝ)
    (S : Set V) {o : V} (c : ArrowWalk dnet.digraph.AdjHom o o) (n₀ : ℕ)
    (hn₀ : cyclicVert c n₀ ∈ S) :
    ∀ k, 1 ≤ k → periodicTraceFrom dnet d S c n₀ (k + c.length) =
      periodicTraceFrom dnet d S c n₀ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have hmem_add : cyclicVert c (n₀ + c.length) ∈ S := by rwa [cyclicVert_add_length]
    rw [show 1 + c.length = c.length + 1 by omega,
      periodicTraceFrom_succ_station dnet d S c n₀ c.length hmem_add,
      periodicTraceFrom_succ_station dnet d S c n₀ 0 (by simpa using hn₀)]
    simp
  | succ k hk ih =>
    have hvert : cyclicVert c (n₀ + (k + c.length)) = cyclicVert c (n₀ + k) := by
      rw [show n₀ + (k + c.length) = (n₀ + k) + c.length by omega, cyclicVert_add_length]
    have hlen : cyclicStepLen dnet c (n₀ + (k + c.length)) = cyclicStepLen dnet c (n₀ + k) := by
      rw [show n₀ + (k + c.length) = (n₀ + k) + c.length by omega, cyclicStepLen_add_length]
    rw [show k + 1 + c.length = (k + c.length) + 1 by omega]
    by_cases hmem : cyclicVert c (n₀ + k) ∈ S
    · rw [periodicTraceFrom_succ_station dnet d S c n₀ (k + c.length) (hvert.symm ▸ hmem),
        periodicTraceFrom_succ_station dnet d S c n₀ k hmem, hlen]
    · rw [periodicTraceFrom_succ_nonstation dnet d S c n₀ (k + c.length) (hvert.symm ▸ hmem),
        periodicTraceFrom_succ_nonstation dnet d S c n₀ k hmem, ih, hlen]

private lemma periodicTraceFrom_le_d {V : Type*} (dnet : DigraphNetwork V) (d : ℝ) (S : Set V)
    {o : V} (c : ArrowWalk dnet.digraph.AdjHom o o) (n₀ : ℕ) :
    ∀ k, periodicTraceFrom dnet d S c n₀ k ≤ d
  | 0 => le_rfl
  | k + 1 => by
    have ih := periodicTraceFrom_le_d dnet d S c n₀ k
    have hnn := cyclicStepLen_nonneg dnet c (n₀ + k)
    by_cases hmem : cyclicVert c (n₀ + k) ∈ S
    · rw [periodicTraceFrom_succ_station dnet d S c n₀ k hmem]; linarith
    · rw [periodicTraceFrom_succ_nonstation dnet d S c n₀ k hmem]; linarith

private lemma periodicTraceFrom_eq_d_sub_segLen {V : Type*} (dnet : DigraphNetwork V) (d : ℝ)
    (S : Set V) {o : V} (c : ArrowWalk dnet.digraph.AdjHom o o) (hc : 0 < c.length) (n₀ : ℕ)
    (hn₀ : cyclicVert c n₀ ∈ S) :
    ∀ k, 1 ≤ k → ∃ j < c.length, j < k ∧ cyclicVert c (n₀ + k - 1 - j) ∈ S ∧
      (∀ t < j, cyclicVert c (n₀ + k - 1 - t) ∉ S) ∧
      periodicTraceFrom dnet d S c n₀ k =
        d - cyclicSegLen dnet c (n₀ + k - 1 - j) (n₀ + k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨0, hc, Nat.zero_lt_one, by simpa using hn₀, fun _ ht ↦ by omega, ?_⟩
    rw [periodicTraceFrom_succ_station dnet d S c n₀ 0 (by simpa using hn₀), add_zero,
      show n₀ + 1 - 1 - 0 = n₀ by omega,
      cyclicSegLen_eq_add_succ dnet c le_rfl, cyclicSegLen_self, zero_add]
  | succ k hk ih =>
    by_cases hmem : cyclicVert c (n₀ + k) ∈ S
    · refine ⟨0, hc, by omega, by simpa using hmem, fun _ ht ↦ by omega, ?_⟩
      rw [periodicTraceFrom_succ_station dnet d S c n₀ k hmem,
        show n₀ + (k + 1) - 1 - 0 = n₀ + k by omega, show n₀ + (k + 1) = n₀ + k + 1 by omega,
        cyclicSegLen_eq_add_succ dnet c le_rfl, cyclicSegLen_self, zero_add]
    · obtain ⟨j, hjc, hjk, hjmem, hjmin, hbeq⟩ := ih
      have hj_succ_lt : j + 1 < c.length := by
        by_contra hge
        have hr_eq : n₀ + k = (n₀ + k - 1 - j) + c.length := by omega
        exact hmem (by rw [hr_eq, cyclicVert_add_length]; exact hjmem)
      refine ⟨j + 1, hj_succ_lt, by omega,
        by rwa [show n₀ + (k + 1) - 1 - (j + 1) = n₀ + k - 1 - j by omega], ?_, ?_⟩
      · intro t ht
        rcases eq_or_ne t 0 with rfl | _
        · simpa using hmem
        · rw [show n₀ + (k + 1) - 1 - t = n₀ + k - 1 - (t - 1) by omega]
          exact hjmin (t - 1) (by omega)
      · rw [periodicTraceFrom_succ_nonstation dnet d S c n₀ k hmem, hbeq,
          show n₀ + (k + 1) - 1 - (j + 1) = n₀ + k - 1 - j by omega,
          show n₀ + (k + 1) = n₀ + k + 1 by omega,
          cyclicSegLen_eq_add_succ dnet c (by omega : n₀ + k - 1 - j ≤ n₀ + k)]; ring

private lemma arrowWalk_eq_origin_of_length_zero {V : Type*} {Q : V → V → Type*} {o v : V}
    {c : ArrowWalk Q o o} (hc : c.length = 0) (hv : v ∈ c.vertices) : v = o := by
  have hlen1 : c.vertices.length = 1 := by simp [ArrowWalk.vertices, hc]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
  have hhead := @Quiver.Path.vertices_head? V ⟨Q⟩ o o c
  change c.vertices.head? = some o at hhead
  rw [ha] at hhead hv
  have hao : a = o := by simpa using hhead
  simpa [hao] using hv

private lemma isCycleTraversable_of_cycleCutFamily {V : Type*} (dnet : DigraphNetwork V)
    {d : ℝ} {S : Set V} {o : V} (c : ArrowWalk dnet.digraph.AdjHom o o) (hcpos : 0 < c.length)
    (hcut : ∀ T ∈ dnet.cycleCutFamily d c, ((T : Set V) ∩ S).Nonempty) :
    dnet.IsCycleTraversable d S c := by
  obtain ⟨_, hv₀T, _⟩ := hcut _ (mem_cycleCutFamily_iff.mpr (Or.inr ⟨hcpos, ⟨0, hcpos⟩, rfl⟩))
  obtain ⟨m₀, _, _, rfl⟩ := mem_cycleCut_iff.mp (Finset.mem_coe.mp hv₀T)
  let n₀ : ℕ := (c.length + 0 - m₀) % c.length
  have hn₀_lt : n₀ < c.length := Nat.mod_lt _ hcpos
  have hn₀_mem : cyclicVert c n₀ ∈ S := by rwa [cyclicVert_mod_length]
  let φ : ℕ → ℕ := fun n ↦ (n + (c.length - n₀)) % c.length
  have hφ_lt (n : ℕ) : φ n < c.length := Nat.mod_lt _ hcpos
  have hφ_mod (n : ℕ) : (n₀ + c.length + φ n) % c.length = n % c.length := by
    dsimp [φ]; rw [Nat.add_mod (n₀ + c.length), Nat.mod_mod, ← Nat.add_mod,
      show n₀ + c.length + (n + (c.length - n₀)) = n + c.length * 2 by omega,
      Nat.add_mul_mod_self_left]
  have hφ_vert (n : ℕ) : cyclicVert c (n₀ + c.length + φ n) = cyclicVert c n := by
    rw [← cyclicVert_mod_length c (n₀ + c.length + φ n), hφ_mod n, cyclicVert_mod_length]
  have hφ_stepLen (n : ℕ) :
      cyclicStepLen dnet c (n₀ + c.length + φ n) = cyclicStepLen dnet c n := by
    rw [← cyclicStepLen_mod_length dnet c (n₀ + c.length + φ n), hφ_mod n,
      cyclicStepLen_mod_length]
  have hφ_succ (n : ℕ) : (φ n + 1 < c.length ∧ φ (n + 1) = φ n + 1) ∨
      (φ n + 1 = c.length ∧ φ (n + 1) = 0) := by
    have h1 : φ (n + 1) = (φ n + 1) % c.length := by
      dsimp [φ]
      rw [show n + 1 + (c.length - n₀) = (n + (c.length - n₀)) + 1 by omega, Nat.mod_add_mod]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (hφ_lt n)) with htop | hwrap
    · rw [Nat.succ_eq_add_one] at htop; exact Or.inr ⟨htop, by rw [h1, htop, Nat.mod_self]⟩
    · exact Or.inl ⟨hwrap, by rw [h1, Nat.mod_eq_of_lt hwrap]⟩
  let b : ℕ → ℝ := fun n ↦ periodicTraceFrom dnet d S c n₀ (c.length + φ n)
  refine ⟨⟨cyclicVert c n₀, cyclicVert_mem_vertices c n₀, hn₀_mem⟩, b, fun n ↦ ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨j, _, _, _, hjmin, hbeq⟩ :=
      periodicTraceFrom_eq_d_sub_segLen dnet d S c hcpos n₀ hn₀_mem (c.length + φ n) (by omega)
    dsimp [b]; rw [hbeq]
    let d_end := n₀ + c.length + φ n
    have hd_end_eq : n₀ + (c.length + φ n) = d_end := by omega
    let i_idx : ℕ := (d_end - 1) % c.length
    obtain ⟨_, hv_i_cut, hv_i_S⟩ :=
      hcut _ (mem_cycleCutFamily_iff.mpr (Or.inr ⟨hcpos, ⟨i_idx, Nat.mod_lt _ hcpos⟩, rfl⟩))
    obtain ⟨m_i, _, hm_i_seg, rfl⟩ := mem_cycleCut_iff.mp (Finset.mem_coe.mp hv_i_cut)
    have hmod_m : (d_end - 1 - m_i) % c.length = (c.length + i_idx - m_i) % c.length := by
      have hdiv := Nat.div_add_mod (d_end - 1) c.length
      change c.length * ((d_end - 1) / c.length) + i_idx = d_end - 1 at hdiv
      have hdiff : d_end - 1 - m_i + c.length =
          (c.length + i_idx - m_i) + c.length * ((d_end - 1) / c.length) := by omega
      rw [← Nat.add_mod_right (d_end - 1 - m_i) c.length, hdiff, Nat.add_mul_mod_self_left]
    have hm_ge_j : j ≤ m_i := by
      by_contra hlt
      exact hjmin m_i (by omega) (by
        rw [hd_end_eq, ← cyclicVert_mod_length, hmod_m, cyclicVert_mod_length]; exact hv_i_S)
    have hcong := cyclicSegLen_congr_mod dnet c hmod_m (m_i + 1)
    rw [show d_end - 1 - m_i + (m_i + 1) = d_end by omega,
      show c.length + i_idx - m_i + (m_i + 1) = c.length + i_idx + 1 by omega] at hcong
    have hseg_le : cyclicSegLen dnet c (d_end - 1 - j) d_end ≤ d :=
      (cyclicSegLen_mono_left dnet c (by omega : d_end - 1 - m_i ≤ d_end - 1 - j)).trans
        (hcong.symm ▸ hm_i_seg)
    rw [← hd_end_eq] at hseg_le; linarith
  · exact periodicTraceFrom_le_d dnet d S c n₀ (c.length + φ n)
  · intro n
    have hb_succ : b (n + 1) = periodicTraceFrom dnet d S c n₀ ((c.length + φ n) + 1) := by
      rcases hφ_succ n with ⟨_, hsucc⟩ | ⟨hwrap, hzero⟩
      · dsimp [b]; rw [hsucc, add_assoc]
      · dsimp [b]; rw [hzero, add_zero,
          ← periodicTraceFrom_add_length dnet d S c n₀ hn₀_mem c.length hcpos,
          show c.length + φ n + 1 = c.length + c.length by omega]
    by_cases hmem : cyclicVert c n ∈ S
    · exact Or.inl ⟨hmem, by rw [hb_succ, periodicTraceFrom_succ_station dnet d S c n₀
        (c.length + φ n) (by rwa [← add_assoc, hφ_vert n]), ← add_assoc, hφ_stepLen n]⟩
    · exact Or.inr ⟨hmem, by rw [hb_succ, periodicTraceFrom_succ_nonstation dnet d S c n₀
        (c.length + φ n) (by rwa [← add_assoc, hφ_vert n]), ← add_assoc, hφ_stepLen n]⟩

/-- A closed directed walk `c` is repeatedly traversable with travel range `d ≥ 0` and station set
`S` if and only if every cut in `dnet.cycleCutFamily d c` intersects `S`. -/
theorem DigraphNetwork.isCycleTraversable_iff_forall_cycleCutFamily {V : Type*}
    (dnet : DigraphNetwork V) {d : ℝ} (hd : 0 ≤ d) {S : Set V} {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) :
    dnet.IsCycleTraversable d S c ↔
      ∀ T ∈ dnet.cycleCutFamily d c, ((T : Set V) ∩ S).Nonempty := by
  by_cases hc : c.length = 0
  · constructor
    · rintro ⟨⟨v, hv, hvS⟩, -⟩ T hT
      rcases arrowWalk_eq_origin_of_length_zero hc hv with rfl
      rcases mem_cycleCutFamily_iff.mp hT with ⟨_, rfl⟩ | ⟨hpos, -⟩
      · exact ⟨v, Finset.mem_coe.mpr (Finset.mem_singleton_self v), hvS⟩
      · omega
    · intro hcut
      obtain ⟨v, hvT, hvS⟩ := hcut {o} (mem_cycleCutFamily_iff.mpr (Or.inl ⟨hc, rfl⟩))
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hvT) with rfl
      refine ⟨⟨v, @Quiver.Path.start_mem_vertices V ⟨dnet.digraph.AdjHom⟩ v v c, hvS⟩,
        fun _ ↦ d, fun _ ↦ ⟨hd, le_rfl⟩, fun _ ↦ Or.inl ⟨?_, ?_⟩⟩
      · simp [cyclicVert_def, hc, hvS]
      · simp [cyclicStepLen_def, hc]
  · have hcpos : 0 < c.length := Nat.pos_of_ne_zero hc
    refine ⟨?_, isCycleTraversable_of_cycleCutFamily dnet c hcpos⟩
    rintro ⟨hne, b, hb_bd, hstep⟩ T hT
    rcases mem_cycleCutFamily_iff.mp hT with ⟨hc0, _⟩ | ⟨_, i, rfl⟩
    · exact absurd hc0 hc
    · obtain ⟨m, hm_lt, hm_mem, hm_min⟩ := exists_last_station_backward hcpos hne i
      have hbeq := b_trace_sub_eq_cyclicSegLen dnet hstep (s := c.length + i.1) (by omega) hm_mem
        fun k hlt _ ↦ by
          have := hm_min (c.length + i.1 - k) (by omega)
          rwa [show c.length + i.1 - (c.length + i.1 - k) = k by omega] at this
      have hseg_le : cyclicSegLen dnet c (c.length + i.1 - m) (c.length + i.1 + 1) ≤ d := by
        linarith [(hb_bd (c.length + i.1 + 1)).1]
      exact ⟨cyclicVert c (c.length + i.1 - m),
        Finset.mem_coe.mpr (mem_cycleCut_iff.mpr ⟨m, hm_lt, hseg_le, rfl⟩), hm_mem⟩

private lemma nonempty_inter_stationSupport_iff_one_le_sum {V : Type*} {T : Finset V}
    {x : V → ℝ} (hx : x ∈ binaryCube V) :
    ((T : Set V) ∩ stationSupport x).Nonempty ↔ 1 ≤ ∑ j ∈ T, x j := by
  classical
  have hx_nn (j : V) : 0 ≤ x j := (binaryCube_subset_unitBox V hx j).1
  constructor
  · rintro ⟨j, hjT, hjS⟩
    calc (1 : ℝ) = x j := ((mem_stationSupport_iff).mp hjS).symm
      _ ≤ ∑ k ∈ T, x k := Finset.single_le_sum (fun k _ ↦ hx_nn k) (Finset.mem_coe.mp hjT)
  · intro hsum
    by_contra hnot
    have hzero : ∀ j ∈ T, x j = 0 := fun j hjT ↦ (mem_binaryCube_iff.mp hx j).elim id fun h1 ↦
      False.elim (hnot ⟨j, Finset.mem_coe.mpr hjT, (mem_stationSupport_iff).mpr h1⟩)
    rw [Finset.sum_eq_zero hzero] at hsum; linarith

/-- Binary placement formulation of cycle traversability by `dnet.cycleCutFamily d c`. -/
theorem DigraphNetwork.isCycleTraversable_stationSupport_iff {V : Type*}
    (dnet : DigraphNetwork V) {d : ℝ} (hd : 0 ≤ d) {x : V → ℝ} (hx : x ∈ binaryCube V)
    {o : V} (c : ArrowWalk dnet.digraph.AdjHom o o) :
    dnet.IsCycleTraversable d (stationSupport x) c ↔
      ∀ T ∈ dnet.cycleCutFamily d c, 1 ≤ ∑ j ∈ T, x j := by
  rw [dnet.isCycleTraversable_iff_forall_cycleCutFamily hd c]
  exact forall₂_congr fun _ _ ↦ nonempty_inter_stationSupport_iff_one_le_sum hx

/-- Symmetric round-trip walk traversability characterized by `net.walkCutFamily d w`. -/
theorem Network.isWalkTraversable_iff_forall_walkCutFamily {V : Type*} (net : Network V)
    {d : ℝ} (hd : 0 ≤ d) {S : Set V} {o dest : V} (w : net.graph.Walk o dest) :
    net.IsWalkTraversable d S w ↔
      ∀ T ∈ net.walkCutFamily d w, ((T : Set V) ∩ S).Nonempty := by
  simp only [Network.isWalkTraversable_iff, Network.mem_walkCutFamily_iff]
  exact net.toDigraphNetwork.isCycleTraversable_iff_forall_cycleCutFamily hd _

/-- Binary placement formulation of symmetric walk traversability by `net.walkCutFamily d w`. -/
theorem Network.isWalkTraversable_stationSupport_iff {V : Type*} (net : Network V)
    {d : ℝ} (hd : 0 ≤ d) {x : V → ℝ} (hx : x ∈ binaryCube V) {o dest : V}
    (w : net.graph.Walk o dest) :
    net.IsWalkTraversable d (stationSupport x) w ↔
      ∀ T ∈ net.walkCutFamily d w, 1 ≤ ∑ j ∈ T, x j := by
  rw [net.isWalkTraversable_iff_forall_walkCutFamily hd w]
  exact forall₂_congr fun _ _ ↦ nonempty_inter_stationSupport_iff_one_le_sum hx

end CutEquivalence

/-! ### Arslan–Yıldız–Karaşan half-battery equivalence -/

section HalfBattery

private def walkSegLen {V : Type*} (net : Network V) {o dest : V} (w : net.graph.Walk o dest)
    (a b : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico a b, net.edgeLen (w.getVert r) (w.getVert (r + 1))

private lemma walkSegLen_mono_sub {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    walkSegLen net w a₂ b₂ ≤ walkSegLen net w a₁ b₁ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico ha hb)
    fun _ _ _ ↦ net.edgeLen_nonneg

private lemma walkSegLen_eq_cyclicSegLen_forward {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) {a b : ℕ} (hb : b ≤ w.length) :
    walkSegLen net w a b = cyclicSegLen net.toDigraphNetwork (net.roundTripArrowWalk w) a b := by
  rw [walkSegLen, cyclicSegLen_def]
  exact Finset.sum_congr rfl fun r hr ↦ (cyclicStepLen_roundTripArrowWalk_lt net w
    (lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 hb)).symm

private lemma walkSegLen_eq_cyclicSegLen_return {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) :
    walkSegLen net w (w.length - b) (w.length - a) =
      cyclicSegLen net.toDigraphNetwork (net.roundTripArrowWalk w)
        (w.length + a) (w.length + b) := by
  rw [walkSegLen, cyclicSegLen_def]
  refine Finset.sum_bij (fun r _ ↦ w.length + (w.length - r - 1))
    (fun r hr ↦ by rw [Finset.mem_Ico] at hr ⊢; omega)
    (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Ico] at hr₁ hr₂; omega)
    (fun s hs ↦ by
      rw [Finset.mem_Ico] at hs
      exact ⟨w.length - (s - w.length) - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun r hr ↦ by
      rw [Finset.mem_Ico] at hr
      rw [cyclicStepLen_roundTripArrowWalk_add_lt net w (by omega),
        show w.length - (w.length - r - 1) - 1 = r by omega,
        show w.length - (w.length - r - 1) = r + 1 by omega])

private lemma walkSegLen_eq_cyclicSegLen_return_zero {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) {b : ℕ} (hb : b ≤ w.length) :
    walkSegLen net w (w.length - b) w.length =
      cyclicSegLen net.toDigraphNetwork (net.roundTripArrowWalk w) w.length (w.length + b) := by
  simpa using walkSegLen_eq_cyclicSegLen_return net w (Nat.zero_le b) hb

private lemma halfBatteryLevel_before_first {V : Type*} (net : Network V) (d : ℝ) (S : Set V)
    {o dest : V} (w : net.graph.Walk o dest) {k₀ : ℕ}
    (hno : ∀ t < k₀, w.getVert t ∉ S) :
    ∀ k ≤ k₀, halfBatteryLevel net d S w k = d / 2 - walkSegLen net w 0 k := by
  intro k hk
  induction k with
  | zero => simp [walkSegLen]
  | succ k ih =>
    rw [halfBatteryLevel_succ_of_notMem net d S w (hno k (by omega)), ih (by omega),
      walkSegLen, walkSegLen, Finset.sum_Ico_succ_top (Nat.zero_le k)]
    ring

private lemma halfBatteryLevel_after_station {V : Type*} (net : Network V) (d : ℝ) (S : Set V)
    {o dest : V} (w : net.graph.Walk o dest) {a k : ℕ} (ha : w.getVert a ∈ S) (hak : a < k)
    (hno : ∀ t, a < t → t < k → w.getVert t ∉ S) :
    halfBatteryLevel net d S w k = d - walkSegLen net w a k := by
  have hk_step : ∀ m, a + 1 ≤ m → m ≤ k →
      halfBatteryLevel net d S w m = d - walkSegLen net w a m := by
    intro m ham hmk
    induction m, ham using Nat.le_induction with
    | base =>
      rw [halfBatteryLevel_succ_of_mem net d S w ha, walkSegLen,
        Finset.sum_Ico_succ_top (le_refl a), Finset.Ico_self, Finset.sum_empty, zero_add]
    | succ m ham ih =>
      rw [halfBatteryLevel_succ_of_notMem net d S w (hno m (by omega) hmk), ih (by omega),
        walkSegLen, walkSegLen, Finset.sum_Ico_succ_top (by omega : a ≤ m)]
      ring
  exact hk_step k hak le_rfl

private lemma halfBatteryLevel_last_station {V : Type*} (net : Network V) (d : ℝ) (S : Set V)
    {o dest : V} (w : net.graph.Walk o dest) (n : ℕ) :
    ((∀ t < n, w.getVert t ∉ S) ∧ halfBatteryLevel net d S w n = d / 2 - walkSegLen net w 0 n) ∨
    (∃ a < n, w.getVert a ∈ S ∧ (∀ t, a < t → t < n → w.getVert t ∉ S) ∧
      halfBatteryLevel net d S w n = d - walkSegLen net w a n) := by
  classical
  let pre : Finset ℕ := (Finset.range n).filter fun a ↦ w.getVert a ∈ S
  by_cases hpre : pre.Nonempty
  · let a := pre.max' hpre
    have ha_mem := pre.max'_mem hpre
    have ha_lt := Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1
    have ha_S : w.getVert a ∈ S := (Finset.mem_filter.mp ha_mem).2
    have hno : ∀ t, a < t → t < n → w.getVert t ∉ S := fun t hat htn htS ↦
      Nat.not_lt_of_ge (pre.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htn, htS⟩)) hat
    exact Or.inr ⟨a, ha_lt, ha_S, hno, halfBatteryLevel_after_station net d S w ha_S ha_lt hno⟩
  · have hno : ∀ t < n, w.getVert t ∉ S := fun t htn htS ↦
      hpre ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htn, htS⟩⟩
    exact Or.inl ⟨hno, halfBatteryLevel_before_first net d S w hno n le_rfl⟩

private lemma exists_station_bounds {V : Type*} {G : SimpleGraph V} {o dest : V}
    (w : G.Walk o dest) {S : Set V} (hne : ∃ v ∈ w.support, v ∈ S) :
    ∃ k₀ k₁ : ℕ, k₀ ≤ k₁ ∧ k₁ ≤ w.length ∧ w.getVert k₀ ∈ S ∧ w.getVert k₁ ∈ S ∧
      (∀ t < k₀, w.getVert t ∉ S) ∧ (∀ t, k₁ < t → t ≤ w.length → w.getVert t ∉ S) := by
  classical
  obtain ⟨v, hv, hvS⟩ := hne
  obtain ⟨kex, hkex_b, hvk⟩ := List.mem_iff_getElem.mp hv
  have hkex_le : kex ≤ w.length := by rw [SimpleGraph.Walk.length_support] at hkex_b; omega
  let stAll : Finset ℕ := (Finset.range (w.length + 1)).filter fun k ↦ w.getVert k ∈ S
  have hst_ne : stAll.Nonempty := ⟨kex, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by rwa [w.getVert_eq_support_getElem hkex_le, hvk]⟩⟩
  have hk₀₁ : stAll.min' hst_ne ≤ stAll.max' hst_ne := stAll.min'_le _ (stAll.max'_mem hst_ne)
  have hk₁_le : stAll.max' hst_ne ≤ w.length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (stAll.max'_mem hst_ne)).1)
  refine ⟨stAll.min' hst_ne, stAll.max' hst_ne, hk₀₁, hk₁_le,
    (Finset.mem_filter.mp (stAll.min'_mem hst_ne)).2,
    (Finset.mem_filter.mp (stAll.max'_mem hst_ne)).2,
    fun t ht htS ↦ Nat.not_lt_of_ge (stAll.min'_le t (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), htS⟩)) ht,
    fun t ht1 htl htS ↦ Nat.not_lt_of_ge (stAll.le_max' t (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), htS⟩)) ht1⟩

private lemma cyclicSegLen_return_to_fwd {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) {k m : ℕ} (hk : k ≤ w.length) (hm : m ≤ w.length) :
    cyclicSegLen net.toDigraphNetwork (net.roundTripArrowWalk w)
      (w.length + (w.length - k)) ((net.roundTripArrowWalk w).length + m) =
      walkSegLen net w 0 k + walkSegLen net w 0 m := by
  have hcl : (net.roundTripArrowWalk w).length = 2 * w.length := net.roundTripArrowWalk_length w
  rw [← cyclicSegLen_add_split net.toDigraphNetwork (net.roundTripArrowWalk w)
      (by omega : w.length + (w.length - k) ≤ (net.roundTripArrowWalk w).length)
      (by omega : (net.roundTripArrowWalk w).length ≤ (net.roundTripArrowWalk w).length + m)]
  have hret : cyclicSegLen net.toDigraphNetwork (net.roundTripArrowWalk w)
      (w.length + (w.length - k)) (net.roundTripArrowWalk w).length = walkSegLen net w 0 k := by
    rw [show (net.roundTripArrowWalk w).length = w.length + w.length by omega,
      ← walkSegLen_eq_cyclicSegLen_return net w (by omega : w.length - k ≤ w.length) le_rfl,
      Nat.sub_self, show w.length - (w.length - k) = k by omega]
  have hfwd : cyclicSegLen net.toDigraphNetwork (net.roundTripArrowWalk w)
      (net.roundTripArrowWalk w).length ((net.roundTripArrowWalk w).length + m) =
      walkSegLen net w 0 m := by
    have h1 : cyclicSegLen net.toDigraphNetwork (net.roundTripArrowWalk w)
        (0 + (net.roundTripArrowWalk w).length) (m + (net.roundTripArrowWalk w).length) =
        walkSegLen net w 0 m :=
      (cyclicSegLen_add_length_eq net.toDigraphNetwork _ (Nat.zero_le m)).trans
        (walkSegLen_eq_cyclicSegLen_forward net w hm).symm
    rwa [Nat.zero_add, Nat.add_comm m] at h1
  rw [hret, hfwd]

private lemma isWalkHalfBattery_of_cycleTraversable {V : Type*} (net : Network V) {d : ℝ}
    {S : Set V} {o dest : V} (w : net.graph.Walk o dest) (hw : 0 < w.length)
    (htr : net.IsWalkTraversable d S w) :
    net.IsWalkHalfBatteryTraversable d S w := by
  classical
  have hcl : (net.roundTripArrowWalk w).length = 2 * w.length := net.roundTripArrowWalk_length w
  obtain ⟨⟨v, hv, hvS⟩, b, hb_bd, hstep⟩ :=
    DigraphNetwork.isCycleTraversable_iff.mp (Network.isWalkTraversable_iff.mp htr)
  have hsup_w : ∃ u ∈ w.support, u ∈ S := by
    rw [net.roundTripArrowWalk_vertices, SimpleGraph.Walk.support_append] at hv
    rcases List.mem_append.mp hv with hm | hm
    · exact ⟨v, hm, hvS⟩
    · exact ⟨v, List.mem_reverse.mp (SimpleGraph.Walk.support_reverse w ▸ List.mem_of_mem_tail hm),
        hvS⟩
  obtain ⟨k₀, k₁, hk₀₁, hk₁_le, hk₀_S, hk₁_S, hk₀_min, hk₁_max⟩ := exists_station_bounds w hsup_w
  have hk₀_le : k₀ ≤ w.length := le_trans hk₀₁ hk₁_le
  have hturn₀ : walkSegLen net w 0 k₀ ≤ d / 2 := by
    rcases Nat.eq_zero_or_pos k₀ with rfl | _
    · simp [walkSegLen]; linarith [(hb_bd 0).1, (hb_bd 0).2]
    · let r₀ := (net.roundTripArrowWalk w).length - k₀
      let s := (net.roundTripArrowWalk w).length + k₀ - 1
      have hr₀_mem : cyclicVert (net.roundTripArrowWalk w) r₀ ∈ S := by
        rw [show r₀ = w.length + (w.length - k₀) by omega,
          cyclicVert_roundTripArrowWalk_add net w (by omega),
          show w.length - (w.length - k₀) = k₀ by omega]; exact hk₀_S
      have hno_turn : ∀ t, r₀ < t → t ≤ s → cyclicVert (net.roundTripArrowWalk w) t ∉ S :=
        fun t _ _ ↦ by
        by_cases hle_c : t < (net.roundTripArrowWalk w).length
        · rw [show t = w.length + (t - w.length) by omega,
            cyclicVert_roundTripArrowWalk_add net w (by omega)]; exact hk₀_min _ (by omega)
        · rw [show t = (t - (net.roundTripArrowWalk w).length) +
              (net.roundTripArrowWalk w).length by omega,
            cyclicVert_add_length, cyclicVert_roundTripArrowWalk_le net w (by omega)]
          exact hk₀_min _ (by omega)
      have hbeq := b_trace_sub_eq_cyclicSegLen net.toDigraphNetwork hstep
        (s := s) (by omega) hr₀_mem hno_turn
      have hseg_eq : cyclicSegLen net.toDigraphNetwork (net.roundTripArrowWalk w) r₀ (s + 1) =
          2 * walkSegLen net w 0 k₀ := by
        rw [show r₀ = w.length + (w.length - k₀) by omega,
          show s + 1 = (net.roundTripArrowWalk w).length + k₀ by omega,
          cyclicSegLen_return_to_fwd net w hk₀_le hk₀_le]; ring
      linarith [(hb_bd (s + 1)).1]
  have hturn₁ : walkSegLen net w k₁ w.length ≤ d / 2 := by
    rcases eq_or_lt_of_le hk₁_le with heq | _
    · rw [heq, walkSegLen, Finset.Ico_self, Finset.sum_empty]; linarith [(hb_bd 0).1, (hb_bd 0).2]
    · let s := 2 * w.length - k₁ - 1
      have hr₁_mem : cyclicVert (net.roundTripArrowWalk w) k₁ ∈ S := by
        rw [cyclicVert_roundTripArrowWalk_le net w hk₁_le]; exact hk₁_S
      have hno_turn : ∀ t, k₁ < t → t ≤ s → cyclicVert (net.roundTripArrowWalk w) t ∉ S :=
        fun t hkt _ ↦ by
        by_cases hle_w : t ≤ w.length
        · rw [cyclicVert_roundTripArrowWalk_le net w hle_w]; exact hk₁_max t hkt hle_w
        · rw [show t = w.length + (t - w.length) by omega,
            cyclicVert_roundTripArrowWalk_add net w (by omega)]
          exact hk₁_max _ (by omega) (by omega)
      have hbeq := b_trace_sub_eq_cyclicSegLen net.toDigraphNetwork hstep
        (s := s) (by omega) hr₁_mem hno_turn
      have hseg_eq : cyclicSegLen net.toDigraphNetwork (net.roundTripArrowWalk w) k₁ (s + 1) =
          2 * walkSegLen net w k₁ w.length := by
        rw [show s + 1 = w.length + (w.length - k₁) by omega,
          ← cyclicSegLen_add_split net.toDigraphNetwork _ hk₁_le (by omega : w.length ≤ _),
          ← walkSegLen_eq_cyclicSegLen_forward net w le_rfl,
          ← walkSegLen_eq_cyclicSegLen_return_zero net w (by omega : w.length - k₁ ≤ w.length),
          show w.length - (w.length - k₁) = k₁ by omega]; ring
      linarith [(hb_bd (s + 1)).1]
  have hnn_hb : ∀ n ≤ w.length, 0 ≤ halfBatteryLevel net d S w n := fun n hn ↦ by
    rcases halfBatteryLevel_last_station net d S w n with
        ⟨hno₀, h0⟩ | ⟨a, _, ha_S, hno_a, ha⟩
    · have hn_le : n ≤ k₀ := by by_contra hlt; exact hno₀ k₀ (by omega) hk₀_S
      rw [h0]; linarith [walkSegLen_mono_sub net w (le_refl 0) hn_le]
    · rw [ha]
      have hbeq := b_trace_sub_eq_cyclicSegLen net.toDigraphNetwork hstep (r₀ := a) (s := n - 1)
        (by omega) (by rw [cyclicVert_roundTripArrowWalk_le net w (by omega)]; exact ha_S)
        fun t hat _ ↦ by
          rw [cyclicVert_roundTripArrowWalk_le net w (by omega)]; exact hno_a t hat (by omega)
      rw [show n - 1 + 1 = n by omega] at hbeq
      rw [walkSegLen_eq_cyclicSegLen_forward net w hn]
      linarith [(hb_bd n).1]
  refine (Network.isWalkHalfBatteryTraversable_iff).mpr ⟨hsup_w, hnn_hb, ?_⟩
  by_cases hdest : dest ∈ S
  · exact Or.inl ⟨hdest, by linarith [(hb_bd 0).1, (hb_bd 0).2]⟩
  · refine Or.inr ⟨hdest, ?_⟩
    have hk₁_lt : k₁ < w.length := lt_of_le_of_ne hk₁_le fun heq ↦
      hdest (by simpa [heq, SimpleGraph.Walk.getVert_length] using hk₁_S)
    rw [halfBatteryLevel_after_station net d S w hk₁_S hk₁_lt
      (fun t h1 h2 ↦ hk₁_max t h1 h2.le)]
    linarith

private lemma cycleCut_nonempty_fwd {V : Type*} (net : Network V) {d : ℝ} {S : Set V} {o dest : V}
    (w : net.graph.Walk o dest) (hnn_hb : ∀ n ≤ w.length, 0 ≤ halfBatteryLevel net d S w n)
    {k₀ : ℕ} (hk₀_le : k₀ ≤ w.length) (hk₀_S : w.getVert k₀ ∈ S)
    (hturn₀ : walkSegLen net w 0 k₀ ≤ d / 2) (i : Fin (net.roundTripArrowWalk w).length)
    (hfwd : i.1 < w.length) :
    ((cycleCut net.toDigraphNetwork d (net.roundTripArrowWalk w) i : Set V) ∩ S).Nonempty := by
  classical
  have hcl : (net.roundTripArrowWalk w).length = 2 * w.length := net.roundTripArrowWalk_length w
  obtain ⟨n, hn_lt⟩ := i; dsimp only at hfwd
  rcases halfBatteryLevel_last_station net d S w (n + 1) with
      ⟨hno, _⟩ | ⟨j, hj_lt, hj_S, _, hj_eq⟩
  · have hk₀_gt : n < k₀ := by by_contra hle; exact hno k₀ (by omega) hk₀_S
    refine ⟨w.getVert k₀, Finset.mem_coe.mpr (mem_cycleCut_iff.mpr ⟨n + k₀, by omega, ?_, ?_⟩),
      hk₀_S⟩
    · have hsub1 := walkSegLen_mono_sub net w (le_refl 0) (by omega : n + 1 ≤ k₀)
      rw [show (net.roundTripArrowWalk w).length + n - (n + k₀) =
          w.length + (w.length - k₀) by omega,
        show (net.roundTripArrowWalk w).length + n + 1 =
          (net.roundTripArrowWalk w).length + (n + 1) by omega,
        cyclicSegLen_return_to_fwd net w hk₀_le (by omega)]
      linarith
    · rw [show (net.roundTripArrowWalk w).length + n - (n + k₀) =
          w.length + (w.length - k₀) by omega,
        cyclicVert_roundTripArrowWalk_add net w (by omega),
        show w.length - (w.length - k₀) = k₀ by omega]
  · have hlvl := hnn_hb (n + 1) (by omega)
    rw [hj_eq] at hlvl
    refine ⟨w.getVert j, Finset.mem_coe.mpr (mem_cycleCut_iff.mpr ⟨n - j, by omega, ?_, ?_⟩),
      hj_S⟩
    · rw [show (net.roundTripArrowWalk w).length + n - (n - j) =
          j + (net.roundTripArrowWalk w).length by omega,
        show (net.roundTripArrowWalk w).length + n + 1 =
          (n + 1) + (net.roundTripArrowWalk w).length by omega,
        cyclicSegLen_add_length_eq net.toDigraphNetwork _ (by omega : j ≤ n + 1),
        ← walkSegLen_eq_cyclicSegLen_forward net w (by omega)]
      linarith
    · rw [show (net.roundTripArrowWalk w).length + n - (n - j) =
          j + (net.roundTripArrowWalk w).length by omega,
        cyclicVert_add_length, cyclicVert_roundTripArrowWalk_le net w (by omega)]

private lemma cycleCut_nonempty_ret {V : Type*} (net : Network V) {d : ℝ} {S : Set V} {o dest : V}
    (w : net.graph.Walk o dest) (hnn_hb : ∀ n ≤ w.length, 0 ≤ halfBatteryLevel net d S w n)
    {k₁ : ℕ} (hk₁_le : k₁ ≤ w.length) (hk₁_S : w.getVert k₁ ∈ S)
    (hturn₁ : walkSegLen net w k₁ w.length ≤ d / 2) (i : Fin (net.roundTripArrowWalk w).length)
    (hret_idx : w.length ≤ i.1) :
    ((cycleCut net.toDigraphNetwork d (net.roundTripArrowWalk w) i : Set V) ∩ S).Nonempty := by
  classical
  have hcl : (net.roundTripArrowWalk w).length = 2 * w.length := net.roundTripArrowWalk_length w
  obtain ⟨n, hn_lt⟩ := i; dsimp only at hret_idx; rw [hcl] at hn_lt
  let r := n - w.length
  have hr_lt : r < w.length := by omega
  let stRet : Finset ℕ := (Finset.Icc (w.length - r) w.length).filter fun k ↦ w.getVert k ∈ S
  by_cases hret : stRet.Nonempty
  · let k := stRet.min' hret
    have hk_mem := stRet.min'_mem hret
    have hk_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1
    have hk_S : w.getVert k ∈ S := (Finset.mem_filter.mp hk_mem).2
    have hk_min : ∀ t, w.length - r ≤ t → t < k → w.getVert t ∉ S := fun t hwt htk htS ↦
      Nat.not_lt_of_ge (stRet.min'_le t (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hwt, by omega⟩, htS⟩)) htk
    have hseg_ret_le : walkSegLen net w (w.length - r - 1) k ≤ d := by
      have hlvl := hnn_hb k hk_icc.2
      have hd0 : 0 ≤ d := by linarith [hnn_hb 0 (Nat.zero_le _), halfBatteryLevel_zero net d S w]
      rcases halfBatteryLevel_last_station net d S w k with
          ⟨_, h0⟩ | ⟨a, ha_lt, _, _, ha_eq⟩
      · rw [h0] at hlvl
        linarith [walkSegLen_mono_sub net w (Nat.zero_le (w.length - r - 1)) (le_refl k)]
      · have ha_le : a ≤ w.length - r - 1 := by by_contra hgt; exact hk_min a (by omega) ha_lt ‹_›
        rw [ha_eq] at hlvl; linarith [walkSegLen_mono_sub net w ha_le (le_refl k)]
    let m := k - (w.length - r)
    refine ⟨w.getVert k, Finset.mem_coe.mpr (mem_cycleCut_iff.mpr ⟨m, by omega, ?_, ?_⟩), hk_S⟩
    · rw [show (net.roundTripArrowWalk w).length + n - m =
          w.length + (w.length - k) + (net.roundTripArrowWalk w).length by omega,
        show (net.roundTripArrowWalk w).length + n + 1 =
          w.length + (r + 1) + (net.roundTripArrowWalk w).length by omega,
        cyclicSegLen_add_length_eq net.toDigraphNetwork _ (by omega),
        ← walkSegLen_eq_cyclicSegLen_return net w (by omega : w.length - k ≤ r + 1) (by omega),
        show w.length - (w.length - k) = k by omega,
        show w.length - (r + 1) = w.length - r - 1 by omega]
      exact hseg_ret_le
    · rw [show (net.roundTripArrowWalk w).length + n - m =
          w.length + (w.length - k) + (net.roundTripArrowWalk w).length by omega,
        cyclicVert_add_length, cyclicVert_roundTripArrowWalk_add net w (by omega),
        show w.length - (w.length - k) = k by omega]
  · have hk₁_lt : k₁ < w.length - r := by
      by_contra hge
      exact hret ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk₁_le⟩, hk₁_S⟩⟩
    let m := r + (w.length - k₁)
    refine ⟨w.getVert k₁, Finset.mem_coe.mpr (mem_cycleCut_iff.mpr ⟨m, by omega, ?_, ?_⟩), hk₁_S⟩
    · dsimp only
      rw [show (net.roundTripArrowWalk w).length + n - m =
          k₁ + (net.roundTripArrowWalk w).length by omega]
      have hmid : cyclicSegLen net.toDigraphNetwork (net.roundTripArrowWalk w)
          (w.length + (net.roundTripArrowWalk w).length)
          ((net.roundTripArrowWalk w).length + n + 1) =
          walkSegLen net w (w.length - r - 1) w.length := by
        rw [show (net.roundTripArrowWalk w).length + n + 1 =
            w.length + (r + 1) + (net.roundTripArrowWalk w).length by omega,
          cyclicSegLen_add_length_eq net.toDigraphNetwork _ (by omega),
          ← walkSegLen_eq_cyclicSegLen_return_zero net w (by omega : r + 1 ≤ w.length),
          show w.length - (r + 1) = w.length - r - 1 by omega]
      rw [← cyclicSegLen_add_split net.toDigraphNetwork _
          (m := w.length + (net.roundTripArrowWalk w).length) (by omega) (by omega),
        cyclicSegLen_add_length_eq net.toDigraphNetwork _ hk₁_le,
        ← walkSegLen_eq_cyclicSegLen_forward net w le_rfl, hmid]
      linarith [walkSegLen_mono_sub net w (by omega : k₁ ≤ w.length - r - 1) (le_refl w.length)]
    · rw [show (net.roundTripArrowWalk w).length + n - m =
          k₁ + (net.roundTripArrowWalk w).length by omega,
        cyclicVert_add_length, cyclicVert_roundTripArrowWalk_le net w hk₁_le]

private lemma cycleCut_nonempty_of_isWalkHalfBattery {V : Type*} (net : Network V) {d : ℝ}
    {S : Set V} {o dest : V} (w : net.graph.Walk o dest) (hw : 0 < w.length)
    (hhb : net.IsWalkHalfBatteryTraversable d S w) :
    ∀ T ∈ net.walkCutFamily d w, ((T : Set V) ∩ S).Nonempty := by
  classical
  obtain ⟨hsup, hnn_hb, hdest_cond⟩ := (Network.isWalkHalfBatteryTraversable_iff).mp hhb
  have hcl : (net.roundTripArrowWalk w).length = 2 * w.length := net.roundTripArrowWalk_length w
  obtain ⟨k₀, k₁, hk₀₁, hk₁_le, hk₀_S, hk₁_S, hk₀_min, hk₁_max⟩ := exists_station_bounds w hsup
  have hk₀_le : k₀ ≤ w.length := le_trans hk₀₁ hk₁_le
  have hturn₀ : walkSegLen net w 0 k₀ ≤ d / 2 := by
    by_cases hk0 : k₀ = 0
    · rw [hk0, walkSegLen, Finset.Ico_self, Finset.sum_empty]
      linarith [hnn_hb 0 (Nat.zero_le _), halfBatteryLevel_zero net d S w]
    · have hlvl := hnn_hb k₀ hk₀_le
      rw [halfBatteryLevel_before_first net d S w hk₀_min k₀ le_rfl] at hlvl; linarith
  have hturn₁ : walkSegLen net w k₁ w.length ≤ d / 2 := by
    rcases hdest_cond with ⟨hdest, _⟩ | ⟨hdest, hhalf⟩
    · have hk₁_eq : k₁ = w.length := by
        by_contra hlt
        exact hk₁_max w.length (by omega) le_rfl
          (by simpa [SimpleGraph.Walk.getVert_length] using hdest)
      rw [hk₁_eq, walkSegLen, Finset.Ico_self, Finset.sum_empty]
      linarith [hnn_hb 0 (Nat.zero_le _), halfBatteryLevel_zero net d S w]
    · have hk₁_lt : k₁ < w.length := lt_of_le_of_ne hk₁_le fun heq ↦
        hdest (by simpa [heq, SimpleGraph.Walk.getVert_length] using hk₁_S)
      rw [halfBatteryLevel_after_station net d S w hk₁_S hk₁_lt
        (fun t h1 h2 ↦ hk₁_max t h1 h2.le)] at hhalf
      linarith
  intro T hT
  rw [Network.mem_walkCutFamily_iff, mem_cycleCutFamily_iff] at hT
  rcases hT with ⟨hc0, _⟩ | ⟨_, i, rfl⟩
  · omega
  · by_cases hfwd : i.1 < w.length
    · exact cycleCut_nonempty_fwd net w hnn_hb hk₀_le hk₀_S hturn₀ i hfwd
    · exact cycleCut_nonempty_ret net w hnn_hb hk₁_le hk₁_S hturn₁ i (by omega)

/-- Equivalence of symmetric round-trip traversability (`IsWalkTraversable`) and one-way
50%-battery traversability (`IsWalkHalfBatteryTraversable`, Arslan et al. 2014). -/
theorem Network.isWalkTraversable_iff_isWalkHalfBatteryTraversable {V : Type*} (net : Network V)
    (d : ℝ) (S : Set V) {o dest : V} (w : net.graph.Walk o dest) :
    net.IsWalkTraversable d S w ↔ net.IsWalkHalfBatteryTraversable d S w := by
  classical
  by_cases hd : 0 ≤ d
  · by_cases hw0 : w.length = 0
    · cases w with
      | nil =>
        have hc0 : (net.roundTripArrowWalk (.nil : net.graph.Walk o o)).length = 0 := by
          rw [net.roundTripArrowWalk_length]; simp
        rw [net.isWalkTraversable_iff_forall_walkCutFamily hd,
          Network.isWalkHalfBatteryTraversable_iff]
        constructor
        · intro hcut
          obtain ⟨v, hv1, hv2⟩ := hcut {o}
            (by rw [Network.mem_walkCutFamily_iff, mem_cycleCutFamily_iff]; exact Or.inl ⟨hc0, rfl⟩)
          have hvo : v = o := Finset.mem_singleton.mp (Finset.mem_coe.mp hv1)
          have hoS : o ∈ S := hvo ▸ hv2
          refine ⟨⟨o, SimpleGraph.Walk.start_mem_support _, hoS⟩, fun n hn ↦ ?_,
            Or.inl ⟨hoS, by linarith⟩⟩
          have hn0 : n = 0 := by simpa using hn
          subst hn0; simp [halfBatteryLevel_zero]; linarith
        · rintro ⟨⟨v, hv, hvS⟩, -⟩ T hT
          rcases (by simpa using hv : v = o) with rfl
          rw [Network.mem_walkCutFamily_iff, mem_cycleCutFamily_iff] at hT
          rcases hT with ⟨_, rfl⟩ | ⟨hpos, -⟩
          · exact ⟨v, Finset.mem_coe.mpr (Finset.mem_singleton_self v), hvS⟩
          · omega
      | cons _ _ => simp at hw0
    · have hwpos : 0 < w.length := Nat.pos_of_ne_zero hw0
      refine ⟨isWalkHalfBattery_of_cycleTraversable net w hwpos, fun hhb ↦ ?_⟩
      exact (net.isWalkTraversable_iff_forall_walkCutFamily hd w).mpr
        (cycleCut_nonempty_of_isWalkHalfBattery net w hwpos hhb)
  · constructor
    · rintro ⟨-, b, hb, -⟩; exact absurd ((hb 0).1.trans (hb 0).2) hd
    · rintro ⟨-, hnn, -⟩
      have h0 := hnn 0 (Nat.zero_le _); rw [halfBatteryLevel_zero] at h0
      exact absurd (by linarith) hd

/-- Binary placement formulation of one-way 50%-battery walk traversability. -/
theorem Network.isWalkHalfBatteryTraversable_stationSupport_iff {V : Type*} (net : Network V)
    {d : ℝ} (hd : 0 ≤ d) {x : V → ℝ} (hx : x ∈ binaryCube V) {o dest : V}
    (w : net.graph.Walk o dest) :
    net.IsWalkHalfBatteryTraversable d (stationSupport x) w ↔
      ∀ T ∈ net.walkCutFamily d w, 1 ≤ ∑ j ∈ T, x j := by
  rw [← net.isWalkTraversable_iff_isWalkHalfBatteryTraversable,
    net.isWalkTraversable_stationSupport_iff hd hx w]

end HalfBattery

/-! ### Cut-family aggregation and cardinality bound -/

section Aggregation

/-- An intersection criterion across an aggregated cut family holds iff some component family in
`R` satisfies all its cut intersections. -/
theorem aggCutFamilyOf_nonempty_inter_iff {V α : Type*} (R : Finset α)
    (C : α → Finset (Finset V)) (U : Set V) :
    (∀ S ∈ aggCutFamilyOf R C, ((S : Set V) ∩ U).Nonempty) ↔
      ∃ r ∈ R, ∀ T ∈ C r, ((T : Set V) ∩ U).Nonempty := by
  classical
  constructor
  · intro hagg; by_contra hnone; push Not at hnone
    have hdisj : ∀ r ∈ R, ∃ T ∈ C r, ((T : Set V) ∩ U) = ∅ := fun r hr ↦ by
      obtain ⟨T, hTC, hTe⟩ := hnone r hr
      exact ⟨T, hTC, Set.not_nonempty_iff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mpr hTe)⟩
    choose f hfC hfEmpty using hdisj
    let S : Finset V := R.attach.biUnion fun r ↦ f r.1 r.2
    obtain ⟨v, hvS, hvU⟩ := hagg S ((mem_aggCutFamilyOf_iff_biUnion).mpr ⟨f, hfC, rfl⟩)
    simp only [S, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_attach,
      Set.mem_iUnion, Subtype.exists] at hvS
    obtain ⟨r, hr, _, hvfr⟩ := hvS
    have hv_in : v ∈ (f r hr : Set V) ∩ U := ⟨Finset.mem_coe.mpr hvfr, hvU⟩
    rw [hfEmpty r hr] at hv_in; exact hv_in
  · rintro ⟨r₀, hr₀, hC⟩ S hS
    obtain ⟨f, hfC, hSv⟩ := mem_aggCutFamilyOf_iff.mp hS
    obtain ⟨v, hvT, hvU⟩ := hC (f r₀ hr₀) (hfC r₀ hr₀)
    exact ⟨v, (Finset.mem_coe.trans (hSv v)).mpr ⟨r₀, hr₀, Finset.mem_coe.mp hvT⟩, hvU⟩

/-- Aggregated cut characterization of original demand service for any station set `S`. -/
theorem FRLPDemand.isServed_iff_forall_aggCutFamily {V : Type*} {net : Network V}
    (q : FRLPDemand net) {d : ℝ} (hd : 0 ≤ d) (S : Set V) :
    q.IsServed d S ↔ ∀ T ∈ q.aggCutFamily d, ((T : Set V) ∩ S).Nonempty := by
  rw [FRLPDemand.aggCutFamily_def, aggCutFamilyOf_nonempty_inter_iff q.paths,
    FRLPDemand.isServed_iff]
  exact exists_congr fun r ↦ and_congr_right fun _ ↦
    net.isWalkTraversable_iff_forall_walkCutFamily hd r

/-- A demand `q` in the original FRLP is served by binary station placement `x` iff every
aggregated cut in `q.aggCutFamily d` contains at least one open station. -/
theorem FRLPDemand.isServed_stationSupport_iff {V : Type*} {net : Network V}
    (q : FRLPDemand net) {d : ℝ} (hd : 0 ≤ d) {x : V → ℝ} (hx : x ∈ binaryCube V) :
    q.IsServed d (stationSupport x) ↔ ∀ T ∈ q.aggCutFamily d, 1 ≤ ∑ j ∈ T, x j := by
  rw [q.isServed_iff_forall_aggCutFamily hd (stationSupport x)]
  exact forall₂_congr fun _ _ ↦ nonempty_inter_stationSupport_iff_one_le_sum hx

/-- Aggregated cut characterization of cyclic demand service for any station set `S`. -/
theorem CyclicDemand.isServed_iff_forall_aggCutFamily {V : Type*} {dnet : DigraphNetwork V}
    (q : CyclicDemand dnet) {d : ℝ} (hd : 0 ≤ d) (S : Set V) :
    q.IsServed d S ↔ ∀ T ∈ q.aggCutFamily d, ((T : Set V) ∩ S).Nonempty := by
  rw [CyclicDemand.aggCutFamily_def, aggCutFamilyOf_nonempty_inter_iff q.cycles,
    CyclicDemand.isServed_iff]
  exact exists_congr fun c ↦ and_congr_right fun _ ↦
    dnet.isCycleTraversable_iff_forall_cycleCutFamily hd c

/-- A cyclic demand `q` is served by binary station placement `x` iff every aggregated cut in
`q.aggCutFamily d` contains at least one open station. -/
theorem CyclicDemand.isServed_stationSupport_iff {V : Type*} {dnet : DigraphNetwork V}
    (q : CyclicDemand dnet) {d : ℝ} (hd : 0 ≤ d) {x : V → ℝ} (hx : x ∈ binaryCube V) :
    q.IsServed d (stationSupport x) ↔ ∀ T ∈ q.aggCutFamily d, 1 ≤ ∑ j ∈ T, x j := by
  rw [q.isServed_iff_forall_aggCutFamily hd (stationSupport x)]
  exact forall₂_congr fun _ _ ↦ nonempty_inter_stationSupport_iff_one_le_sum hx

/-- Aggregation over a singleton index set coincides with the component cut family. -/
@[simp]
theorem aggCutFamilyOf_singleton {V α : Type*} (r : α) (C : α → Finset (Finset V)) :
    aggCutFamilyOf {r} C = C r := by
  classical
  ext S; rw [mem_aggCutFamilyOf_iff]
  constructor
  · rintro ⟨f, hf, hS⟩
    have heq : S = f r (Finset.mem_singleton_self r) := by ext v; simp [hS v]
    exact heq ▸ hf r (Finset.mem_singleton_self r)
  · intro hS
    refine ⟨fun _ _ ↦ S, fun r' hr' ↦ ?_, fun v ↦ by simp⟩
    rcases Finset.mem_singleton.mp hr' with rfl; exact hS

private lemma aggCutFamilyOf_pair {V α : Type*} [DecidableEq V] [DecidableEq α] {a b : α}
    (hab : a ≠ b) (C : α → Finset (Finset V)) :
    aggCutFamilyOf {a, b} C = (C a).biUnion fun A ↦ (C b).image fun B ↦ A ∪ B := by
  classical
  ext S; rw [mem_aggCutFamilyOf_iff_biUnion, Finset.mem_biUnion]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f a (Finset.mem_insert_self a {b}), hf a _, Finset.mem_image.mpr
      ⟨f b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), hf b _, ?_⟩⟩
    ext v; simp
  · rintro ⟨A, hA, hB_ex⟩
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB_ex
    refine ⟨fun r _ ↦ if r = a then A else B, fun r hr ↦ ?_, by ext v; simp [hab.symm]⟩
    rcases Finset.mem_insert.mp hr with rfl | hr2
    · simpa using hA
    · rcases Finset.mem_singleton.mp hr2 with rfl; simpa [hab.symm] using hB

/-- When `q.paths = {r}` is a singleton, `q.aggCutFamily d` equals `q.disaggCutFamily d r`. -/
theorem FRLPDemand.aggCutFamily_singleton {V : Type*} {net : Network V}
    (q : FRLPDemand net) (d : ℝ) {r : net.graph.Walk q.origin q.dest} (hq : q.paths = {r}) :
    q.aggCutFamily d = q.disaggCutFamily d r := by
  rw [FRLPDemand.aggCutFamily_def, hq, aggCutFamilyOf_singleton]

/-- When `q.cycles = {c}` is a singleton, `q.aggCutFamily d` equals `q.disaggCutFamily d c`. -/
theorem CyclicDemand.aggCutFamily_singleton {V : Type*} {dnet : DigraphNetwork V}
    (q : CyclicDemand dnet) (d : ℝ) {c : ArrowWalk dnet.digraph.AdjHom q.origin q.origin}
    (hq : q.cycles = {c}) :
    q.aggCutFamily d = q.disaggCutFamily d c := by
  rw [CyclicDemand.aggCutFamily_def, hq, aggCutFamilyOf_singleton]

/-- Cardinality of the aggregated cut family is bounded above by the product of disaggregated
cut-family cardinalities. -/
theorem card_aggCutFamilyOf_le_prod {V α : Type*} (R : Finset α) (C : α → Finset (Finset V)) :
    (aggCutFamilyOf R C).card ≤ ∏ r ∈ R, (C r).card := by
  classical
  calc (aggCutFamilyOf R C).card
      ≤ (R.pi C).card := Finset.card_image_le
    _ = ∏ r ∈ R, (C r).card := Finset.card_pi R C

end Aggregation


end Papers.arxiv_2409_04554
