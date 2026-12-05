module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Hausmann, "Faster Game Solving by
   Fixpoint Acceleration", arXiv:2404.13687, https://arxiv.org/abs/2404.13687, DOI:
   https://doi.org/10.4204/EPTCS.435.6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2404_13687.Fixpoints
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# DAG Sub-Structures and the DAG Attractor Fixpoint Characterization

This module formalizes Sections 3 (`sec:dag`) and 4 (`sec:solve`) of Daniel Hausmann,
*Faster Game Solving by Fixpoint Acceleration* (`arXiv:2404.13687`), establishing Equation (2)
(`eq:sfp`): the winning region restricted to real (non-DAG) nodes `V' = V \ W` is characterized
by the nested fixpoint of the DAG attractor function `DAttr_W : 𝒫(V')^k → 𝒫(V')`.

## Main definitions

* `Papers.arxiv_2404_13687.IsDAG`, `Papers.arxiv_2404_13687.RealNode`,
  `Papers.arxiv_2404_13687.ReachableViaDAG`, `Papers.arxiv_2404_13687.IsPositionalDAG`:
  DAG sub-structures and positional DAGs (Definition 1, `main.tex:620-629`).
* `Papers.arxiv_2404_13687.CanAttractWithinDAG`, `Papers.arxiv_2404_13687.dagAttractor`:
  alternating multi-step attraction within a DAG `W` and the monotone DAG attractor operator
  `DAttr_W` (Definition 2, `main.tex:635-653`).

## Main results

* `Papers.arxiv_2404_13687.isDAG_iff_no_infinite_play_in`: on finite arenas, `W` is a DAG iff
  no infinite play stays inside `W` forever.
* `Papers.arxiv_2404_13687.winningRegion_inter_realNodes_eq_evalFixpoint_dagAttractor`:
  Equation (2) (`eq:sfp`, `main.tex:673-676`), proved for every finite serial parity game and
  every DAG `W` (generalizing positional DAGs), with a companion direct positional strategy
  gluing theorem `exists_glued_positional_winningStrategy_of_isPositionalDAG` matching
  `main.tex:720-726`.
-/

public section

namespace Papers.arxiv_2404_13687

open Cslib Filter

universe u

/-! ### Definition 1: DAGs and Positional DAGs (`main.tex:620-629`) -/

section DAGDefs

variable {V : Type u}

/-- Edge relation restricted to a subset `W ⊆ V`. -/
def dagEdge (A : Arena V) (W : Set V) (x y : V) : Prop :=
  x ∈ W ∧ y ∈ W ∧ A.edge x y

theorem dagEdge_iff (A : Arena V) (W : Set V) (x y : V) :
    dagEdge A W x y ↔ x ∈ W ∧ y ∈ W ∧ A.edge x y := Iff.rfl

/-- A subset `W ⊆ V` is a DAG in arena `A` if it contains no `E`-cycle
(Definition 1, `main.tex:621-622`). -/
def IsDAG (A : Arena V) (W : Set V) : Prop :=
  ∀ w ∈ W, ¬ Relation.TransGen (dagEdge A W) w w

theorem isDAG_iff (A : Arena V) (W : Set V) :
    IsDAG A W ↔ ∀ w ∈ W, ¬ Relation.TransGen (dagEdge A W) w w := Iff.rfl

/-- The type of real (non-DAG) nodes `V' = V \ W` with respect to `W`. -/
abbrev RealNode (W : Set V) : Type u :=
  { v : V // v ∉ W }

/-- Real node `v ∈ V'` can reach DAG node `w ∈ W` without visiting any other real node
(Definition 1, `main.tex:626-628`). -/
def ReachableViaDAG (A : Arena V) (W : Set V) (v w : V) : Prop :=
  v ∉ W ∧ w ∈ W ∧ ∃ u ∈ W, A.edge v u ∧ Relation.ReflTransGen (dagEdge A W) u w

theorem reachableViaDAG_iff (A : Arena V) (W : Set V) (v w : V) :
    ReachableViaDAG A W v w ↔
      v ∉ W ∧ w ∈ W ∧ ∃ u ∈ W, A.edge v u ∧ Relation.ReflTransGen (dagEdge A W) u w := Iff.rfl

/-- A DAG `W` is positional if for every existential node `w ∈ W ∩ V_∃`, there is a unique real
node `v ∈ V'` from which `w` is reachable without visiting any other real node
(Definition 1, `main.tex:626-628`). -/
def IsPositionalDAG (A : Arena V) (W : Set V) : Prop :=
  IsDAG A W ∧ ∀ w ∈ W, A.owner w = .exists → ∃! v : V, ReachableViaDAG A W v w

theorem isPositionalDAG_iff (A : Arena V) (W : Set V) :
    IsPositionalDAG A W ↔
      IsDAG A W ∧ ∀ w ∈ W, A.owner w = .exists → ∃! v : V, ReachableViaDAG A W v w := Iff.rfl

/-- Helper: a `TransGen (dagEdge A W) w w` cycle yields a nonempty finite cycle in `W`. -/
private theorem exists_cycle_of_transGen_self {A : Arena V} {W : Set V} {w : V}
    (h : Relation.TransGen (dagEdge A W) w w) :
    ∃ (n : ℕ) (c : ℕ → V), 0 < n ∧ c 0 = w ∧ c n = w ∧
      (∀ i ≤ n, c i ∈ W) ∧ (∀ i < n, A.edge (c i) (c (i + 1))) := by
  have hpath : ∀ {a b : V}, Relation.TransGen (dagEdge A W) a b →
      ∃ (n : ℕ) (c : ℕ → V), 0 < n ∧ c 0 = a ∧ c n = b ∧
        (∀ i ≤ n, c i ∈ W) ∧ (∀ i < n, A.edge (c i) (c (i + 1))) := by
    intro a b hab
    induction hab with
    | @single b' hab' =>
      refine ⟨1, fun i ↦ if i = 0 then a else b', Nat.zero_lt_one, rfl, rfl, ?_, ?_⟩
      · intro i hi
        by_cases h0 : i = 0
        · simpa [h0] using hab'.1
        · simpa [h0] using hab'.2.1
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa using hab'.2.2
    | @tail b' c' _ hbc ih =>
      obtain ⟨n, f, hn, hf0, hfn, hfW, hfe⟩ := ih
      refine ⟨n + 1, fun i ↦ if i ≤ n then f i else c', by omega, by simp [hf0], by simp, ?_, ?_⟩
      · intro i hi
        by_cases hin : i ≤ n
        · simpa [hin] using hfW i hin
        · simpa [hin] using hbc.2.1
      · intro i hi
        by_cases hin : i < n
        · have hle1 : i ≤ n := Nat.le_of_lt hin
          have hle2 : i + 1 ≤ n := hin
          simpa [hle1, hle2] using hfe i hin
        · have hieq : i = n := by omega
          have hnot : ¬ n + 1 ≤ n := by omega
          rw [hieq]
          simpa [hnot, hfn] using hbc.2.2
  exact hpath h

/-- Helper: a segment of a play inside `W` gives a `TransGen (dagEdge A W)` chain. -/
private theorem transGen_dagEdge_of_play {A : Arena V} {W : Set V} {π : ωSequence V}
    (hplay : A.IsPlay π) {a b : ℕ} (hab : a < b) (hW : ∀ j, a ≤ j → j ≤ b → π j ∈ W) :
    Relation.TransGen (dagEdge A W) (π a) (π b) := by
  rw [Arena.isPlay_iff] at hplay
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  clear hab
  induction d with
  | zero =>
    exact Relation.TransGen.single ⟨hW a le_rfl (by omega), hW (a + 1) (by omega) le_rfl, hplay a⟩
  | succ d ih =>
    have hprev := ih (fun j hj1 hj2 ↦ hW j hj1 (by omega))
    have hstep : dagEdge A W (π (a + d + 1)) (π (a + d + 1 + 1)) :=
      ⟨hW (a + d + 1) (by omega) (by omega), hW (a + d + 1 + 1) (by omega) le_rfl,
        hplay (a + d + 1)⟩
    exact Relation.TransGen.tail hprev hstep

/-- On a finite arena, `W` is a DAG iff no infinite play stays inside `W` forever
(`main.tex:622`). -/
theorem isDAG_iff_no_infinite_play_in [Finite V] (A : Arena V) (W : Set V) :
    IsDAG A W ↔ ∀ π : ωSequence V, A.IsPlay π → ¬ ∀ n, π n ∈ W := by
  constructor
  · intro hdag π hplay hall
    obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ π n)
    rcases lt_or_gt_of_ne hne with hij | hji
    · have htr := transGen_dagEdge_of_play hplay hij (fun r _ _ ↦ hall r)
      rw [heq] at htr
      exact hdag (π j) (hall j) htr
    · have htr := transGen_dagEdge_of_play hplay hji (fun r _ _ ↦ hall r)
      rw [heq] at htr
      exact hdag (π j) (hall j) htr
  · intro hno w hw hcyc
    obtain ⟨n, c, hn, hc0, hcn, hcW, hce⟩ := exists_cycle_of_transGen_self hcyc
    let π : ωSequence V := ⟨fun t ↦ c (t % n)⟩
    have hplay : A.IsPlay π := by
      rw [Arena.isPlay_iff]
      intro t
      change A.edge (c (t % n)) (c ((t + 1) % n))
      by_cases hlt : t % n + 1 < n
      · have hmod : (t + 1) % n = t % n + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hlt]
        rw [hmod]
        exact hce (t % n) (Nat.mod_lt t hn)
      · have hlast : t % n + 1 = n := by
          have := Nat.mod_lt t hn
          omega
        have hmod : (t + 1) % n = 0 := by
          have hdvd : n ∣ t + 1 := by
            have hdiv := Nat.div_add_mod t n
            refine ⟨t / n + 1, ?_⟩
            rw [Nat.mul_add, Nat.mul_one]
            omega
          exact Nat.mod_eq_zero_of_dvd hdvd
        rw [hmod]
        have hstep := hce (t % n) (Nat.mod_lt t hn)
        rwa [hlast, hcn, ← hc0] at hstep
    exact hno π hplay fun t ↦ hcW (t % n) (Nat.le_of_lt (Nat.mod_lt t hn))

/-- In a finite arena with a DAG `W`, every infinite play visits a real node strictly after any
given index `n`. -/
theorem exists_real_after_of_isDAG [Finite V] {A : Arena V} {W : Set V} (hW : IsDAG A W)
    {π : ωSequence V} (hplay : A.IsPlay π) (n : ℕ) :
    ∃ m > n, π m ∉ W := by
  by_contra hall
  push Not at hall
  have htail : A.IsPlay (π.drop (n + 1)) := Arena.isPlay_drop hplay (n + 1)
  exact (isDAG_iff_no_infinite_play_in A W).mp hW (π.drop (n + 1)) htail fun i ↦
    hall (i + (n + 1)) (by omega)

/-- In a finite arena with a DAG `W`, every infinite play visits a first real node strictly after
any given index `n`. -/
theorem exists_first_real_after_of_isDAG [Finite V] {A : Arena V} {W : Set V} (hW : IsDAG A W)
    {π : ωSequence V} (hplay : A.IsPlay π) (n : ℕ) :
    ∃ m > n, π m ∉ W ∧ ∀ j, n < j → j < m → π j ∈ W := by
  classical
  have hex : ∃ d : ℕ, π (n + 1 + d) ∉ W := by
    obtain ⟨m, hm, hreal⟩ := exists_real_after_of_isDAG hW hplay n
    exact ⟨m - (n + 1), by rwa [show n + 1 + (m - (n + 1)) = m by omega]⟩
  let d := Nat.find hex
  refine ⟨n + 1 + d, by omega, Nat.find_spec hex, ?_⟩
  intro j hj1 hj2
  by_contra hnot
  have hlt : j - (n + 1) < d := by omega
  have hmem : π (n + 1 + (j - (n + 1))) ∉ W := by
    rwa [show n + 1 + (j - (n + 1)) = j by omega]
  exact Nat.find_min hex hlt hmem

/-- Every intermediate DAG node visited between a real node `π a ∉ W` and a later DAG node `π j`
is reachable via `W` from `π a`. -/
theorem reachableViaDAG_of_play_segment {A : Arena V} {W : Set V} {π : ωSequence V}
    (hplay : A.IsPlay π) {a j : ℕ} (ha : π a ∉ W) (haj : a < j)
    (hW : ∀ i, a < i → i ≤ j → π i ∈ W) :
    ReachableViaDAG A W (π a) (π j) := by
  rw [Arena.isPlay_iff] at hplay
  refine ⟨ha, hW j haj le_rfl, π (a + 1), hW (a + 1) (by omega) (by omega), hplay a, ?_⟩
  by_cases heq : a + 1 = j
  · rw [heq]
  · exact Relation.TransGen.to_reflTransGen
      (transGen_dagEdge_of_play (Arena.isPlay_iff.mpr hplay) (by omega)
        fun i hi1 hi2 ↦ hW i (by omega) hi2)

end DAGDefs

/-! ### Segment Maximal Priorities and Definition 2: `DAttr_W` (`main.tex:635-653`) -/

section DAGAttractorDef

variable {V : Type u}

/-- Maximal priority visited along the half-open segment `[a, b)` of play `π`. -/
def segmentMaxPrio (G : ParityGame V) (π : ωSequence V) (a b : ℕ) : ℕ :=
  (Finset.range (b - a)).sup (fun t ↦ G.prio (π (a + t)))

theorem prio_le_segmentMaxPrio (G : ParityGame V) (π : ωSequence V) {a b j : ℕ}
    (haj : a ≤ j) (hjb : j < b) :
    G.prio (π j) ≤ segmentMaxPrio G π a b := by
  have hmem : j - a ∈ Finset.range (b - a) := Finset.mem_range.mpr (by omega)
  have hle := Finset.le_sup (f := fun t ↦ G.prio (π (a + t))) hmem
  rwa [show a + (j - a) = j by omega] at hle

theorem segmentMaxPrio_le_of_forall (G : ParityGame V) (π : ωSequence V) {a b m : ℕ}
    (h : ∀ j, a ≤ j → j < b → G.prio (π j) ≤ m) :
    segmentMaxPrio G π a b ≤ m := by
  apply Finset.sup_le
  intro t ht
  exact h (a + t) (Nat.le_add_right a t) (by rw [Finset.mem_range] at ht; omega)

theorem exists_eq_segmentMaxPrio (G : ParityGame V) (π : ωSequence V) {a b : ℕ} (hab : a < b) :
    ∃ j, a ≤ j ∧ j < b ∧ G.prio (π j) = segmentMaxPrio G π a b := by
  have hne : (Finset.range (b - a)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range (b - a)) hne
    (fun t ↦ G.prio (π (a + t)))
  rw [Finset.mem_range] at ht
  exact ⟨a + t, Nat.le_add_right a t, by omega, hmax.symm⟩

theorem segmentMaxPrio_drop (G : ParityGame V) (π : ωSequence V) (a n : ℕ) :
    segmentMaxPrio G (π.drop a) 0 n = segmentMaxPrio G π a (a + n) := by
  unfold segmentMaxPrio
  have hsub : a + n - a = n := by omega
  rw [Nat.sub_zero, hsub]
  apply Finset.sup_congr rfl
  intro t _
  change G.prio (π (0 + t + a)) = G.prio (π (a + t))
  rw [Nat.zero_add, Nat.add_comm]

theorem segmentMaxPrio_unit (G : ParityGame V) (π : ωSequence V) (a : ℕ) :
    segmentMaxPrio G π a (a + 1) = G.prio (π a) := by
  unfold segmentMaxPrio
  have hsub : a + 1 - a = 1 := by omega
  rw [hsub]
  simp

/-- Segment-partition max-priority equivalence: if `idx : ℕ → ℕ` strictly increases from
`idx 0 = 0`, then `π` satisfies the parity condition iff the maximal infinitely recurring value of
`segmentMaxPrio G π (idx r) (idx (r + 1))` is even. -/
theorem parity_objective_iff_segmentMax (G : ParityGame V) {k : ℕ} (hhi : ∀ v, G.prio v ≤ k)
    (π : ωSequence V) {idx : ℕ → ℕ} (h0 : idx 0 = 0) (hmono : StrictMono idx) :
    G.objective π ↔
      ∃ p : ℕ, Even p ∧
        (∃ᶠ r in atTop, segmentMaxPrio G π (idx r) (idx (r + 1)) = p) ∧
        ∀ q : ℕ, p < q → ¬ ∃ᶠ r in atTop, segmentMaxPrio G π (idx r) (idx (r + 1)) = q := by
  have hidx_ge : ∀ n, n ≤ idx n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have := hmono (Nat.lt_add_one n)
      omega
  have hseg_imp_play : ∀ p, (∃ᶠ r in atTop, segmentMaxPrio G π (idx r) (idx (r + 1)) = p) →
      (∃ᶠ t in atTop, G.prio (π t) = p) := by
    intro p hfreq
    rw [Filter.frequently_atTop] at hfreq ⊢
    intro N
    obtain ⟨r, hr, hseg⟩ := hfreq N
    obtain ⟨j, hj1, _, hjeq⟩ := exists_eq_segmentMaxPrio G π (hmono (Nat.lt_add_one r))
    have := hidx_ge r
    exact ⟨j, by omega, hjeq.trans hseg⟩
  have hcover : ∀ t, ∃ r, idx r ≤ t ∧ t < idx (r + 1) := by
    intro t
    have hex : ∃ r, t < idx (r + 1) :=
      ⟨t, lt_of_lt_of_le (Nat.lt_add_one t) (hidx_ge (t + 1))⟩
    classical
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    cases hr : Nat.find hex with
    | zero => rw [h0]; exact Nat.zero_le _
    | succ r' =>
      have hnot := Nat.find_min hex (show r' < Nat.find hex by rw [hr]; exact Nat.lt_add_one r')
      omega
  have hseg_bdd : ∀ r, segmentMaxPrio G π (idx r) (idx (r + 1)) ≤ k :=
    fun r ↦ segmentMaxPrio_le_of_forall G π fun j _ _ ↦ hhi (π j)
  obtain ⟨p₁, _, hinf₁, hmax₁⟩ := exists_max_frequently_of_bdd (f := fun t ↦ G.prio (π t))
    (fun t ↦ hhi (π t))
  obtain ⟨p₂, _, hinf₂, hmax₂⟩ := exists_max_frequently_of_bdd
    (f := fun r ↦ segmentMaxPrio G π (idx r) (idx (r + 1))) hseg_bdd
  have hp2_le_p1 : p₂ ≤ p₁ := by
    by_contra hgt
    exact hmax₁ p₂ (not_le.mp hgt) (hseg_imp_play p₂ hinf₂)
  have hp1_le_p2 : p₁ ≤ p₂ := by
    have hle_ev : ∀ᶠ t in atTop, G.prio (π t) ≤ p₁ := by
      let hiSet : Finset ℕ := (Finset.range (k + 1)).filter (p₁ < ·)
      have hall : ∀ q ∈ hiSet, ∀ᶠ t in atTop, G.prio (π t) ≠ q := by
        intro q hq
        rw [Finset.mem_filter] at hq
        exact Filter.not_frequently.mp (hmax₁ q hq.2)
      filter_upwards [(Filter.eventually_all_finset hiSet).2 hall] with t ht
      by_contra hgt
      have hmem : G.prio (π t) ∈ hiSet := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (hhi (π t)), not_le.mp hgt⟩
      exact ht (G.prio (π t)) hmem rfl
    rw [Filter.eventually_atTop] at hle_ev
    obtain ⟨T, hT⟩ := hle_ev
    have hseg_p1 : ∃ᶠ r in atTop, segmentMaxPrio G π (idx r) (idx (r + 1)) = p₁ := by
      rw [Filter.frequently_atTop]
      intro N
      let K := max N T
      obtain ⟨t, htM, htp⟩ := Filter.frequently_atTop.mp hinf₁ (idx K)
      obtain ⟨r, hr1, hr2⟩ := hcover t
      have hrK : K ≤ r := by
        by_contra hlt
        have h1 : idx (r + 1) ≤ idx K := hmono.monotone (by omega)
        omega
      have hrN : N ≤ r := (le_max_left N T).trans hrK
      have hidx_ge_T : T ≤ idx r := ((le_max_right N T).trans hrK).trans (hidx_ge r)
      refine ⟨r, hrN, le_antisymm ?_ ?_⟩
      · exact segmentMaxPrio_le_of_forall G π fun j hj1 _ ↦ hT j (hidx_ge_T.trans hj1)
      · rw [← htp]
        exact prio_le_segmentMaxPrio G π hr1 hr2
    by_contra hgt
    exact hmax₂ p₁ (not_le.mp hgt) hseg_p1
  have hp_eq : p₁ = p₂ := le_antisymm hp1_le_p2 hp2_le_p1
  rw [ParityGame.objective_iff]
  constructor
  · rintro ⟨p, hev, hinf, hmax⟩
    have hp1 : p = p₁ := by
      rcases lt_trichotomy p p₁ with h | h | h
      · exact absurd hinf₁ (hmax p₁ h)
      · exact h
      · exact absurd hinf (hmax₁ p h)
    subst hp1
    rw [hp_eq] at hev
    exact ⟨p₂, hev, hinf₂, hmax₂⟩
  · rintro ⟨p, hev, hinf, hmax⟩
    have hp2 : p = p₂ := by
      rcases lt_trichotomy p p₂ with h | h | h
      · exact absurd hinf₂ (hmax p₂ h)
      · exact h
      · exact absurd hinf (hmax₂ p h)
    subst hp2
    rw [← hp_eq] at hev
    exact ⟨p₁, hev, hinf₁, hmax₁⟩

/-- Player `∃` can attract to `Vbar = (V_1, ..., V_k)` from real node `v ∈ V'` within DAG `W`
(Definition 2, `main.tex:635-642`). -/
def CanAttractWithinDAG (G : ParityGame V) (W : Set V) {k : ℕ}
    (Vbar : Fin k → Set (RealNode W)) (v : RealNode W) : Prop :=
  ∃ s : V → V,
    G.arena.IsValidFrom .exists (Arena.positionalToStrategy s) v.val ∧
    ∀ π : ωSequence V, G.arena.IsPlay π → π 0 = v.val →
      G.arena.IsCompatible .exists (Arena.positionalToStrategy s) π →
      ∃ n > 0, ∃ hn : π n ∉ W,
        (∀ j, 0 < j → j < n → π j ∈ W) ∧
        ∃ p : Fin k, segmentMaxPrio G π 0 n = p.val + 1 ∧ ⟨π n, hn⟩ ∈ Vbar p

theorem canAttractWithinDAG_iff (G : ParityGame V) (W : Set V) {k : ℕ}
    (Vbar : Fin k → Set (RealNode W)) (v : RealNode W) :
    CanAttractWithinDAG G W Vbar v ↔
      ∃ s : V → V,
        G.arena.IsValidFrom .exists (Arena.positionalToStrategy s) v.val ∧
        ∀ π : ωSequence V, G.arena.IsPlay π → π 0 = v.val →
          G.arena.IsCompatible .exists (Arena.positionalToStrategy s) π →
          ∃ n > 0, ∃ hn : π n ∉ W,
            (∀ j, 0 < j → j < n → π j ∈ W) ∧
            ∃ p : Fin k, segmentMaxPrio G π 0 n = p.val + 1 ∧ ⟨π n, hn⟩ ∈ Vbar p := Iff.rfl

/-- The monotone DAG attractor operator `DAttr_W : 𝒫(V')^k → 𝒫(V')`
(Definition 2, Equation `eq:dag`, `main.tex:643-649`). -/
def dagAttractor (G : ParityGame V) (W : Set V) (k : ℕ) :
    (Fin k → Set (RealNode W)) →o Set (RealNode W) where
  toFun Vbar := { v : RealNode W | CanAttractWithinDAG G W Vbar v }
  monotone' _ _ hsub v hv := by
    obtain ⟨s, hval, hattr⟩ := hv
    refine ⟨s, hval, fun π hplay h0 hcomp ↦ ?_⟩
    obtain ⟨n, hn0, hn, hmid, p, hp, hmem⟩ := hattr π hplay h0 hcomp
    exact ⟨n, hn0, hn, hmid, p, hp, hsub p hmem⟩

theorem mem_dagAttractor_iff (G : ParityGame V) (W : Set V) (k : ℕ)
    (Vbar : Fin k → Set (RealNode W)) (v : RealNode W) :
    v ∈ dagAttractor G W k Vbar ↔ CanAttractWithinDAG G W Vbar v := Iff.rfl

/-- Helper: on a serial arena, any `CanAttractWithinDAG` witness can be repaired to a globally
edge-valid positional strategy with the same attraction guarantee from `v`. -/
private theorem exists_global_attracting_strategy {G : ParityGame V} (hser : G.arena.IsSerial)
    {W : Set V} {k : ℕ} {Vbar : Fin k → Set (RealNode W)} {v : RealNode W}
    (hv : CanAttractWithinDAG G W Vbar v) :
    ∃ s : V → V,
      (∀ x, G.arena.owner x = .exists → G.arena.edge x (s x)) ∧
      ∀ π : ωSequence V, G.arena.IsPlay π → π 0 = v.val →
        G.arena.IsCompatible .exists (Arena.positionalToStrategy s) π →
        ∃ n > 0, ∃ hn : π n ∉ W,
          (∀ j, 0 < j → j < n → π j ∈ W) ∧
          ∃ p : Fin k, segmentMaxPrio G π 0 n = p.val + 1 ∧ ⟨π n, hn⟩ ∈ Vbar p := by
  classical
  rw [Arena.isSerial_iff] at hser
  obtain ⟨σ₀, hval₀, hattr₀⟩ := hv
  let s : V → V := fun x ↦
    if ∃ h, G.arena.CompatiblePrefix .exists (Arena.positionalToStrategy σ₀) v.val h x
    then σ₀ x else Classical.choose (hser x)
  have hglob : ∀ x, G.arena.owner x = .exists → G.arena.edge x (s x) := by
    intro x hx
    dsimp only [s]
    split_ifs with hr
    · obtain ⟨h, hp⟩ := hr
      have he := (Arena.isValidFrom_iff).mp hval₀ h x hp hx
      rwa [Arena.positionalToStrategy_apply] at he
    · exact Classical.choose_spec (hser x)
  refine ⟨s, hglob, fun π hplay h0 hcomp ↦ ?_⟩
  have hcomp₀ : G.arena.IsCompatible .exists (Arena.positionalToStrategy σ₀) π := by
    rw [Arena.isCompatible_iff] at hcomp ⊢
    have hpref : ∀ m, G.arena.CompatiblePrefix .exists (Arena.positionalToStrategy σ₀)
        v.val (π.take m) (π m) ∧
        (G.arena.owner (π m) = .exists → π (m + 1) = σ₀ (π m)) := by
      intro m
      induction m with
      | zero =>
        have hp0 : G.arena.CompatiblePrefix .exists (Arena.positionalToStrategy σ₀)
            v.val (π.take 0) (π 0) := by
          change G.arena.CompatiblePrefix .exists _ v.val [] (π 0)
          rw [h0]; exact .start
        refine ⟨hp0, fun ho ↦ ?_⟩
        have hc := hcomp 0 ho
        rw [Arena.positionalToStrategy_apply] at hc
        dsimp only [s] at hc
        have hr : ∃ h, G.arena.CompatiblePrefix .exists (Arena.positionalToStrategy σ₀)
            v.val h (π 0) := ⟨π.take 0, hp0⟩
        simpa only [hr, ↓reduceIte] using hc
      | succ m ih =>
        have hpm : G.arena.CompatiblePrefix .exists (Arena.positionalToStrategy σ₀)
            v.val (π.take (m + 1)) (π (m + 1)) := by
          rw [omegaSequence_take_succ]
          exact .step ih.1 ((Arena.isPlay_iff).mp hplay m)
            (fun ho ↦ by rw [Arena.positionalToStrategy_apply]; exact ih.2 ho)
        refine ⟨hpm, fun ho ↦ ?_⟩
        have hc := hcomp (m + 1) ho
        rw [Arena.positionalToStrategy_apply] at hc
        dsimp only [s] at hc
        have hr : ∃ h, G.arena.CompatiblePrefix .exists (Arena.positionalToStrategy σ₀)
            v.val h (π (m + 1)) := ⟨π.take (m + 1), hpm⟩
        simpa only [hr, ↓reduceIte] using hc
    intro j hj
    rw [Arena.positionalToStrategy_apply]
    exact (hpref j).2 hj
  exact hattr₀ π hplay h0 hcomp₀

/-- Helper: given a globally valid positional strategy `s` and a finite `s`-compatible prefix
inside `W` from `u ∈ V'` to a first real exit `w ∈ V'` (at step `n > 0`), extend it to an
infinite `s`-compatible play in a serial arena so the attraction property of `s` applies to the
segment. -/
private theorem attract_on_finite_segment {G : ParityGame V} (hser : G.arena.IsSerial)
    {W : Set V} {k : ℕ} {Vbar : Fin k → Set (RealNode W)} {u : RealNode W} {s : V → V}
    (hglob : ∀ x, G.arena.owner x = .exists → G.arena.edge x (s x))
    (hattr : ∀ π : ωSequence V, G.arena.IsPlay π → π 0 = u.val →
      G.arena.IsCompatible .exists (Arena.positionalToStrategy s) π →
      ∃ n > 0, ∃ hn : π n ∉ W,
        (∀ j, 0 < j → j < n → π j ∈ W) ∧
        ∃ p : Fin k, segmentMaxPrio G π 0 n = p.val + 1 ∧ ⟨π n, hn⟩ ∈ Vbar p)
    {π : ωSequence V} (hplay : G.arena.IsPlay π) {a b : ℕ} (hab : a < b)
    (ha : π a = u.val) (hb : π b ∉ W) (hmid : ∀ j, a < j → j < b → π j ∈ W)
    (hcomp_seg : ∀ j, a ≤ j → j < b → G.arena.owner (π j) = .exists → π (j + 1) = s (π j)) :
    ∃ p : Fin k, segmentMaxPrio G π a b = p.val + 1 ∧ ⟨π b, hb⟩ ∈ Vbar p := by
  classical
  rw [Arena.isSerial_iff] at hser
  -- Extend the prefix `π a, ..., π b` infinitely from `π b` using `s` for `∃` and `hser` for `∀`.
  let nextV : V → V := fun x ↦
    if G.arena.owner x = .exists then s x else Classical.choose (hser x)
  have hnext_edge : ∀ x, G.arena.edge x (nextV x) := by
    intro x
    dsimp only [nextV]
    split_ifs with ho
    · exact hglob x ho
    · exact Classical.choose_spec (hser x)
  let π' : ωSequence V :=
    ⟨fun t ↦ if t ≤ b - a then π (a + t) else nextV^[t - (b - a)] (π b)⟩
  have hπ'_le : ∀ t ≤ b - a, π' t = π (a + t) := fun t ht ↦ by
    change (if t ≤ b - a then π (a + t) else _) = _
    simp only [ht, ↓reduceIte]
  have hπ'_ge : ∀ t, b - a ≤ t → π' t = nextV^[t - (b - a)] (π b) := by
    intro t ht
    by_cases heq : t = b - a
    · subst heq
      rw [hπ'_le _ le_rfl, Nat.sub_self, Function.iterate_zero, id_eq,
        show a + (b - a) = b by omega]
    · have hnot : ¬ t ≤ b - a := by omega
      change (if t ≤ b - a then _ else _) = _
      simp only [hnot, ↓reduceIte]
  have hplay' : G.arena.IsPlay π' := by
    rw [Arena.isPlay_iff]
    intro t
    by_cases ht : t < b - a
    · rw [hπ'_le t (Nat.le_of_lt ht), hπ'_le (t + 1) ht, show a + (t + 1) = a + t + 1 by omega]
      exact (Arena.isPlay_iff).mp hplay (a + t)
    · have hge : b - a ≤ t := not_lt.mp ht
      rw [hπ'_ge t hge, hπ'_ge (t + 1) (by omega),
        show t + 1 - (b - a) = t - (b - a) + 1 by omega, Function.iterate_succ_apply']
      exact hnext_edge _
  have h0' : π' 0 = u.val := by
    rw [hπ'_le 0 (Nat.zero_le _), Nat.add_zero, ha]
  have hcomp' : G.arena.IsCompatible .exists (Arena.positionalToStrategy s) π' := by
    rw [Arena.isCompatible_iff]
    intro t ho
    rw [Arena.positionalToStrategy_apply]
    by_cases ht : t < b - a
    · rw [hπ'_le t (Nat.le_of_lt ht)] at ho ⊢
      rw [hπ'_le (t + 1) ht, show a + (t + 1) = a + t + 1 by omega]
      exact hcomp_seg (a + t) (Nat.le_add_right a t) (by omega) ho
    · have hge : b - a ≤ t := not_lt.mp ht
      rw [hπ'_ge t hge] at ho ⊢
      rw [hπ'_ge (t + 1) (by omega), show t + 1 - (b - a) = t - (b - a) + 1 by omega,
        Function.iterate_succ_apply']
      simp only [nextV, ho, ↓reduceIte]
  obtain ⟨n, hn0, hn_real, hmid', p, hp, hmem⟩ := hattr π' hplay' h0' hcomp'
  have hneq : n = b - a := by
    rcases lt_trichotomy n (b - a) with hlt | heq | hgt
    · rw [hπ'_le n (Nat.le_of_lt hlt)] at hn_real
      exact absurd (hmid (a + n) (by omega) (by omega)) hn_real
    · exact heq
    · have := hmid' (b - a) (by omega) hgt
      rw [hπ'_le (b - a) le_rfl, show a + (b - a) = b by omega] at this
      exact absurd this hb
  subst hneq
  have hseg_eq : segmentMaxPrio G π' 0 (b - a) = segmentMaxPrio G π a b := by
    unfold segmentMaxPrio
    rw [Nat.sub_zero]
    apply Finset.sup_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [Nat.zero_add, hπ'_le t (Nat.le_of_lt ht)]
  have hpt_eq : (⟨π' (b - a), hn_real⟩ : RealNode W) = ⟨π b, hb⟩ :=
    Subtype.ext <| (hπ'_le (b - a) le_rfl).trans (congrArg π (by omega))
  rw [hseg_eq] at hp
  rw [hpt_eq] at hmem
  exact ⟨p, hp, hmem⟩

/-- When `W = ∅`, `DAttr_∅` recovers the one-step Walukiewicz parity operator `parityStep`
(`main.tex:679-682`). -/
theorem mem_dagAttractor_empty_iff (G : ParityGame V) (hser : G.arena.IsSerial) {k : ℕ}
    (hlo : ∀ v, 1 ≤ G.prio v) (hhi : ∀ v, G.prio v ≤ k)
    (Vbar : Fin k → Set (RealNode (∅ : Set V))) (v : RealNode (∅ : Set V)) :
    v ∈ dagAttractor G ∅ k Vbar ↔
      v.val ∈ parityStep G k (fun i ↦ Subtype.val '' Vbar i) := by
  classical
  rw [Arena.isSerial_iff] at hser
  simp only [mem_dagAttractor_iff, canAttractWithinDAG_iff, mem_parityStep_iff, mem_cpre_iff]
  have hpi : ∃ i : Fin k, G.prio v.val = i.val + 1 := by
    have := hlo v.val
    have := hhi v.val
    exact ⟨⟨G.prio v.val - 1, by omega⟩, by dsimp; omega⟩
  constructor
  · rintro ⟨s, hval, hattr⟩
    obtain ⟨i, hi⟩ := hpi
    refine ⟨i, hi, ?_⟩
    cases ho : G.arena.owner v.val with
    | «exists» =>
      left
      refine ⟨rfl, s v.val, ?_, ?_⟩
      · have hv := (Arena.isValidFrom_iff).mp hval [] v.val .start ho
        rwa [Arena.positionalToStrategy_apply] at hv
      · let τ : List V → V → V := fun _ u ↦ Classical.choose (hser u)
        have hτ : G.arena.IsValidFrom Player.exists.dual τ v.val :=
          Arena.isValidFrom_of_global (fun _ u _ ↦ Classical.choose_spec (hser u)) v.val
        obtain ⟨π, hplay, h0, hcomp, _⟩ := Arena.exists_joint_play hval hτ
        obtain ⟨n, hn0, hn, hmid, p, hp, hmem⟩ := hattr π hplay h0 hcomp
        have hn1 : n = 1 := by
          by_contra hne
          exact hmid 1 (by omega) (by omega)
        subst hn1
        have hp1 : π 1 = s v.val := by
          have hc := (Arena.isCompatible_iff).mp hcomp 0 (h0.symm ▸ ho)
          simpa only [Arena.positionalToStrategy_apply, h0] using hc
        have hseg : segmentMaxPrio G π 0 1 = G.prio v.val := by
          rw [segmentMaxPrio_unit G π 0, h0]
        have hpi_eq : p = i := Fin.ext (by omega)
        subst hpi_eq
        exact ⟨⟨π 1, hn⟩, hmem, hp1⟩
    | «forall» =>
      right
      refine ⟨rfl, fun w hw ↦ ?_⟩
      let τ : List V → V → V := fun hist u ↦
        if hist = [] ∧ u = v.val then w else Classical.choose (hser u)
      have hτ : G.arena.IsValidFrom Player.exists.dual τ v.val := by
        apply Arena.isValidFrom_of_global
        intro hist u _
        dsimp only [τ]
        split_ifs with h
        · exact h.2.symm ▸ hw
        · exact Classical.choose_spec (hser u)
      obtain ⟨π, hplay, h0, hcomp, hcompτ⟩ := Arena.exists_joint_play hval hτ
      obtain ⟨n, hn0, hn, hmid, p, hp, hmem⟩ := hattr π hplay h0 hcomp
      have hn1 : n = 1 := by
        by_contra hne
        exact hmid 1 (by omega) (by omega)
      subst hn1
      have hp1 : π 1 = w := by
        have hc := (Arena.isCompatible_iff).mp hcompτ 0 (by rw [h0, ho, Player.dual_exists])
        have htake0 : π.take 0 = [] := rfl
        simpa only [τ, htake0, h0, and_self, ↓reduceIte] using hc
      have hseg : segmentMaxPrio G π 0 1 = G.prio v.val := by
        rw [segmentMaxPrio_unit G π 0, h0]
      have hpi_eq : p = i := Fin.ext (by omega)
      subst hpi_eq
      exact ⟨⟨π 1, hn⟩, hmem, hp1⟩
  · rintro ⟨i, hi, hc⟩
    let s : V → V := fun u ↦
      if h : u = v.val ∧ G.arena.owner v.val = .exists then
        Classical.choose (show ∃ w, G.arena.edge v.val w ∧ w ∈ Subtype.val '' Vbar i by
          rcases hc with ⟨_, hex⟩ | ⟨hfa, _⟩
          · exact hex
          · exact absurd (h.2.symm.trans hfa) (by decide))
      else Classical.choose (hser u)
    have hglob : ∀ u, G.arena.owner u = .exists → G.arena.edge u (s u) := by
      intro u _
      dsimp only [s]
      split_ifs with h
      · have hspec := Classical.choose_spec
          (show ∃ w, G.arena.edge v.val w ∧ w ∈ Subtype.val '' Vbar i by
            rcases hc with ⟨_, hex⟩ | ⟨hfa, _⟩
            · exact hex
            · exact absurd (h.2.symm.trans hfa) (by decide))
        exact h.1.symm ▸ hspec.1
      · exact Classical.choose_spec (hser u)
    refine ⟨s, Arena.isValidFrom_of_global (σ := Arena.positionalToStrategy s)
      (fun _ u ho ↦ by rw [Arena.positionalToStrategy_apply]; exact hglob u ho) v.val,
      fun π hplay h0 hcomp ↦ ?_⟩
    refine ⟨1, Nat.zero_lt_one, Set.notMem_empty (π 1), fun j hj1 hj2 ↦ by omega, i, ?_, ?_⟩
    · rw [segmentMaxPrio_unit G π 0, h0, hi]
    · cases ho : G.arena.owner v.val with
      | «exists» =>
        have hp1 : π 1 = s v.val := by
          have hc0 := (Arena.isCompatible_iff).mp hcomp 0 (h0.symm ▸ ho)
          simpa only [Arena.positionalToStrategy_apply, h0] using hc0
        have hspec := (Classical.choose_spec (show ∃ w, G.arena.edge v.val w ∧
            w ∈ Subtype.val '' Vbar i by
          rcases hc with ⟨_, hex⟩ | ⟨hfa, _⟩
          · exact hex
          · exact absurd (ho.symm.trans hfa) (by decide))).2
        obtain ⟨x, hx, hxe⟩ := hspec
        have hs_eq : s v.val = x.val := by
          dsimp only [s]
          simp only [ho, and_self, ↓reduceDIte]
          exact hxe.symm
        have hsub : (⟨π 1, Set.notMem_empty _⟩ : RealNode ∅) = x :=
          Subtype.ext (hp1.trans hs_eq)
        rwa [hsub]
      | «forall» =>
        rcases hc with ⟨hex, _⟩ | ⟨_, hall⟩
        · exact absurd (ho.symm.trans hex) (by decide)
        · have he : G.arena.edge v.val (π 1) := h0 ▸ (Arena.isPlay_iff).mp hplay 0
          obtain ⟨x, hx, hxe⟩ := hall (π 1) he
          have hsub : (⟨π 1, Set.notMem_empty _⟩ : RealNode ∅) = x := Subtype.ext hxe.symm
          rwa [hsub]

end DAGAttractorDef

/-! ### Equation (2) (`eq:sfp`): `Win_G ∩ V' = ν Y_k. ... μ Y_1. DAttr_W(Y_1, ..., Y_k)` -/

section MainEquation

variable {V : Type u}

/-- Forward direction (`⇒`) of Equation (2) (`eq:sfp`) for ANY DAG `W`: every real node in
`evalFixpoint (dagAttractor G W k)` belongs to `Win_G`. Constructs a `MemoryStrategy` with memory
`RealNode W` remembering the last visited real node. -/
theorem mem_winningRegion_of_mem_evalFixpoint_dagAttractor [Finite V]
    (G : ParityGame V) (hser : G.arena.IsSerial) {k : ℕ} (hhi : ∀ v, G.prio v ≤ k)
    {W : Set V} (hW : IsDAG G.arena W) {v₀ : RealNode W}
    (hv₀ : v₀ ∈ evalFixpoint (dagAttractor G W k)) :
    v₀.val ∈ G.winningRegion := by
  classical
  have hser' := (Arena.isSerial_iff).mp hser
  let f := dagAttractor G W k
  have hlocal_ex : ∀ u : RealNode W, ∃ σ : V → V,
      (∀ x, G.arena.owner x = .exists → G.arena.edge x (σ x)) ∧
      (u ∈ evalFixpoint f →
        ∀ π : ωSequence V, G.arena.IsPlay π → π 0 = u.val →
          G.arena.IsCompatible .exists (Arena.positionalToStrategy σ) π →
          ∃ n > 0, ∃ hn : π n ∉ W, (∀ j, 0 < j → j < n → π j ∈ W) ∧
            ∃ p : Fin k, segmentMaxPrio G π 0 n = p.val + 1 ∧
              ⟨π n, hn⟩ ∈ ordWitnessTuple f u p) := by
    intro u
    by_cases hu : u ∈ evalFixpoint f
    · obtain ⟨σ, hglob, hattr⟩ := exists_global_attracting_strategy hser (ordSig_spec f hu).1
      exact ⟨σ, hglob, fun _ ↦ hattr⟩
    · exact ⟨fun x ↦ Classical.choose (hser' x), fun x _ ↦ Classical.choose_spec (hser' x),
        fun hu' ↦ absurd hu' hu⟩
  choose localStrat hlocal_glob hlocal_attr using hlocal_ex
  let μ : MemoryStrategy G.arena .exists (RealNode W) :=
    { init := v₀
      update := fun m _ w ↦ if hw : w ∈ W then m else ⟨w, hw⟩
      move := fun v m ↦ localStrat m v
      move_edge := fun v m ho ↦ hlocal_glob m v ho }
  rw [ParityGame.mem_winningRegion_iff, Arena.mem_winningRegion_iff]
  refine ⟨μ.toStrategy, ?_⟩
  rw [Arena.isWinningStrategy_iff]
  refine ⟨μ.isValidFrom_toStrategy v₀.val, fun π hplay h0 hcomp ↦ ?_⟩
  have hnext : ∀ n, ∃ m > n, π m ∉ W ∧ ∀ j, n < j → j < m → π j ∈ W :=
    fun n ↦ exists_first_real_after_of_isDAG hW hplay n
  let idx : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ Classical.choose (hnext prev))
  have hidx0 : idx 0 = 0 := rfl
  have hidx_step : ∀ r, idx r < idx (r + 1) ∧ π (idx (r + 1)) ∉ W ∧
      ∀ j, idx r < j → j < idx (r + 1) → π j ∈ W :=
    fun r ↦ Classical.choose_spec (hnext (idx r))
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun r ↦ (hidx_step r).1
  have hidx_real : ∀ r, π (idx r) ∉ W := by
    intro r
    cases r with
    | zero => rw [hidx0, h0]; exact v₀.2
    | succ r => exact (hidx_step r).2.1
  let realAt (r : ℕ) : RealNode W := ⟨π (idx r), hidx_real r⟩
  have hmem_track : ∀ t, ∀ r, idx r ≤ t → t < idx (r + 1) →
      μ.updatePlay μ.init (π.take t) (π t) = realAt r := by
    intro t
    induction t with
    | zero =>
      intro r hr1 _
      have hr0 : r = 0 := by
        rcases Nat.eq_zero_or_pos r with rfl | hpos
        · rfl
        · have := hidx_mono hpos
          omega
      subst hr0
      change μ.updatePlay μ.init [] (π 0) = realAt 0
      rw [MemoryStrategy.updatePlay_nil]
      exact Subtype.ext h0.symm
    | succ t ih =>
      intro r hr1 hr2
      rw [omegaSequence_take_succ, μ.updatePlay_append_singleton]
      by_cases hmemW : π (t + 1) ∈ W
      · have hlt : idx r ≤ t := by
          rcases eq_or_lt_of_le hr1 with heq | hlt
          · exact absurd hmemW (heq ▸ hidx_real r)
          · omega
        have hupd : μ.update (μ.updatePlay μ.init (π.take t) (π t)) (π t) (π (t + 1)) =
            μ.updatePlay μ.init (π.take t) (π t) := by
          change (if hw : π (t + 1) ∈ W then μ.updatePlay μ.init (π.take t) (π t) else _) = _
          simp only [hmemW, ↓reduceDIte]
        rw [hupd]
        exact ih r hlt (by omega)
      · have heq : t + 1 = idx r := by
          rcases eq_or_lt_of_le hr1 with heq | hlt
          · exact heq.symm
          · exact absurd ((hidx_step r).2.2 (t + 1) hlt hr2) hmemW
        have hupd : μ.update (μ.updatePlay μ.init (π.take t) (π t)) (π t) (π (t + 1)) =
            (⟨π (t + 1), hmemW⟩ : RealNode W) := by
          change (if hw : π (t + 1) ∈ W then _ else (⟨π (t + 1), hw⟩ : RealNode W)) =
            (⟨π (t + 1), hmemW⟩ : RealNode W)
          simp only [hmemW, ↓reduceDIte]
        rw [hupd]
        exact Subtype.ext (congrArg π heq)
  have hseg : ∀ r, realAt r ∈ evalFixpoint f ∧
      ∃ p : Fin k, segmentMaxPrio G π (idx r) (idx (r + 1)) = p.val + 1 ∧
        realAt (r + 1) ∈ ordWitnessTuple f (realAt r) p := by
    intro r
    have hstep_from : ∀ r', realAt r' ∈ evalFixpoint f →
        ∃ p : Fin k, segmentMaxPrio G π (idx r') (idx (r' + 1)) = p.val + 1 ∧
          realAt (r' + 1) ∈ ordWitnessTuple f (realAt r') p := by
      intro r' hr'
      have hcomp_seg : ∀ j, idx r' ≤ j → j < idx (r' + 1) →
          G.arena.owner (π j) = .exists → π (j + 1) = localStrat (realAt r') (π j) := by
        intro j hj1 hj2 ho
        have hc := (Arena.isCompatible_iff).mp hcomp j ho
        rw [MemoryStrategy.toStrategy_apply] at hc
        change π (j + 1) = localStrat (μ.updatePlay μ.init (π.take j) (π j)) (π j) at hc
        rwa [hmem_track j r' hj1 hj2] at hc
      exact attract_on_finite_segment hser (hlocal_glob (realAt r'))
        (hlocal_attr (realAt r') hr') hplay (hidx_step r').1 rfl (hidx_real (r' + 1))
        (hidx_step r').2.2 hcomp_seg
    induction r with
    | zero =>
      have hr0 : realAt 0 ∈ evalFixpoint f := by
        have heq : realAt 0 = v₀ := Subtype.ext h0
        rwa [heq]
      exact ⟨hr0, hstep_from 0 hr0⟩
    | succ r ih =>
      obtain ⟨hr, p, _, hmem⟩ := ih
      have hr1 : realAt (r + 1) ∈ evalFixpoint f := ((ordSig_spec f hr).2 p (realAt (r + 1)) hmem).1
      exact ⟨hr1, hstep_from (r + 1) hr1⟩
  choose p hp_eq hp_mem using fun r ↦ (hseg r).2
  obtain ⟨q, hev, hinf, hmax⟩ := parity_of_ordSig_descent (sig := ordSig f) (u := realAt) (idx := p)
    (fun r hodd ↦ ((ordSig_spec f (hseg r).1).2 (p r) (realAt (r + 1)) (hp_mem r)).2.1 hodd)
    (fun r hev ↦ ((ordSig_spec f (hseg r).1).2 (p r) (realAt (r + 1)) (hp_mem r)).2.2 hev)
  rw [parity_objective_iff_segmentMax G hhi π hidx0 hidx_mono]
  refine ⟨q, hev, hinf.mono fun r hr ↦ (hp_eq r).trans hr, ?_⟩
  intro q' hq' hfq'
  exact hmax q' hq' (hfq'.mono fun r hr ↦ (hp_eq r).symm.trans hr)

/-- Direct positional strategy gluing for positional DAGs (`main.tex:720-726`): when `W` is a
positional DAG, gluing the local attracting positional strategies yields a uniform positional
winning strategy on `G` directly without memory. -/
theorem exists_glued_positional_winningStrategy_of_isPositionalDAG [Finite V]
    (G : ParityGame V) (hser : G.arena.IsSerial) {k : ℕ} (hhi : ∀ v, G.prio v ≤ k)
    {W : Set V} (hpos : IsPositionalDAG G.arena W) :
    ∃ t : V → V, ∀ v : RealNode W, v ∈ evalFixpoint (dagAttractor G W k) →
      G.arena.IsPositionalWinning .exists G.objective t v.val := by
  classical
  have hser' := (Arena.isSerial_iff).mp hser
  let f := dagAttractor G W k
  have hlocal_ex : ∀ u : RealNode W, ∃ σ : V → V,
      (∀ x, G.arena.owner x = .exists → G.arena.edge x (σ x)) ∧
      (u ∈ evalFixpoint f →
        ∀ π : ωSequence V, G.arena.IsPlay π → π 0 = u.val →
          G.arena.IsCompatible .exists (Arena.positionalToStrategy σ) π →
          ∃ n > 0, ∃ hn : π n ∉ W, (∀ j, 0 < j → j < n → π j ∈ W) ∧
            ∃ p : Fin k, segmentMaxPrio G π 0 n = p.val + 1 ∧
              ⟨π n, hn⟩ ∈ ordWitnessTuple f u p) := by
    intro u
    by_cases hu : u ∈ evalFixpoint f
    · obtain ⟨σ, hglob, hattr⟩ := exists_global_attracting_strategy hser (ordSig_spec f hu).1
      exact ⟨σ, hglob, fun _ ↦ hattr⟩
    · exact ⟨fun x ↦ Classical.choose (hser' x), fun x _ ↦ Classical.choose_spec (hser' x),
        fun hu' ↦ absurd hu' hu⟩
  choose localStrat hlocal_glob hlocal_attr using hlocal_ex
  let t : V → V := fun x ↦
    if hx : x ∈ W then
      if ho : G.arena.owner x = .exists then
        let hex := hpos.2 x hx ho
        let u := Classical.choose hex.exists
        have hu : ReachableViaDAG G.arena W u x := Classical.choose_spec hex.exists
        localStrat ⟨u, hu.1⟩ x
      else
        Classical.choose (hser' x)
    else
      localStrat ⟨x, hx⟩ x
  have ht_glob : ∀ x, G.arena.owner x = .exists → G.arena.edge x (t x) := by
    intro x ho
    dsimp only [t]
    by_cases hx : x ∈ W
    · simp only [hx, ↓reduceDIte, ho]
      exact hlocal_glob _ x ho
    · simp only [hx, ↓reduceDIte]
      exact hlocal_glob ⟨x, hx⟩ x ho
  have ht_real : ∀ (u : RealNode W), t u.val = localStrat u u.val := by
    intro u
    dsimp only [t]
    simp only [u.2, ↓reduceDIte]
  have ht_dag : ∀ (u : RealNode W) {w : V}, w ∈ W → G.arena.owner w = .exists →
      ReachableViaDAG G.arena W u.val w → t w = localStrat u w := by
    intro u w hw ho hreach
    dsimp only [t]
    simp only [hw, ↓reduceDIte, ho]
    have huniq := (hpos.2 w hw ho).unique
      (Classical.choose_spec (hpos.2 w hw ho).exists) hreach
    have hsub : (⟨Classical.choose (hpos.2 w hw ho).exists,
        (Classical.choose_spec (hpos.2 w hw ho).exists).1⟩ : RealNode W) = u :=
      Subtype.ext huniq
    rw [hsub]
  refine ⟨t, fun v₀ hv₀ ↦ ?_⟩
  rw [Arena.isPositionalWinning_iff, Arena.isWinningStrategy_iff]
  refine ⟨Arena.isValidFrom_of_global (σ := Arena.positionalToStrategy t)
    (fun _ x ho ↦ by rw [Arena.positionalToStrategy_apply]; exact ht_glob x ho) v₀.val,
    fun π hplay h0 hcomp ↦ ?_⟩
  have hnext : ∀ n, ∃ m > n, π m ∉ W ∧ ∀ j, n < j → j < m → π j ∈ W :=
    fun n ↦ exists_first_real_after_of_isDAG hpos.1 hplay n
  let idx : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ Classical.choose (hnext prev))
  have hidx0 : idx 0 = 0 := rfl
  have hidx_step : ∀ r, idx r < idx (r + 1) ∧ π (idx (r + 1)) ∉ W ∧
      ∀ j, idx r < j → j < idx (r + 1) → π j ∈ W :=
    fun r ↦ Classical.choose_spec (hnext (idx r))
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun r ↦ (hidx_step r).1
  have hidx_real : ∀ r, π (idx r) ∉ W := by
    intro r
    cases r with
    | zero => rw [hidx0, h0]; exact v₀.2
    | succ r => exact (hidx_step r).2.1
  let realAt (r : ℕ) : RealNode W := ⟨π (idx r), hidx_real r⟩
  have hseg : ∀ r, realAt r ∈ evalFixpoint f ∧
      ∃ p : Fin k, segmentMaxPrio G π (idx r) (idx (r + 1)) = p.val + 1 ∧
        realAt (r + 1) ∈ ordWitnessTuple f (realAt r) p := by
    have hstep_from : ∀ r', realAt r' ∈ evalFixpoint f →
        ∃ p : Fin k, segmentMaxPrio G π (idx r') (idx (r' + 1)) = p.val + 1 ∧
          realAt (r' + 1) ∈ ordWitnessTuple f (realAt r') p := by
      intro r' hr'
      have hcomp_seg : ∀ j, idx r' ≤ j → j < idx (r' + 1) →
          G.arena.owner (π j) = .exists → π (j + 1) = localStrat (realAt r') (π j) := by
        intro j hj1 hj2 ho
        have hc := (Arena.isCompatible_iff).mp hcomp j ho
        rw [Arena.positionalToStrategy_apply] at hc
        rw [hc]
        rcases eq_or_lt_of_le hj1 with rfl | hlt
        · exact ht_real (realAt r')
        · have hjW : π j ∈ W := (hidx_step r').2.2 j hlt hj2
          have hreach : ReachableViaDAG G.arena W (realAt r').val (π j) :=
            reachableViaDAG_of_play_segment hplay (hidx_real r') hlt
              fun i hi1 hi2 ↦ (hidx_step r').2.2 i hi1 (lt_of_le_of_lt hi2 hj2)
          exact ht_dag (realAt r') hjW ho hreach
      exact attract_on_finite_segment hser (hlocal_glob (realAt r'))
        (hlocal_attr (realAt r') hr') hplay (hidx_step r').1 rfl (hidx_real (r' + 1))
        (hidx_step r').2.2 hcomp_seg
    intro r
    induction r with
    | zero =>
      have hr0 : realAt 0 ∈ evalFixpoint f := by
        have heq : realAt 0 = v₀ := Subtype.ext h0
        rwa [heq]
      exact ⟨hr0, hstep_from 0 hr0⟩
    | succ r ih =>
      obtain ⟨hr, p, _, hmem⟩ := ih
      have hr1 : realAt (r + 1) ∈ evalFixpoint f := ((ordSig_spec f hr).2 p (realAt (r + 1)) hmem).1
      exact ⟨hr1, hstep_from (r + 1) hr1⟩
  choose p hp_eq hp_mem using fun r ↦ (hseg r).2
  obtain ⟨q, hev, hinf, hmax⟩ := parity_of_ordSig_descent (sig := ordSig f) (u := realAt) (idx := p)
    (fun r hodd ↦ ((ordSig_spec f (hseg r).1).2 (p r) (realAt (r + 1)) (hp_mem r)).2.1 hodd)
    (fun r hev ↦ ((ordSig_spec f (hseg r).1).2 (p r) (realAt (r + 1)) (hp_mem r)).2.2 hev)
  rw [parity_objective_iff_segmentMax G hhi π hidx0 hidx_mono]
  refine ⟨q, hev, hinf.mono fun r hr ↦ (hp_eq r).trans hr, ?_⟩
  intro q' hq' hfq'
  exact hmax q' hq' (hfq'.mono fun r hr ↦ (hp_eq r).symm.trans hr)

/-- A finite `t`-compatible segment from real node `u` to real node `v` visiting only `W` in
between, with maximal priority `p + 1` on `[0, len)`. -/
private def HasDAGSegment (G : ParityGame V) (W : Set V) (t : V → V) {k : ℕ}
    (u v : RealNode W) (p : Fin k) : Prop :=
  ∃ (len : ℕ) (seg : ℕ → V), 0 < len ∧
    seg 0 = u.val ∧ seg len = v.val ∧
    (∀ j < len, G.arena.edge (seg j) (seg (j + 1))) ∧
    (∀ j < len, G.arena.owner (seg j) = .exists → seg (j + 1) = t (seg j)) ∧
    (∀ j, 0 < j → j < len → seg j ∈ W) ∧
    (Finset.range len).sup (fun j ↦ G.prio (seg j)) = p.val + 1

/-- Reverse direction (`⇐`) of Equation (2) (`eq:sfp`, `main.tex:743-769`): every real node in
`Win_G` belongs to `evalFixpoint (dagAttractor G W k)`. -/
theorem mem_evalFixpoint_dagAttractor_of_mem_winningRegion [Finite V]
    (G : ParityGame V) {k : ℕ} (hlo : ∀ v, 1 ≤ G.prio v) (hhi : ∀ v, G.prio v ≤ k)
    {W : Set V} (hW : IsDAG G.arena W) {v₀ : RealNode W}
    (hv₀ : v₀.val ∈ G.winningRegion) :
    v₀ ∈ evalFixpoint (dagAttractor G W k) := by
  classical
  let f := dagAttractor G W k
  obtain ⟨t, ht⟩ := exists_uniform_positional_winningStrategy G hhi
  let VbarOf (u : RealNode W) : Fin k → Set (RealNode W) :=
    fun p ↦ { v' : RealNode W | HasDAGSegment G W t u v' p }
  have hattr_u : ∀ u : RealNode W, u.val ∈ G.winningRegion →
      u ∈ f (VbarOf u) := by
    intro u hu
    rw [mem_dagAttractor_iff, canAttractWithinDAG_iff]
    refine ⟨t,
      ((Arena.isWinningStrategy_iff).mp ((Arena.isPositionalWinning_iff).mp (ht u.val hu))).1,
      fun π hplay h0 hcomp ↦ ?_⟩
    obtain ⟨n, hn0, hn, hmid⟩ := exists_first_real_after_of_isDAG hW hplay 0
    have hmax_lo : 1 ≤ segmentMaxPrio G π 0 n := by
      have hle := prio_le_segmentMaxPrio G π (le_refl 0) hn0
      have := hlo (π 0)
      omega
    have hmax_hi : segmentMaxPrio G π 0 n ≤ k :=
      segmentMaxPrio_le_of_forall G π fun j _ _ ↦ hhi (π j)
    let p : Fin k := ⟨segmentMaxPrio G π 0 n - 1, by omega⟩
    have hp : segmentMaxPrio G π 0 n = p.val + 1 := by
      dsimp only [p]
      omega
    refine ⟨n, hn0, hn, hmid, p, hp, ?_⟩
    refine ⟨n, fun j ↦ π j, hn0, h0, rfl,
      fun j _ ↦ (Arena.isPlay_iff).mp hplay j,
      fun j _ ho ↦ by
        have hc := (Arena.isCompatible_iff).mp hcomp j ho
        rwa [Arena.positionalToStrategy_apply] at hc,
      hmid, ?_⟩
    simpa only [segmentMaxPrio, Nat.sub_zero, Nat.zero_add] using hp
  -- Reachability preservation under `HasDAGSegment`: if `u ∈ Win_G` and `HasDAGSegment u v p`,
  -- then `v ∈ Win_G`.
  have hseg_win : ∀ u v : RealNode W, ∀ p : Fin k,
      u.val ∈ G.winningRegion → HasDAGSegment G W t u v p → v.val ∈ G.winningRegion := by
    intro u v p hu ⟨len, seg, _, h0, hlen, hedges, hcompat, _, _⟩
    have hpref : ∀ j ≤ len, ∃ hist, G.arena.CompatiblePrefix .exists
        (Arena.positionalToStrategy t) u.val hist (seg j) := by
      intro j hj
      induction j with
      | zero => exact ⟨[], h0.symm ▸ .start⟩
      | succ j ih =>
        obtain ⟨hist, hp⟩ := ih (Nat.le_of_succ_le hj)
        refine ⟨hist ++ [seg j], .step hp (hedges j hj) fun ho ↦ ?_⟩
        rw [Arena.positionalToStrategy_apply]
        exact hcompat j hj ho
    obtain ⟨hist, hp⟩ := hpref len le_rfl
    rw [hlen] at hp
    have hwin_v := Arena.isPositionalWinning_of_compatiblePrefix G.objective_tail (ht u.val hu) hp
    rw [ParityGame.mem_winningRegion_iff, Arena.mem_winningRegion_iff]
    exact ⟨Arena.positionalToStrategy t, (Arena.isPositionalWinning_iff).mp hwin_v⟩
  -- Define positional strategy `s` in `fixpointGame f` matching `main.tex:746-756`.
  let s : FixpointGameNode (RealNode W) k → FixpointGameNode (RealNode W) k := fun
    | .elem u => .tuple (VbarOf u)
    | x => x
  rw [evalFixpoint_eq_winningRegion_fixpointGame, ParityGame.mem_winningRegion_iff,
    Arena.mem_winningRegion_iff]
  refine ⟨Arena.positionalToStrategy s, ?_⟩
  rw [Arena.isWinningStrategy_iff, Arena.isValidFrom_iff]
  refine ⟨?_, ?_⟩
  · intro hist node hpref hown
    have hinv : ∀ h n, (fixpointGame f).arena.CompatiblePrefix .exists
        (Arena.positionalToStrategy s) (.elem v₀) h n →
        match n with
        | .elem u => u.val ∈ G.winningRegion
        | .tuple X => ∃ u : RealNode W, u.val ∈ G.winningRegion ∧ X = VbarOf u
        | .pair u _ => u.val ∈ G.winningRegion := by
      intro h n hp
      induction hp with
      | start => exact hv₀
      | @step h' a b _ he hc ih =>
        rw [fixpointGame_edge_iff] at he
        cases a with
        | elem u =>
          have hbe : b = .tuple (VbarOf u) := by
            simpa only [Arena.positionalToStrategy_apply] using hc (fixpointGame_owner_elem f u)
          subst hbe
          exact ⟨u, ih, rfl⟩
        | tuple X =>
          cases b with
          | elem _ => exact False.elim he
          | tuple _ => exact False.elim he
          | pair v' p =>
            obtain ⟨u, hu, rfl⟩ := ih
            exact hseg_win u v' p hu he
        | pair u p =>
          cases b with
          | elem u' =>
            have hEq : u' = u := he
            subst hEq
            exact ih
          | tuple _ => exact False.elim he
          | pair _ _ => exact False.elim he
    have hn := hinv hist node hpref
    cases node with
    | elem u =>
      rw [Arena.positionalToStrategy_apply, fixpointGame_edge_elem_tuple]
      exact hattr_u u hn
    | tuple _ => rw [fixpointGame_owner_tuple] at hown; cases hown
    | pair _ _ => rw [fixpointGame_owner_pair] at hown; cases hown
  · intro τ hplayτ h0τ hcompτ
    rw [Arena.isCompatible_iff] at hcompτ
    obtain ⟨u, X, p, hu0, htri⟩ := fixpointGame_play_tripartite f hplayτ h0τ
    have hseg_ex : ∀ r, HasDAGSegment G W t (u r) (u (r + 1)) (p r) := by
      intro r
      have hc := hcompτ (3 * r) (by rw [(htri r).1, fixpointGame_owner_elem])
      rw [(htri r).1, (htri r).2.1, Arena.positionalToStrategy_apply] at hc
      have hXr : X r = VbarOf (u r) := FixpointGameNode.tuple.inj hc
      have hmem := (htri r).2.2.2.2
      rwa [hXr] at hmem
    choose len seg hlen_pos hseg0 hsegl hseg_edge hseg_comp hseg_mid hseg_max using hseg_ex
    -- Concatenate the finite segments `seg r` using cumulative offsets `off r`.
    let off : ℕ → ℕ := Nat.rec 0 (fun r acc ↦ acc + len r)
    have hoff0 : off 0 = 0 := rfl
    have hoff_succ : ∀ r, off (r + 1) = off r + len r := fun _ ↦ rfl
    have hoff_mono : StrictMono off :=
      strictMono_nat_of_lt_succ fun r ↦ by rw [hoff_succ]; have := hlen_pos r; omega
    have hoff_ge : ∀ r, r ≤ off r := by
      intro r
      induction r with
      | zero => exact Nat.zero_le _
      | succ r ih => rw [hoff_succ]; have := hlen_pos r; omega
    have hblock : ∀ n, ∃ r, off r ≤ n ∧ n < off (r + 1) := by
      intro n
      have hex : ∃ r, n < off (r + 1) :=
        ⟨n, lt_of_lt_of_le (Nat.lt_add_one n) (hoff_ge (n + 1))⟩
      refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
      cases hr : Nat.find hex with
      | zero => rw [hoff0]; exact Nat.zero_le _
      | succ r' =>
        have := Nat.find_min hex (show r' < Nat.find hex by rw [hr]; exact Nat.lt_add_one r')
        omega
    let blk (n : ℕ) : ℕ := Classical.choose (hblock n)
    have hblk_spec : ∀ n, off (blk n) ≤ n ∧ n < off (blk n + 1) :=
      fun n ↦ Classical.choose_spec (hblock n)
    have hblk_unique : ∀ n r, off r ≤ n → n < off (r + 1) → blk n = r := by
      intro n r hr1 hr2
      obtain ⟨h1, h2⟩ := hblk_spec n
      rcases lt_trichotomy (blk n) r with hlt | heq | hgt
      · have hle : off (blk n + 1) ≤ off r := hoff_mono.monotone (Nat.succ_le_of_lt hlt)
        omega
      · exact heq
      · have hle : off (r + 1) ≤ off (blk n) := hoff_mono.monotone (Nat.succ_le_of_lt hgt)
        omega
    let π : ωSequence V := ⟨fun n ↦ seg (blk n) (n - off (blk n))⟩
    have hπ_at : ∀ r d, d < len r → π (off r + d) = seg r d := by
      intro r d hd
      have hb : blk (off r + d) = r := hblk_unique (off r + d) r (Nat.le_add_right _ _)
        (by rw [hoff_succ]; omega)
      change seg (blk (off r + d)) (off r + d - off (blk (off r + d))) = seg r d
      rw [hb, Nat.add_sub_cancel_left]
    have hπ_off : ∀ r, π (off r) = (u r).val := by
      intro r
      have := hπ_at r 0 (hlen_pos r)
      rw [Nat.add_zero, hseg0 r] at this
      exact this
    have hπ_play : G.arena.IsPlay π := by
      rw [Arena.isPlay_iff]
      intro n
      set r := blk n with hr_def
      obtain ⟨h1, h2⟩ := hblk_spec n
      rw [← hr_def] at h1 h2
      let d := n - off r
      have hd : d < len r := by rw [hoff_succ] at h2; omega
      have hn_eq : n = off r + d := by omega
      have hπn : π n = seg r d := by rw [hn_eq, hπ_at r d hd]
      rw [hπn]
      by_cases hd1 : d + 1 < len r
      · have hπn1 : π (n + 1) = seg r (d + 1) := by
          rw [show n + 1 = off r + (d + 1) by omega, hπ_at r (d + 1) hd1]
        rw [hπn1]
        exact hseg_edge r d hd
      · have hdeq : d + 1 = len r := by omega
        have hπn1 : π (n + 1) = seg r (d + 1) := by
          rw [show n + 1 = off (r + 1) by rw [hoff_succ]; omega, hπ_off (r + 1), hdeq, hsegl r]
        rw [hπn1]
        exact hseg_edge r d hd
    have hπ_0 : π 0 = v₀.val := by
      rw [← hoff0, hπ_off 0, hu0]
    have hπ_comp : G.arena.IsCompatible .exists (Arena.positionalToStrategy t) π := by
      rw [Arena.isCompatible_iff]
      intro n ho
      rw [Arena.positionalToStrategy_apply]
      set r := blk n with hr_def
      obtain ⟨h1, h2⟩ := hblk_spec n
      rw [← hr_def] at h1 h2
      let d := n - off r
      have hd : d < len r := by rw [hoff_succ] at h2; omega
      have hn_eq : n = off r + d := by omega
      have hπn : π n = seg r d := by rw [hn_eq, hπ_at r d hd]
      rw [hπn] at ho ⊢
      by_cases hd1 : d + 1 < len r
      · rw [show n + 1 = off r + (d + 1) by omega, hπ_at r (d + 1) hd1]
        exact hseg_comp r d hd ho
      · have hdeq : d + 1 = len r := by omega
        rw [show n + 1 = off (r + 1) by rw [hoff_succ]; omega, hπ_off (r + 1), ← hsegl r, ← hdeq]
        exact hseg_comp r d hd ho
    have hπ_win : G.objective π :=
      ((Arena.isWinningStrategy_iff).mp ((Arena.isPositionalWinning_iff).mp (ht v₀.val hv₀))).2
        π hπ_play hπ_0 hπ_comp
    rw [parity_objective_iff_segmentMax G hhi π hoff0 hoff_mono] at hπ_win
    have hseg_eq : ∀ r, segmentMaxPrio G π (off r) (off (r + 1)) = (p r).val + 1 := by
      intro r
      unfold segmentMaxPrio
      rw [hoff_succ, Nat.add_sub_cancel_left]
      have hcongr : (Finset.range (len r)).sup (fun d ↦ G.prio (π (off r + d))) =
          (Finset.range (len r)).sup (fun d ↦ G.prio (seg r d)) := by
        apply Finset.sup_congr rfl
        intro d hd
        rw [hπ_at r d (Finset.mem_range.mp hd)]
      rw [hcongr, hseg_max r]
    obtain ⟨q, hevq, hinfq, hmaxq⟩ := hπ_win
    have hq1 : 1 ≤ q := by
      obtain ⟨r, _, hr⟩ := Filter.frequently_atTop.mp hinfq 0
      rw [hseg_eq r] at hr
      omega
    have htri' : ∀ r, τ (3 * r) = .elem (u r) ∧ τ (3 * r + 1) = .tuple (X r) ∧
        τ (3 * r + 2) = .pair (u (r + 1)) (p r) :=
      fun r ↦ ⟨(htri r).1, (htri r).2.1, (htri r).2.2.1⟩
    rw [ParityGame.objective_iff]
    refine ⟨q, hevq, ?_, ?_⟩
    · rw [fixpointGame_frequently_prio_iff f htri' hq1]
      exact hinfq.mono fun r hr ↦ (hseg_eq r).symm.trans hr
    · intro q' hq' hfq'
      rw [fixpointGame_frequently_prio_iff f htri' (by omega)] at hfq'
      exact hmaxq q' hq' (hfq'.mono fun r hr ↦ (hseg_eq r).trans hr)

/-- **Equation (2) (`eq:sfp`, `main.tex:673-676`, elementwise form)**: For any finite serial
parity game `G` with priorities in `{1, ..., k}` and any DAG `W ⊆ V` (including every positional
DAG), a real node `v ∈ V' = V \ W` belongs to `Win_G` iff it belongs to the nested fixpoint
`ν Y_k. μ Y_{k-1}. ... μ Y_1. DAttr_W(Y_1, ..., Y_k)`. -/
theorem mem_winningRegion_iff_mem_evalFixpoint_dagAttractor [Finite V]
    (G : ParityGame V) (hser : G.arena.IsSerial) {k : ℕ}
    (hlo : ∀ v, 1 ≤ G.prio v) (hhi : ∀ v, G.prio v ≤ k)
    {W : Set V} (hW : IsDAG G.arena W) (v : RealNode W) :
    v.val ∈ G.winningRegion ↔ v ∈ evalFixpoint (dagAttractor G W k) :=
  ⟨mem_evalFixpoint_dagAttractor_of_mem_winningRegion G hlo hhi hW,
   mem_winningRegion_of_mem_evalFixpoint_dagAttractor G hser hhi hW⟩

/-- **Equation (2) (`eq:sfp`, `main.tex:673-676`, set equality)**:
`Win_G ∩ V' = ν Y_k. μ Y_{k-1}. ... μ Y_1. DAttr_W(Y_1, ..., Y_k)`. -/
theorem winningRegion_inter_realNodes_eq_evalFixpoint_dagAttractor [Finite V]
    (G : ParityGame V) (hser : G.arena.IsSerial) {k : ℕ}
    (hlo : ∀ v, 1 ≤ G.prio v) (hhi : ∀ v, G.prio v ≤ k)
    {W : Set V} (hW : IsDAG G.arena W) :
    G.winningRegion ∩ Wᶜ = Subtype.val '' evalFixpoint (dagAttractor G W k) := by
  ext v
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_image]
  constructor
  · rintro ⟨hv, hreal⟩
    exact ⟨⟨v, hreal⟩, (mem_winningRegion_iff_mem_evalFixpoint_dagAttractor G hser hlo hhi hW
      ⟨v, hreal⟩).mp hv, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(mem_winningRegion_iff_mem_evalFixpoint_dagAttractor G hser hlo hhi hW u).mpr hu, u.2⟩

end MainEquation

end Papers.arxiv_2404_13687
