module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Giannetti, "Games on Graphs: A
   Time-Efficient Algorithm for Solving Finite Reachability and Safety Games", arXiv:2406.05245,
   https://arxiv.org/abs/2406.05245. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2406_05245.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Determinacy of Reachability Games and Reachability–Safety Duality

This module formalizes the core theoretical results in Section 1.2 of Christian Giannetti,
*"Games on Graphs: A Time-Efficient Algorithm for Solving Finite Reachability and Safety Games"*
(`arXiv:2406.05245`, `main.tex:141-217`):

- The controllable predecessor operator `cpre` and inductive attractor stages `attrStep`
  (`main.tex:149-155`), together with monotonicity, stabilization in at most `|V|` stages on
  finite graphs, and characterization via `OrderHom.lfp`.
- The rank function `attrRank : V → ℕ∞` (`main.tex:163-172`) and its two defining properties
  `(i)` and `(ii)` (`main.tex:174-192`).
- Constructive rank-descent and trap memoryless strategies (`main.tex:193-194`).
- The **Theorem of determinacy of reachability games** (`main.tex:145`) and the positional
  determinacy part of the **First corollary** (`main.tex:200`).
- **Duality of reachability and safety games** (`main.tex:202-215`) and the positional
  determinacy part of the **Second corollary** (`main.tex:216`).
-/

public section

namespace Papers.arxiv_2406_05245

open Cslib Cslib.ωSequence

namespace GameGraph

variable {V : Type*}

/-- The controllable predecessor operator `CPre_p(X)` for player `p` (`main.tex:151-152`,
`main.tex:255-257`): positions in `V_p` with a successor in `X`, together with positions in
`V_{p.other}` all of whose successors lie in `X`. -/
@[expose]
public def cpre (G : GameGraph V) (p : Player) (X : Set V) : Set V :=
  { v | G.owner v = p ∧ (G.succ v ∩ X).Nonempty } ∪
  { v | G.owner v = p.other ∧ G.succ v ⊆ X }

/-- Membership characterization for `G.cpre p X`. -/
theorem mem_cpre_iff {G : GameGraph V} {p : Player} {X : Set V} {v : V} :
    v ∈ G.cpre p X ↔
      (G.owner v = p ∧ ∃ w ∈ G.succ v, w ∈ X) ∨
      (G.owner v = p.other ∧ ∀ w ∈ G.succ v, w ∈ X) := by
  simp only [cpre, Set.mem_union, Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff,
    Set.subset_def]

/-- `G.cpre p` is monotone in `X`. -/
theorem cpre_mono (G : GameGraph V) (p : Player) : Monotone (G.cpre p) := by
  intro X Y hXY v hv
  rw [mem_cpre_iff] at hv ⊢
  rcases hv with ⟨hown, w, hw, hwX⟩ | ⟨hown, hall⟩
  · exact Or.inl ⟨hown, w, hw, hXY hwX⟩
  · exact Or.inr ⟨hown, fun w hw ↦ hXY (hall w hw)⟩

/-- Exact De Morgan duality of controllable predecessors (`main.tex:260`):
`(CPre_p(X))ᶜ = CPre_{p.other}(Xᶜ)`. -/
theorem compl_cpre (G : GameGraph V) (p : Player) (X : Set V) :
    (G.cpre p X)ᶜ = G.cpre p.other Xᶜ := by
  ext v
  simp only [Set.mem_compl_iff, mem_cpre_iff, Player.other_other]
  rcases Player.eq_or_eq_other p (G.owner v) with h | h
  · constructor
    · intro hnot
      right
      refine ⟨h, fun w hw hwX ↦ hnot (Or.inl ⟨h, w, hw, hwX⟩)⟩
    · rintro (⟨h', _⟩ | ⟨_, hall⟩)
      · exact absurd (h.symm.trans h') (Player.ne_other p)
      · rintro (⟨_, w, hw, hwX⟩ | ⟨h', _⟩)
        · exact hall w hw hwX
        · exact absurd (h.symm.trans h') (Player.ne_other p)
  · constructor
    · intro hnot
      left
      refine ⟨h, ?_⟩
      by_contra hnone
      push Not at hnone
      exact hnot (Or.inr ⟨h, hnone⟩)
    · rintro (⟨_, w, hw, hwX⟩ | ⟨h', _⟩)
      · rintro (⟨h', _⟩ | ⟨_, hall⟩)
        · exact absurd (h.symm.trans h') (Player.other_ne p)
        · exact hwX (hall w hw)
      · exact absurd (h.symm.trans h') (Player.other_ne p)

/-- Controllable predecessor under swapping player roles. -/
theorem cpre_swapPlayers (G : GameGraph V) (p : Player) (X : Set V) :
    G.swapPlayers.cpre p X = G.cpre p.other X := by
  ext v
  simp only [mem_cpre_iff, swapPlayers_owner, swapPlayers_succ, Player.other_other]
  constructor
  · rintro (⟨h, hex⟩ | ⟨h, hall⟩)
    · exact Or.inl ⟨by simpa [Player.other_other] using congrArg Player.other h, hex⟩
    · exact Or.inr ⟨by simpa [Player.other_other] using congrArg Player.other h, hall⟩
  · rintro (⟨h, hex⟩ | ⟨h, hall⟩)
    · exact Or.inl ⟨by simp [h], hex⟩
    · exact Or.inr ⟨by simp [h], hall⟩

/-- The `i`-th attractor stage `Attr^p_i(F)` (`main.tex:149-152`):
`Attr^p_0(F) = F` and `Attr^p_{i+1}(F) = Attr^p_i(F) ∪ CPre_p(Attr^p_i(F))`. -/
@[expose]
public def attrStep (G : GameGraph V) (p : Player) (F : Set V) : ℕ → Set V
  | 0 => F
  | i + 1 => attrStep G p F i ∪ G.cpre p (attrStep G p F i)

/-- Base stage `Attr^p_0(F) = F`. -/
@[simp]
theorem attrStep_zero (G : GameGraph V) (p : Player) (F : Set V) :
    G.attrStep p F 0 = F := rfl

/-- Inductive stage `Attr^p_{i+1}(F) = Attr^p_i(F) ∪ CPre_p(Attr^p_i(F))`. -/
@[simp]
theorem attrStep_succ (G : GameGraph V) (p : Player) (F : Set V) (i : ℕ) :
    G.attrStep p F (i + 1) = G.attrStep p F i ∪ G.cpre p (G.attrStep p F i) := rfl

/-- Each stage is contained in the next stage. -/
theorem attrStep_subset_succ (G : GameGraph V) (p : Player) (F : Set V) (i : ℕ) :
    G.attrStep p F i ⊆ G.attrStep p F (i + 1) :=
  Set.subset_union_left

/-- The attractor sequence `i ↦ Attr^p_i(F)` is monotonically increasing (`main.tex:155`). -/
theorem attrStep_mono (G : GameGraph V) (p : Player) (F : Set V) :
    Monotone (G.attrStep p F) :=
  monotone_nat_of_le_succ (G.attrStep_subset_succ p F)

/-- Every stage contains the target set `F`. -/
theorem subset_attrStep (G : GameGraph V) (p : Player) (F : Set V) (i : ℕ) :
    F ⊆ G.attrStep p F i :=
  G.attrStep_mono p F (Nat.zero_le i)

/-- Once two consecutive stages coincide, all subsequent stages remain equal. -/
theorem attrStep_eq_of_eq_succ {G : GameGraph V} {p : Player} {F : Set V} {k : ℕ}
    (hk : G.attrStep p F (k + 1) = G.attrStep p F k) :
    ∀ n : ℕ, k ≤ n → G.attrStep p F n = G.attrStep p F k := by
  intro n hkn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  clear hkn
  induction d with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, attrStep_succ, ih, ← attrStep_succ, hk]

/-- On a finite graph, the attractor sequence reaches a fixed point after at most `|V|` stages:
`Attr^p_{|V|+1}(F) = Attr^p_{|V|}(F)` (`main.tex:155`). -/
theorem attrStep_stabilizes [Fintype V] (G : GameGraph V) (p : Player) (F : Set V) :
    G.attrStep p F (Fintype.card V + 1) = G.attrStep p F (Fintype.card V) := by
  classical
  let s : ℕ → Finset V := fun i ↦ (G.attrStep p F i).toFinset
  have hs_mono : ∀ i, s i ⊆ s (i + 1) := fun i v hv ↦ by
    simp only [s, Set.mem_toFinset] at hv ⊢
    exact G.attrStep_subset_succ p F i hv
  by_contra hne
  have hstrict : ∀ i ≤ Fintype.card V, s i ⊂ s (i + 1) := by
    intro i hi
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hs_mono i, fun heq ↦ hne ?_⟩
    have hset : G.attrStep p F (i + 1) = G.attrStep p F i := by
      ext v
      have hv := Finset.ext_iff.mp heq v
      simpa only [s, Set.mem_toFinset] using hv.symm
    have h1 := G.attrStep_eq_of_eq_succ hset (Fintype.card V + 1) (Nat.le_succ_of_le hi)
    have h2 := G.attrStep_eq_of_eq_succ hset (Fintype.card V) hi
    exact h1.trans h2.symm
  have hcard : ∀ i ≤ Fintype.card V + 1, i ≤ (s i).card := by
    intro i hi
    induction i with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk : k ≤ Fintype.card V := Nat.le_of_succ_le_succ hi
      have hlt : (s k).card < (s (k + 1)).card := Finset.card_lt_card (hstrict k hk)
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (Nat.le_succ_of_le hk)) hlt)
  have hbig : Fintype.card V + 1 ≤ (s (Fintype.card V + 1)).card := hcard _ le_rfl
  have hle : (s (Fintype.card V + 1)).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- The attractor `Attr^p(F) = ⋃ i, Attr^p_i(F)` of `F` for player `p` (`main.tex:155`). -/
@[expose]
public def attr (G : GameGraph V) (p : Player) (F : Set V) : Set V :=
  ⋃ i : ℕ, G.attrStep p F i

/-- Membership in `G.attr p F` iff membership in some finite stage `G.attrStep p F i`. -/
theorem mem_attr_iff {G : GameGraph V} {p : Player} {F : Set V} {v : V} :
    v ∈ G.attr p F ↔ ∃ i : ℕ, v ∈ G.attrStep p F i := by
  simp only [attr, Set.mem_iUnion]

/-- Every stage `Attr^p_i(F)` is contained in `Attr^p(F)`. -/
theorem attrStep_subset_attr (G : GameGraph V) (p : Player) (F : Set V) (i : ℕ) :
    G.attrStep p F i ⊆ G.attr p F :=
  Set.subset_iUnion (G.attrStep p F) i

/-- The target set `F` is contained in `Attr^p(F)`. -/
theorem subset_attr (G : GameGraph V) (p : Player) (F : Set V) :
    F ⊆ G.attr p F :=
  G.attrStep_subset_attr p F 0

/-- On a finite graph, `Attr^p(F)` equals the `|V|`-th stage `Attr^p_{|V|}(F)` (`main.tex:155`). -/
theorem attr_eq_attrStep_card [Fintype V] (G : GameGraph V) (p : Player) (F : Set V) :
    G.attr p F = G.attrStep p F (Fintype.card V) := by
  apply Set.Subset.antisymm
  · intro v hv
    rw [mem_attr_iff] at hv
    obtain ⟨i, hi⟩ := hv
    rcases le_total i (Fintype.card V) with hle | hge
    · exact G.attrStep_mono p F hle hi
    · rw [G.attrStep_eq_of_eq_succ (G.attrStep_stabilizes p F) i hge] at hi
      exact hi
  · exact G.attrStep_subset_attr p F (Fintype.card V)

/-- On a finite graph, `Attr^p(F)` is closed under `CPre_p`:
`Attr^p(F) = Attr^p(F) ∪ CPre_p(Attr^p(F))` (`main.tex:155`). -/
theorem attr_fixedPoint [Finite V] (G : GameGraph V) (p : Player) (F : Set V) :
    G.attr p F ∪ G.cpre p (G.attr p F) = G.attr p F := by
  cases nonempty_fintype V
  rw [G.attr_eq_attrStep_card p F, ← attrStep_succ, G.attrStep_stabilizes p F]

/-- `CPre_p(Attr^p(F)) ⊆ Attr^p(F)` on any finite graph. -/
theorem cpre_attr_subset [Finite V] (G : GameGraph V) (p : Player) (F : Set V) :
    G.cpre p (G.attr p F) ⊆ G.attr p F := by
  intro v hv
  rw [← G.attr_fixedPoint p F]
  exact Or.inr hv

/-- The monotone operator `X ↦ F ∪ CPre_p(X)` whose least fixed point is `Attr^p(F)`. -/
@[expose]
public def attrHom (G : GameGraph V) (p : Player) (F : Set V) : Set V →o Set V where
  toFun X := F ∪ G.cpre p X
  monotone' _ _ hXY := Set.union_subset_union_right F (G.cpre_mono p hXY)

/-- On a finite graph, `Attr^p(F)` is the least fixed point `OrderHom.lfp` of
`X ↦ F ∪ CPre_p(X)`. -/
theorem attr_eq_lfp [Finite V] (G : GameGraph V) (p : Player) (F : Set V) :
    G.attr p F = (G.attrHom p F).lfp := by
  apply Set.Subset.antisymm
  · intro v hv
    rw [mem_attr_iff] at hv
    obtain ⟨i, hi⟩ := hv
    have hstep : ∀ k, G.attrStep p F k ⊆ (G.attrHom p F).lfp := by
      intro k
      induction k with
      | zero =>
        calc
          F ⊆ F ∪ G.cpre p (G.attrHom p F).lfp := Set.subset_union_left
          _ = (G.attrHom p F).lfp := (G.attrHom p F).map_lfp
      | succ m ih =>
        rw [attrStep_succ]
        refine Set.union_subset ih ?_
        calc
          G.cpre p (G.attrStep p F m) ⊆ G.cpre p (G.attrHom p F).lfp := G.cpre_mono p ih
          _ ⊆ F ∪ G.cpre p (G.attrHom p F).lfp := Set.subset_union_right
          _ = (G.attrHom p F).lfp := (G.attrHom p F).map_lfp
    exact hstep i hi
  · apply OrderHom.lfp_le
    exact Set.union_subset (G.subset_attr p F) (G.cpre_attr_subset p F)

/-- The attractor rank function `rank : V → ℕ∞` (`main.tex:163-172`), mapping each `v ∈ Attr^p(F)`
to the least stage `i` at which `v ∈ Attr^p_i(F)`, and each `v ∉ Attr^p(F)` to `⊤` (`∞`). -/
public noncomputable def attrRank (G : GameGraph V) (p : Player) (F : Set V) (v : V) : ℕ∞ := by
  classical
  exact if h : v ∈ G.attr p F then (Nat.find (mem_attr_iff.mp h) : ℕ∞) else ⊤

/-- `rank(v) = ∞` iff `v ∉ Attr^p(F)` (`main.tex:169`). -/
theorem attrRank_eq_top_iff {G : GameGraph V} {p : Player} {F : Set V} {v : V} :
    G.attrRank p F v = ⊤ ↔ v ∉ G.attr p F := by
  classical
  unfold attrRank
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `rank(v) ≠ ∞` iff `v ∈ Attr^p(F)`. -/
theorem attrRank_ne_top_iff {G : GameGraph V} {p : Player} {F : Set V} {v : V} :
    G.attrRank p F v ≠ ⊤ ↔ v ∈ G.attr p F := by
  rw [ne_eq, attrRank_eq_top_iff, not_not]

/-- If `v ∈ Attr^p_i(F)`, then `rank(v) ≤ i`. -/
theorem attrRank_le_of_mem_attrStep {G : GameGraph V} {p : Player} {F : Set V}
    {v : V} {i : ℕ} (hv : v ∈ G.attrStep p F i) :
    G.attrRank p F v ≤ i := by
  classical
  have hmem : v ∈ G.attr p F := G.attrStep_subset_attr p F i hv
  simp only [attrRank, hmem, ↓reduceDIte]
  exact_mod_cast Nat.find_min' (mem_attr_iff.mp hmem) hv

/-- `rank(v) = 0` iff `v ∈ F`. -/
theorem attrRank_eq_zero_iff {G : GameGraph V} {p : Player} {F : Set V} {v : V} :
    G.attrRank p F v = 0 ↔ v ∈ F := by
  classical
  unfold attrRank
  split_ifs with h
  · constructor
    · intro h0
      have hfind : Nat.find (mem_attr_iff.mp h) = 0 := by exact_mod_cast h0
      have hspec := Nat.find_spec (mem_attr_iff.mp h)
      rwa [hfind, attrStep_zero] at hspec
    · intro hvF
      have hle : Nat.find (mem_attr_iff.mp h) ≤ 0 := Nat.find_min' (mem_attr_iff.mp h) hvF
      have h0 : Nat.find (mem_attr_iff.mp h) = 0 := Nat.eq_zero_of_le_zero hle
      simp [h0]
  · constructor
    · intro h0
      exact absurd h0 (by simp)
    · intro hvF
      exact absurd (G.subset_attr p F hvF) h

/-- **Rank property (i)** (`main.tex:174-183`): for every `v ∈ Attr^p(F)`, either
- `v ∈ F`, or
- `v ∈ V_p \ F` and some successor `w ∈ E⁺(v)` satisfies `rank(w) < rank(v)`, or
- `v ∈ V_{p.other} \ F` and every successor `w ∈ E⁺(v)` satisfies `rank(w) < rank(v)`. -/
theorem attrRank_prop_i {G : GameGraph V} {p : Player} {F : Set V} {v : V}
    (hv : v ∈ G.attr p F) :
    v ∈ F ∨
    (G.owner v = p ∧ v ∉ F ∧ ∃ w ∈ G.succ v, G.attrRank p F w < G.attrRank p F v) ∨
    (G.owner v = p.other ∧ v ∉ F ∧ ∀ w ∈ G.succ v, G.attrRank p F w < G.attrRank p F v) := by
  classical
  by_cases hvF : v ∈ F
  · exact Or.inl hvF
  · right
    let k := Nat.find (mem_attr_iff.mp hv)
    have hrank : G.attrRank p F v = (k : ℕ∞) := by
      simp only [attrRank, hv, ↓reduceDIte, k]
    have hk_spec : v ∈ G.attrStep p F k := Nat.find_spec (mem_attr_iff.mp hv)
    have hk_ne : k ≠ 0 := by
      intro h0
      rw [h0, attrStep_zero] at hk_spec
      exact hvF hk_spec
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    have hnot_m : v ∉ G.attrStep p F m :=
      Nat.find_min (mem_attr_iff.mp hv) (by omega)
    rw [hm, attrStep_succ] at hk_spec
    have hcpre : v ∈ G.cpre p (G.attrStep p F m) := hk_spec.resolve_left hnot_m
    rw [mem_cpre_iff] at hcpre
    have hlt_m : (m : ℕ∞) < (k : ℕ∞) := by
      rw [hm]
      exact_mod_cast Nat.lt_succ_self m
    rcases hcpre with ⟨hown, w, hw, hwm⟩ | ⟨hown, hall⟩
    · left
      refine ⟨hown, hvF, w, hw, ?_⟩
      rw [hrank]
      exact lt_of_le_of_lt (G.attrRank_le_of_mem_attrStep hwm) hlt_m
    · right
      refine ⟨hown, hvF, fun w hw ↦ ?_⟩
      rw [hrank]
      exact lt_of_le_of_lt (G.attrRank_le_of_mem_attrStep (hall w hw)) hlt_m

/-- **Rank property (ii)** (`main.tex:184-192`): on a finite graph, for every `v ∉ Attr^p(F)`,
either
- `v ∈ V_p` and every successor `w ∈ E⁺(v)` satisfies `rank(w) = ∞`, or
- `v ∈ V_{p.other}` and some successor `w ∈ E⁺(v)` satisfies `rank(w) = ∞`. -/
theorem attrRank_prop_ii [Finite V] {G : GameGraph V} {p : Player} {F : Set V} {v : V}
    (hv : v ∉ G.attr p F) :
    (G.owner v = p ∧ ∀ w ∈ G.succ v, G.attrRank p F w = ⊤) ∨
    (G.owner v = p.other ∧ ∃ w ∈ G.succ v, G.attrRank p F w = ⊤) := by
  have hnot_cpre : v ∉ G.cpre p (G.attr p F) := fun hc ↦ hv (G.cpre_attr_subset p F hc)
  have hcompl : v ∈ G.cpre p.other (G.attr p F)ᶜ := by
    rw [← G.compl_cpre p (G.attr p F)]
    exact hnot_cpre
  rw [mem_cpre_iff, Player.other_other] at hcompl
  rcases hcompl with ⟨hown, w, hw, hw_not⟩ | ⟨hown, hall⟩
  · right
    exact ⟨hown, w, hw, attrRank_eq_top_iff.mpr hw_not⟩
  · left
    exact ⟨hown, fun w hw ↦ attrRank_eq_top_iff.mpr (hall w hw)⟩

/-- Constructive rank-descending memoryless strategy `f : V₀ → V` for Player 0 (`main.tex:193`):
for `v ∈ Attr⁰(F) \ F`, selects a successor `f(v) ∈ E⁺(v)` with `rank(f(v)) < rank(v)`. -/
public noncomputable def attrMemorylessStrategy0 (G : GameGraph V) (hnd : G.NoDeadEnds)
    (F : Set V) : G.MemorylessStrategy .player0 := by
  classical
  refine
    { move := fun v hv ↦
        if h : v ∈ G.attr .player0 F ∧ v ∉ F then
          (by
            rcases G.attrRank_prop_i h.1 with hvF | ⟨_, _, hex⟩ | ⟨h1, _, _⟩
            · exact absurd hvF h.2
            · exact hex
            · exact absurd (hv.symm.trans h1) (by decide) :
              ∃ w ∈ G.succ v, G.attrRank .player0 F w < G.attrRank .player0 F v).choose
        else
          (hnd v).choose
      move_adj := fun v hv ↦ ?_ }
  split_ifs with h
  · exact (by
      rcases G.attrRank_prop_i h.1 with hvF | ⟨_, _, hex⟩ | ⟨h1, _, _⟩
      · exact absurd hvF h.2
      · exact hex
      · exact absurd (hv.symm.trans h1) (by decide) :
        ∃ w ∈ G.succ v, G.attrRank .player0 F w < G.attrRank .player0 F v).choose_spec.1
  · exact (hnd v).choose_spec

/-- On `v ∈ (Attr⁰(F) \ F) ∩ V₀`, `attrMemorylessStrategy0` strictly decreases `attrRank`. -/
theorem attrMemorylessStrategy0_rank_lt {G : GameGraph V} {hnd : G.NoDeadEnds} {F : Set V}
    {v : V} (hv0 : G.owner v = .player0) (hvA : v ∈ G.attr .player0 F) (hvF : v ∉ F) :
    G.attrRank .player0 F ((G.attrMemorylessStrategy0 hnd F).move v hv0) <
      G.attrRank .player0 F v := by
  classical
  simp only [attrMemorylessStrategy0, hvA, hvF, not_false_eq_true, and_self, ↓reduceDIte]
  exact (by
    rcases G.attrRank_prop_i hvA with hvF' | ⟨_, _, hex⟩ | ⟨h1, _, _⟩
    · exact absurd hvF' hvF
    · exact hex
    · exact absurd (hv0.symm.trans h1) (by decide) :
      ∃ w ∈ G.succ v, G.attrRank .player0 F w < G.attrRank .player0 F v).choose_spec.2

/-- Constructive trap memoryless strategy `g : V₁ → V` for Player 1 (`main.tex:194`):
for `v ∈ (V \ Attr⁰(F)) ∩ V₁`, selects a successor `g(v) ∈ E⁺(v)` with `rank(g(v)) = ∞`. -/
public noncomputable def trapMemorylessStrategy1 [Finite V] (G : GameGraph V)
    (hnd : G.NoDeadEnds) (F : Set V) : G.MemorylessStrategy .player1 := by
  classical
  refine
    { move := fun v hv ↦
        if h : v ∈ G.attr .player0 F then
          (hnd v).choose
        else
          (by
            rcases G.attrRank_prop_ii h with ⟨h0, _⟩ | ⟨_, hex⟩
            · exact absurd (hv.symm.trans h0) (by decide)
            · exact hex :
              ∃ w ∈ G.succ v, G.attrRank .player0 F w = ⊤).choose
      move_adj := fun v hv ↦ ?_ }
  split_ifs with h
  · exact (hnd v).choose_spec
  · exact (by
      rcases G.attrRank_prop_ii h with ⟨h0, _⟩ | ⟨_, hex⟩
      · exact absurd (hv.symm.trans h0) (by decide)
      · exact hex :
        ∃ w ∈ G.succ v, G.attrRank .player0 F w = ⊤).choose_spec.1

/-- On `v ∈ (V \ Attr⁰(F)) ∩ V₁`, `trapMemorylessStrategy1` preserves `attrRank = ⊤`. -/
theorem trapMemorylessStrategy1_rank_top [Finite V] {G : GameGraph V} {hnd : G.NoDeadEnds}
    {F : Set V} {v : V} (hv1 : G.owner v = .player1) (hvA : v ∉ G.attr .player0 F) :
    G.attrRank .player0 F ((G.trapMemorylessStrategy1 hnd F).move v hv1) = ⊤ := by
  classical
  simp only [trapMemorylessStrategy1, hvA, ↓reduceDIte]
  exact (by
    rcases G.attrRank_prop_ii hvA with ⟨h0, _⟩ | ⟨_, hex⟩
    · exact absurd (hv1.symm.trans h0) (by decide)
    · exact hex :
      ∃ w ∈ G.succ v, G.attrRank .player0 F w = ⊤).choose_spec.2

/-- Every play starting in `Attr⁰(F)` and following `attrMemorylessStrategy0` reaches `F`
(`main.tex:193`), proved via well-founded descent on `attrRank`. -/
theorem attrMemorylessStrategy0_uniformlyWinning (G : GameGraph V) (hnd : G.NoDeadEnds)
    (F : Set V) :
    (reachabilityGame G F).IsUniformlyWinning
      (G.attrMemorylessStrategy0 hnd F) (G.attr .player0 F) := by
  intro v₀ hv₀ π hπ hfol
  simp only [Game.playerWins_player0, reachabilityGame_winCond, mem_reachabilityCondition]
  by_contra hno
  push Not at hno
  have hdesc : ∀ n : ℕ,
      π n ∈ G.attr .player0 F ∧
      G.attrRank .player0 F (π (n + 1)) < G.attrRank .player0 F (π n) := by
    intro n
    induction n with
    | zero =>
      have h0A : π 0 ∈ G.attr .player0 F := hπ.1 ▸ hv₀
      refine ⟨h0A, ?_⟩
      cases hown : G.owner (π 0) with
      | player0 =>
        have hstep := hfol 0 hown
        rw [hstep]
        exact G.attrMemorylessStrategy0_rank_lt hown h0A (hno 0)
      | player1 =>
        rcases G.attrRank_prop_i h0A with hvF | ⟨h0, _, _⟩ | ⟨_, _, hall⟩
        · exact absurd hvF (hno 0)
        · exact absurd (hown.symm.trans h0) (by decide)
        · exact hall (π 1) (hπ.2 0)
    | succ k ih =>
      have hkA : π (k + 1) ∈ G.attr .player0 F := by
        rw [← attrRank_ne_top_iff]
        exact ne_top_of_lt ih.2
      refine ⟨hkA, ?_⟩
      cases hown : G.owner (π (k + 1)) with
      | player0 =>
        have hstep := hfol (k + 1) hown
        rw [hstep]
        exact G.attrMemorylessStrategy0_rank_lt hown hkA (hno (k + 1))
      | player1 =>
        rcases G.attrRank_prop_i hkA with hvF | ⟨h0, _, _⟩ | ⟨_, _, hall⟩
        · exact absurd hvF (hno (k + 1))
        · exact absurd (hown.symm.trans h0) (by decide)
        · exact hall (π (k + 2)) (hπ.2 (k + 1))
  have hle_fin : ∀ n : ℕ, ∃ m : ℕ, G.attrRank .player0 F (π n) = m := fun n ↦
    ENat.ne_top_iff_exists.mp (attrRank_ne_top_iff.mpr (hdesc n).1) |>
      fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩
  obtain ⟨r₀, hr₀⟩ := hle_fin 0
  have hdrop : ∀ n : ℕ, G.attrRank .player0 F (π n) + n ≤ r₀ := by
    intro n
    induction n with
    | zero => simp [hr₀]
    | succ k ih =>
      obtain ⟨rk, hrk⟩ := hle_fin k
      obtain ⟨rsk, hrsk⟩ := hle_fin (k + 1)
      have hlt : rsk < rk := by
        have h := (hdesc k).2
        rw [hrsk, hrk] at h
        exact_mod_cast h
      rw [hrk] at ih
      have ih_nat : rk + k ≤ r₀ := by exact_mod_cast ih
      rw [hrsk]
      exact_mod_cast (show rsk + (k + 1) ≤ r₀ by omega)
  have hcontra := hdrop (r₀ + 1)
  obtain ⟨r_end, hr_end⟩ := hle_fin (r₀ + 1)
  rw [hr_end] at hcontra
  have hcontra_nat : r_end + (r₀ + 1) ≤ r₀ := by exact_mod_cast hcontra
  omega

/-- Every play starting in `V \ Attr⁰(F)` and following `trapMemorylessStrategy1` stays at
`rank = ∞` forever and hence never reaches `F` (`main.tex:194`). -/
theorem trapMemorylessStrategy1_uniformlyWinning [Finite V] (G : GameGraph V)
    (hnd : G.NoDeadEnds) (F : Set V) :
    (reachabilityGame G F).IsUniformlyWinning
      (G.trapMemorylessStrategy1 hnd F) (G.attr .player0 F)ᶜ := by
  intro v₀ hv₀ π hπ hfol
  simp only [Game.playerWins_player1, reachabilityGame_winCond, mem_reachabilityCondition,
    not_exists]
  have hinv : ∀ n : ℕ, G.attrRank .player0 F (π n) = ⊤ := by
    intro n
    induction n with
    | zero =>
      rw [hπ.1]
      exact attrRank_eq_top_iff.mpr hv₀
    | succ k ih =>
      have hk_not : π k ∉ G.attr .player0 F := attrRank_eq_top_iff.mp ih
      cases hown : G.owner (π k) with
      | player0 =>
        rcases G.attrRank_prop_ii hk_not with ⟨_, hall⟩ | ⟨h1, _⟩
        · exact hall (π (k + 1)) (hπ.2 k)
        · exact absurd (hown.symm.trans h1) (by decide)
      | player1 =>
        have hstep := hfol k hown
        rw [hstep]
        exact G.trapMemorylessStrategy1_rank_top hown hk_not
  intro n hnF
  have htop := hinv n
  have hzero : G.attrRank .player0 F (π n) = 0 := attrRank_eq_zero_iff.mpr hnF
  rw [hzero] at htop
  exact absurd htop (by simp)

end GameGraph

section DeterminacyAndDuality

variable {V : Type*}

/-- Player 0's winning region in a finite deadlock-free reachability game equals `Attr⁰(F)`
(`main.tex:159`). -/
theorem winningRegion_reachabilityGame_player0 [Finite V] (G : GameGraph V)
    (hnd : G.NoDeadEnds) (F : Set V) :
    (reachabilityGame G F).winningRegion .player0 = G.attr .player0 F := by
  apply Set.Subset.antisymm
  · intro v hv
    by_contra hnot
    have hv1 : v ∈ (reachabilityGame G F).winningRegion .player1 :=
      ⟨(G.trapMemorylessStrategy1 hnd F).toStrategy,
        G.trapMemorylessStrategy1_uniformlyWinning hnd F v hnot⟩
    exact Set.disjoint_left.mp (reachabilityGame G F).disjoint_winningRegions hv hv1
  · intro v hv
    exact ⟨(G.attrMemorylessStrategy0 hnd F).toStrategy,
      G.attrMemorylessStrategy0_uniformlyWinning hnd F v hv⟩

/-- Player 1's winning region in a finite deadlock-free reachability game equals `V \ Attr⁰(F)`
(`main.tex:160`). -/
theorem winningRegion_reachabilityGame_player1 [Finite V] (G : GameGraph V)
    (hnd : G.NoDeadEnds) (F : Set V) :
    (reachabilityGame G F).winningRegion .player1 = (G.attr .player0 F)ᶜ := by
  apply Set.Subset.antisymm
  · intro v hv hvA
    have hv0 : v ∈ (reachabilityGame G F).winningRegion .player0 :=
      ⟨(G.attrMemorylessStrategy0 hnd F).toStrategy,
        G.attrMemorylessStrategy0_uniformlyWinning hnd F v hvA⟩
    exact Set.disjoint_left.mp (reachabilityGame G F).disjoint_winningRegions hv0 hv
  · intro v hv
    exact ⟨(G.trapMemorylessStrategy1 hnd F).toStrategy,
      G.trapMemorylessStrategy1_uniformlyWinning hnd F v hv⟩

/-- **Theorem of determinacy of reachability games** (`main.tex:145`):
for every finite deadlock-free reachability game `G = (V, V₀, E, F)`, there exists a partition
`W₀ ∪ W₁ = V` (disjoint) such that Player 0 has a winning strategy from every `v ∈ W₀` and
Player 1 has a winning strategy from every `v ∈ W₁`. -/
theorem reachabilityGame_determinacy [Finite V] (G : GameGraph V) (hnd : G.NoDeadEnds)
    (F : Set V) :
    ∃ W₀ W₁ : Set V,
      W₀ ∪ W₁ = Set.univ ∧
      Disjoint W₀ W₁ ∧
      (∀ v ∈ W₀, ∃ σ : G.Strategy .player0, (reachabilityGame G F).IsWinningStrategyFrom σ v) ∧
      (∀ v ∈ W₁, ∃ τ : G.Strategy .player1, (reachabilityGame G F).IsWinningStrategyFrom τ v) := by
  refine ⟨G.attr .player0 F, (G.attr .player0 F)ᶜ, Set.union_compl_self _, disjoint_compl_right,
    ?_, ?_⟩
  · intro v hv
    exact ⟨(G.attrMemorylessStrategy0 hnd F).toStrategy,
      G.attrMemorylessStrategy0_uniformlyWinning hnd F v hv⟩
  · intro v hv
    exact ⟨(G.trapMemorylessStrategy1 hnd F).toStrategy,
      G.trapMemorylessStrategy1_uniformlyWinning hnd F v hv⟩

/-- Every finite deadlock-free reachability game satisfies `Game.IsDetermined`. -/
theorem isDetermined_reachabilityGame [Finite V] (G : GameGraph V) (hnd : G.NoDeadEnds)
    (F : Set V) :
    (reachabilityGame G F).IsDetermined := by
  rw [Game.isDetermined_iff_union_eq_univ, winningRegion_reachabilityGame_player0 G hnd F,
    winningRegion_reachabilityGame_player1 G hnd F]
  exact Set.union_compl_self _

/-- **First corollary of reachability games' theorem of determinacy (positional determinacy)**
(`main.tex:200`): `V` partitions into `W₀ ⊔ W₁` such that Player 0 has a uniform memoryless
winning strategy over `W₀` and Player 1 has a uniform memoryless winning strategy over `W₁`.
(See `LinearTime.lean` for the accompanying `O(|V| + |E|)` algorithmic computation.) -/
theorem reachabilityGame_positional_determinacy [Finite V] (G : GameGraph V)
    (hnd : G.NoDeadEnds) (F : Set V) :
    ∃ (W₀ W₁ : Set V) (f : G.MemorylessStrategy .player0) (g : G.MemorylessStrategy .player1),
      W₀ ∪ W₁ = Set.univ ∧
      Disjoint W₀ W₁ ∧
      (reachabilityGame G F).IsUniformlyWinning f W₀ ∧
      (reachabilityGame G F).IsUniformlyWinning g W₁ :=
  ⟨G.attr .player0 F, (G.attr .player0 F)ᶜ,
    G.attrMemorylessStrategy0 hnd F, G.trapMemorylessStrategy1 hnd F,
    Set.union_compl_self _, disjoint_compl_right,
    G.attrMemorylessStrategy0_uniformlyWinning hnd F,
    G.trapMemorylessStrategy1_uniformlyWinning hnd F⟩

/-- Transfer a strategy for `p.other` on `G.swapPlayers` back to player `p` on `G`. -/
private def strategyOfSwap {G : GameGraph V} {p : Player}
    (τ : G.swapPlayers.Strategy p.other) : G.Strategy p where
  move hist v hv := τ.move hist v (by simp [hv])
  move_adj hist v hv hinit := τ.move_adj hist v (by simp [hv]) hinit

private theorem strategyOfSwap_follows_iff {G : GameGraph V} {p : Player}
    (τ : G.swapPlayers.Strategy p.other) (π : ωSequence V) :
    (strategyOfSwap τ).Follows π ↔ τ.Follows π := by
  constructor
  · intro h n hv
    have hv' : G.owner (π n) = p := by
      have h' : (G.owner (π n)).other = p.other := hv
      simpa [Player.other_other] using congrArg Player.other h'
    exact h n hv'
  · intro h n hv
    exact h n (by simp [hv])

/-- Transfer a memoryless strategy for `p.other` on `G.swapPlayers` back to player `p` on `G`. -/
private def memorylessOfSwap {G : GameGraph V} {p : Player}
    (f : G.swapPlayers.MemorylessStrategy p.other) : G.MemorylessStrategy p where
  move v hv := f.move v (by simp [hv])
  move_adj v hv := f.move_adj v (by simp [hv])

/-- Strategy-level duality between safety and reachability games (`main.tex:202-215`):
a strategy `σ` for Player 0 is winning from `v₀` in `(G, Safe(F))` iff `σ.toSwap` is winning
for Player 1 from `v₀` in `(G.swapPlayers, Reach(Fᶜ))`. -/
theorem safety_reachability_strategy_duality (G : GameGraph V) (F : Set V)
    (σ : G.Strategy .player0) (v₀ : V) :
    (safetyGame G F).IsWinningStrategyFrom σ v₀ ↔
      (reachabilityGame G.swapPlayers Fᶜ).IsWinningStrategyFrom σ.toSwap v₀ := by
  constructor
  · intro h π hπ hfol
    have hwin := h π hπ ((GameGraph.Strategy.follows_toSwap_iff σ π).mp hfol)
    simp only [Game.playerWins_player0, safetyGame_winCond, mem_safetyCondition] at hwin
    simp only [Player.other_player0, Game.playerWins_player1, reachabilityGame_winCond,
      mem_reachabilityCondition, Set.mem_compl_iff, not_exists, not_not]
    exact hwin
  · intro h π hπ hfol
    have hwin := h π hπ ((GameGraph.Strategy.follows_toSwap_iff σ π).mpr hfol)
    simp only [Player.other_player0, Game.playerWins_player1, reachabilityGame_winCond,
      mem_reachabilityCondition, Set.mem_compl_iff, not_exists, not_not] at hwin
    simp only [Game.playerWins_player0, safetyGame_winCond, mem_safetyCondition]
    exact hwin

/-- Strategy-level duality for Player 1 in a safety game and Player 0 in the dual reachability
game. -/
theorem safety_reachability_strategy_duality_player1 (G : GameGraph V) (F : Set V)
    (τ : G.Strategy .player1) (v₀ : V) :
    (safetyGame G F).IsWinningStrategyFrom τ v₀ ↔
      (reachabilityGame G.swapPlayers Fᶜ).IsWinningStrategyFrom τ.toSwap v₀ := by
  constructor
  · intro h π hπ hfol
    have hwin := h π hπ ((GameGraph.Strategy.follows_toSwap_iff τ π).mp hfol)
    simp only [Game.playerWins_player1, safetyGame_winCond, mem_safetyCondition,
      not_forall] at hwin
    simp only [Player.other_player1, Game.playerWins_player0, reachabilityGame_winCond,
      mem_reachabilityCondition, Set.mem_compl_iff]
    exact hwin
  · intro h π hπ hfol
    have hwin := h π hπ ((GameGraph.Strategy.follows_toSwap_iff τ π).mpr hfol)
    simp only [Player.other_player1, Game.playerWins_player0, reachabilityGame_winCond,
      mem_reachabilityCondition, Set.mem_compl_iff] at hwin
    simp only [Game.playerWins_player1, safetyGame_winCond, mem_safetyCondition, not_forall]
    exact hwin

/-- **Duality of reachability and safety games** (`main.tex:204-215`, `P₁ ↔ P₂`):
Player 0 has a winning strategy from `v₀` in the safety game `(V, V₀, V₁, E, F)` if and only if
Player 1 has a winning strategy from `v₀` in the reachability game `(V, V₁, V₀, E, V \ F)` where
the players' roles are switched. -/
theorem safety_reachability_duality (G : GameGraph V) (F : Set V) (v₀ : V) :
    (∃ σ : G.Strategy .player0, (safetyGame G F).IsWinningStrategyFrom σ v₀) ↔
      (∃ τ : G.swapPlayers.Strategy .player1,
        (reachabilityGame G.swapPlayers Fᶜ).IsWinningStrategyFrom τ v₀) := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ.toSwap, (safety_reachability_strategy_duality G F σ v₀).mp hσ⟩
  · rintro ⟨τ, hτ⟩
    refine ⟨strategyOfSwap (p := .player0) τ, fun π hπ hfol ↦ ?_⟩
    have hwin := hτ π hπ ((strategyOfSwap_follows_iff (p := .player0) τ π).mp hfol)
    simp only [Game.playerWins_player1, reachabilityGame_winCond, mem_reachabilityCondition,
      Set.mem_compl_iff, not_exists, not_not] at hwin
    exact hwin

/-- Winning-region form of reachability–safety duality (`main.tex:204-215`). -/
theorem winningRegion_safetyGame_eq_dual_player0 (G : GameGraph V) (F : Set V) :
    (safetyGame G F).winningRegion .player0 =
      (reachabilityGame G.swapPlayers Fᶜ).winningRegion .player1 := by
  ext v₀
  exact safety_reachability_duality G F v₀

/-- Player 1's winning region in a safety game equals Player 0's winning region in the dual
reachability game. -/
theorem winningRegion_safetyGame_eq_dual_player1 (G : GameGraph V) (F : Set V) :
    (safetyGame G F).winningRegion .player1 =
      (reachabilityGame G.swapPlayers Fᶜ).winningRegion .player0 := by
  ext v₀
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨τ.toSwap, (safety_reachability_strategy_duality_player1 G F τ v₀).mp hτ⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨strategyOfSwap (p := .player1) σ, fun π hπ hfol ↦ ?_⟩
    have hwin := hσ π hπ ((strategyOfSwap_follows_iff (p := .player1) σ π).mp hfol)
    simp only [Game.playerWins_player0, reachabilityGame_winCond, mem_reachabilityCondition,
      Set.mem_compl_iff] at hwin
    simp only [Game.playerWins_player1, safetyGame_winCond, mem_safetyCondition, not_forall]
    exact hwin

/-- Player 0's winning region in a finite deadlock-free safety game `(G, Safe(F))` equals
`V \ Attr¹(V \ F)`. -/
theorem winningRegion_safetyGame_player0 [Finite V] (G : GameGraph V) (hnd : G.NoDeadEnds)
    (F : Set V) :
    (safetyGame G F).winningRegion .player0 = (G.swapPlayers.attr .player0 Fᶜ)ᶜ := by
  rw [winningRegion_safetyGame_eq_dual_player0,
    winningRegion_reachabilityGame_player1 G.swapPlayers hnd Fᶜ]

/-- Player 1's winning region in a finite deadlock-free safety game `(G, Safe(F))` equals
`Attr¹(V \ F)`. -/
theorem winningRegion_safetyGame_player1 [Finite V] (G : GameGraph V) (hnd : G.NoDeadEnds)
    (F : Set V) :
    (safetyGame G F).winningRegion .player1 = G.swapPlayers.attr .player0 Fᶜ := by
  rw [winningRegion_safetyGame_eq_dual_player1,
    winningRegion_reachabilityGame_player0 G.swapPlayers hnd Fᶜ]

/-- Uniform memoryless strategy duality between safety and reachability games. -/
theorem safety_reachability_uniform_memoryless_duality (G : GameGraph V) (F : Set V)
    (f : G.MemorylessStrategy .player0) (U : Set V) :
    (safetyGame G F).IsUniformlyWinning f U ↔
      (reachabilityGame G.swapPlayers Fᶜ).IsUniformlyWinning f.toSwap U := by
  constructor
  · intro hf v hv
    exact (safety_reachability_strategy_duality G F f.toStrategy v).mp (hf v hv)
  · intro hf v hv
    exact (safety_reachability_strategy_duality G F f.toStrategy v).mpr (hf v hv)

/-- **Second corollary of reachability games' theorem of determinacy (positional determinacy)**
(`main.tex:216`): for every finite deadlock-free safety game `(G, Safe(F))`, `V` partitions into
`W₀ ⊔ W₁` such that Player 0 has a uniform memoryless winning strategy over `W₀` and Player 1 has
a uniform memoryless winning strategy over `W₁`.
(See `LinearTime.lean` for the accompanying `O(|V| + |E|)` algorithmic computation.) -/
theorem safetyGame_positional_determinacy [Finite V] (G : GameGraph V) (hnd : G.NoDeadEnds)
    (F : Set V) :
    ∃ (W₀ W₁ : Set V) (f : G.MemorylessStrategy .player0) (g : G.MemorylessStrategy .player1),
      W₀ ∪ W₁ = Set.univ ∧
      Disjoint W₀ W₁ ∧
      (safetyGame G F).IsUniformlyWinning f W₀ ∧
      (safetyGame G F).IsUniformlyWinning g W₁ := by
  obtain ⟨W₁', W₀', g', f', hunion, hdisj, hg', hf'⟩ :=
    reachabilityGame_positional_determinacy G.swapPlayers hnd Fᶜ
  refine ⟨W₀', W₁', memorylessOfSwap (p := .player0) f', memorylessOfSwap (p := .player1) g',
    ?_, hdisj.symm, ?_, ?_⟩
  · rw [Set.union_comm, hunion]
  · intro v hv π hπ hfol
    have hfol' : f'.toStrategy.Follows π :=
      (strategyOfSwap_follows_iff (p := .player0) f'.toStrategy π).mp hfol
    have hwin := hf' v hv π hπ hfol'
    simp only [Game.playerWins_player1, reachabilityGame_winCond, mem_reachabilityCondition,
      Set.mem_compl_iff, not_exists, not_not] at hwin
    exact hwin
  · intro v hv π hπ hfol
    have hfol' : g'.toStrategy.Follows π :=
      (strategyOfSwap_follows_iff (p := .player1) g'.toStrategy π).mp hfol
    have hwin := hg' v hv π hπ hfol'
    simp only [Game.playerWins_player0, reachabilityGame_winCond, mem_reachabilityCondition,
      Set.mem_compl_iff] at hwin
    simp only [Game.playerWins_player1, safetyGame_winCond, mem_safetyCondition, not_forall]
    exact hwin

/-- Every finite deadlock-free safety game satisfies `Game.IsDetermined`. -/
theorem isDetermined_safetyGame [Finite V] (G : GameGraph V) (hnd : G.NoDeadEnds) (F : Set V) :
    (safetyGame G F).IsDetermined := by
  rw [Game.isDetermined_iff_union_eq_univ, winningRegion_safetyGame_player0 G hnd F,
    winningRegion_safetyGame_player1 G hnd F, Set.union_comm]
  exact Set.union_compl_self _

end DeterminacyAndDuality

end Papers.arxiv_2406_05245
