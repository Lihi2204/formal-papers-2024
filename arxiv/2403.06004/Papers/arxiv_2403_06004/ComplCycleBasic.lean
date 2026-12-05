module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariestha Widyastuty Bustan, ANM Salman,
   Pritta Etriana Putri, "Determining the Locating Rainbow Connection Number of
   Vertex-Transitive Graphs", arXiv:2403.06004 (v1), https://arxiv.org/abs/2403.06004. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06004.RegularGraphs
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Fin.VecNotation

/-!
# Complement Cycle Graphs `R_{(n, 3)} = (C_n)ᶜ` and Small-Order Colorings

Basic structural properties of the complement cycle graph `complCycleGraph n` (`advance.tex:313`,
Figure `fig7`), its color-code distance-$2$ characterization, and explicit locating rainbow
colorings from Figures `R56`, `R456`, and `R7-22`.
-/

public section

namespace Papers.arxiv_2403_06004

open SimpleGraph

/-! ### 1. Complement Cycle Graphs `R_{(n, 3)} = (cycleGraph n)ᶜ` -/

section ComplCycleBasic

/-- The complement cycle graph `R_{(n, 3)} = (cycleGraph n)ᶜ` (`advance.tex:313`, Figure `fig7`). -/
@[expose] def complCycleGraph (n : ℕ) : SimpleGraph (Fin n) := (cycleGraph n)ᶜ

/-- Definitional expansion of `complCycleGraph`. -/
theorem complCycleGraph_def : complCycleGraph = fun n : ℕ ↦ (cycleGraph n)ᶜ := by
  unfold complCycleGraph
  rfl

/-- Adjacency characterization for `complCycleGraph n`. -/
@[simp]
theorem complCycleGraph_adj (n : ℕ) (u v : Fin n) :
    (complCycleGraph n).Adj u v ↔ u ≠ v ∧ ¬ (cycleGraph n).Adj u v := by
  rw [complCycleGraph_def, compl_adj]

/-- Decidable adjacency instance for `complCycleGraph n`. -/
instance instDecidableRelComplCycleGraphAdj (n : ℕ) :
    DecidableRel (complCycleGraph n).Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ ¬ (cycleGraph n).Adj u v) (complCycleGraph_adj n u v).symm

private lemma cycleGraph_neighborFinset_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).neighborFinset v = {v + 1, v - 1} := by
  ext u
  rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | hvu
    · exact Or.inl rfl
    · exact Or.inr (eq_sub_of_add_eq hvu.symm)
  · rcases h with rfl | rfl
    · exact TauCeti.cycleGraph_adj_add_one hn v
    · have h1 := TauCeti.cycleGraph_adj_add_one hn (v - 1)
      rw [sub_add_cancel] at h1
      exact h1.symm

private lemma add_one_ne_sub_one_fin {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n) :
    v + 1 ≠ v - 1 := by
  intro h
  have h2 : v + (1 + 1) = v + 0 := by
    calc v + (1 + 1) = (v + 1) + 1 := (add_assoc v 1 1).symm
      _ = (v - 1) + 1 := by rw [h]
      _ = v := sub_add_cancel v 1
      _ = v + 0 := (add_zero v).symm
  have h20 : (1 + 1 : Fin n) = 0 := add_left_cancel h2
  have hv := congrArg Fin.val h20
  have h1val : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  rw [Fin.val_add, Fin.val_zero, h1val, Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- For `n ≥ 3`, `complCycleGraph n` is `(n - 3)`-regular (`advance.tex:313`). -/
theorem complCycleGraph_isRegularOfDegree {n : ℕ} (hn : 3 ≤ n) :
    (complCycleGraph n).IsRegularOfDegree (n - 3) := by
  have : NeZero n := ⟨by omega⟩
  intro v
  have hcyc : (cycleGraph n).degree v = 2 := by
    rw [← card_neighborFinset_eq_degree, cycleGraph_neighborFinset_eq hn v,
      Finset.card_pair (add_one_ne_sub_one_fin hn v)]
  have hns : (complCycleGraph n).neighborFinset v = ((cycleGraph n)ᶜ).neighborFinset v := by
    ext u
    simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, hns, card_neighborFinset_eq_degree, degree_compl,
    Fintype.card_fin, hcyc]
  omega

/-- Every `complCycleGraph n` is vertex-transitive via cyclic shifts on `Fin n`. -/
theorem complCycleGraph_isVertexTransitive (n : ℕ) :
    (complCycleGraph n).IsVertexTransitive := by
  intro u v
  rcases n with _ | m
  · exact u.elim0
  · refine ⟨{ toEquiv := Equiv.addRight (v - u), map_rel_iff' := ?_ }, ?_⟩
    · intro a b
      simp [complCycleGraph_adj, cycleGraph_adj']
    · simp

/-- For `n ≥ 5`, `complCycleGraph n` is connected (`advance.tex:313`). -/
theorem complCycleGraph_connected {n : ℕ} (hn : 5 ≤ n) : (complCycleGraph n).Connected :=
  connected_of_isRegularOfDegree_sub (Fintype.card_fin n) (by omega) (by omega)
    (complCycleGraph_isRegularOfDegree (by omega))

/-- For `3 ≤ n`, `complCycleGraph n` is connected if and only if `5 ≤ n` (`advance.tex:313`). -/
theorem complCycleGraph_connected_iff {n : ℕ} (hn : 3 ≤ n) :
    (complCycleGraph n).Connected ↔ 5 ≤ n := by
  refine ⟨fun hconn ↦ ?_, complCycleGraph_connected⟩
  by_contra hlt
  have h34 : n = 3 ∨ n = 4 := by omega
  rcases h34 with rfl | rfl
  · obtain ⟨w⟩ := hconn 0 1
    have h3_nadj : ∀ u v : Fin 3, ¬ (complCycleGraph 3).Adj u v := by decide
    have hconst : ∀ {u v : Fin 3}, (complCycleGraph 3).Walk u v → u = v := by
      intro u v p
      induction p with
      | nil => rfl
      | cons hadj _ _ => exact absurd hadj (h3_nadj _ _)
    exact absurd (hconst w) (by decide)
  · obtain ⟨w⟩ := hconn 0 1
    have h4_par : ∀ a b : Fin 4, (complCycleGraph 4).Adj a b → a.val % 2 = b.val % 2 := by decide
    have hpar : ∀ {u v : Fin 4}, (complCycleGraph 4).Walk u v → u.val % 2 = v.val % 2 := by
      intro u v p
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (h4_par _ _ hadj).trans ih
    exact absurd (hpar w) (by decide)

/-- For `n ≥ 5`, `complCycleGraph n` has extended diameter `2`. -/
theorem complCycleGraph_ediam_eq_two {n : ℕ} (hn : 5 ≤ n) : (complCycleGraph n).ediam = 2 :=
  ediam_eq_two_of_isRegularOfDegree_sub (Fintype.card_fin n) (by omega) (by omega)
    (complCycleGraph_isRegularOfDegree (by omega))

/-- For `n ≥ 5`, `complCycleGraph n` has diameter `2`. -/
theorem complCycleGraph_diam_eq_two {n : ℕ} (hn : 5 ≤ n) : (complCycleGraph n).diam = 2 :=
  diam_eq_two_of_isRegularOfDegree_sub (Fintype.card_fin n) (by omega) (by omega)
    (complCycleGraph_isRegularOfDegree (by omega))

/-- **Figure `fig7`** (`advance.tex:314-319`, `Figure/n3reg.png`): `R_{(12,1)}` (`⊤ : SimpleGraph
(Fin 12)`) is `(12 - 1)`-regular and `R_{(12,3)}` (`complCycleGraph 12`) is `(12 - 3)`-regular,
vertex-transitive, and connected of diameter `2`. -/
theorem fig7 :
    (⊤ : SimpleGraph (Fin 12)).IsRegularOfDegree (12 - 1) ∧
      (complCycleGraph 12).IsRegularOfDegree (12 - 3) ∧
      (complCycleGraph 12).IsVertexTransitive ∧
      (complCycleGraph 12).Connected ∧
      (complCycleGraph 12).diam = 2 := by
  refine ⟨fun v ↦ ?_, complCycleGraph_isRegularOfDegree (by decide),
    complCycleGraph_isVertexTransitive 12, complCycleGraph_connected (by decide),
    complCycleGraph_diam_eq_two (by decide)⟩
  rw [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl,
    Finset.card_singleton, Fintype.card_fin]

/-- Characterization of color-code entry `2` in `complCycleGraph n` (`n ≥ 5`): `colorCode c v a = 2`
iff `c v ≠ a` and every `a`-colored vertex is adjacent to `v` on the removed cycle `cycleGraph n`.
-/
theorem complCycleGraph_colorCode_eq_two_iff {α : Type*} {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {c : Fin n → α} (v : Fin n) {a : α} (ha : a ∈ Set.range c) :
    (complCycleGraph n).colorCode c v a = 2 ↔
      c v ≠ a ∧ ∀ u : Fin n, c u = a → u = v - 1 ∨ u = v + 1 := by
  have hed : (complCycleGraph n).ediam ≤ 2 := (complCycleGraph_ediam_eq_two hn).le
  refine ⟨fun h2 ↦ ⟨?_, fun u hu ↦ ?_⟩, ?_⟩
  · intro hcv
    rw [colorCode_apply, ← hcv, colorClassEDist_self] at h2
    exact absurd h2 (by decide)
  · have hne : v ≠ u := fun h ↦ by
      rw [h, colorCode_apply, ← hu, colorClassEDist_self] at h2
      exact absurd h2 (by decide)
    have hnadj : ¬ (complCycleGraph n).Adj v u := fun hadj ↦ by
      have hle : (complCycleGraph n).colorCode c v a ≤ 1 := by
        rw [colorCode_apply]
        exact (colorClassEDist_le_edist hu).trans_eq (edist_eq_one_iff_adj.mpr hadj)
      rw [h2] at hle
      exact absurd hle (by decide)
    rw [complCycleGraph_adj, not_and, not_not] at hnadj
    have hcyc : (cycleGraph n).Adj v u := hnadj hne
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcyc with rfl | hvu
    · exact Or.inr rfl
    · exact Or.inl (eq_sub_of_add_eq hvu.symm)
  · rintro ⟨hcv, hsub⟩
    obtain ⟨u₀, hu₀⟩ := ha
    have hle2 : (complCycleGraph n).colorCode c v a ≤ 2 := by
      rw [colorCode_apply]
      exact (colorClassEDist_le_edist hu₀).trans (edist_le_ediam.trans hed)
    have hge2 : 2 ≤ (complCycleGraph n).colorCode c v a := by
      rw [colorCode_apply, colorClassEDist_def]
      refine le_sInf ?_
      rintro _ ⟨u, hu, rfl⟩
      have hvu : v ≠ u := fun h ↦ hcv (h ▸ hu)
      have hnadj : ¬ (complCycleGraph n).Adj v u := by
        rw [complCycleGraph_adj, not_and, not_not]
        intro _
        rcases hsub u hu with huv_eq | huv_eq
        · rw [huv_eq]
          have h1 := TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ n) (v - 1)
          rw [sub_add_cancel] at h1
          exact h1.symm
        · rw [huv_eq]
          exact TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ n) v
      have hne0 : (complCycleGraph n).edist v u ≠ 0 :=
        fun h0 ↦ hvu (edist_eq_zero_iff.mp h0)
      have hne1 : (complCycleGraph n).edist v u ≠ 1 :=
        fun h1 ↦ hnadj (edist_eq_one_iff_adj.mp h1)
      have h1le : (1 : ℕ∞) ≤ (complCycleGraph n).edist v u :=
        Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)
      exact Order.add_one_le_of_lt (lt_of_le_of_ne h1le hne1.symm)
    exact le_antisymm hle2 hge2

/-- Every off-vertex color-code entry in `complCycleGraph n` (`n ≥ 5`) for an occurring color
equals `1` or `2`. -/
theorem complCycleGraph_colorCode_eq_one_or_two {α : Type*} {n : ℕ} (hn : 5 ≤ n)
    (c : Fin n → α) (v : Fin n) {a : α} (ha : a ∈ Set.range c) (hne : c v ≠ a) :
    (complCycleGraph n).colorCode c v a = 1 ∨ (complCycleGraph n).colorCode c v a = 2 := by
  have hed : (complCycleGraph n).ediam ≤ 2 := (complCycleGraph_ediam_eq_two hn).le
  have h1 : (1 : ℕ∞) ≤ (complCycleGraph n).colorCode c v a := by
    rw [colorCode_apply]
    exact one_le_colorClassEDist_of_ne hne
  have h2 : (complCycleGraph n).colorCode c v a ≤ 2 := by
    obtain ⟨u, hu⟩ := ha
    rw [colorCode_apply]
    exact (colorClassEDist_le_edist hu).trans (edist_le_ediam.trans hed)
  rcases eq_or_lt_of_le h2 with h | h
  · exact Or.inr h
  · left
    have hle1 : (complCycleGraph n).colorCode c v a ≤ 1 :=
      (ENat.lt_add_one_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mp
        (h.trans_eq (by decide : (2 : ℕ∞) = 1 + 1))
    exact le_antisymm hle1 h1

end ComplCycleBasic

/-! ### 2. Small-Order Colorings (`R56`, `R456`, `R7-22`) -/

section SmallColorings

private def isTwoAtBool (n k : ℕ) [NeZero n] (c : Fin n → Fin k) (u : Fin n) (a : Fin k) : Bool :=
  (c u != a) &&
  (List.finRange n).any (fun w ↦ c w == a) &&
  (List.finRange n).all (fun w ↦ !(c w == a) || (w == u - 1) || (w == u + 1))

private lemma isTwoAtBool_eq_true_iff {n k : ℕ} [NeZero n] (hn : 5 ≤ n) (c : Fin n → Fin k)
    (u : Fin n) (a : Fin k) :
    isTwoAtBool n k c u a = true ↔ (complCycleGraph n).colorCode c u a = 2 := by
  simp only [isTwoAtBool, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne, ne_eq, List.mem_finRange,
    true_and, true_imp_iff]
  constructor
  · rintro ⟨⟨hcu, w₀, hw₀⟩, hall⟩
    refine (complCycleGraph_colorCode_eq_two_iff hn u ⟨w₀, hw₀⟩).mpr ⟨hcu, fun w hw ↦ ?_⟩
    rcases hall w with (hne | h1) | h2
    · exact absurd hw hne
    · exact Or.inl h1
    · exact Or.inr h2
  · intro h2
    by_cases ha : a ∈ Set.range c
    · obtain ⟨hcu, hsub⟩ := (complCycleGraph_colorCode_eq_two_iff hn u ha).mp h2
      obtain ⟨w₀, hw₀⟩ := ha
      refine ⟨⟨hcu, w₀, hw₀⟩, fun w ↦ ?_⟩
      by_cases hw : c w = a
      · rcases hsub w hw with h1 | h2'
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2'
      · exact Or.inl (Or.inl hw)
    · exfalso
      have htop := colorClassEDist_eq_top_of_notMem_range (G := complCycleGraph n) ha (v := u)
      have heq : (complCycleGraph n).colorCode c u a = ⊤ := by rw [colorCode_apply, htop]
      rw [h2] at heq
      exact absurd heq (by decide)

private lemma isLocatingRainbowColoring_complCycleGraph_of_check {n k : ℕ} [NeZero n]
    (hn : 5 ≤ n) (c : Fin n → Fin k)
    (hchk : ∀ u v : Fin n, u < v →
      c u ≠ c v ∨ ∃ a : Fin k, isTwoAtBool n k c u a ≠ isTwoAtBool n k c v a) :
    (complCycleGraph n).IsLocatingRainbowColoring c := by
  have hed : (complCycleGraph n).ediam ≤ 2 := (complCycleGraph_ediam_eq_two hn).le
  refine isLocatingRainbowColoring_iff.mpr
    ⟨SimpleGraph.isRainbowVertexColoring_of_ediam_le_two hed c, fun u v hcode ↦ ?_⟩
  by_contra hne
  have hpair : ∀ {x y : Fin n}, x < y →
      (complCycleGraph n).colorCode c x = (complCycleGraph n).colorCode c y → False := by
    intro x y hxy hcd
    rcases hchk x y hxy with hcne | ⟨a, ha⟩
    · have h0 : (complCycleGraph n).colorCode c y (c x) = 0 := by
        rw [← congrFun hcd (c x), colorCode_apply, colorClassEDist_self]
      exact hcne (colorClassEDist_eq_zero_iff.mp h0).symm
    · have heq := congrFun hcd a
      have hbool : isTwoAtBool n k c x a = isTwoAtBool n k c y a := by
        apply Bool.eq_iff_iff.mpr
        rw [isTwoAtBool_eq_true_iff hn c x a, isTwoAtBool_eq_true_iff hn c y a, heq]
      exact ha hbool
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hpair hlt hcode
  · exact hpair hgt hcode.symm

/-- Explicit locating rainbow `3`-coloring of `complCycleGraph 5` (`R_{(5,3)}`) from Figure `R56`
(`advance.tex:344-349`, `Figure/56new.png` (a)). -/
def figR56_5Coloring : Fin 5 → Fin 3 := ![0, 0, 0, 1, 2]

/-- Definitional expansion of `figR56_5Coloring`. -/
theorem figR56_5Coloring_def : figR56_5Coloring = (![0, 0, 0, 1, 2] : Fin 5 → Fin 3) := by
  unfold figR56_5Coloring
  rfl

/-- Pointwise evaluation of `figR56_5Coloring`. -/
@[simp]
theorem figR56_5Coloring_apply (i : Fin 5) :
    figR56_5Coloring i = (![0, 0, 0, 1, 2] : Fin 5 → Fin 3) i := by
  rw [figR56_5Coloring_def]

/-- `figR56_5Coloring` is a locating rainbow `3`-coloring of `complCycleGraph 5`. -/
theorem figR56_5Coloring_isLocatingRainbowColoring :
    (complCycleGraph 5).IsLocatingRainbowColoring figR56_5Coloring :=
  isLocatingRainbowColoring_complCycleGraph_of_check (by omega) figR56_5Coloring (by decide)

/-- Explicit locating rainbow `3`-coloring of `complCycleGraph 6` (`R_{(6,3)}`) from Figure `R56`
(`advance.tex:344-349`, `Figure/56new.png` (b)). -/
def figR56_6Coloring : Fin 6 → Fin 3 := ![0, 0, 0, 1, 0, 2]

/-- Definitional expansion of `figR56_6Coloring`. -/
theorem figR56_6Coloring_def : figR56_6Coloring = (![0, 0, 0, 1, 0, 2] : Fin 6 → Fin 3) := by
  unfold figR56_6Coloring
  rfl

/-- Pointwise evaluation of `figR56_6Coloring`. -/
@[simp]
theorem figR56_6Coloring_apply (i : Fin 6) :
    figR56_6Coloring i = (![0, 0, 0, 1, 0, 2] : Fin 6 → Fin 3) i := by
  rw [figR56_6Coloring_def]

/-- `figR56_6Coloring` is a locating rainbow `3`-coloring of `complCycleGraph 6`. -/
theorem figR56_6Coloring_isLocatingRainbowColoring :
    (complCycleGraph 6).IsLocatingRainbowColoring figR56_6Coloring :=
  isLocatingRainbowColoring_complCycleGraph_of_check (by omega) figR56_6Coloring (by decide)

/-- Explicit locating rainbow `5`-coloring of `complCycleGraph 9` (`R_{(9,3)}`) from Figure `R456`
(`advance.tex:377-382`, `Figure/rn32.png` (a)). -/
def figR456_9Coloring : Fin 9 → Fin 5 := ![0, 0, 0, 1, 0, 2, 0, 3, 4]

/-- Definitional expansion of `figR456_9Coloring`. -/
theorem figR456_9Coloring_def :
    figR456_9Coloring = (![0, 0, 0, 1, 0, 2, 0, 3, 4] : Fin 9 → Fin 5) := by
  unfold figR456_9Coloring
  rfl

/-- Pointwise evaluation of `figR456_9Coloring`. -/
@[simp]
theorem figR456_9Coloring_apply (i : Fin 9) :
    figR456_9Coloring i = (![0, 0, 0, 1, 0, 2, 0, 3, 4] : Fin 9 → Fin 5) i := by
  rw [figR456_9Coloring_def]

/-- `figR456_9Coloring` is a locating rainbow `5`-coloring of `complCycleGraph 9`. -/
theorem figR456_9Coloring_isLocatingRainbowColoring :
    (complCycleGraph 9).IsLocatingRainbowColoring figR456_9Coloring :=
  isLocatingRainbowColoring_complCycleGraph_of_check (by omega) figR456_9Coloring (by decide)

/-- Explicit locating rainbow `5`-coloring of `complCycleGraph 10` (`R_{(10,3)}`) from Figure
`R456` (`advance.tex:377-382`, `Figure/rn32.png` (b)). -/
def figR456_10Coloring : Fin 10 → Fin 5 := ![0, 0, 0, 1, 0, 2, 0, 0, 3, 4]

/-- Definitional expansion of `figR456_10Coloring`. -/
theorem figR456_10Coloring_def :
    figR456_10Coloring = (![0, 0, 0, 1, 0, 2, 0, 0, 3, 4] : Fin 10 → Fin 5) := by
  unfold figR456_10Coloring
  rfl

/-- Pointwise evaluation of `figR456_10Coloring`. -/
@[simp]
theorem figR456_10Coloring_apply (i : Fin 10) :
    figR456_10Coloring i = (![0, 0, 0, 1, 0, 2, 0, 0, 3, 4] : Fin 10 → Fin 5) i := by
  rw [figR456_10Coloring_def]

/-- `figR456_10Coloring` is a locating rainbow `5`-coloring of `complCycleGraph 10`. -/
theorem figR456_10Coloring_isLocatingRainbowColoring :
    (complCycleGraph 10).IsLocatingRainbowColoring figR456_10Coloring :=
  isLocatingRainbowColoring_complCycleGraph_of_check (by omega) figR456_10Coloring (by decide)

/-- Explicit locating rainbow `5`-coloring of `complCycleGraph 11` (`R_{(11,3)}`) from Figure
`R456` (`advance.tex:377-382`, `Figure/rn32.png` (c)). -/
def figR456_11Coloring : Fin 11 → Fin 5 := ![0, 0, 0, 1, 0, 2, 0, 0, 3, 0, 4]

/-- Definitional expansion of `figR456_11Coloring`. -/
theorem figR456_11Coloring_def :
    figR456_11Coloring = (![0, 0, 0, 1, 0, 2, 0, 0, 3, 0, 4] : Fin 11 → Fin 5) := by
  unfold figR456_11Coloring
  rfl

/-- Pointwise evaluation of `figR456_11Coloring`. -/
@[simp]
theorem figR456_11Coloring_apply (i : Fin 11) :
    figR456_11Coloring i = (![0, 0, 0, 1, 0, 2, 0, 0, 3, 0, 4] : Fin 11 → Fin 5) i := by
  rw [figR456_11Coloring_def]

/-- `figR456_11Coloring` is a locating rainbow `5`-coloring of `complCycleGraph 11`. -/
theorem figR456_11Coloring_isLocatingRainbowColoring :
    (complCycleGraph 11).IsLocatingRainbowColoring figR456_11Coloring :=
  isLocatingRainbowColoring_complCycleGraph_of_check (by omega) figR456_11Coloring (by decide)

/-- Explicit locating rainbow `6`-coloring of `complCycleGraph 12` (`R_{(12,3)}`) from Figure
`R7-22` (`advance.tex:384-389`, `Figure/rn3.png` (a)). -/
def figR722_12Coloring : Fin 12 → Fin 6 := ![0, 0, 0, 1, 0, 2, 0, 0, 3, 0, 4, 5]

/-- Definitional expansion of `figR722_12Coloring`. -/
theorem figR722_12Coloring_def :
    figR722_12Coloring = (![0, 0, 0, 1, 0, 2, 0, 0, 3, 0, 4, 5] : Fin 12 → Fin 6) := by
  unfold figR722_12Coloring
  rfl

/-- Pointwise evaluation of `figR722_12Coloring`. -/
@[simp]
theorem figR722_12Coloring_apply (i : Fin 12) :
    figR722_12Coloring i = (![0, 0, 0, 1, 0, 2, 0, 0, 3, 0, 4, 5] : Fin 12 → Fin 6) i := by
  rw [figR722_12Coloring_def]

/-- `figR722_12Coloring` is a locating rainbow `6`-coloring of `complCycleGraph 12`. -/
theorem figR722_12Coloring_isLocatingRainbowColoring :
    (complCycleGraph 12).IsLocatingRainbowColoring figR722_12Coloring :=
  isLocatingRainbowColoring_complCycleGraph_of_check (by omega) figR722_12Coloring (by decide)

/-- Explicit locating rainbow `6`-coloring of `complCycleGraph 13` (`R_{(13,3)}`) from Figure
`R7-22` (`advance.tex:384-389`, `Figure/rn3.png` (b)). -/
def figR722_13Coloring : Fin 13 → Fin 6 := ![0, 0, 0, 1, 0, 2, 0, 0, 3, 0, 4, 0, 5]

/-- Definitional expansion of `figR722_13Coloring`. -/
theorem figR722_13Coloring_def :
    figR722_13Coloring = (![0, 0, 0, 1, 0, 2, 0, 0, 3, 0, 4, 0, 5] : Fin 13 → Fin 6) := by
  unfold figR722_13Coloring
  rfl

/-- Pointwise evaluation of `figR722_13Coloring`. -/
@[simp]
theorem figR722_13Coloring_apply (i : Fin 13) :
    figR722_13Coloring i = (![0, 0, 0, 1, 0, 2, 0, 0, 3, 0, 4, 0, 5] : Fin 13 → Fin 6) i := by
  rw [figR722_13Coloring_def]

/-- `figR722_13Coloring` is a locating rainbow `6`-coloring of `complCycleGraph 13`. -/
theorem figR722_13Coloring_isLocatingRainbowColoring :
    (complCycleGraph 13).IsLocatingRainbowColoring figR722_13Coloring :=
  isLocatingRainbowColoring_complCycleGraph_of_check (by omega) figR722_13Coloring (by decide)

end SmallColorings

end Papers.arxiv_2403_06004
