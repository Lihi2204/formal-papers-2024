module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Frei, Matthias Gehnen, Dennis Komm,
   Rastislav Královič, Richard Královič, Peter Rossmanith, Moritz Stocker, "Tree Coloring:
   Random Order and Predictions", arXiv:2405.18151, https://arxiv.org/abs/2405.18151. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Online Tree and Bipartite Graph Coloring

Shared definitions and foundational API for the formalization of
*Tree Coloring: Random Order and Predictions* (`arXiv:2405.18151`).

## Main definitions

- `mexPos`, `adviceColor`, `parityColor`, `mexParity`: minimum excluded positive natural numbers
  (colors in `{1, 2, 3, ...}`) and parity-constrained variants.
- `numColors`, `maxColor`, `errorCount`: distinct color count, maximum color, and prediction error
  count on a finite vertex set.
- `randomOrderProb`, `randomOrderExpect`: uniform probability and expectation over all vertex
  arrival orderings `Fin (Fintype.card V) ≃ V`.
- `firstFitColor`, `adviceFirstFitColor`, `cbipColor`, `adviceCBipColor`, `parityFirstFitColor`:
  the five online graph coloring algorithms studied in the paper.
- `OnlinePredictionAlgorithm`, `IsValidOnTrees`, `IsConsistentOnTrees`, `IsValidOnBipartite`,
  `IsConsistentOnBipartite`: general deterministic online coloring algorithms with 1-bit
  predictions.

## Main results

- Properness (`*_isProper`) and lower bound `1 ≤ c v` for all five concrete algorithms.
- Exact probability `randomOrderProb_list_increasing` that a nodup list of `r` vertices arrives in
  order equals `1 / r!`.
- Expectation layer-cake decomposition `randomOrderExpect_eq_sum_prob`.
-/

public section

namespace Papers.arxiv_2405_18151

open Finset

/-! ### Minimum Excluded Positive Colors -/

/-- Smallest positive natural number (`≥ 1`) not belonging to `S`. -/
def mexPos (S : Finset ℕ) : ℕ :=
  (Finset.Icc 1 (S.card + 1) \ S).min' (by
    refine Finset.nonempty_of_ne_empty fun h => ?_
    have hsub : Finset.Icc 1 (S.card + 1) ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp h
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega)

/-- Every color returned by `mexPos` is at least `1`. -/
theorem one_le_mexPos (S : Finset ℕ) : 1 ≤ mexPos S := by
  have hmem : mexPos S ∈ Finset.Icc 1 (S.card + 1) \ S := Finset.min'_mem _ _
  exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hmem).1).1

/-- The color returned by `mexPos S` is not in `S`. -/
theorem mexPos_not_mem (S : Finset ℕ) : mexPos S ∉ S :=
  (Finset.mem_sdiff.mp (Finset.min'_mem _ _)).2

/-- Every positive integer strictly below `mexPos S` belongs to `S`. -/
theorem mem_of_lt_mexPos {S : Finset ℕ} {k : ℕ} (hk1 : 1 ≤ k) (hk : k < mexPos S) : k ∈ S := by
  by_contra hnot
  have hle : mexPos S ≤ S.card + 1 :=
    (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.min'_mem _ _)).1).2
  have hmem : k ∈ Finset.Icc 1 (S.card + 1) \ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, by omega⟩, hnot⟩
  have hmin : mexPos S ≤ k := Finset.min'_le _ k hmem
  omega

/-- Characterization of `mexPos S`: if `m ≥ 1` is absent from `S` and all smaller positive
integers lie in `S`, then `mexPos S = m`. -/
theorem mexPos_eq_of_spec {S : Finset ℕ} {m : ℕ} (hm1 : 1 ≤ m) (hnm : m ∉ S)
    (hmin : ∀ k, 1 ≤ k → k < m → k ∈ S) : mexPos S = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact mexPos_not_mem S (hmin (mexPos S) (one_le_mexPos S) hlt)
  · exact hnm (mem_of_lt_mexPos hm1 hgt)

/-- `mexPos ∅ = 1`. -/
@[simp]
theorem mexPos_empty : mexPos ∅ = 1 :=
  mexPos_eq_of_spec (by omega) (by simp) (fun _ hk1 hk => by omega)

/-- Mapping a 1-bit advice value `b ∈ {0, 1}` to its initial color: `1 ↦ 1`, `0 ↦ 2`. -/
def adviceColor (b : Fin 2) : ℕ :=
  match b with
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1

/-- `adviceColor 1 = 1`. -/
@[simp]
theorem adviceColor_one : adviceColor 1 = 1 := by decide

/-- `adviceColor 0 = 2`. -/
@[simp]
theorem adviceColor_zero : adviceColor 0 = 2 := by decide

/-- `1 ≤ adviceColor b`. -/
theorem one_le_adviceColor (b : Fin 2) : 1 ≤ adviceColor b := by
  fin_cases b <;> decide

/-- `adviceColor b ≤ 2`. -/
theorem adviceColor_le_two (b : Fin 2) : adviceColor b ≤ 2 := by
  fin_cases b <;> decide

/-- `adviceColor b` has parity `b.val`. -/
@[simp]
theorem adviceColor_mod_two (b : Fin 2) : adviceColor b % 2 = b.val := by
  fin_cases b <;> decide

/-- `adviceColor` is injective. -/
theorem adviceColor_injective : Function.Injective adviceColor := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [adviceColor]

/-- If `a ≠ b` in `Fin 2`, then `mexPos {adviceColor a} = adviceColor b`. -/
theorem mexPos_singleton_adviceColor {a b : Fin 2} (hab : a ≠ b) :
    mexPos {adviceColor a} = adviceColor b := by
  fin_cases a <;> fin_cases b
  · exact (hab rfl).elim
  · exact mexPos_eq_of_spec (by decide) (by decide) (fun k hk1 hk => by
      change k < 1 at hk; omega)
  · exact mexPos_eq_of_spec (by decide) (by decide) (fun k hk1 hk => by
      change k < 2 at hk
      change k ∈ ({1} : Finset ℕ)
      rw [Finset.mem_singleton]
      omega)
  · exact (hab rfl).elim

/-- The `j`-th positive integer of parity `b`: `1, 3, 5, ...` for `b = 1` and `2, 4, 6, ...`
for `b = 0`. -/
def parityColor (b : Fin 2) (j : ℕ) : ℕ :=
  2 * j + adviceColor b

/-- `1 ≤ parityColor b j`. -/
theorem one_le_parityColor (b : Fin 2) (j : ℕ) : 1 ≤ parityColor b j := by
  have := one_le_adviceColor b
  unfold parityColor
  omega

/-- `parityColor b j % 2 = b.val`. -/
@[simp]
theorem parityColor_mod_two (b : Fin 2) (j : ℕ) : parityColor b j % 2 = b.val := by
  unfold parityColor
  rw [Nat.mul_add_mod, adviceColor_mod_two]

/-- `parityColor b` is injective. -/
theorem parityColor_injective (b : Fin 2) : Function.Injective (parityColor b) := by
  intro i j h
  unfold parityColor at h
  omega

/-- Smallest positive integer of parity `b` not belonging to `S`. -/
def mexParity (b : Fin 2) (S : Finset ℕ) : ℕ :=
  ((Finset.range (S.card + 1)).image (parityColor b) \ S).min' (by
    refine Finset.nonempty_of_ne_empty fun h => ?_
    have hsub : (Finset.range (S.card + 1)).image (parityColor b) ⊆ S :=
      Finset.sdiff_eq_empty_iff_subset.mp h
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (parityColor_injective b), Finset.card_range] at hcard
    omega)

/-- `1 ≤ mexParity b S`. -/
theorem one_le_mexParity (b : Fin 2) (S : Finset ℕ) : 1 ≤ mexParity b S := by
  have hmem : mexParity b S ∈ (Finset.range (S.card + 1)).image (parityColor b) \ S :=
    Finset.min'_mem _ _
  rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hmem).1 with ⟨j, _, hj⟩
  rw [← hj]
  exact one_le_parityColor b j

/-- `mexParity b S` has parity `b.val`. -/
@[simp]
theorem mexParity_mod_two (b : Fin 2) (S : Finset ℕ) : mexParity b S % 2 = b.val := by
  have hmem : mexParity b S ∈ (Finset.range (S.card + 1)).image (parityColor b) \ S :=
    Finset.min'_mem _ _
  rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hmem).1 with ⟨j, _, hj⟩
  rw [← hj]
  exact parityColor_mod_two b j

/-- `mexParity b S ∉ S`. -/
theorem mexParity_not_mem (b : Fin 2) (S : Finset ℕ) : mexParity b S ∉ S := by
  have hmem : mexParity b S ∈ (Finset.range (S.card + 1)).image (parityColor b) \ S :=
    Finset.min'_mem _ _
  exact (Finset.mem_sdiff.mp hmem).2

/-- Every positive integer strictly below `mexParity b S` with parity `b` belongs to `S`. -/
theorem mem_of_lt_mexParity {b : Fin 2} {S : Finset ℕ} {k : ℕ}
    (hk1 : 1 ≤ k) (hmod : k % 2 = b.val) (hk : k < mexParity b S) : k ∈ S := by
  by_contra hnot
  have hmem0 : mexParity b S ∈ (Finset.range (S.card + 1)).image (parityColor b) \ S :=
    Finset.min'_mem _ _
  rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hmem0).1 with ⟨j0, hj0, hj0eq⟩
  rw [Finset.mem_range] at hj0
  have hadv : adviceColor b ≤ k := by
    fin_cases b
    · change 2 ≤ k
      change k % 2 = 0 at hmod
      omega
    · change 1 ≤ k
      exact hk1
  let j : ℕ := (k - adviceColor b) / 2
  have hk_eq : parityColor b j = k := by
    unfold parityColor
    fin_cases b
    · change 2 * ((k - 2) / 2) + 2 = k
      change k % 2 = 0 at hmod
      change 2 ≤ k at hadv
      omega
    · change 2 * ((k - 1) / 2) + 1 = k
      change k % 2 = 1 at hmod
      omega
  have hj_lt : j < S.card + 1 := by
    have : parityColor b j < parityColor b j0 := by rw [hk_eq, hj0eq]; exact hk
    unfold parityColor at this
    omega
  have hmem : k ∈ (Finset.range (S.card + 1)).image (parityColor b) \ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, hk_eq⟩, hnot⟩
  have hmin : mexParity b S ≤ k := Finset.min'_le _ k hmem
  omega

/-- If `adviceColor b ∉ S`, then `mexParity b S = adviceColor b`. -/
theorem mexParity_eq_adviceColor_of_not_mem {b : Fin 2} {S : Finset ℕ}
    (h : adviceColor b ∉ S) : mexParity b S = adviceColor b := by
  have hmem : adviceColor b ∈ (Finset.range (S.card + 1)).image (parityColor b) \ S := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩, h⟩
    simp [parityColor]
  have hle : mexParity b S ≤ adviceColor b := Finset.min'_le _ _ hmem
  have h1 := one_le_mexParity b S
  have hmod := mexParity_mod_two b S
  fin_cases b
  · have h1' : 1 ≤ mexParity 0 S := h1
    have hle' : mexParity 0 S ≤ 2 := hle
    have hmod' : mexParity 0 S % 2 = 0 := hmod
    change mexParity 0 S = 2
    omega
  · have h1' : 1 ≤ mexParity 1 S := h1
    have hle' : mexParity 1 S ≤ 1 := hle
    change mexParity 1 S = 1
    omega

/-! ### Color Counts and Error Counts -/

/-- Number of distinct colors used by a coloring `c : V → ℕ`. -/
def numColors {V : Type*} [Fintype V] (c : V → ℕ) : ℕ :=
  (Finset.univ.image c).card

/-- Characterization of `numColors` via `Finset.image`. -/
theorem numColors_eq {V : Type*} [Fintype V] (c : V → ℕ) :
    numColors c = (Finset.univ.image c).card := by
  rfl

/-- Maximum color value assigned by `c : V → ℕ` (returns `0` if `V` is empty). -/
def maxColor {V : Type*} [Fintype V] (c : V → ℕ) : ℕ :=
  Finset.univ.sup c

/-- Number of vertices where prediction `p` disagrees with the reference 2-coloring `pStar`. -/
def errorCount {V : Type*} [Fintype V] (p pStar : V → Fin 2) : ℕ :=
  (Finset.univ.filter (fun v => p v ≠ pStar v)).card

/-- Characterization of `errorCount` via `Finset.filter`. -/
theorem errorCount_eq {V : Type*} [Fintype V] (p pStar : V → Fin 2) :
    errorCount p pStar = (Finset.univ.filter (fun v => p v ≠ pStar v)).card := by
  rfl

/-- The number of distinct colors never exceeds the number of vertices. -/
theorem numColors_le_card {V : Type*} [Fintype V] (c : V → ℕ) :
    numColors c ≤ Fintype.card V :=
  Finset.card_image_le

/-- On a nonempty vertex set, at least one color is used. -/
theorem one_le_numColors {V : Type*} [Fintype V] [Nonempty V] (c : V → ℕ) :
    1 ≤ numColors c := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact Finset.card_pos.mpr ⟨c v, Finset.mem_image_of_mem c (Finset.mem_univ v)⟩

/-- Every vertex color is at most `maxColor c`. -/
theorem le_maxColor {V : Type*} [Fintype V] (c : V → ℕ) (v : V) :
    c v ≤ maxColor c :=
  Finset.le_sup (f := c) (Finset.mem_univ v)

/-- On a nonempty vertex set, some vertex attains `maxColor c`. -/
theorem exists_eq_maxColor {V : Type*} [Fintype V] [Nonempty V] (c : V → ℕ) :
    ∃ v : V, c v = maxColor c := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty c
  exact ⟨v, hv.symm⟩

/-- If every vertex receives a color `≥ 1`, then `numColors c ≤ maxColor c`. -/
theorem numColors_le_maxColor {V : Type*} [Fintype V] {c : V → ℕ} (hc : ∀ v, 1 ≤ c v) :
    numColors c ≤ maxColor c := by
  have hsub : Finset.univ.image c ⊆ Finset.Icc 1 (maxColor c) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨v, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨hc v, le_maxColor c v⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hle : numColors c ≤ maxColor c + 1 - 1 := hcard
  omega

/-- If every vertex receives a color `≥ 1` and `numColors c ≥ ℓ` with `ℓ ≥ 1`, then some vertex
receives color at least `ℓ`. -/
theorem exists_color_ge_of_numColors_ge {V : Type*} [Fintype V] {c : V → ℕ} {ℓ : ℕ}
    (hc : ∀ v, 1 ≤ c v) (hℓ : 1 ≤ ℓ) (h : ℓ ≤ numColors c) : ∃ v : V, ℓ ≤ c v := by
  have hne : Nonempty V := by
    have hpos : 0 < (Finset.univ.image c).card := by unfold numColors at h; omega
    obtain ⟨_, hv⟩ := Finset.card_pos.mp hpos
    rcases Finset.mem_image.mp hv with ⟨v, _, _⟩
    exact ⟨v⟩
  obtain ⟨v, hv⟩ := exists_eq_maxColor c
  exact ⟨v, by have := numColors_le_maxColor hc; omega⟩

/-- Post-composing with an injective map preserves `numColors`. -/
theorem numColors_comp_of_injective {V α : Type*} [Fintype V] [DecidableEq α]
    (f : V → α) {g : α → ℕ} (hg : Function.Injective g) :
    numColors (fun v => g (f v)) = (Finset.univ.image f).card := by
  unfold numColors
  rw [show (Finset.univ.image (fun v => g (f v))) = (Finset.univ.image f).image g by
    ext x; simp]
  exact Finset.card_image_of_injective _ hg

/-- Any proper coloring `c : V → ℕ` certifies `G.chromaticNumber ≤ numColors c`. -/
theorem chromaticNumber_le_numColors_of_proper {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : V → ℕ} (hproper : ∀ u v, G.Adj u v → c u ≠ c v) :
    G.chromaticNumber ≤ (numColors c : ℕ∞) := by
  let S := Finset.univ.image c
  let e : S ≃ Fin S.card := S.equivFin
  have hcol : G.Coloring (Fin S.card) :=
    SimpleGraph.Coloring.mk
      (fun v => e ⟨c v, Finset.mem_image_of_mem c (Finset.mem_univ v)⟩)
      (fun hadj heq => hproper _ _ hadj (congrArg Subtype.val (e.injective heq)))
  exact SimpleGraph.Colorable.chromaticNumber_le ⟨hcol⟩

/-- Every proper 2-coloring of a finite tree uses exactly `T.chromaticNumber` colors. -/
theorem tree_coloring_two_optimal {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (pStar : T.Coloring (Fin 2)) :
    ((Finset.univ.image pStar).card : ℕ∞) = T.chromaticNumber := by
  have hne : Nonempty V := hT.connected.nonempty
  by_cases hcard : Fintype.card V = 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hbot : T = ⊥ := by
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      exact hadj.ne (Subsingleton.elim u v)
    have hchi : T.chromaticNumber = 1 := by
      rw [hbot]
      exact SimpleGraph.chromaticNumber_bot
    rw [hchi]
    obtain ⟨v0⟩ := hne
    have himg : Finset.univ.image pStar = {pStar v0} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨u, hu⟩ => by rw [Subsingleton.elim u v0] at hu; exact hu.symm,
        fun hx => ⟨v0, hx.symm⟩⟩
    rw [himg, Finset.card_singleton]
    rfl
  · have hge2 : 2 ≤ Fintype.card V := by
      have := Fintype.card_pos (α := V)
      omega
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := hnt.exists_pair_ne
    obtain ⟨w⟩ := hT.connected u v
    have hne_bot : T ≠ ⊥ := by
      intro hbot
      cases w with
      | nil => exact huv rfl
      | cons hadj _ => rw [hbot] at hadj; exact hadj
    have hchi : T.chromaticNumber = 2 :=
      SimpleGraph.chromaticNumber_eq_two_iff.mpr ⟨hT.isBipartite, hne_bot⟩
    rw [hchi]
    have hle : (Finset.univ.image pStar).card ≤ 2 := by
      calc (Finset.univ.image pStar).card ≤ Fintype.card (Fin 2) := Finset.card_le_univ _
        _ = 2 := Fintype.card_fin 2
    have hge : 2 ≤ (Finset.univ.image pStar).card := by
      have hadj_ex : ∃ a b : V, T.Adj a b := by
        cases w with
        | nil => exact (huv rfl).elim
        | cons hadj _ => exact ⟨_, _, hadj⟩
      obtain ⟨a, b, hab⟩ := hadj_ex
      have hne' : pStar a ≠ pStar b := pStar.valid hab
      have hsub : ({pStar a, pStar b} : Finset (Fin 2)) ⊆ Finset.univ.image pStar := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hne'] at h2
      exact h2
    have heq : (Finset.univ.image pStar).card = 2 := by omega
    rw [heq]
    rfl

/-! ### Uniform Random Vertex Ordering Probability and Expectation -/

/-- Uniform probability of an event `E` over all vertex arrival orderings
`σ : Fin (Fintype.card V) ≃ V`. -/
noncomputable def randomOrderProb {V : Type*} [Fintype V]
    (E : (Fin (Fintype.card V) ≃ V) → Prop) : ℝ :=
  (Nat.card { σ : Fin (Fintype.card V) ≃ V // E σ } : ℝ) /
    (Nat.card (Fin (Fintype.card V) ≃ V) : ℝ)

/-- Uniform expectation of a natural-valued random variable `X` over all vertex arrival orderings
`σ : Fin (Fintype.card V) ≃ V`. -/
noncomputable def randomOrderExpect {V : Type*} [Fintype V]
    (X : (Fin (Fintype.card V) ≃ V) → ℕ) : ℝ :=
  let _ : Fintype (Fin (Fintype.card V) ≃ V) := Fintype.ofFinite _
  (∑ σ : Fin (Fintype.card V) ≃ V, (X σ : ℝ)) /
    (Nat.card (Fin (Fintype.card V) ≃ V) : ℝ)

/-- The number of orderings of `V` is `(Fintype.card V)!`. -/
theorem natCard_orderings {V : Type*} [Fintype V] :
    Nat.card (Fin (Fintype.card V) ≃ V) = (Fintype.card V).factorial := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have h : Nat.card (Fin (Fintype.card V) ≃ V) =
      Nat.card (Equiv.Perm (Fin (Fintype.card V))) :=
    Nat.card_congr (Equiv.equivCongr (Equiv.refl _) e.symm)
  rw [h, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- The number of orderings of `V` is strictly positive. -/
theorem natCard_orderings_pos {V : Type*} [Fintype V] :
    0 < Nat.card (Fin (Fintype.card V) ≃ V) := by
  rw [natCard_orderings]
  exact Nat.factorial_pos _

/-- Express `randomOrderProb` via `Finset.filter` given any `Fintype` and `DecidablePred`. -/
private theorem randomOrderProb_eq_filter_div {V : Type*} [Fintype V]
    [Fintype (Fin (Fintype.card V) ≃ V)]
    (E : (Fin (Fintype.card V) ≃ V) → Prop) [DecidablePred E] :
    randomOrderProb E =
      ((Finset.univ.filter E).card : ℝ) /
        ((Fintype.card (Fin (Fintype.card V) ≃ V)) : ℝ) := by
  unfold randomOrderProb
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `0 ≤ randomOrderProb E`. -/
theorem randomOrderProb_nonneg {V : Type*} [Fintype V]
    (E : (Fin (Fintype.card V) ≃ V) → Prop) : 0 ≤ randomOrderProb E := by
  unfold randomOrderProb
  positivity

/-- If an event `E` never occurs, then `randomOrderProb E = 0`. -/
theorem randomOrderProb_eq_zero {V : Type*} [Fintype V]
    {E : (Fin (Fintype.card V) ≃ V) → Prop} (h : ∀ σ, ¬ E σ) :
    randomOrderProb E = 0 := by
  classical
  let _ : Fintype (Fin (Fintype.card V) ≃ V) := Fintype.ofFinite _
  rw [randomOrderProb_eq_filter_div]
  have hempty : Finset.univ.filter E = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    exact fun σ _ => h σ
  simp [hempty]

/-- `randomOrderProb E ≤ 1`. -/
theorem randomOrderProb_le_one {V : Type*} [Fintype V]
    (E : (Fin (Fintype.card V) ≃ V) → Prop) : randomOrderProb E ≤ 1 := by
  classical
  let _ : Fintype (Fin (Fintype.card V) ≃ V) := Fintype.ofFinite _
  rw [randomOrderProb_eq_filter_div]
  have hpos : (0 : ℝ) < (Fintype.card (Fin (Fintype.card V) ≃ V) : ℝ) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.cast_pos.mpr natCard_orderings_pos
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_filter_le _ _

/-- Monotonicity of `randomOrderProb`. -/
theorem randomOrderProb_mono {V : Type*} [Fintype V]
    {E₁ E₂ : (Fin (Fintype.card V) ≃ V) → Prop} (h : ∀ σ, E₁ σ → E₂ σ) :
    randomOrderProb E₁ ≤ randomOrderProb E₂ := by
  classical
  let _ : Fintype (Fin (Fintype.card V) ≃ V) := Fintype.ofFinite _
  rw [randomOrderProb_eq_filter_div, randomOrderProb_eq_filter_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter E₁ ⊆ Finset.univ.filter E₂ := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact h σ hσ
  exact_mod_cast Finset.card_le_card hsub

/-- Finite union bound for `randomOrderProb`. -/
theorem randomOrderProb_union_bound {V ι : Type*} [Fintype V] (s : Finset ι)
    (E : ι → (Fin (Fintype.card V) ≃ V) → Prop) :
    randomOrderProb (fun σ => ∃ a ∈ s, E a σ) ≤ ∑ a ∈ s, randomOrderProb (E a) := by
  classical
  let _ : Fintype (Fin (Fintype.card V) ≃ V) := Fintype.ofFinite _
  rw [randomOrderProb_eq_filter_div]
  simp_rw [randomOrderProb_eq_filter_div]
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter (fun σ => ∃ a ∈ s, E a σ) ⊆
      s.biUnion (fun a => Finset.univ.filter (E a)) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hσ ⊢
    exact hσ
  have hcard : (Finset.univ.filter (fun σ => ∃ a ∈ s, E a σ)).card ≤
      ∑ a ∈ s, (Finset.univ.filter (E a)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  exact_mod_cast hcard

/-- If `∀ σ, X σ ∈ s`, then `randomOrderExpect X = ∑ ℓ ∈ s, ℓ * randomOrderProb (X · = ℓ)`. -/
theorem randomOrderExpect_eq_sum_prob {V : Type*} [Fintype V]
    (X : (Fin (Fintype.card V) ≃ V) → ℕ) (s : Finset ℕ) (hX : ∀ σ, X σ ∈ s) :
    randomOrderExpect X = ∑ ℓ ∈ s, (ℓ : ℝ) * randomOrderProb (fun σ => X σ = ℓ) := by
  classical
  let _ : Fintype (Fin (Fintype.card V) ≃ V) := Fintype.ofFinite _
  unfold randomOrderExpect
  simp_rw [randomOrderProb_eq_filter_div, ← Nat.card_eq_fintype_card, mul_div_assoc',
    ← Finset.sum_div]
  congr 1
  have hpart :
      ∑ σ : Fin (Fintype.card V) ≃ V, (X σ : ℝ) =
        ∑ ℓ ∈ s, ∑ σ ∈ Finset.univ.filter (fun σ => X σ = ℓ), (X σ : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun σ _ => hX σ)]
  rw [hpart]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hconst : ∑ σ ∈ Finset.univ.filter (fun σ => X σ = ℓ), (X σ : ℝ) =
      ∑ _σ ∈ Finset.univ.filter (fun σ => X σ = ℓ), (ℓ : ℝ) := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [hσ]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Sum of point probabilities over a range containing all values of `X` is `1`. -/
theorem sum_randomOrderProb_eq_one {V : Type*} [Fintype V]
    (X : (Fin (Fintype.card V) ≃ V) → ℕ) (s : Finset ℕ) (hX : ∀ σ, X σ ∈ s) :
    ∑ ℓ ∈ s, randomOrderProb (fun σ => X σ = ℓ) = 1 := by
  classical
  let _ : Fintype (Fin (Fintype.card V) ≃ V) := Fintype.ofFinite _
  simp_rw [randomOrderProb_eq_filter_div]
  rw [← Finset.sum_div]
  have hsum : (∑ ℓ ∈ s, (Finset.univ.filter (fun σ => X σ = ℓ)).card) =
      Fintype.card (Fin (Fintype.card V) ≃ V) := by
    have hcard := Finset.card_eq_sum_card_fiberwise (f := X)
      (s := (Finset.univ : Finset (Fin (Fintype.card V) ≃ V))) (t := s) (fun σ _ => hX σ)
    rw [Finset.card_univ] at hcard
    exact hcard.symm
  rw [← Nat.cast_sum, hsum]
  have hpos : 0 < Fintype.card (Fin (Fintype.card V) ≃ V) := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_orderings_pos
  exact div_self (Nat.cast_ne_zero.mpr hpos.ne')

/-- For any nodup list `L` of `r` vertices in `V`, the probability under a uniform random ordering
`σ : Fin (Fintype.card V) ≃ V` that the vertices of `L` arrive strictly in the order listed in `L`
is `1 / r!`. -/
theorem randomOrderProb_list_increasing {V : Type*} [Fintype V]
    (L : List V) (hnd : L.Nodup) :
    randomOrderProb (fun σ => L.Pairwise (fun u v => σ.symm u < σ.symm v)) =
      1 / (L.length.factorial : ℝ) := by
  classical
  let n := Fintype.card V
  let r := L.length
  let P : (Fin n ≃ V) → Prop := fun σ => L.Pairwise (fun u v => σ.symm u < σ.symm v)
  have hP_iff : ∀ σ : Fin n ≃ V, P σ ↔ StrictMono (fun i : Fin r => σ.symm (L.get i)) := by
    intro σ
    dsimp [P]
    rw [List.pairwise_iff_get]
    constructor
    · intro h i j hij; exact h i j hij
    · intro h i j hij; exact h hij
  let g : Fin r ↪ V := ⟨fun i => L.get i, fun i j hij =>
    (List.Nodup.get_inj_iff hnd).mp hij⟩
  have hcard_mul : r.factorial * Nat.card { σ : Fin n ≃ V // P σ } = Nat.card (Fin n ≃ V) := by
    let F_good := { σ : Fin n ≃ V // P σ }
    have hperm_card : Nat.card (Equiv.Perm (Fin r)) = r.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rw [← hperm_card, ← Nat.card_prod]
    refine Nat.card_congr ?_
    let permOnV (τ : Equiv.Perm (Fin r)) : Equiv.Perm V :=
      τ.extendDomain (Equiv.ofInjective g g.injective)
    have hperm_apply : ∀ (τ : Equiv.Perm (Fin r)) (i : Fin r),
        permOnV τ (g i) = g (τ i) := by
      intro τ i
      dsimp [permOnV]
      have h1 := Equiv.Perm.extendDomain_apply_image
        (f := Equiv.ofInjective g g.injective) τ i
      simpa [Equiv.ofInjective_apply] using h1
    have hperm_symm_apply : ∀ (τ : Equiv.Perm (Fin r)) (i : Fin r),
        (permOnV τ).symm (g i) = g (τ.symm i) := by
      intro τ i
      dsimp [permOnV]
      rw [← Equiv.Perm.extendDomain_symm]
      have h1 := Equiv.Perm.extendDomain_apply_image
        (f := Equiv.ofInjective g g.injective) τ.symm i
      simpa [Equiv.ofInjective_apply] using h1
    let toFun : Equiv.Perm (Fin r) × F_good → (Fin n ≃ V) :=
      fun ⟨τ, ⟨σ, _⟩⟩ => σ.trans (permOnV τ)
    have hto_inj : Function.Injective toFun := by
      intro ⟨τ₁, ⟨σ₁, hσ₁⟩⟩ ⟨τ₂, ⟨σ₂, hσ₂⟩⟩ heq
      have hsm1 : StrictMono (fun i : Fin r => σ₁.symm (g i)) := (hP_iff σ₁).mp hσ₁
      have hsm2 : StrictMono (fun i : Fin r => σ₂.symm (g i)) := (hP_iff σ₂).mp hσ₂
      have hset : Set.range (fun i : Fin r => σ₁.symm (g i)) =
          Set.range (fun i : Fin r => σ₂.symm (g i)) := by
        ext k
        simp only [Set.mem_range]
        constructor
        · rintro ⟨i, hi⟩
          have h1 : toFun ⟨τ₁, ⟨σ₁, hσ₁⟩⟩ k = g (τ₁ i) := by
            dsimp [toFun]
            rw [← hi, σ₁.apply_symm_apply, hperm_apply]
          rw [heq] at h1
          dsimp [toFun] at h1
          have h2 : σ₂ k = g (τ₂.symm (τ₁ i)) := by
            have := congrArg (permOnV τ₂).symm h1
            simp only [Equiv.symm_apply_apply, hperm_symm_apply] at this
            exact this
          exact ⟨τ₂.symm (τ₁ i), by rw [← h2, σ₂.symm_apply_apply]⟩
        · rintro ⟨i, hi⟩
          have h1 : toFun ⟨τ₂, ⟨σ₂, hσ₂⟩⟩ k = g (τ₂ i) := by
            dsimp [toFun]
            rw [← hi, σ₂.apply_symm_apply, hperm_apply]
          rw [← heq] at h1
          dsimp [toFun] at h1
          have h2 : σ₁ k = g (τ₁.symm (τ₂ i)) := by
            have := congrArg (permOnV τ₁).symm h1
            simp only [Equiv.symm_apply_apply, hperm_symm_apply] at this
            exact this
          exact ⟨τ₁.symm (τ₂ i), by rw [← h2, σ₁.symm_apply_apply]⟩
      have hfn_eq : (fun i : Fin r => σ₁.symm (g i)) = (fun i : Fin r => σ₂.symm (g i)) := by
        have hfin : (Finset.univ.image (fun i : Fin r => σ₁.symm (g i))) =
            (Finset.univ.image (fun i : Fin r => σ₂.symm (g i))) := by
          ext k
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          have := Set.ext_iff.mp hset k
          simpa [Set.mem_range] using this
        have hord1 : ∀ i : Fin r, (Finset.univ.image (fun j : Fin r => σ₁.symm (g j))).orderEmbOfFin
            (by rw [Finset.card_image_of_injective _ hsm1.injective, Finset.card_fin]) i =
            σ₁.symm (g i) := by
          have h1 := Finset.orderEmbOfFin_unique
            (s := Finset.univ.image (fun j : Fin r => σ₁.symm (g j)))
            (h := by rw [Finset.card_image_of_injective _ hsm1.injective, Finset.card_fin])
            (f := fun j : Fin r => σ₁.symm (g j))
            (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)) hsm1
          exact fun i => (congrFun h1 i).symm
        have hord2 : ∀ i : Fin r, (Finset.univ.image (fun j : Fin r => σ₂.symm (g j))).orderEmbOfFin
            (by rw [Finset.card_image_of_injective _ hsm2.injective, Finset.card_fin]) i =
            σ₂.symm (g i) := by
          have h2 := Finset.orderEmbOfFin_unique
            (s := Finset.univ.image (fun j : Fin r => σ₂.symm (g j)))
            (h := by rw [Finset.card_image_of_injective _ hsm2.injective, Finset.card_fin])
            (f := fun j : Fin r => σ₂.symm (g j))
            (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)) hsm2
          exact fun i => (congrFun h2 i).symm
        funext i
        rw [← hord1 i, ← hord2 i]
        simp_rw [hfin]
      have hτ : τ₁ = τ₂ := by
        ext i
        have hi := congrFun hfn_eq i
        have h1 : toFun ⟨τ₁, ⟨σ₁, hσ₁⟩⟩ (σ₁.symm (g i)) = g (τ₁ i) := by
          dsimp [toFun]; rw [σ₁.apply_symm_apply, hperm_apply]
        have h2 : toFun ⟨τ₂, ⟨σ₂, hσ₂⟩⟩ (σ₂.symm (g i)) = g (τ₂ i) := by
          dsimp [toFun]; rw [σ₂.apply_symm_apply, hperm_apply]
        rw [heq, hi] at h1
        rw [h1] at h2
        exact congrArg Fin.val (g.injective h2)
      subst hτ
      have hσ : σ₁ = σ₂ := by
        ext k
        have h1 := Equiv.congr_fun heq k
        dsimp [toFun] at h1
        exact (permOnV τ₁).injective h1
      subst hσ
      rfl
    have hto_surj : Function.Surjective toFun := by
      intro ρ
      let S : Finset (Fin n) := Finset.univ.image (fun i : Fin r => ρ.symm (g i))
      have hS_card : S.card = r := by
        have hinj : Function.Injective (fun i : Fin r => ρ.symm (g i)) :=
          ρ.symm.injective.comp g.injective
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      let emb : Fin r ↪o Fin n := S.orderEmbOfFin hS_card
      have hemb_mem : ∀ i : Fin r, emb i ∈ S := fun i => Finset.orderEmbOfFin_mem S hS_card i
      let τFun : Fin r → Fin r := fun i =>
        Classical.choose (Finset.mem_image.mp (hemb_mem i))
      have hτ_spec : ∀ i : Fin r, ρ.symm (g (τFun i)) = emb i := fun i =>
        (Classical.choose_spec (Finset.mem_image.mp (hemb_mem i))).2
      have hτ_inj : Function.Injective τFun := by
        intro i j hij
        have h1 : emb i = emb j := by rw [← hτ_spec i, ← hτ_spec j, hij]
        exact emb.injective h1
      let τ : Equiv.Perm (Fin r) :=
        Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
      let σ : Fin n ≃ V := ρ.trans (permOnV τ).symm
      have hσ_P : P σ := by
        rw [hP_iff]
        have hσ_eq : ∀ i : Fin r, σ.symm (g i) = emb i := by
          intro i
          have h1 : σ.symm (g i) = ρ.symm (permOnV τ (g i)) := rfl
          rw [h1, hperm_apply]
          exact hτ_spec i
        intro i j hij
        change σ.symm (g i) < σ.symm (g j)
        rw [hσ_eq i, hσ_eq j]
        exact emb.strictMono hij
      refine ⟨⟨τ, ⟨σ, hσ_P⟩⟩, ?_⟩
      ext k
      dsimp [toFun, σ]
      simp
    exact Equiv.ofBijective toFun ⟨hto_inj, hto_surj⟩
  unfold randomOrderProb
  have hpos_tot : (0 : ℝ) < (Nat.card (Fin n ≃ V) : ℝ) :=
    Nat.cast_pos.mpr natCard_orderings_pos
  have hpos_fac : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  rw [div_eq_div_iff hpos_tot.ne' hpos_fac.ne']
  rw [one_mul, mul_comm]
  exact_mod_cast hcard_mul

/-! ### Prefix Graphs, Opposite Shores, and Online Coloring Recursion -/

/-- Strong recursion on arrival indices `Fin n` defining an online coloring algorithm. -/
def onlineColorRec (n : ℕ) (step : (i : Fin n) → ((j : Fin n) → j < i → ℕ) → ℕ) : Fin n → ℕ :=
  WellFounded.fix (InvImage.wf Fin.val wellFounded_lt) fun i rec =>
    step i (fun j hj => rec j hj)

/-- Unfolding equation for `onlineColorRec`. -/
theorem onlineColorRec_eq (n : ℕ)
    (step : (i : Fin n) → ((j : Fin n) → j < i → ℕ) → ℕ) (i : Fin n) :
    onlineColorRec n step i = step i (fun j _ => onlineColorRec n step j) := by
  conv_lhs => rw [onlineColorRec, WellFounded.fix_eq]
  rfl

/-- The induced subgraph of `G` on the vertices revealed up to and including step `i`. -/
def revealedGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    SimpleGraph { v : V // σ.symm v ≤ i } :=
  G.induce { v : V | σ.symm v ≤ i }

/-- Adjacency in `revealedGraph G σ i` is inherited directly from `G`. -/
@[simp]
theorem revealedGraph_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} {i : Fin (Fintype.card V)}
    {u v : { w : V // σ.symm w ≤ i }} :
    (revealedGraph G σ i).Adj u v ↔ G.Adj u.val v.val :=
  Iff.rfl

/-- The set of vertices revealed strictly before step `i` that are adjacent to `σ i`. -/
noncomputable def earlierNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => σ.symm u < i ∧ G.Adj u (σ i))

/-- Membership characterization for `earlierNeighbors`. -/
theorem mem_earlierNeighbors {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} {i : Fin (Fintype.card V)} {u : V} :
    u ∈ earlierNeighbors G σ i ↔ σ.symm u < i ∧ G.Adj u (σ i) := by
  classical
  unfold earlierNeighbors
  simp

/-- The vertices revealed strictly before step `i` that lie on the opposite bipartition shore
from `σ i` in the connected component of `σ i` in `revealedGraph G σ i` (characterized
intrinsically by the existence of an odd-length walk to `σ i`). -/
noncomputable def oppositeShore {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) : Finset V := by
  classical
  exact Finset.univ.filter (fun u =>
    σ.symm u < i ∧ ∃ (hu : σ.symm u ≤ i)
      (w : (revealedGraph G σ i).Walk ⟨u, hu⟩ ⟨σ i, by simp⟩), Odd w.length)

/-- Membership characterization for `oppositeShore`. -/
theorem mem_oppositeShore {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} {i : Fin (Fintype.card V)} {u : V} :
    u ∈ oppositeShore G σ i ↔
      σ.symm u < i ∧ ∃ (hu : σ.symm u ≤ i)
        (w : (revealedGraph G σ i).Walk ⟨u, hu⟩ ⟨σ i, by simp⟩), Odd w.length := by
  classical
  unfold oppositeShore
  simp

/-- Every earlier neighbor of `σ i` belongs to `oppositeShore G σ i`. -/
theorem earlierNeighbors_subset_oppositeShore {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    earlierNeighbors G σ i ⊆ oppositeShore G σ i := by
  intro u hu
  rw [mem_earlierNeighbors] at hu
  rw [mem_oppositeShore]
  refine ⟨hu.1, le_of_lt hu.1, ?_⟩
  have hadj : (revealedGraph G σ i).Adj ⟨u, le_of_lt hu.1⟩ ⟨σ i, by simp⟩ := hu.2
  exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp⟩

/-! ### The Five Online Coloring Algorithms -/

/-- `FirstFit`: colors each arriving vertex with the smallest positive color not already assigned
to an earlier neighbor. -/
noncomputable def firstFitColor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (v : V) : ℕ :=
  let _ := Classical.decRel G.Adj
  onlineColorRec (Fintype.card V)
    (fun i rec =>
      let nbrs := Finset.univ.filter (fun j : Fin (Fintype.card V) => j < i ∧ G.Adj (σ j) (σ i))
      mexPos (nbrs.attach.image fun ⟨j, hj⟩ => rec j (Finset.mem_filter.mp hj).2.1))
    (σ.symm v)

/-- Defining recursion equation for `firstFitColor`. -/
theorem firstFitColor_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    firstFitColor G σ (σ i) =
      mexPos ((earlierNeighbors G σ i).image (firstFitColor G σ)) := by
  classical
  unfold firstFitColor
  rw [σ.symm_apply_apply, onlineColorRec_eq]
  dsimp only
  congr 1
  ext c
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_univ, mem_earlierNeighbors]
  constructor
  · rintro ⟨j, ⟨hji, hadj⟩, hc⟩
    refine ⟨σ j, ⟨by simpa using hji, hadj⟩, ?_⟩
    simpa [firstFitColor] using hc
  · rintro ⟨u, ⟨hu, hadj⟩, hc⟩
    refine ⟨σ.symm u, ⟨hu, by simpa using hadj⟩, ?_⟩
    simpa [firstFitColor] using hc

/-- Every color assigned by `FirstFit` is at least `1`. -/
theorem one_le_firstFitColor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (v : V) : 1 ≤ firstFitColor G σ v := by
  have hv : v = σ (σ.symm v) := (σ.apply_symm_apply v).symm
  rw [hv, firstFitColor_eq]
  exact one_le_mexPos _

/-- `FirstFit` always produces a proper coloring of `G`. -/
theorem firstFitColor_isProper {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) {u v : V} (hadj : G.Adj u v) :
    firstFitColor G σ u ≠ firstFitColor G σ v := by
  have hne : σ.symm u ≠ σ.symm v := fun h => hadj.ne (σ.symm.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · intro heq
    have hmem : firstFitColor G σ v ∈
        (earlierNeighbors G σ (σ.symm v)).image (firstFitColor G σ) :=
      Finset.mem_image.mpr ⟨u, mem_earlierNeighbors.mpr ⟨hlt, by simpa using hadj⟩, heq⟩
    have hv_eq : firstFitColor G σ v =
        mexPos ((earlierNeighbors G σ (σ.symm v)).image (firstFitColor G σ)) := by
      simpa [σ.apply_symm_apply] using firstFitColor_eq G σ (σ.symm v)
    rw [hv_eq] at hmem
    exact mexPos_not_mem _ hmem
  · intro heq
    have hmem : firstFitColor G σ u ∈
        (earlierNeighbors G σ (σ.symm u)).image (firstFitColor G σ) :=
      Finset.mem_image.mpr ⟨v, mem_earlierNeighbors.mpr ⟨hgt, by simpa using hadj.symm⟩, heq.symm⟩
    have hu_eq : firstFitColor G σ u =
        mexPos ((earlierNeighbors G σ (σ.symm u)).image (firstFitColor G σ)) := by
      simpa [σ.apply_symm_apply] using firstFitColor_eq G σ (σ.symm u)
    rw [hu_eq] at hmem
    exact mexPos_not_mem _ hmem

/-- `AdviceFirstFit`: colors isolated arriving vertices by `adviceColor (p v)`, and non-isolated
arriving vertices by `FirstFit`. -/
noncomputable def adviceFirstFitColor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) (v : V) : ℕ :=
  let _ := Classical.decRel G.Adj
  onlineColorRec (Fintype.card V)
    (fun i rec =>
      let nbrs := Finset.univ.filter (fun j : Fin (Fintype.card V) => j < i ∧ G.Adj (σ j) (σ i))
      if nbrs = ∅ then adviceColor (p (σ i))
      else mexPos (nbrs.attach.image fun ⟨j, hj⟩ => rec j (Finset.mem_filter.mp hj).2.1))
    (σ.symm v)

/-- Defining recursion equation for `adviceFirstFitColor`. -/
theorem adviceFirstFitColor_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) (i : Fin (Fintype.card V)) :
    adviceFirstFitColor G σ p (σ i) =
      let _ := Classical.dec (earlierNeighbors G σ i = ∅)
      if earlierNeighbors G σ i = ∅ then adviceColor (p (σ i))
      else mexPos ((earlierNeighbors G σ i).image (adviceFirstFitColor G σ p)) := by
  classical
  unfold adviceFirstFitColor
  rw [σ.symm_apply_apply, onlineColorRec_eq]
  have hempty :
      (Finset.univ.filter (fun j : Fin (Fintype.card V) => j < i ∧ G.Adj (σ j) (σ i)) = ∅) ↔
      (earlierNeighbors G σ i = ∅) := by
    simp only [Finset.eq_empty_iff_forall_notMem, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_earlierNeighbors]
    constructor
    · intro h u hu
      exact h (σ.symm u) ⟨hu.1, by simpa using hu.2⟩
    · intro h j hj
      exact h (σ j) ⟨by simpa using hj.1, hj.2⟩
  dsimp only
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (hempty.mp h1)).elim
  · exact (h1 (hempty.mpr h2)).elim
  · congr 1
    ext c
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Finset.mem_univ, mem_earlierNeighbors]
    constructor
    · rintro ⟨j, ⟨hji, hadj⟩, hc⟩
      refine ⟨σ j, ⟨by simpa using hji, hadj⟩, ?_⟩
      simpa [adviceFirstFitColor] using hc
    · rintro ⟨u, ⟨hu, hadj⟩, hc⟩
      refine ⟨σ.symm u, ⟨hu, by simpa using hadj⟩, ?_⟩
      simpa [adviceFirstFitColor] using hc

/-- Every color assigned by `AdviceFirstFit` is at least `1`. -/
theorem one_le_adviceFirstFitColor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) (v : V) :
    1 ≤ adviceFirstFitColor G σ p v := by
  have hv : v = σ (σ.symm v) := (σ.apply_symm_apply v).symm
  rw [hv, adviceFirstFitColor_eq]
  split_ifs
  · exact one_le_adviceColor _
  · exact one_le_mexPos _

/-- `AdviceFirstFit` always produces a proper coloring of `G`. -/
theorem adviceFirstFitColor_isProper {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) {u v : V} (hadj : G.Adj u v) :
    adviceFirstFitColor G σ p u ≠ adviceFirstFitColor G σ p v := by
  have hne : σ.symm u ≠ σ.symm v := fun h => hadj.ne (σ.symm.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · intro heq
    have hu_mem : u ∈ earlierNeighbors G σ (σ.symm v) :=
      mem_earlierNeighbors.mpr ⟨hlt, by simpa using hadj⟩
    have hne_empty : earlierNeighbors G σ (σ.symm v) ≠ ∅ :=
      Finset.ne_empty_of_mem hu_mem
    have hmem : adviceFirstFitColor G σ p v ∈
        (earlierNeighbors G σ (σ.symm v)).image (adviceFirstFitColor G σ p) :=
      Finset.mem_image.mpr ⟨u, hu_mem, heq⟩
    have hv_eq : adviceFirstFitColor G σ p v =
        mexPos ((earlierNeighbors G σ (σ.symm v)).image (adviceFirstFitColor G σ p)) := by
      have h := adviceFirstFitColor_eq G σ p (σ.symm v)
      rw [σ.apply_symm_apply] at h
      simpa [hne_empty] using h
    rw [hv_eq] at hmem
    exact mexPos_not_mem _ hmem
  · intro heq
    have hv_mem : v ∈ earlierNeighbors G σ (σ.symm u) :=
      mem_earlierNeighbors.mpr ⟨hgt, by simpa using hadj.symm⟩
    have hne_empty : earlierNeighbors G σ (σ.symm u) ≠ ∅ :=
      Finset.ne_empty_of_mem hv_mem
    have hmem : adviceFirstFitColor G σ p u ∈
        (earlierNeighbors G σ (σ.symm u)).image (adviceFirstFitColor G σ p) :=
      Finset.mem_image.mpr ⟨v, hv_mem, heq.symm⟩
    have hu_eq : adviceFirstFitColor G σ p u =
        mexPos ((earlierNeighbors G σ (σ.symm u)).image (adviceFirstFitColor G σ p)) := by
      have h := adviceFirstFitColor_eq G σ p (σ.symm u)
      rw [σ.apply_symm_apply] at h
      simpa [hne_empty] using h
    rw [hu_eq] at hmem
    exact mexPos_not_mem _ hmem

/-- `CBip`: colors each arriving vertex with the smallest positive color not used on the opposite
bipartition shore of its current connected component. -/
noncomputable def cbipColor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (v : V) : ℕ :=
  let _ := Classical.decEq V
  onlineColorRec (Fintype.card V)
    (fun i rec =>
      let opp := Finset.univ.filter (fun j : Fin (Fintype.card V) =>
        j < i ∧ σ j ∈ oppositeShore G σ i)
      mexPos (opp.attach.image fun ⟨j, hj⟩ => rec j (Finset.mem_filter.mp hj).2.1))
    (σ.symm v)

/-- Defining recursion equation for `cbipColor`. -/
theorem cbipColor_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    cbipColor G σ (σ i) =
      mexPos ((oppositeShore G σ i).image (cbipColor G σ)) := by
  classical
  unfold cbipColor
  rw [σ.symm_apply_apply, onlineColorRec_eq]
  dsimp only
  congr 1
  ext c
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_univ]
  constructor
  · rintro ⟨j, ⟨_, hmem⟩, hc⟩
    refine ⟨σ j, hmem, ?_⟩
    simpa [cbipColor] using hc
  · rintro ⟨u, hmem, hc⟩
    have hlt : σ.symm u < i := (mem_oppositeShore.mp hmem).1
    refine ⟨σ.symm u, ⟨hlt, by simpa using hmem⟩, ?_⟩
    simpa [cbipColor] using hc

/-- Every color assigned by `CBip` is at least `1`. -/
theorem one_le_cbipColor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (v : V) : 1 ≤ cbipColor G σ v := by
  have hv : v = σ (σ.symm v) := (σ.apply_symm_apply v).symm
  rw [hv, cbipColor_eq]
  exact one_le_mexPos _

/-- `CBip` always produces a proper coloring of `G`. -/
theorem cbipColor_isProper {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) {u v : V} (hadj : G.Adj u v) :
    cbipColor G σ u ≠ cbipColor G σ v := by
  have hne : σ.symm u ≠ σ.symm v := fun h => hadj.ne (σ.symm.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · intro heq
    have hu_mem : u ∈ oppositeShore G σ (σ.symm v) :=
      earlierNeighbors_subset_oppositeShore G σ (σ.symm v)
        (mem_earlierNeighbors.mpr ⟨hlt, by simpa using hadj⟩)
    have hmem : cbipColor G σ v ∈ (oppositeShore G σ (σ.symm v)).image (cbipColor G σ) :=
      Finset.mem_image.mpr ⟨u, hu_mem, heq⟩
    have hv_eq : cbipColor G σ v =
        mexPos ((oppositeShore G σ (σ.symm v)).image (cbipColor G σ)) := by
      simpa [σ.apply_symm_apply] using cbipColor_eq G σ (σ.symm v)
    rw [hv_eq] at hmem
    exact mexPos_not_mem _ hmem
  · intro heq
    have hv_mem : v ∈ oppositeShore G σ (σ.symm u) :=
      earlierNeighbors_subset_oppositeShore G σ (σ.symm u)
        (mem_earlierNeighbors.mpr ⟨hgt, by simpa using hadj.symm⟩)
    have hmem : cbipColor G σ u ∈ (oppositeShore G σ (σ.symm u)).image (cbipColor G σ) :=
      Finset.mem_image.mpr ⟨v, hv_mem, heq.symm⟩
    have hu_eq : cbipColor G σ u =
        mexPos ((oppositeShore G σ (σ.symm u)).image (cbipColor G σ)) := by
      simpa [σ.apply_symm_apply] using cbipColor_eq G σ (σ.symm u)
    rw [hu_eq] at hmem
    exact mexPos_not_mem _ hmem

/-- `AdviceCBip`: colors isolated arriving vertices by `adviceColor (p v)`, and non-isolated
arriving vertices by `CBip`. -/
noncomputable def adviceCBipColor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) (v : V) : ℕ :=
  let _ := Classical.decEq V
  onlineColorRec (Fintype.card V)
    (fun i rec =>
      let _ := Classical.dec (earlierNeighbors G σ i = ∅)
      if earlierNeighbors G σ i = ∅ then adviceColor (p (σ i))
      else
        let opp := Finset.univ.filter (fun j : Fin (Fintype.card V) =>
          j < i ∧ σ j ∈ oppositeShore G σ i)
        mexPos (opp.attach.image fun ⟨j, hj⟩ => rec j (Finset.mem_filter.mp hj).2.1))
    (σ.symm v)

/-- Defining recursion equation for `adviceCBipColor`. -/
theorem adviceCBipColor_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) (i : Fin (Fintype.card V)) :
    adviceCBipColor G σ p (σ i) =
      let _ := Classical.dec (earlierNeighbors G σ i = ∅)
      if earlierNeighbors G σ i = ∅ then adviceColor (p (σ i))
      else mexPos ((oppositeShore G σ i).image (adviceCBipColor G σ p)) := by
  classical
  unfold adviceCBipColor
  rw [σ.symm_apply_apply, onlineColorRec_eq]
  dsimp only
  split_ifs with h
  · rfl
  · congr 1
    ext c
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨j, ⟨_, hmem⟩, hc⟩
      refine ⟨σ j, hmem, ?_⟩
      simpa [adviceCBipColor] using hc
    · rintro ⟨u, hmem, hc⟩
      have hlt : σ.symm u < i := (mem_oppositeShore.mp hmem).1
      refine ⟨σ.symm u, ⟨hlt, by simpa using hmem⟩, ?_⟩
      simpa [adviceCBipColor] using hc

/-- Every color assigned by `AdviceCBip` is at least `1`. -/
theorem one_le_adviceCBipColor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) (v : V) :
    1 ≤ adviceCBipColor G σ p v := by
  have hv : v = σ (σ.symm v) := (σ.apply_symm_apply v).symm
  rw [hv, adviceCBipColor_eq]
  split_ifs
  · exact one_le_adviceColor _
  · exact one_le_mexPos _

/-- `AdviceCBip` always produces a proper coloring of `G`. -/
theorem adviceCBipColor_isProper {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) {u v : V} (hadj : G.Adj u v) :
    adviceCBipColor G σ p u ≠ adviceCBipColor G σ p v := by
  have hne : σ.symm u ≠ σ.symm v := fun h => hadj.ne (σ.symm.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · intro heq
    have hu_nbr : u ∈ earlierNeighbors G σ (σ.symm v) :=
      mem_earlierNeighbors.mpr ⟨hlt, by simpa using hadj⟩
    have hne_empty : earlierNeighbors G σ (σ.symm v) ≠ ∅ := Finset.ne_empty_of_mem hu_nbr
    have hu_opp : u ∈ oppositeShore G σ (σ.symm v) :=
      earlierNeighbors_subset_oppositeShore G σ (σ.symm v) hu_nbr
    have hmem : adviceCBipColor G σ p v ∈
        (oppositeShore G σ (σ.symm v)).image (adviceCBipColor G σ p) :=
      Finset.mem_image.mpr ⟨u, hu_opp, heq⟩
    have hv_eq : adviceCBipColor G σ p v =
        mexPos ((oppositeShore G σ (σ.symm v)).image (adviceCBipColor G σ p)) := by
      have h := adviceCBipColor_eq G σ p (σ.symm v)
      rw [σ.apply_symm_apply] at h
      simpa [hne_empty] using h
    rw [hv_eq] at hmem
    exact mexPos_not_mem _ hmem
  · intro heq
    have hv_nbr : v ∈ earlierNeighbors G σ (σ.symm u) :=
      mem_earlierNeighbors.mpr ⟨hgt, by simpa using hadj.symm⟩
    have hne_empty : earlierNeighbors G σ (σ.symm u) ≠ ∅ := Finset.ne_empty_of_mem hv_nbr
    have hv_opp : v ∈ oppositeShore G σ (σ.symm u) :=
      earlierNeighbors_subset_oppositeShore G σ (σ.symm u) hv_nbr
    have hmem : adviceCBipColor G σ p u ∈
        (oppositeShore G σ (σ.symm u)).image (adviceCBipColor G σ p) :=
      Finset.mem_image.mpr ⟨v, hv_opp, heq.symm⟩
    have hu_eq : adviceCBipColor G σ p u =
        mexPos ((oppositeShore G σ (σ.symm u)).image (adviceCBipColor G σ p)) := by
      have h := adviceCBipColor_eq G σ p (σ.symm u)
      rw [σ.apply_symm_apply] at h
      simpa [hne_empty] using h
    rw [hu_eq] at hmem
    exact mexPos_not_mem _ hmem

/-- `ParityFirstFit`: colors each arriving vertex `v` with the smallest positive color having
the same parity as `p v` that is not already assigned to an earlier neighbor. -/
noncomputable def parityFirstFitColor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) (v : V) : ℕ :=
  let _ := Classical.decRel G.Adj
  onlineColorRec (Fintype.card V)
    (fun i rec =>
      let nbrs := Finset.univ.filter (fun j : Fin (Fintype.card V) => j < i ∧ G.Adj (σ j) (σ i))
      mexParity (p (σ i)) (nbrs.attach.image fun ⟨j, hj⟩ => rec j (Finset.mem_filter.mp hj).2.1))
    (σ.symm v)

/-- Defining recursion equation for `parityFirstFitColor`. -/
theorem parityFirstFitColor_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) (i : Fin (Fintype.card V)) :
    parityFirstFitColor G σ p (σ i) =
      mexParity (p (σ i)) ((earlierNeighbors G σ i).image (parityFirstFitColor G σ p)) := by
  classical
  unfold parityFirstFitColor
  rw [σ.symm_apply_apply, onlineColorRec_eq]
  dsimp only
  congr 1
  ext c
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_univ, mem_earlierNeighbors]
  constructor
  · rintro ⟨j, ⟨hji, hadj⟩, hc⟩
    refine ⟨σ j, ⟨by simpa using hji, hadj⟩, ?_⟩
    simpa [parityFirstFitColor] using hc
  · rintro ⟨u, ⟨hu, hadj⟩, hc⟩
    refine ⟨σ.symm u, ⟨hu, by simpa using hadj⟩, ?_⟩
    simpa [parityFirstFitColor] using hc

/-- Every color assigned by `ParityFirstFit` is at least `1`. -/
theorem one_le_parityFirstFitColor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) (v : V) :
    1 ≤ parityFirstFitColor G σ p v := by
  have hv : v = σ (σ.symm v) := (σ.apply_symm_apply v).symm
  rw [hv, parityFirstFitColor_eq]
  exact one_le_mexParity _ _

/-- The color assigned by `ParityFirstFit` to `v` has parity `(p v).val`. -/
theorem parityFirstFitColor_mod_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) (v : V) :
    parityFirstFitColor G σ p v % 2 = (p v).val := by
  have hv : v = σ (σ.symm v) := (σ.apply_symm_apply v).symm
  rw [hv, parityFirstFitColor_eq]
  simp

/-- `ParityFirstFit` always produces a proper coloring of `G`. -/
theorem parityFirstFitColor_isProper {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) {u v : V} (hadj : G.Adj u v) :
    parityFirstFitColor G σ p u ≠ parityFirstFitColor G σ p v := by
  have hne : σ.symm u ≠ σ.symm v := fun h => hadj.ne (σ.symm.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · intro heq
    have hmem : parityFirstFitColor G σ p v ∈
        (earlierNeighbors G σ (σ.symm v)).image (parityFirstFitColor G σ p) :=
      Finset.mem_image.mpr ⟨u, mem_earlierNeighbors.mpr ⟨hlt, by simpa using hadj⟩, heq⟩
    have hv_eq : parityFirstFitColor G σ p v =
        mexParity (p v) ((earlierNeighbors G σ (σ.symm v)).image (parityFirstFitColor G σ p)) := by
      simpa [σ.apply_symm_apply] using parityFirstFitColor_eq G σ p (σ.symm v)
    rw [hv_eq] at hmem
    exact mexParity_not_mem _ _ hmem
  · intro heq
    have hmem : parityFirstFitColor G σ p u ∈
        (earlierNeighbors G σ (σ.symm u)).image (parityFirstFitColor G σ p) :=
      Finset.mem_image.mpr ⟨v, mem_earlierNeighbors.mpr ⟨hgt, by simpa using hadj.symm⟩, heq.symm⟩
    have hu_eq : parityFirstFitColor G σ p u =
        mexParity (p u) ((earlierNeighbors G σ (σ.symm u)).image (parityFirstFitColor G σ p)) := by
      simpa [σ.apply_symm_apply] using parityFirstFitColor_eq G σ p (σ.symm u)
    rw [hu_eq] at hmem
    exact mexParity_not_mem _ _ hmem

/-! ### General Deterministic Online Coloring Algorithms with Predictions -/

/-- A deterministic online graph coloring algorithm with 1-bit vertex predictions.
When vertex `m` arrives, the algorithm observes only the induced graph on `Fin (m + 1)` and
the predictions on `Fin (m + 1)`, and irrevocably outputs a color in `ℕ`. -/
@[ext]
structure OnlinePredictionAlgorithm where
  /-- Color assigned to vertex `m` given the graph and predictions on `Fin (m + 1)`. -/
  step : (m : ℕ) → SimpleGraph (Fin (m + 1)) → (Fin (m + 1) → Fin 2) → ℕ

/-- Run a deterministic online prediction algorithm on a graph `G` on `Fin n` presented in order
`0, 1, ..., n - 1` with advice bits `p`. -/
def OnlinePredictionAlgorithm.run (alg : OnlinePredictionAlgorithm) {n : ℕ}
    (G : SimpleGraph (Fin n)) (p : Fin n → Fin 2) (i : Fin n) : ℕ :=
  alg.step i.val (G.comap (Fin.castLE (by omega))) (fun j => p (Fin.castLE (by omega) j))

/-- Step-evaluation formula for `OnlinePredictionAlgorithm.run`. -/
theorem OnlinePredictionAlgorithm.run_apply (alg : OnlinePredictionAlgorithm) {n : ℕ}
    (G : SimpleGraph (Fin n)) (p : Fin n → Fin 2) (i : Fin n) :
    alg.run G p i =
      alg.step i.val (G.comap (Fin.castLE (by omega))) (fun j => p (Fin.castLE (by omega) j)) := by
  rfl

/-- Prefix-invariance (the online property): if two instances agree on their first `m` vertices,
`alg.run` assigns identical colors to all vertices `i < m`. -/
theorem OnlinePredictionAlgorithm.run_prefix_eq (alg : OnlinePredictionAlgorithm)
    {m n₁ n₂ : ℕ} (hm₁ : m ≤ n₁) (hm₂ : m ≤ n₂)
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    {p₁ : Fin n₁ → Fin 2} {p₂ : Fin n₂ → Fin 2}
    (hG : ∀ a b : Fin m, G₁.Adj (Fin.castLE hm₁ a) (Fin.castLE hm₁ b) ↔
      G₂.Adj (Fin.castLE hm₂ a) (Fin.castLE hm₂ b))
    (hp : ∀ a : Fin m, p₁ (Fin.castLE hm₁ a) = p₂ (Fin.castLE hm₂ a))
    (i : Fin m) :
    alg.run G₁ p₁ (Fin.castLE hm₁ i) = alg.run G₂ p₂ (Fin.castLE hm₂ i) := by
  unfold OnlinePredictionAlgorithm.run
  dsimp only [Fin.val_castLE]
  have hgraph : G₁.comap (Fin.castLE (by omega : i.val + 1 ≤ n₁)) =
      G₂.comap (Fin.castLE (by omega : i.val + 1 ≤ n₂)) := by
    ext a b
    exact hG (Fin.castLE (by omega) a) (Fin.castLE (by omega) b)
  have hpred : (fun j : Fin (i.val + 1) => p₁ (Fin.castLE (by omega) j)) =
      (fun j : Fin (i.val + 1) => p₂ (Fin.castLE (by omega) j)) := by
    funext j
    exact hp (Fin.castLE (by omega) j)
  rw [hgraph, hpred]

/-- `alg` produces a proper coloring on every finite tree and every advice string. -/
def OnlinePredictionAlgorithm.IsValidOnTrees (alg : OnlinePredictionAlgorithm) : Prop :=
  ∀ {n : ℕ} (T : SimpleGraph (Fin n)), T.IsTree →
    ∀ (p : Fin n → Fin 2) (u v : Fin n), T.Adj u v → alg.run T p u ≠ alg.run T p v

/-- Constructor lemma for `IsValidOnTrees`. -/
theorem OnlinePredictionAlgorithm.isValidOnTrees_of_forall {alg : OnlinePredictionAlgorithm}
    (h : ∀ {n : ℕ} (T : SimpleGraph (Fin n)), T.IsTree →
      ∀ (p : Fin n → Fin 2) (u v : Fin n), T.Adj u v → alg.run T p u ≠ alg.run T p v) :
    alg.IsValidOnTrees :=
  h

/-- Projection lemma for `IsValidOnTrees`. -/
theorem OnlinePredictionAlgorithm.IsValidOnTrees.adj_ne {alg : OnlinePredictionAlgorithm}
    (h : alg.IsValidOnTrees) {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (p : Fin n → Fin 2) {u v : Fin n} (hadj : T.Adj u v) :
    alg.run T p u ≠ alg.run T p v :=
  h T hT p u v hadj

/-- `alg` is consistent on trees: it is valid on all trees and uses at most `2` colors whenever
the advice string is a valid 2-coloring of the tree. -/
structure OnlinePredictionAlgorithm.IsConsistentOnTrees
    (alg : OnlinePredictionAlgorithm) : Prop where
  /-- `alg` produces a proper coloring on every tree. -/
  valid : alg.IsValidOnTrees
  /-- `alg` uses at most `2` colors on every tree with error-free advice. -/
  consistent : ∀ {n : ℕ} (T : SimpleGraph (Fin n)), T.IsTree →
    ∀ (pStar : T.Coloring (Fin 2)), numColors (alg.run T pStar) ≤ 2

/-- `alg` produces a proper coloring on every finite bipartite graph and every advice string. -/
def OnlinePredictionAlgorithm.IsValidOnBipartite (alg : OnlinePredictionAlgorithm) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), G.IsBipartite →
    ∀ (p : Fin n → Fin 2) (u v : Fin n), G.Adj u v → alg.run G p u ≠ alg.run G p v

/-- Constructor lemma for `IsValidOnBipartite`. -/
theorem OnlinePredictionAlgorithm.isValidOnBipartite_of_forall {alg : OnlinePredictionAlgorithm}
    (h : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), G.IsBipartite →
      ∀ (p : Fin n → Fin 2) (u v : Fin n), G.Adj u v → alg.run G p u ≠ alg.run G p v) :
    alg.IsValidOnBipartite :=
  h

/-- Projection lemma for `IsValidOnBipartite`. -/
theorem OnlinePredictionAlgorithm.IsValidOnBipartite.adj_ne {alg : OnlinePredictionAlgorithm}
    (h : alg.IsValidOnBipartite) {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsBipartite)
    (p : Fin n → Fin 2) {u v : Fin n} (hadj : G.Adj u v) :
    alg.run G p u ≠ alg.run G p v :=
  h G hG p u v hadj

/-- `alg` is consistent on bipartite graphs: it is valid on all bipartite graphs and uses at most
`2` colors whenever the advice string is a valid 2-coloring of the graph. -/
structure OnlinePredictionAlgorithm.IsConsistentOnBipartite
    (alg : OnlinePredictionAlgorithm) : Prop where
  /-- `alg` produces a proper coloring on every bipartite graph. -/
  valid : alg.IsValidOnBipartite
  /-- `alg` uses at most `2` colors on every bipartite graph with error-free advice. -/
  consistent : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), G.IsBipartite →
    ∀ (pStar : G.Coloring (Fin 2)), numColors (alg.run G pStar) ≤ 2

/-- Any online prediction algorithm consistent on bipartite graphs is consistent on trees. -/
theorem OnlinePredictionAlgorithm.IsConsistentOnBipartite.toTrees
    {alg : OnlinePredictionAlgorithm} (h : alg.IsConsistentOnBipartite) :
    alg.IsConsistentOnTrees :=
  ⟨fun T hT => h.valid T hT.isBipartite, fun T hT => h.consistent T hT.isBipartite⟩

end Papers.arxiv_2405_18151

end
