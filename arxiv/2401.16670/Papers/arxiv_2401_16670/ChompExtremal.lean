module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pat Devlin, Paulina Trifonova,
   "Combinatorial games played randomly: Chomp and nim", arXiv:2401.16670,
   https://arxiv.org/abs/2401.16670. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.DirichletHyperbola
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2401_16670.ChompGame

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Random Chomp: Hyperbolic Extremal Boards and Asymptotic Bounds

This module proves the sharp extremal upper bound and asymptotic attainment for the expected
number of turns in random Chomp over all boards of cardinality `N`, using only standard Lean
axioms:

1. **Hyperbolic boards**: `hyperbolicBoard t` is the Young diagram `𝒫_t` of 0-indexed cells
   `(i, j)` with `(i + 1) * (j + 1) ≤ t`, matching `Nat.hyperbolaFinset t` in cardinality and
   having expected game length `∑ m ∈ Icc 1 t, σ_0(m) / m`.
2. **Threshold and greedy extremal boards**: `extremalTau N` is the unique `τ` with
   `|𝒫_τ| ≤ N < |𝒫_{τ + 1}|`, and `extremalBoard N` is a board of `N` cells sandwiched between
   `𝒫_τ` and `𝒫_{τ + 1}` maximizing `expectedTurns B` among all boards with `B.card = N`.
3. **Asymptotics and attainment**: proves `expectedTurns (extremalBoard N) / H_N ^ 2 → 1 / 2` as
   `N → ∞`, and packages the two-sided harmonic bounds `H_N ≤ 𝔼[B] ≤ (1 / 2 + o(1)) H_N ^ 2` with
   explicit extremal boards `B_min = rowBoard N` and `B_max = extremalBoard N`.

## Main declarations

- `Papers.arxiv_2401_16670.hyperbolicBoard`, `Papers.arxiv_2401_16670.card_hyperbolicBoard`,
  `Papers.arxiv_2401_16670.expectedTurns_hyperbolicBoard`: hyperbolic boards and their exact
  cardinality and expected game length.
- `Papers.arxiv_2401_16670.extremalTau`, `Papers.arxiv_2401_16670.extremalBoard`,
  `Papers.arxiv_2401_16670.expectedTurns_le_extremalBoard`: greedy extremal board construction
  and optimality over all `YoungDiagram`s of a given cardinality.
- `Papers.arxiv_2401_16670.tendsto_expectedTurns_extremalBoard_div_harmonic_sq`:
  the `(1 / 2) * H_N ^ 2` asymptotic upper bound.
- `Papers.arxiv_2401_16670.extremal_expectedTurns_bounds_and_attainment`:
  full lower/upper bounds and explicit attainment for all board sizes.

## Source correspondence

- `RandomChomp.tex` (`arXiv:2401.16670`, 2024-01-29):
  - Section `\ref{section:chomp expected value}`, proof of Theorem `\ref{chomp:extremal shapes}`:
    `hyperbolicBoard`, `extremalTau`, `extremalBoard`, `expectedTurns_le_extremalBoard`,
    `tendsto_expectedTurns_extremalBoard_div_harmonic_sq`.
  - Theorem `\ref{chomp:extremal shapes}`:
    `extremal_expectedTurns_bounds_and_attainment`.

## Formalization Notes

In `RandomChomp.tex:298`, the closing prose summary of the proof writes
`\mathbb{E}[B'] = (1/2 + o(1)) \log(|B|)` with the exponent `^2` omitted, whereas Theorem
`\ref{chomp:extremal shapes}` (`RandomChomp.tex:78`) and the intermediate estimate at
`RandomChomp.tex:286` carry the square. The formalization proves the stated theorem with `H_N^2`.
-/

public section

namespace Papers.arxiv_2401_16670

open Finset Filter

section HyperbolicBoards

/-- The hyperbolic Chomp board `𝒫_t` consisting of all 0-indexed cells `(i, j)` satisfying
`(i + 1) * (j + 1) ≤ t`. -/
def hyperbolicBoard (t : ℕ) : YoungDiagram where
  cells := (Finset.range t ×ˢ Finset.range t).filter fun c ↦ (c.1 + 1) * (c.2 + 1) ≤ t
  isLowerSet := by
    intro ⟨b₁, b₂⟩ ⟨a₁, a₂⟩ hab hb
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb ⊢
    have h1 : a₁ + 1 ≤ b₁ + 1 := Nat.succ_le_succ hab.1
    have h2 : a₂ + 1 ≤ b₂ + 1 := Nat.succ_le_succ hab.2
    exact ⟨⟨lt_of_le_of_lt hab.1 hb.1.1, lt_of_le_of_lt hab.2 hb.1.2⟩,
      (Nat.mul_le_mul h1 h2).trans hb.2⟩

/-- Definitional characterization of the cells finset of `hyperbolicBoard t`. -/
theorem cells_hyperbolicBoard (t : ℕ) :
    (hyperbolicBoard t).cells =
      (Finset.range t ×ˢ Finset.range t).filter fun c ↦ (c.1 + 1) * (c.2 + 1) ≤ t := by
  rw [hyperbolicBoard]

/-- Membership characterization for `hyperbolicBoard t`: `(i, j) ∈ hyperbolicBoard t` iff
`(i + 1) * (j + 1) ≤ t`. -/
@[simp]
theorem mem_hyperbolicBoard_iff {t : ℕ} {c : ℕ × ℕ} :
    c ∈ hyperbolicBoard t ↔ (c.1 + 1) * (c.2 + 1) ≤ t := by
  rw [← YoungDiagram.mem_cells, cells_hyperbolicBoard, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_range]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩
    · have h1 : c.1 + 1 ≤ t := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) h
      omega
    · have h2 : c.2 + 1 ≤ t := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) h
      omega

/-- `hyperbolicBoard 0` is the empty board. -/
@[simp]
theorem hyperbolicBoard_zero : hyperbolicBoard 0 = ⊥ := by
  ext c
  simp

/-- `hyperbolicBoard 1` is the single-cell board `rowBoard 1`. -/
theorem hyperbolicBoard_one : hyperbolicBoard 1 = rowBoard 1 := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_hyperbolicBoard_iff, mem_rowBoard_iff]
  constructor
  · intro h
    have hi : i = 0 := by nlinarith
    have hj : j = 0 := by nlinarith
    exact ⟨hi, by omega⟩
  · rintro ⟨rfl, hj⟩
    have : j = 0 := by omega
    subst this
    norm_num

/-- Monotonicity of `hyperbolicBoard` in `t`. -/
@[gcongr, mono]
theorem hyperbolicBoard_mono {s t : ℕ} (hst : s ≤ t) :
    hyperbolicBoard s ≤ hyperbolicBoard t := by
  intro c hc
  rw [mem_hyperbolicBoard_iff] at hc ⊢
  exact hc.trans hst

/-- Summing a function of `(i + 1, j + 1)` over `(i, j) ∈ hyperbolicBoard t` equals summing over
the 1-indexed hyperbola lattice `Nat.hyperbolaFinset t`. -/
theorem sum_hyperbolicBoard_eq_sum_hyperbolaFinset {M : Type*} [AddCommMonoid M]
    (t : ℕ) (f : ℕ × ℕ → M) :
    ∑ c ∈ (hyperbolicBoard t).cells, f (c.1 + 1, c.2 + 1) =
      ∑ p ∈ Nat.hyperbolaFinset t, f p := by
  refine Finset.sum_bij' (fun c _ ↦ (c.1 + 1, c.2 + 1)) (fun p _ ↦ (p.1 - 1, p.2 - 1))
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro c hc
    rw [YoungDiagram.mem_cells, mem_hyperbolicBoard_iff] at hc
    rw [Nat.mem_hyperbolaFinset]
    exact ⟨Nat.succ_pos _, Nat.succ_pos _, hc⟩
  · intro p hp
    rw [Nat.mem_hyperbolaFinset] at hp
    rw [YoungDiagram.mem_cells, mem_hyperbolicBoard_iff,
      Nat.sub_add_cancel hp.1, Nat.sub_add_cancel hp.2.1]
    exact hp.2.2
  · intro c _
    exact Prod.ext (Nat.add_sub_cancel c.1 1) (Nat.add_sub_cancel c.2 1)
  · intro p hp
    rw [Nat.mem_hyperbolaFinset] at hp
    exact Prod.ext (Nat.sub_add_cancel hp.1) (Nat.sub_add_cancel hp.2.1)

/-- The cardinality of `hyperbolicBoard t` equals `(Nat.hyperbolaFinset t).card`. -/
theorem card_hyperbolicBoard (t : ℕ) :
    (hyperbolicBoard t).card = (Nat.hyperbolaFinset t).card := by
  simpa [YoungDiagram.card] using
    sum_hyperbolicBoard_eq_sum_hyperbolaFinset t (fun _ ↦ (1 : ℕ))

/-- Expected number of turns starting from `hyperbolicBoard t`, expressed as the reciprocal
divisor sum `∑ m ∈ Icc 1 t, σ_0(m) / m`. -/
theorem expectedTurns_hyperbolicBoard (t : ℕ) :
    expectedTurns (hyperbolicBoard t) =
      ∑ m ∈ Finset.Icc 1 t, (ArithmeticFunction.sigma 0 m : ℝ) / (m : ℝ) := by
  rw [expectedTurns_eq_sum_cells, ← Nat.sum_hyperbolaFinset_inv_eq_sum_Icc]
  simpa [Nat.cast_add, Nat.cast_one] using
    sum_hyperbolicBoard_eq_sum_hyperbolaFinset t (fun p ↦ ((p.1 : ℝ) * (p.2 : ℝ))⁻¹)

/-- The single-row board `rowBoard t` is contained in `hyperbolicBoard t`. -/
theorem rowBoard_le_hyperbolicBoard (t : ℕ) : rowBoard t ≤ hyperbolicBoard t := by
  intro ⟨i, j⟩ hc
  obtain ⟨rfl, hj⟩ := mem_rowBoard_iff.mp hc
  rw [mem_hyperbolicBoard_iff]
  omega

/-- Every hyperbolic board `hyperbolicBoard t` has at least `t` cells. -/
theorem le_card_hyperbolicBoard (t : ℕ) : t ≤ (hyperbolicBoard t).card := by
  calc
    t = (rowBoard t).card := (card_rowBoard t).symm
    _ ≤ (hyperbolicBoard t).card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (rowBoard_le_hyperbolicBoard t))

/-- Every hyperbolic board `hyperbolicBoard t` has at most `t * t` cells. -/
theorem card_hyperbolicBoard_le_sq (t : ℕ) : (hyperbolicBoard t).card ≤ t * t := by
  have hsub : (hyperbolicBoard t).cells ⊆ Finset.range t ×ˢ Finset.range t := by
    rw [cells_hyperbolicBoard]
    exact Finset.filter_subset _ _
  simpa [YoungDiagram.card, Finset.card_product, Finset.card_range] using
    Finset.card_le_card hsub

/-- Upper bound `|𝒫_t| ≤ t * H_t` obtained by summing row slices `⌊t / x⌋ ≤ t / x`. -/
theorem card_hyperbolicBoard_le_mul_harmonic (t : ℕ) :
    ((hyperbolicBoard t).card : ℝ) ≤ (t : ℝ) * (harmonic t : ℝ) := by
  rw [card_hyperbolicBoard]
  have hfib : (Nat.hyperbolaFinset t).card =
      ∑ x ∈ Finset.Icc 1 t, ((Nat.hyperbolaFinset t).filter fun p ↦ p.1 = x).card := by
    refine Finset.card_eq_sum_card_fiberwise fun p hp ↦ ?_
    rw [Finset.mem_coe, Nat.mem_hyperbolaFinset] at hp
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨hp.1, le_trans (Nat.le_mul_of_pos_right _ hp.2.1) hp.2.2⟩
  have hslice : ∀ x ∈ Finset.Icc 1 t,
      ((Nat.hyperbolaFinset t).filter fun p ↦ p.1 = x).card ≤ t / x := by
    intro x hx
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
    calc
      ((Nat.hyperbolaFinset t).filter fun p ↦ p.1 = x).card
        ≤ (Finset.Icc 1 (t / x)).card := by
          refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_hyperbolaFinset] at hp
            simp only [Finset.mem_coe, Finset.mem_Icc]
            refine ⟨hp.1.2.1, (Nat.le_div_iff_mul_le hx1).mpr ?_⟩
            rw [mul_comm, ← hp.2]
            exact hp.1.2.2
          · intro p₁ hp₁ p₂ hp₂ hsnd
            simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
            exact Prod.ext (hp₁.2.trans hp₂.2.symm) hsnd
      _ = t / x := by simp [Nat.card_Icc]
  have hle_nat : (Nat.hyperbolaFinset t).card ≤ ∑ x ∈ Finset.Icc 1 t, t / x := by
    rw [hfib]
    exact Finset.sum_le_sum hslice
  have hle_real : ((Nat.hyperbolaFinset t).card : ℝ) ≤
      ∑ x ∈ Finset.Icc 1 t, ((t / x : ℕ) : ℝ) := by
    exact_mod_cast hle_nat
  have hdiv_real : ∑ x ∈ Finset.Icc 1 t, ((t / x : ℕ) : ℝ) ≤
      ∑ x ∈ Finset.Icc 1 t, (t : ℝ) / (x : ℝ) := by
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hx_pos : (0 : ℝ) < (x : ℝ) := by
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
      positivity
    rw [le_div_iff₀ hx_pos]
    exact_mod_cast Nat.div_mul_le_self t x
  have hharm : (harmonic t : ℝ) = ∑ x ∈ Finset.Icc 1 t, (x : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  calc
    ((Nat.hyperbolaFinset t).card : ℝ)
      ≤ ∑ x ∈ Finset.Icc 1 t, (t : ℝ) / (x : ℝ) := hle_real.trans hdiv_real
    _ = (t : ℝ) * ∑ x ∈ Finset.Icc 1 t, (x : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [div_eq_mul_inv]
    _ = (t : ℝ) * (harmonic t : ℝ) := by rw [hharm]

/-- Adjacent hyperbolic boards differ by at most `t + 1` cells. -/
theorem card_hyperbolicBoard_succ_sub_le (t : ℕ) :
    (hyperbolicBoard (t + 1)).card - (hyperbolicBoard t).card ≤ t + 1 := by
  have hsub : (hyperbolicBoard t).cells ⊆ (hyperbolicBoard (t + 1)).cells :=
    YoungDiagram.cells_subset_iff.mpr (hyperbolicBoard_mono (Nat.le_succ t))
  rw [YoungDiagram.card, YoungDiagram.card, ← Finset.card_sdiff_of_subset hsub]
  calc
    ((hyperbolicBoard (t + 1)).cells \ (hyperbolicBoard t).cells).card
      ≤ (Finset.range (t + 1)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro c hc
          simp only [Finset.mem_coe, Finset.mem_sdiff, YoungDiagram.mem_cells,
            mem_hyperbolicBoard_iff] at hc
          simp only [Finset.mem_coe, Finset.mem_range]
          have h1 : c.1 + 1 ≤ (c.1 + 1) * (c.2 + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          omega
        · intro c₁ hc₁ c₂ hc₂ hfst
          simp only [Finset.mem_coe, Finset.mem_sdiff, YoungDiagram.mem_cells,
            mem_hyperbolicBoard_iff] at hc₁ hc₂
          have heq1 : (c₁.1 + 1) * (c₁.2 + 1) = t + 1 := by omega
          have heq2 : (c₂.1 + 1) * (c₂.2 + 1) = t + 1 := by omega
          have hmul : (c₁.1 + 1) * (c₁.2 + 1) = (c₁.1 + 1) * (c₂.2 + 1) := by
            rw [heq1, ← heq2, hfst]
          have hsnd : c₁.2 + 1 = c₂.2 + 1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) hmul
          exact Prod.ext hfst (by omega)
    _ = t + 1 := Finset.card_range (t + 1)

end HyperbolicBoards

section ExtremalThreshold

/-- The unique threshold `τ` satisfying
`(hyperbolicBoard τ).card ≤ N < (hyperbolicBoard (τ + 1)).card`. -/
def extremalTau (N : ℕ) : ℕ :=
  ((Finset.range (N + 2)).filter fun t ↦ (hyperbolicBoard t).card ≤ N).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      by simp [YoungDiagram.card]⟩⟩

/-- By definition of `extremalTau N`, `|𝒫_{extremalTau N}| ≤ N`. -/
theorem card_hyperbolicBoard_extremalTau_le (N : ℕ) :
    (hyperbolicBoard (extremalTau N)).card ≤ N := by
  rw [extremalTau]
  exact (Finset.mem_filter.mp
    (Finset.max'_mem ((Finset.range (N + 2)).filter fun t ↦ (hyperbolicBoard t).card ≤ N) _)).2

/-- `extremalTau N ≤ N`. -/
theorem extremalTau_le (N : ℕ) : extremalTau N ≤ N :=
  (le_card_hyperbolicBoard (extremalTau N)).trans (card_hyperbolicBoard_extremalTau_le N)

/-- By maximality of `extremalTau N`, `N < |𝒫_{extremalTau N + 1}|`. -/
theorem lt_card_hyperbolicBoard_extremalTau_succ (N : ℕ) :
    N < (hyperbolicBoard (extremalTau N + 1)).card := by
  by_contra hnot
  have hle : (hyperbolicBoard (extremalTau N + 1)).card ≤ N := Nat.le_of_not_lt hnot
  have hmem : extremalTau N + 1 ∈
      (Finset.range (N + 2)).filter fun t ↦ (hyperbolicBoard t).card ≤ N := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hle⟩
    have := extremalTau_le N
    omega
  have hmax : extremalTau N + 1 ≤ extremalTau N := by
    rw [extremalTau]
    exact Finset.le_max' _ _ hmem
  omega

/-- For `1 ≤ N`, we have `1 ≤ extremalTau N`. -/
theorem one_le_extremalTau {N : ℕ} (hN : 1 ≤ N) : 1 ≤ extremalTau N := by
  rw [extremalTau]
  refine Finset.le_max' _ 1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
  simpa [hyperbolicBoard_one] using hN

/-- `extremalTau N → ∞` as `N → ∞`. -/
theorem tendsto_extremalTau_atTop : Filter.Tendsto extremalTau Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨(M + 1) * (M + 1), fun N hN ↦ ?_⟩
  have hlt := lt_card_hyperbolicBoard_extremalTau_succ N
  have hsq := card_hyperbolicBoard_le_sq (extremalTau N + 1)
  have hgt : (M + 1) * (M + 1) < (extremalTau N + 1) * (extremalTau N + 1) := by omega
  nlinarith

end ExtremalThreshold

section ExtremalBoard

/-- Adding any subset `S` of the boundary `𝒫_{t+1} \ 𝒫_t` to `𝒫_t` yields a valid
`YoungDiagram`. -/
private def hyperbolicExtend (t : ℕ) (S : Finset (ℕ × ℕ))
    (hS : S ⊆ (hyperbolicBoard (t + 1)).cells \ (hyperbolicBoard t).cells) : YoungDiagram where
  cells := (hyperbolicBoard t).cells ∪ S
  isLowerSet := by
    intro ⟨b₁, b₂⟩ ⟨a₁, a₂⟩ hab hb
    simp only [Finset.mem_coe, Finset.mem_union] at hb ⊢
    rcases hb with hb | hb
    · left
      exact (hyperbolicBoard t).isLowerSet hab hb
    · rcases eq_or_ne (a₁, a₂) (b₁, b₂) with heq | hne
      · right
        exact heq ▸ hb
      · left
        have hb' := (Finset.mem_sdiff.mp (hS hb)).1
        rw [YoungDiagram.mem_cells, mem_hyperbolicBoard_iff] at hb' ⊢
        have ha₁ : a₁ + 1 ≤ b₁ + 1 := Nat.succ_le_succ hab.1
        have ha₂ : a₂ + 1 ≤ b₂ + 1 := Nat.succ_le_succ hab.2
        have hlt : (a₁ + 1) * (a₂ + 1) < (b₁ + 1) * (b₂ + 1) := by
          have h12 : a₁ < b₁ ∨ a₂ < b₂ := by
            by_contra hnot
            push Not at hnot
            exact hne (Prod.ext (le_antisymm hab.1 hnot.1) (le_antisymm hab.2 hnot.2))
          rcases h12 with h1 | h2
          · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ h1)
              (Nat.succ_pos _)) (Nat.mul_le_mul_left _ ha₂)
          · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ ha₁)
              (Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ h2) (Nat.succ_pos _))
        dsimp only at hb' ⊢
        omega

private theorem exists_boundary_subset (N : ℕ) :
    ∃ S ⊆ (hyperbolicBoard (extremalTau N + 1)).cells \
        (hyperbolicBoard (extremalTau N)).cells,
      S.card = N - (hyperbolicBoard (extremalTau N)).card := by
  have hsub : (hyperbolicBoard (extremalTau N)).cells ⊆
      (hyperbolicBoard (extremalTau N + 1)).cells :=
    YoungDiagram.cells_subset_iff.mpr (hyperbolicBoard_mono (Nat.le_succ _))
  have hle : N - (hyperbolicBoard (extremalTau N)).card ≤
      ((hyperbolicBoard (extremalTau N + 1)).cells \
        (hyperbolicBoard (extremalTau N)).cells).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    have hlt := lt_card_hyperbolicBoard_extremalTau_succ N
    change N - (hyperbolicBoard (extremalTau N)).card ≤
      (hyperbolicBoard (extremalTau N + 1)).card - (hyperbolicBoard (extremalTau N)).card
    omega
  exact Finset.exists_subset_card_eq hle

/-- A greedy extremal Chomp board of `N` cells, obtained by extending `𝒫_{extremalTau N}` by
`N - |𝒫_{extremalTau N}|` cells from the boundary `𝒫_{extremalTau N + 1} \ 𝒫_{extremalTau N}`. -/
noncomputable def extremalBoard (N : ℕ) : YoungDiagram :=
  hyperbolicExtend (extremalTau N)
    (exists_boundary_subset N).choose (exists_boundary_subset N).choose_spec.1

/-- `extremalBoard N` contains `hyperbolicBoard (extremalTau N)`. -/
theorem hyperbolicBoard_le_extremalBoard (N : ℕ) :
    hyperbolicBoard (extremalTau N) ≤ extremalBoard N := by
  intro c hc
  rw [← YoungDiagram.mem_cells]
  exact Finset.mem_union_left _ hc

/-- `extremalBoard N` is contained in `hyperbolicBoard (extremalTau N + 1)`. -/
theorem extremalBoard_le_hyperbolicBoard_succ (N : ℕ) :
    extremalBoard N ≤ hyperbolicBoard (extremalTau N + 1) := by
  intro c hc
  rw [← YoungDiagram.mem_cells] at hc
  rcases Finset.mem_union.mp hc with hc0 | hcS
  · exact hyperbolicBoard_mono (Nat.le_succ _) hc0
  · exact (Finset.mem_sdiff.mp ((exists_boundary_subset N).choose_spec.1 hcS)).1

/-- The cardinality of `extremalBoard N` is `N`. -/
@[simp]
theorem card_extremalBoard (N : ℕ) : (extremalBoard N).card = N := by
  have hdisj : Disjoint (hyperbolicBoard (extremalTau N)).cells
      (exists_boundary_subset N).choose := by
    rw [Finset.disjoint_left]
    intro c hc0 hcS
    exact (Finset.mem_sdiff.mp ((exists_boundary_subset N).choose_spec.1 hcS)).2 hc0
  have hcardS : (exists_boundary_subset N).choose.card =
      N - (hyperbolicBoard (extremalTau N)).card :=
    (exists_boundary_subset N).choose_spec.2
  have hle := card_hyperbolicBoard_extremalTau_le N
  rw [YoungDiagram.card]
  change ((hyperbolicBoard (extremalTau N)).cells ∪ (exists_boundary_subset N).choose).card = N
  rw [Finset.card_union_of_disjoint hdisj, hcardS]
  change (hyperbolicBoard (extremalTau N)).card +
    (N - (hyperbolicBoard (extremalTau N)).card) = N
  omega

/-- Expected number of turns of any board `B'` sandwiched between `𝒫_t` and `𝒫_{t + 1}`. -/
theorem expectedTurns_eq_of_hyperbolicBoard_sandwich {t : ℕ} {B' : YoungDiagram}
    (hle : hyperbolicBoard t ≤ B') (hge : B' ≤ hyperbolicBoard (t + 1)) :
    expectedTurns B' =
      ((B'.card - (hyperbolicBoard t).card : ℕ) : ℝ) / ((t : ℝ) + 1) +
        expectedTurns (hyperbolicBoard t) := by
  rw [expectedTurns_eq_sum_cells, expectedTurns_eq_sum_cells]
  have hsub : (hyperbolicBoard t).cells ⊆ B'.cells := YoungDiagram.cells_subset_iff.mpr hle
  rw [← Finset.sum_sdiff hsub]
  congr 1
  have hconst : ∀ c ∈ B'.cells \ (hyperbolicBoard t).cells,
      ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ = ((t : ℝ) + 1)⁻¹ := by
    intro c hc
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hc
    have h1 := mem_hyperbolicBoard_iff.mp (hge hc.1)
    have h2 : ¬ (c.1 + 1) * (c.2 + 1) ≤ t := fun h ↦ hc.2 (mem_hyperbolicBoard_iff.mpr h)
    have heq : (c.1 + 1) * (c.2 + 1) = t + 1 := by omega
    have hreal : ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ)) = (t : ℝ) + 1 := by exact_mod_cast heq
    rw [hreal]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_sdiff_of_subset hsub,
    nsmul_eq_mul, div_eq_mul_inv]

/-- Exact expected number of turns starting from `extremalBoard N`. -/
theorem expectedTurns_extremalBoard (N : ℕ) :
    expectedTurns (extremalBoard N) =
      ((N - (hyperbolicBoard (extremalTau N)).card : ℕ) : ℝ) /
          ((extremalTau N : ℝ) + 1) +
        expectedTurns (hyperbolicBoard (extremalTau N)) := by
  have h := expectedTurns_eq_of_hyperbolicBoard_sandwich
    (hyperbolicBoard_le_extremalBoard N) (extremalBoard_le_hyperbolicBoard_succ N)
  simpa [card_extremalBoard] using h

/-- Any board `B` has expected game length at most that of `extremalBoard B.card`. -/
theorem expectedTurns_le_extremalBoard (B : YoungDiagram) :
    expectedTurns B ≤ expectedTurns (extremalBoard B.card) := by
  set N := B.card
  set τ := extremalTau N
  set B' := extremalBoard N
  rw [expectedTurns_eq_sum_cells, expectedTurns_eq_sum_cells]
  have hcard : B.cells.card = B'.cells.card := (card_extremalBoard N).symm
  have hsdiff_card : (B.cells \ B'.cells).card = (B'.cells \ B.cells).card :=
    Finset.card_sdiff_eq_card_sdiff_iff.mpr hcard
  have hB_split :
      ∑ c ∈ B.cells, ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ =
        ∑ c ∈ B.cells ∩ B'.cells, ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ +
          ∑ c ∈ B.cells \ B'.cells, ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ :=
    (Finset.sum_inter_add_sum_sdiff B.cells B'.cells _).symm
  have hB'_split :
      ∑ c ∈ B'.cells, ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ =
        ∑ c ∈ B'.cells ∩ B.cells, ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ +
          ∑ c ∈ B'.cells \ B.cells, ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ :=
    (Finset.sum_inter_add_sum_sdiff B'.cells B.cells _).symm
  have hB_le :
      ∑ c ∈ B.cells \ B'.cells, ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ ≤
        ((B.cells \ B'.cells).card : ℝ) * ((τ : ℝ) + 1)⁻¹ := by
    calc
      ∑ c ∈ B.cells \ B'.cells, ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹
        ≤ ∑ _c ∈ B.cells \ B'.cells, ((τ : ℝ) + 1)⁻¹ := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          rw [Finset.mem_sdiff, YoungDiagram.mem_cells] at hc
          have hnot : c ∉ hyperbolicBoard τ :=
            fun hmem ↦ hc.2 (hyperbolicBoard_le_extremalBoard N hmem)
          have hgt : τ + 1 ≤ (c.1 + 1) * (c.2 + 1) := by
            have := mt mem_hyperbolicBoard_iff.mpr hnot
            omega
          have hpos : (0 : ℝ) < (τ : ℝ) + 1 := by positivity
          refine inv_anti₀ hpos ?_
          exact_mod_cast hgt
      _ = ((B.cells \ B'.cells).card : ℝ) * ((τ : ℝ) + 1)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hB'_ge :
      ((B'.cells \ B.cells).card : ℝ) * ((τ : ℝ) + 1)⁻¹ ≤
        ∑ c ∈ B'.cells \ B.cells, ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ := by
    calc
      ((B'.cells \ B.cells).card : ℝ) * ((τ : ℝ) + 1)⁻¹
        = ∑ _c ∈ B'.cells \ B.cells, ((τ : ℝ) + 1)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ B'.cells \ B.cells, ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          rw [Finset.mem_sdiff, YoungDiagram.mem_cells] at hc
          have hmem : c ∈ hyperbolicBoard (τ + 1) :=
            extremalBoard_le_hyperbolicBoard_succ N hc.1
          have hle : (c.1 + 1) * (c.2 + 1) ≤ τ + 1 := mem_hyperbolicBoard_iff.mp hmem
          have hpos : (0 : ℝ) < (c.1 + 1 : ℝ) * (c.2 + 1 : ℝ) := by positivity
          refine inv_anti₀ hpos ?_
          exact_mod_cast hle
  rw [hB_split, hB'_split, Finset.inter_comm B.cells B'.cells]
  refine add_le_add le_rfl ?_
  calc
    ∑ c ∈ B.cells \ B'.cells, ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹
      ≤ ((B.cells \ B'.cells).card : ℝ) * ((τ : ℝ) + 1)⁻¹ := hB_le
    _ = ((B'.cells \ B.cells).card : ℝ) * ((τ : ℝ) + 1)⁻¹ := by rw [hsdiff_card]
    _ ≤ ∑ c ∈ B'.cells \ B.cells, ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ))⁻¹ := hB'_ge

end ExtremalBoard

section Asymptotics

private lemma log_le_two_sqrt_real {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hsm : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    calc
      Real.log x = Real.log ((Real.sqrt x) ^ 2) := by rw [Real.sq_sqrt hx.le]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; norm_num
  linarith [Real.log_le_sub_one_of_pos hsm]

private lemma tendsto_log_extremalTau_div_log :
    Filter.Tendsto (fun N : ℕ ↦ Real.log (extremalTau N) / Real.log N)
      Filter.atTop (nhds 1) := by
  have hlog_tau : Filter.Tendsto (fun N : ℕ ↦ Real.log (extremalTau N))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_extremalTau_atTop)
  let u : ℝ → ℝ := fun x ↦ Real.log 2 / x + 2 * Real.sqrt (2 * x⁻¹ ^ 2 + x⁻¹)
  have hu : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.log 2 / x) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have h2_arg : Filter.Tendsto (fun x : ℝ ↦ 2 * x⁻¹ ^ 2 + x⁻¹) Filter.atTop (nhds 0) := by
      have ht := ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_inv_atTop_zero.pow 2)).add tendsto_inv_atTop_zero
      simpa using ht
    have h2 : Filter.Tendsto (fun x : ℝ ↦ 2 * Real.sqrt (2 * x⁻¹ ^ 2 + x⁻¹))
        Filter.atTop (nhds 0) := by
      have hs : Filter.Tendsto (fun x : ℝ ↦ Real.sqrt (2 * x⁻¹ ^ 2 + x⁻¹))
          Filter.atTop (nhds (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp h2_arg
      simpa using tendsto_const_nhds.mul hs
    simpa [u] using h1.add h2
  have huN : Filter.Tendsto (fun N : ℕ ↦ u (Real.log (extremalTau N)))
      Filter.atTop (nhds 0) := hu.comp hlog_tau
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      0 ≤ 1 - Real.log (extremalTau N) / Real.log N ∧
        1 - Real.log (extremalTau N) / Real.log N ≤ u (Real.log (extremalTau N)) := by
    filter_upwards [tendsto_extremalTau_atTop.eventually (Filter.eventually_ge_atTop 2)]
      with N htau2
    set τ := extremalTau N
    have hτN : τ ≤ N := extremalTau_le N
    have hN2 : 2 ≤ N := htau2.trans hτN
    have hτ1 : (1 : ℝ) < (τ : ℝ) := by exact_mod_cast (by omega : 1 < τ)
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hlogτ_pos : 0 < Real.log (τ : ℝ) := Real.log_pos hτ1
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have hlog_le : Real.log (τ : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hτN)
    have hdiv_le : Real.log (τ : ℝ) / Real.log (N : ℝ) ≤ 1 :=
      (div_le_one hlogN_pos).mpr hlog_le
    have hN_lt_P : (N : ℝ) < ((hyperbolicBoard (τ + 1)).card : ℝ) := by
      exact_mod_cast lt_card_hyperbolicBoard_extremalTau_succ N
    have hP_le : ((hyperbolicBoard (τ + 1)).card : ℝ) ≤
        ((τ + 1 : ℕ) : ℝ) * (harmonic (τ + 1) : ℝ) :=
      card_hyperbolicBoard_le_mul_harmonic (τ + 1)
    have hharm_le : (harmonic (τ + 1) : ℝ) ≤ 1 + Real.log ((τ + 1 : ℕ) : ℝ) :=
      harmonic_le_one_add_log (τ + 1)
    have hτ1_pos : (0 : ℝ) < (τ : ℝ) + 1 := by positivity
    have hlogτ1_nn : 0 ≤ Real.log ((τ : ℝ) + 1) :=
      Real.log_nonneg (by linarith)
    have hN_lt_mul : (N : ℝ) < ((τ : ℝ) + 1) * (1 + Real.log ((τ : ℝ) + 1)) := by
      have h1 : (N : ℝ) < ((τ + 1 : ℕ) : ℝ) * (harmonic (τ + 1) : ℝ) :=
        lt_of_lt_of_le hN_lt_P hP_le
      have h2 : ((τ + 1 : ℕ) : ℝ) * (harmonic (τ + 1) : ℝ) ≤
          ((τ + 1 : ℕ) : ℝ) * (1 + Real.log ((τ + 1 : ℕ) : ℝ)) := by
        gcongr
      have hlt := lt_of_lt_of_le h1 h2
      simpa [Nat.cast_add, Nat.cast_one] using hlt
    have hlogN_lt : Real.log (N : ℝ) <
        Real.log ((τ : ℝ) + 1) + Real.log (1 + Real.log ((τ : ℝ) + 1)) := by
      rw [← Real.log_mul hτ1_pos.ne' (by linarith)]
      exact Real.log_lt_log (by positivity) hN_lt_mul
    have hτ_succ_le : (τ : ℝ) + 1 ≤ 2 * (τ : ℝ) := by
      have : (1 : ℝ) ≤ (τ : ℝ) := by linarith
      linarith
    have hlog_succ_le : Real.log ((τ : ℝ) + 1) ≤ Real.log 2 + Real.log (τ : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log hτ1_pos hτ_succ_le
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_log_le : Real.log (1 + Real.log ((τ : ℝ) + 1)) ≤
        2 * Real.sqrt (2 + Real.log (τ : ℝ)) := by
      have h1 := log_le_two_sqrt_real (by linarith : 0 < 1 + Real.log ((τ : ℝ) + 1))
      have h2 : Real.sqrt (1 + Real.log ((τ : ℝ) + 1)) ≤ Real.sqrt (2 + Real.log (τ : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith)
      linarith
    have hdiff_le : Real.log (N : ℝ) - Real.log (τ : ℝ) ≤
        Real.log 2 + 2 * Real.sqrt (2 + Real.log (τ : ℝ)) := by linarith
    have hsqrt_eq : Real.sqrt (2 + Real.log (τ : ℝ)) / Real.log (τ : ℝ) =
        Real.sqrt (2 * (Real.log (τ : ℝ))⁻¹ ^ 2 + (Real.log (τ : ℝ))⁻¹) := by
      have hx := hlogτ_pos
      calc
        Real.sqrt (2 + Real.log (τ : ℝ)) / Real.log (τ : ℝ)
          = Real.sqrt (2 + Real.log (τ : ℝ)) / Real.sqrt (Real.log (τ : ℝ) ^ 2) := by
            rw [Real.sqrt_sq hx.le]
        _ = Real.sqrt ((2 + Real.log (τ : ℝ)) / Real.log (τ : ℝ) ^ 2) := by
            rw [Real.sqrt_div (by positivity)]
        _ = Real.sqrt (2 * (Real.log (τ : ℝ))⁻¹ ^ 2 + (Real.log (τ : ℝ))⁻¹) := by
            congr 1
            field_simp [hx.ne']
    refine ⟨sub_nonneg.mpr hdiv_le, ?_⟩
    calc
      1 - Real.log (τ : ℝ) / Real.log (N : ℝ)
        = (Real.log (N : ℝ) - Real.log (τ : ℝ)) / Real.log (N : ℝ) := by
          field_simp [hlogN_pos.ne']
      _ ≤ (Real.log 2 + 2 * Real.sqrt (2 + Real.log (τ : ℝ))) / Real.log (N : ℝ) := by
          gcongr
      _ ≤ (Real.log 2 + 2 * Real.sqrt (2 + Real.log (τ : ℝ))) / Real.log (τ : ℝ) := by
          have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          exact div_le_div_of_nonneg_left (by positivity) hlogτ_pos hlog_le
      _ = Real.log 2 / Real.log (τ : ℝ) +
            2 * (Real.sqrt (2 + Real.log (τ : ℝ)) / Real.log (τ : ℝ)) := by ring
      _ = u (Real.log (τ : ℝ)) := by rw [hsqrt_eq]
  have hzero : Filter.Tendsto (fun N : ℕ ↦ 1 - Real.log (extremalTau N) / Real.log N)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds huN
      (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
  have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hzero
  simpa using hsub

private lemma tendsto_harmonic_atTop :
    Filter.Tendsto (fun N : ℕ ↦ (harmonic N : ℝ)) Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun N : ℕ ↦ Real.log ((N + 1 : ℕ) : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact tendsto_atTop_mono (fun N ↦ log_add_one_le_harmonic N) hlog

private lemma tendsto_log_div_harmonic :
    Filter.Tendsto (fun N : ℕ ↦ Real.log N / (harmonic N : ℝ)) Filter.atTop (nhds 1) := by
  have hlogN : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Filter.Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlogN
  have hupper : Filter.Tendsto (fun N : ℕ ↦ 1 + (Real.log (N : ℝ))⁻¹)
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv_log
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ (harmonic N : ℝ) / Real.log N ∧
        (harmonic N : ℝ) / Real.log N ≤ 1 + (Real.log (N : ℝ))⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have hlo : Real.log (N : ℝ) ≤ (harmonic N : ℝ) :=
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ N)).trans
        (log_add_one_le_harmonic N)
    have hhi : (harmonic N : ℝ) ≤ 1 + Real.log (N : ℝ) := harmonic_le_one_add_log N
    refine ⟨(one_le_div hlog_pos).mpr hlo, ?_⟩
    rw [div_le_iff₀ hlog_pos]
    calc
      (harmonic N : ℝ) ≤ 1 + Real.log (N : ℝ) := hhi
      _ = (1 + (Real.log (N : ℝ))⁻¹) * Real.log (N : ℝ) := by
          field_simp [hlog_pos.ne']
          ring
  have hratio : Filter.Tendsto (fun N : ℕ ↦ (harmonic N : ℝ) / Real.log N)
      Filter.atTop (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
  simpa [inv_div] using hratio.inv₀ one_ne_zero

/-- Asymptotic upper limit for the extremal expected game length:
`expectedTurns (extremalBoard N) / H_N ^ 2 → 1 / 2` as `N → ∞`. -/
theorem tendsto_expectedTurns_extremalBoard_div_harmonic_sq :
    Filter.Tendsto
      (fun N : ℕ ↦ expectedTurns (extremalBoard N) / (harmonic N : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 2)) := by
  obtain ⟨C, _, hC⟩ := Nat.exists_abs_sum_Icc_card_divisors_div_sub_le
  let err : ℕ → ℝ := fun N ↦
    expectedTurns (extremalBoard N) -
      ((Real.log (extremalTau N)) ^ 2 / 2 +
        2 * Real.eulerMascheroniConstant * Real.log (extremalTau N))
  have herr_bound : ∀ N : ℕ, 1 ≤ N → |err N| ≤ 1 + C := by
    intro N hN
    have hτ1 : 1 ≤ extremalTau N := one_le_extremalTau hN
    have hrem_nn : 0 ≤ ((N - (hyperbolicBoard (extremalTau N)).card : ℕ) : ℝ) /
        ((extremalTau N : ℝ) + 1) := by positivity
    have hrem_le : ((N - (hyperbolicBoard (extremalTau N)).card : ℕ) : ℝ) /
        ((extremalTau N : ℝ) + 1) ≤ 1 := by
      have hlt := lt_card_hyperbolicBoard_extremalTau_succ N
      have hdiff := card_hyperbolicBoard_succ_sub_le (extremalTau N)
      have hnum : N - (hyperbolicBoard (extremalTau N)).card ≤ extremalTau N + 1 := by omega
      have hpos : (0 : ℝ) < (extremalTau N : ℝ) + 1 := by positivity
      rw [div_le_one hpos]
      exact_mod_cast hnum
    have hhyp := hC (extremalTau N) hτ1
    rw [← expectedTurns_hyperbolicBoard] at hhyp
    have herr_eq : err N =
        ((N - (hyperbolicBoard (extremalTau N)).card : ℕ) : ℝ) /
            ((extremalTau N : ℝ) + 1) +
          (expectedTurns (hyperbolicBoard (extremalTau N)) -
            ((Real.log (extremalTau N)) ^ 2 / 2 +
              2 * Real.eulerMascheroniConstant * Real.log (extremalTau N))) := by
      dsimp only [err]
      rw [expectedTurns_extremalBoard]
      ring
    rw [herr_eq]
    calc
      |((N - (hyperbolicBoard (extremalTau N)).card : ℕ) : ℝ) /
            ((extremalTau N : ℝ) + 1) +
          (expectedTurns (hyperbolicBoard (extremalTau N)) -
            ((Real.log (extremalTau N)) ^ 2 / 2 +
              2 * Real.eulerMascheroniConstant * Real.log (extremalTau N)))|
        ≤ |((N - (hyperbolicBoard (extremalTau N)).card : ℕ) : ℝ) /
              ((extremalTau N : ℝ) + 1)| +
            |expectedTurns (hyperbolicBoard (extremalTau N)) -
              ((Real.log (extremalTau N)) ^ 2 / 2 +
                2 * Real.eulerMascheroniConstant * Real.log (extremalTau N))| :=
          abs_add_le _ _
      _ ≤ 1 + C := by
          rw [abs_of_nonneg hrem_nn]
          exact add_le_add hrem_le hhyp
  have hinv_harm : Filter.Tendsto (fun N : ℕ ↦ (harmonic N : ℝ)⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_harmonic_atTop
  have herr_tendsto : Filter.Tendsto (fun N : ℕ ↦ err N / (harmonic N : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
    have hhi : Filter.Tendsto (fun N : ℕ ↦ (1 + C) * ((harmonic N : ℝ)⁻¹) ^ 2)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 1 + C)).mul (hinv_harm.pow 2)
    have hlo : Filter.Tendsto (fun N : ℕ ↦ -((1 + C) * ((harmonic N : ℝ)⁻¹) ^ 2))
        Filter.atTop (nhds 0) := by
      simpa using hhi.neg
    have hev : ∀ᶠ N : ℕ in Filter.atTop,
        -((1 + C) * ((harmonic N : ℝ)⁻¹) ^ 2) ≤ err N / (harmonic N : ℝ) ^ 2 ∧
          err N / (harmonic N : ℝ) ^ 2 ≤ (1 + C) * ((harmonic N : ℝ)⁻¹) ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have habs := abs_le.mp (herr_bound N hN)
      have hsq_nn : 0 ≤ ((harmonic N : ℝ) ^ 2)⁻¹ := by positivity
      have h1 : -((1 + C) * ((harmonic N : ℝ)⁻¹) ^ 2) ≤ err N / (harmonic N : ℝ) ^ 2 := by
        rw [div_eq_mul_inv, inv_pow, ← neg_mul]
        exact mul_le_mul_of_nonneg_right (by linarith [habs.1]) hsq_nn
      have h2 : err N / (harmonic N : ℝ) ^ 2 ≤ (1 + C) * ((harmonic N : ℝ)⁻¹) ^ 2 := by
        rw [div_eq_mul_inv, inv_pow]
        exact mul_le_mul_of_nonneg_right habs.2 hsq_nn
      exact ⟨h1, h2⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
  have ht1 : Filter.Tendsto
      (fun N : ℕ ↦ (1 / 2 : ℝ) * (Real.log (extremalTau N) / Real.log N) ^ 2 *
        (Real.log N / (harmonic N : ℝ)) ^ 2)
      Filter.atTop (nhds (1 / 2)) := by
    have hlim := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      (tendsto_log_extremalTau_div_log.pow 2)).mul (tendsto_log_div_harmonic.pow 2)
    simpa using hlim
  have ht2 : Filter.Tendsto
      (fun N : ℕ ↦ 2 * Real.eulerMascheroniConstant *
        (Real.log (extremalTau N) / Real.log N) *
        (Real.log N / (harmonic N : ℝ)) * (harmonic N : ℝ)⁻¹)
      Filter.atTop (nhds 0) := by
    have hlim := (((tendsto_const_nhds (x := 2 * Real.eulerMascheroniConstant)).mul
      tendsto_log_extremalTau_div_log).mul tendsto_log_div_harmonic).mul hinv_harm
    simpa using hlim
  have hsum : Filter.Tendsto
      (fun N : ℕ ↦ (1 / 2 : ℝ) * (Real.log (extremalTau N) / Real.log N) ^ 2 *
          (Real.log N / (harmonic N : ℝ)) ^ 2 +
        2 * Real.eulerMascheroniConstant *
          (Real.log (extremalTau N) / Real.log N) *
          (Real.log N / (harmonic N : ℝ)) * (harmonic N : ℝ)⁻¹ +
        err N / (harmonic N : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 2)) := by
    simpa using (ht1.add ht2).add herr_tendsto
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hharm_pos : 0 < (harmonic N : ℝ) :=
    lt_of_lt_of_le hlog_pos
      ((Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ N)).trans
        (log_add_one_le_harmonic N))
  dsimp only [err]
  field_simp [hlog_pos.ne', hharm_pos.ne']
  ring

/-- Sharp bounds and explicit attainment for the expected number of turns in random Chomp:
for every `N : ℕ` and board `B` with `B.card = N`,
`H_N ≤ 𝔼[B] ≤ (1 / 2 + o(N)) * H_N ^ 2`, and there exist boards `B_min` and `B_max` of
cardinality `N` attaining the minimum and maximum expected game lengths. -/
theorem extremal_expectedTurns_bounds_and_attainment :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      (∀ N : ℕ, ∀ B : YoungDiagram, B.card = N →
        (harmonic N : ℝ) ≤ expectedTurns B ∧
        expectedTurns B ≤ (1 / 2 + o N) * (harmonic N : ℝ) ^ 2) ∧
      (∀ N : ℕ, ∃ B_min B_max : YoungDiagram,
        B_min.card = N ∧ B_max.card = N ∧
        expectedTurns B_min = (harmonic N : ℝ) ∧
        (∀ B : YoungDiagram, B.card = N →
          expectedTurns B_min ≤ expectedTurns B ∧ expectedTurns B ≤ expectedTurns B_max) ∧
        expectedTurns B_max = (1 / 2 + o N) * (harmonic N : ℝ) ^ 2) := by
  let o : ℕ → ℝ := fun N ↦ expectedTurns (extremalBoard N) / (harmonic N : ℝ) ^ 2 - 1 / 2
  have ho : Filter.Tendsto o Filter.atTop (nhds 0) := by
    simpa [o] using tendsto_expectedTurns_extremalBoard_div_harmonic_sq.sub
      (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  have hmax_eq : ∀ N : ℕ,
      expectedTurns (extremalBoard N) = (1 / 2 + o N) * (harmonic N : ℝ) ^ 2 := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hbot : extremalBoard 0 = ⊥ := by
        by_contra hne
        have hpos := ne_bot_iff_card_pos.mp hne
        rw [card_extremalBoard] at hpos
        omega
      simp [hbot, harmonic_zero]
    · have hharm_pos : 0 < (harmonic N : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        refine Finset.sum_pos (fun i hi ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        positivity
      dsimp only [o]
      field_simp [hharm_pos.ne']
      ring
  refine ⟨o, ho, ?_, ?_⟩
  · intro N B hB
    refine ⟨?_, ?_⟩
    · simpa [hB] using harmonic_le_expectedTurns B
    · rw [← hmax_eq N]
      simpa [hB] using expectedTurns_le_extremalBoard B
  · intro N
    refine ⟨rowBoard N, extremalBoard N, card_rowBoard N, card_extremalBoard N,
      expectedTurns_rowBoard N, ?_, hmax_eq N⟩
    intro B hB
    refine ⟨?_, ?_⟩
    · rw [expectedTurns_rowBoard N]
      simpa [hB] using harmonic_le_expectedTurns B
    · simpa [hB] using expectedTurns_le_extremalBoard B

end Asymptotics

end Papers.arxiv_2401_16670
