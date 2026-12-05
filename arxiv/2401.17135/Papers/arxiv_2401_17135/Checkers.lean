module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Billiards, Checkers, and
   Quadratic Reciprocity", arXiv:2401.17135, https://arxiv.org/abs/2401.17135. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.RectGrid
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Fintype.Card

/-!
# Parity Checkers Board, Linear Puzzle Map, Light Chasing, and Diagonal Colorings

This module formalizes the combinatorial and $\mathbb{F}_2$-linear framework for Parity Checkers
from `arXiv:2401.17135v1` on an $(m - 1) \times (n - 1)$ checkerboard under standard Lean axioms,
organized around the rectangular grid graph `Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)`:

1. **Checkerboard and linear puzzle map**: `DarkSquare`, `LightSquare`, `CheckerConfig`,
   `PebblePuzzle`, the $\mathbb{F}_2$-linear adjacency map `pebbleMap`, `IsPuzzleSolution`,
   and the checker cardinality parity identities `checkerCount_add_mod_two` and
   `neg_one_pow_checkerCount_add`.
2. **Transpose symmetry and board cardinality**: `transposeDarkSquare`, `transposeLightSquare`,
   `pebbleMap_transpose`, equal dark/light cardinality `card_darkSquare_eq_card_lightSquare`
   whenever `Even (m - 1) ∨ Even (n - 1)` (in particular when `Nat.Coprime m n`), and the
   bijectivity-surjectivity criterion `pebbleMap_bijective_iff_surjective`.
3. **Light chasing reduction**: `bottomRowPuzzle`, `singleBottomPebble`, `singleLightPebble`,
   `lightChasing_reduction`, `pebbleMap_surjective_of_bottomRow`, and
   `pebbleMap_surjective_of_singleBottomPebble`.
4. **Unit-square diagonal colorings**: `IsStrandConsistent`, `checkerOfColoring`, and the
   exact boundary-jump theorem `pebbleMap_checkerOfColoring`.

## Main declarations

- `Papers.arxiv_2401_17135.DarkSquare`, `Papers.arxiv_2401_17135.LightSquare`,
  `Papers.arxiv_2401_17135.CheckerConfig`, `Papers.arxiv_2401_17135.PebblePuzzle`,
  `Papers.arxiv_2401_17135.pebbleMap`, `Papers.arxiv_2401_17135.IsPuzzleSolution`,
  `Papers.arxiv_2401_17135.checkerCount`,
  `Papers.arxiv_2401_17135.checkerCount_add_mod_two`,
  `Papers.arxiv_2401_17135.neg_one_pow_checkerCount_add`
- `Papers.arxiv_2401_17135.transposeDarkSquare`,
  `Papers.arxiv_2401_17135.transposeLightSquare`,
  `Papers.arxiv_2401_17135.pebbleMap_transpose`,
  `Papers.arxiv_2401_17135.card_darkSquare_eq_card_lightSquare`,
  `Papers.arxiv_2401_17135.pebbleMap_bijective_iff_surjective`
- `Papers.arxiv_2401_17135.bottomRowPuzzle`, `Papers.arxiv_2401_17135.singleBottomPebble`,
  `Papers.arxiv_2401_17135.singleLightPebble`,
  `Papers.arxiv_2401_17135.lightChasing_reduction`,
  `Papers.arxiv_2401_17135.pebbleMap_surjective_of_bottomRow`,
  `Papers.arxiv_2401_17135.pebbleMap_surjective_of_singleBottomPebble`
- `Papers.arxiv_2401_17135.IsStrandConsistent`,
  `Papers.arxiv_2401_17135.checkerOfColoring`,
  `Papers.arxiv_2401_17135.pebbleMap_checkerOfColoring`

## Source correspondence

- `main.tex` (`arXiv:2401.17135v1`): Section 1, Section 5, Proposition 9.
-/

@[expose] public section

namespace Papers.arxiv_2401_17135

section BoardAndPebbleMap

/-- Dark squares of the $(m - 1) \times (n - 1)$ checkerboard, indexed by even-parity cells
`Combinatorics.Grid.rectGridParity u = 0` in `Fin (m - 1) × Fin (n - 1)`. -/
def DarkSquare (m n : ℕ) : Type :=
  {u : Fin (m - 1) × Fin (n - 1) // Combinatorics.Grid.rectGridParity u = 0}

/-- Light squares of the $(m - 1) \times (n - 1)$ checkerboard, indexed by odd-parity cells
`Combinatorics.Grid.rectGridParity u = 1` in `Fin (m - 1) × Fin (n - 1)`. -/
def LightSquare (m n : ℕ) : Type :=
  {u : Fin (m - 1) × Fin (n - 1) // Combinatorics.Grid.rectGridParity u = 1}

/-- Finiteness of `DarkSquare m n`. -/
instance instFintypeDarkSquare (m n : ℕ) : Fintype (DarkSquare m n) :=
  inferInstanceAs
    (Fintype {u : Fin (m - 1) × Fin (n - 1) // Combinatorics.Grid.rectGridParity u = 0})

/-- Decidable equality on `DarkSquare m n`. -/
instance instDecidableEqDarkSquare (m n : ℕ) : DecidableEq (DarkSquare m n) :=
  inferInstanceAs
    (DecidableEq {u : Fin (m - 1) × Fin (n - 1) // Combinatorics.Grid.rectGridParity u = 0})

/-- Finiteness of `LightSquare m n`. -/
instance instFintypeLightSquare (m n : ℕ) : Fintype (LightSquare m n) :=
  inferInstanceAs
    (Fintype {u : Fin (m - 1) × Fin (n - 1) // Combinatorics.Grid.rectGridParity u = 1})

/-- Decidable equality on `LightSquare m n`. -/
instance instDecidableEqLightSquare (m n : ℕ) : DecidableEq (LightSquare m n) :=
  inferInstanceAs
    (DecidableEq {u : Fin (m - 1) × Fin (n - 1) // Combinatorics.Grid.rectGridParity u = 1})

/-- Extensionality for `DarkSquare m n`. -/
@[ext]
lemma DarkSquare.ext {m n : ℕ} {d₁ d₂ : DarkSquare m n} (h : d₁.1 = d₂.1) : d₁ = d₂ :=
  Subtype.ext h

/-- Extensionality for `LightSquare m n`. -/
@[ext]
lemma LightSquare.ext {m n : ℕ} {u₁ u₂ : LightSquare m n} (h : u₁.1 = u₂.1) : u₁ = u₂ :=
  Subtype.ext h

/-- Every dark square has checkerboard parity $0$. -/
lemma DarkSquare.parity {m n : ℕ} (d : DarkSquare m n) :
    Combinatorics.Grid.rectGridParity d.1 = 0 :=
  d.2

/-- Every light square has checkerboard parity $1$. -/
lemma LightSquare.parity {m n : ℕ} (u : LightSquare m n) :
    Combinatorics.Grid.rectGridParity u.1 = 1 :=
  u.2

/-- Coordinate sum modulo $2$ of a dark square vanishes. -/
lemma DarkSquare.add_mod_two {m n : ℕ} (d : DarkSquare m n) :
    ((d.1.1 : ℕ) + (d.1.2 : ℕ)) % 2 = 0 :=
  congrArg Fin.val d.2

/-- Coordinate sum modulo $2$ of a light square equals $1$. -/
lemma LightSquare.add_mod_two {m n : ℕ} (u : LightSquare m n) :
    ((u.1.1 : ℕ) + (u.1.2 : ℕ)) % 2 = 1 :=
  congrArg Fin.val u.2

/-- Modulo-$2$ configuration of checkers placed on the dark squares of an
$(m - 1) \times (n - 1)$ checkerboard. -/
abbrev CheckerConfig (m n : ℕ) : Type := DarkSquare m n → ZMod 2

/-- Modulo-$2$ configuration of pebbles placed on the light squares of an
$(m - 1) \times (n - 1)$ checkerboard. -/
abbrev PebblePuzzle (m n : ℕ) : Type := LightSquare m n → ZMod 2

/-- The $\mathbb{F}_2$-linear puzzle map sending a checker configuration `c : CheckerConfig m n`
to the parity of the number of neighboring checkers at each light square `u : LightSquare m n`
in `Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)`. -/
def pebbleMap (m n : ℕ) : CheckerConfig m n →ₗ[ZMod 2] PebblePuzzle m n where
  toFun c u :=
    ∑ d : DarkSquare m n,
      if (Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)).Adj u.1 d.1 then c d else 0
  map_add' c₁ c₂ := by
    ext u
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp
  map_smul' a c := by
    ext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp

/-- Definitional unfolding of `pebbleMap`. -/
lemma pebbleMap_def (m n : ℕ) (c : CheckerConfig m n) (u : LightSquare m n) :
    pebbleMap m n c u =
      ∑ d : DarkSquare m n,
        if (Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)).Adj u.1 d.1 then c d else 0 := rfl

/-- Evaluation of `pebbleMap` at a light square. -/
@[simp, grind =]
lemma pebbleMap_apply (m n : ℕ) (c : CheckerConfig m n) (u : LightSquare m n) :
    pebbleMap m n c u =
      ∑ d : DarkSquare m n,
        if (Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)).Adj u.1 d.1 then c d else 0 := rfl

/-- Predicate stating that checker configuration `c` solves pebble puzzle `p` modulo $2$. -/
def IsPuzzleSolution (m n : ℕ) (p : PebblePuzzle m n) (c : CheckerConfig m n) : Prop :=
  pebbleMap m n c = p

/-- Characterization of `IsPuzzleSolution`. -/
@[simp, grind =]
lemma isPuzzleSolution_iff {m n : ℕ} {p : PebblePuzzle m n} {c : CheckerConfig m n} :
    IsPuzzleSolution m n p c ↔ pebbleMap m n c = p := Iff.rfl

/-- Superposition of solutions solves the modulo-$2$ sum of the puzzles. -/
lemma isPuzzleSolution_add {m n : ℕ} {p₁ p₂ : PebblePuzzle m n} {c₁ c₂ : CheckerConfig m n}
    (h₁ : IsPuzzleSolution m n p₁ c₁) (h₂ : IsPuzzleSolution m n p₂ c₂) :
    IsPuzzleSolution m n (p₁ + p₂) (c₁ + c₂) := by
  rw [isPuzzleSolution_iff, map_add, h₁, h₂]

/-- Number of nonzero entries (placed checkers) in a checker configuration `c`. -/
def checkerCount {m n : ℕ} (c : CheckerConfig m n) : ℕ :=
  (Finset.univ.filter fun d : DarkSquare m n ↦ c d ≠ 0).card

/-- Definitional unfolding of `checkerCount`. -/
lemma checkerCount_def {m n : ℕ} (c : CheckerConfig m n) :
    checkerCount c = (Finset.univ.filter fun d : DarkSquare m n ↦ c d ≠ 0).card := rfl

private lemma natCast_checkerCount {m n : ℕ} (c : CheckerConfig m n) :
    ((checkerCount c : ℕ) : ZMod 2) = ∑ d : DarkSquare m n, c d := by
  rw [checkerCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs with hd
  · have h1 : c d = 1 := by
      generalize hx : c d = x at hd
      fin_cases x
      · exact absurd rfl hd
      · rfl
    simp [h1]
  · push Not at hd
    simp [hd]

/-- Modulo $2$, the checker count of the superposition `c₁ + c₂` equals the sum of the
individual checker counts. -/
theorem checkerCount_add_mod_two {m n : ℕ} (c₁ c₂ : CheckerConfig m n) :
    ((checkerCount (c₁ + c₂) : ℕ) : ZMod 2) = checkerCount c₁ + checkerCount c₂ := by
  rw [natCast_checkerCount, natCast_checkerCount, natCast_checkerCount, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply]

/-- Multiplicativity of `(-1) ^ checkerCount c` under modulo-$2$ superposition of checker
configurations. -/
theorem neg_one_pow_checkerCount_add {m n : ℕ} (c₁ c₂ : CheckerConfig m n) :
    (-1 : ℤ) ^ checkerCount (c₁ + c₂) = (-1) ^ checkerCount c₁ * (-1) ^ checkerCount c₂ := by
  rw [← pow_add]
  have hmod :
      ((checkerCount (c₁ + c₂) : ℕ) : ZMod 2) =
        ((checkerCount c₁ + checkerCount c₂ : ℕ) : ZMod 2) := by
    rw [Nat.cast_add, checkerCount_add_mod_two]
  have h2 : checkerCount (c₁ + c₂) % 2 = (checkerCount c₁ + checkerCount c₂) % 2 := by
    have hv := congrArg ZMod.val hmod
    rw [ZMod.val_natCast, ZMod.val_natCast] at hv
    exact hv
  have hpow : ∀ k : ℕ, (-1 : ℤ) ^ k = (-1 : ℤ) ^ (k % 2) := fun k ↦ by
    rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
    · simp [pow_mul]
    · simp [pow_add, pow_mul]
  rw [hpow (checkerCount (c₁ + c₂)), h2, ← hpow (checkerCount c₁ + checkerCount c₂)]

end BoardAndPebbleMap

section TransposeAndCardinality

/-- Transpose equivalence swapping rows and columns on dark squares. -/
def transposeDarkSquare (m n : ℕ) : DarkSquare m n ≃ DarkSquare n m where
  toFun d := ⟨d.1.swap, by rw [Combinatorics.Grid.rectGridParity_swap]; exact d.2⟩
  invFun d := ⟨d.1.swap, by rw [Combinatorics.Grid.rectGridParity_swap]; exact d.2⟩
  left_inv d := DarkSquare.ext (Prod.swap_swap d.1)
  right_inv d := DarkSquare.ext (Prod.swap_swap d.1)

/-- Transpose equivalence swapping rows and columns on light squares. -/
def transposeLightSquare (m n : ℕ) : LightSquare m n ≃ LightSquare n m where
  toFun u := ⟨u.1.swap, by rw [Combinatorics.Grid.rectGridParity_swap]; exact u.2⟩
  invFun u := ⟨u.1.swap, by rw [Combinatorics.Grid.rectGridParity_swap]; exact u.2⟩
  left_inv u := LightSquare.ext (Prod.swap_swap u.1)
  right_inv u := LightSquare.ext (Prod.swap_swap u.1)

/-- Underlying coordinate action of `transposeDarkSquare`. -/
lemma transposeDarkSquare_def (m n : ℕ) (d : DarkSquare m n) :
    transposeDarkSquare m n d =
      ⟨d.1.swap, by rw [Combinatorics.Grid.rectGridParity_swap]; exact d.2⟩ := rfl

/-- Coordinate swap evaluation for `transposeDarkSquare`. -/
@[simp, grind =]
lemma transposeDarkSquare_apply (m n : ℕ) (d : DarkSquare m n) :
    (transposeDarkSquare m n d).1 = d.1.swap := rfl

/-- Inverse coordinate swap evaluation for `transposeDarkSquare`. -/
@[simp, grind =]
lemma transposeDarkSquare_symm_apply (m n : ℕ) (d : DarkSquare n m) :
    ((transposeDarkSquare m n).symm d).1 = d.1.swap := rfl

/-- Underlying coordinate action of `transposeLightSquare`. -/
lemma transposeLightSquare_def (m n : ℕ) (u : LightSquare m n) :
    transposeLightSquare m n u =
      ⟨u.1.swap, by rw [Combinatorics.Grid.rectGridParity_swap]; exact u.2⟩ := rfl

/-- Coordinate swap evaluation for `transposeLightSquare`. -/
@[simp, grind =]
lemma transposeLightSquare_apply (m n : ℕ) (u : LightSquare m n) :
    (transposeLightSquare m n u).1 = u.1.swap := rfl

/-- Inverse coordinate swap evaluation for `transposeLightSquare`. -/
@[simp, grind =]
lemma transposeLightSquare_symm_apply (m n : ℕ) (u : LightSquare n m) :
    ((transposeLightSquare m n).symm u).1 = u.1.swap := rfl

/-- Transpose equivariance of `pebbleMap`. -/
theorem pebbleMap_transpose {m n : ℕ} (c : CheckerConfig m n) (u : LightSquare m n) :
    pebbleMap n m (c ∘ transposeDarkSquare n m) (transposeLightSquare m n u) =
      pebbleMap m n c u := by
  simp only [pebbleMap_apply, Function.comp_apply, Combinatorics.Grid.rectGridGraph_adj,
    transposeLightSquare_apply]
  refine Fintype.sum_equiv (transposeDarkSquare n m) _ _ fun d ↦ ?_
  have hadj :
      Combinatorics.Grid.rectGridDist u.1.swap d.1 = 1 ↔
        Combinatorics.Grid.rectGridDist u.1 d.1.swap = 1 := by
    rw [← Combinatorics.Grid.rectGridDist_swap u.1 d.1.swap, Prod.swap_swap]
  by_cases h1 : Combinatorics.Grid.rectGridDist u.1.swap d.1 = 1
  · have h2 := hadj.mp h1
    simp [h1, h2]
  · have h2 : Combinatorics.Grid.rectGridDist u.1 d.1.swap ≠ 1 := fun h2' ↦ h1 (hadj.mpr h2')
    simp [h1, h2]

/-- Transposing both a puzzle and its checker solution preserves `IsPuzzleSolution`. -/
theorem isPuzzleSolution_transpose {m n : ℕ} {p : PebblePuzzle m n} {c : CheckerConfig m n}
    (h : IsPuzzleSolution m n p c) :
    IsPuzzleSolution n m (p ∘ transposeLightSquare n m) (c ∘ transposeDarkSquare n m) := by
  rw [isPuzzleSolution_iff] at h ⊢
  ext v
  have hv := congrFun h (transposeLightSquare n m v)
  have htr := pebbleMap_transpose c (transposeLightSquare n m v)
  have hid : transposeLightSquare m n (transposeLightSquare n m v) = v :=
    LightSquare.ext (Prod.swap_swap v.1)
  rw [hid] at htr
  exact htr.trans hv

/-- Transposing a checker configuration preserves `checkerCount`. -/
theorem checkerCount_transpose {m n : ℕ} (c : CheckerConfig m n) :
    checkerCount (c ∘ transposeDarkSquare n m) = checkerCount c := by
  rw [checkerCount_def, checkerCount_def]
  refine Finset.card_equiv (transposeDarkSquare n m) fun d ↦ ?_
  simp

private def darkLightEquivOfEvenRow {m n : ℕ} (hm : Even (m - 1)) :
    DarkSquare m n ≃ LightSquare m n where
  toFun d := ⟨(Fin.rev d.1.1, d.1.2), by
    rcases hm with ⟨k, hk⟩
    have hlt := d.1.1.isLt
    have hpar := d.add_mod_two
    rw [Combinatorics.Grid.rectGridParity_def]
    ext
    simp only [Fin.val_rev, Fin.val_one]
    omega⟩
  invFun u := ⟨(Fin.rev u.1.1, u.1.2), by
    rcases hm with ⟨k, hk⟩
    have hlt := u.1.1.isLt
    have hpar := u.add_mod_two
    rw [Combinatorics.Grid.rectGridParity_def]
    ext
    simp only [Fin.val_rev, Fin.val_zero]
    omega⟩
  left_inv d := by
    ext
    · simp
    · rfl
  right_inv u := by
    ext
    · simp
    · rfl

private def darkLightEquivOfEvenCol {m n : ℕ} (hn : Even (n - 1)) :
    DarkSquare m n ≃ LightSquare m n :=
  (transposeDarkSquare m n).trans
    ((darkLightEquivOfEvenRow hn).trans (transposeLightSquare n m))

/-- Whenever at least one side of the $(m - 1) \times (n - 1)$ checkerboard is even, there are
equally many dark and light squares. -/
theorem card_darkSquare_eq_card_lightSquare {m n : ℕ} (h : Even (m - 1) ∨ Even (n - 1)) :
    Fintype.card (DarkSquare m n) = Fintype.card (LightSquare m n) := by
  rcases h with hm | hn
  · exact Fintype.card_congr (darkLightEquivOfEvenRow hm)
  · exact Fintype.card_congr (darkLightEquivOfEvenCol hn)

/-- If `Nat.Coprime m n`, then at least one of `m - 1` or `n - 1` is even. -/
lemma even_sub_one_of_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    Even (m - 1) ∨ Even (n - 1) := by
  by_cases hm0 : m = 0
  · left; simp [hm0]
  by_cases hn0 : n = 0
  · right; simp [hn0]
  by_contra hcontra
  push Not at hcontra
  obtain ⟨hm_odd, hn_odd⟩ := hcontra
  have hm_even : 2 ∣ m := by obtain ⟨k, hk⟩ := hm_odd; exact ⟨k + 1, by omega⟩
  have hn_even : 2 ∣ n := by obtain ⟨k, hk⟩ := hn_odd; exact ⟨k + 1, by omega⟩
  have h2 : 2 ∣ Nat.gcd m n := Nat.dvd_gcd hm_even hn_even
  rw [h.gcd_eq_one] at h2
  omega

/-- Coprime dimensions $m$ and $n$ yield equally many dark and light squares on the
$(m - 1) \times (n - 1)$ checkerboard. -/
theorem card_darkSquare_eq_card_lightSquare_of_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    Fintype.card (DarkSquare m n) = Fintype.card (LightSquare m n) :=
  card_darkSquare_eq_card_lightSquare (even_sub_one_of_coprime h)

/-- Total number of dark and light squares equals $(m - 1)(n - 1)$. -/
theorem card_darkSquare_add_card_lightSquare (m n : ℕ) :
    Fintype.card (DarkSquare m n) + Fintype.card (LightSquare m n) = (m - 1) * (n - 1) := by
  have e : DarkSquare m n ⊕ LightSquare m n ≃ Fin (m - 1) × Fin (n - 1) :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun u ↦
        if h : Combinatorics.Grid.rectGridParity u = 0 then Sum.inl ⟨u, h⟩
        else Sum.inr ⟨u, by
          have hp := (Combinatorics.Grid.rectGridParity u).isLt
          ext; change (Combinatorics.Grid.rectGridParity u : ℕ) = 1
          have hne : (Combinatorics.Grid.rectGridParity u : ℕ) ≠ 0 :=
            fun h0 ↦ h (Fin.ext h0)
          omega⟩
      left_inv := fun s ↦ by
        rcases s with ⟨u, hu⟩ | ⟨u, hu⟩ <;> dsimp only <;> split_ifs with h0
        · rfl
        · exact False.elim (h0 hu)
        · exfalso; have : (0 : Fin 2) = 1 := h0.symm.trans hu; omega
        · rfl
      right_inv := fun u ↦ by dsimp only; split_ifs <;> rfl }
  have hcard := Fintype.card_congr e
  simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using hcard

/-- When `Even (m - 1) ∨ Even (n - 1)`, the number of dark squares is half of $(m - 1)(n - 1)$. -/
theorem two_mul_card_darkSquare {m n : ℕ} (h : Even (m - 1) ∨ Even (n - 1)) :
    2 * Fintype.card (DarkSquare m n) = (m - 1) * (n - 1) := by
  have hsum := card_darkSquare_add_card_lightSquare m n
  rw [← card_darkSquare_eq_card_lightSquare h] at hsum
  omega

/-- When `Even (m - 1) ∨ Even (n - 1)`, `pebbleMap m n` is bijective if and only if it is
surjective. -/
theorem pebbleMap_bijective_iff_surjective {m n : ℕ} (h : Even (m - 1) ∨ Even (n - 1)) :
    Function.Bijective (pebbleMap m n) ↔ Function.Surjective (pebbleMap m n) := by
  have hcard : Fintype.card (CheckerConfig m n) = Fintype.card (PebblePuzzle m n) := by
    simp only [Fintype.card_fun, card_darkSquare_eq_card_lightSquare h]
  exact (Fintype.bijective_iff_surjective_and_card (pebbleMap m n)).trans (and_iff_left hcard)

end TransposeAndCardinality

section LightChasing

/-- Pebble puzzle placing pebbles on every light square of the bottom row (`row = 0`). -/
def bottomRowPuzzle (m n : ℕ) : PebblePuzzle m n :=
  fun u ↦ if (u.1.1 : ℕ) = 0 then 1 else 0

/-- Definitional unfolding of `bottomRowPuzzle`. -/
lemma bottomRowPuzzle_def (m n : ℕ) (u : LightSquare m n) :
    bottomRowPuzzle m n u = if (u.1.1 : ℕ) = 0 then 1 else 0 := rfl

/-- Evaluation of `bottomRowPuzzle` at a light square. -/
@[simp, grind =]
lemma bottomRowPuzzle_apply (m n : ℕ) (u : LightSquare m n) :
    bottomRowPuzzle m n u = if (u.1.1 : ℕ) = 0 then 1 else 0 := rfl

/-- Pebble puzzle with a single pebble on the $k$-th light square from the left in the bottom
row (`row = 0`, $0$-indexed column `2 * k - 1`, corresponding to $1$-indexed square $2k$ for
`1 ≤ k` and `2 * k < n`). -/
def singleBottomPebble (m n : ℕ) (k : ℕ) : PebblePuzzle m n :=
  fun u ↦ if (u.1.1 : ℕ) = 0 ∧ (u.1.2 : ℕ) = 2 * k - 1 then 1 else 0

/-- Definitional unfolding of `singleBottomPebble`. -/
lemma singleBottomPebble_def (m n k : ℕ) (u : LightSquare m n) :
    singleBottomPebble m n k u =
      if (u.1.1 : ℕ) = 0 ∧ (u.1.2 : ℕ) = 2 * k - 1 then 1 else 0 := rfl

/-- Evaluation of `singleBottomPebble` at a light square. -/
@[simp, grind =]
lemma singleBottomPebble_apply (m n k : ℕ) (u : LightSquare m n) :
    singleBottomPebble m n k u =
      if (u.1.1 : ℕ) = 0 ∧ (u.1.2 : ℕ) = 2 * k - 1 then 1 else 0 := rfl

/-- Indicator pebble puzzle with a single pebble at light square `u₀`. -/
def singleLightPebble {m n : ℕ} (u₀ : LightSquare m n) : PebblePuzzle m n :=
  fun u ↦ if u = u₀ then 1 else 0

/-- Definitional unfolding of `singleLightPebble`. -/
lemma singleLightPebble_def {m n : ℕ} (u₀ u : LightSquare m n) :
    singleLightPebble u₀ u = if u = u₀ then 1 else 0 := rfl

/-- Evaluation of `singleLightPebble` at a light square. -/
@[simp, grind =]
lemma singleLightPebble_apply {m n : ℕ} (u₀ u : LightSquare m n) :
    singleLightPebble u₀ u = if u = u₀ then 1 else 0 := rfl

/-- For `1 < m`, `1 ≤ k`, and `2 * k < n`, `singleBottomPebble m n k` equals `singleLightPebble`
at the bottom-row light square `(0, 2 * k - 1)`. -/
lemma singleBottomPebble_eq_singleLightPebble {m n k : ℕ} (hm : 1 < m) (hk : 1 ≤ k)
    (hkn : 2 * k < n) :
    singleBottomPebble m n k =
      singleLightPebble
        ⟨(⟨0, by omega⟩, ⟨2 * k - 1, by omega⟩), by
          rw [Combinatorics.Grid.rectGridParity_def]
          ext; change (0 + (2 * k - 1)) % 2 = 1; omega⟩ := by
  let u₀ : LightSquare m n :=
    ⟨(⟨0, by omega⟩, ⟨2 * k - 1, by omega⟩), by
      rw [Combinatorics.Grid.rectGridParity_def]
      ext; change (0 + (2 * k - 1)) % 2 = 1; omega⟩
  change singleBottomPebble m n k = singleLightPebble u₀
  ext u
  rw [singleBottomPebble_apply, singleLightPebble_apply]
  by_cases h1 : (u.1.1 : ℕ) = 0 ∧ (u.1.2 : ℕ) = 2 * k - 1
  · have h2 : u = u₀ := by
      ext
      · exact h1.1
      · exact h1.2
    subst h2
    simp only [h1, ↓reduceIte, and_self]
  · have h2 : u ≠ u₀ := by
      intro heq
      apply h1
      exact ⟨congrArg (fun x ↦ (x.1.1 : ℕ)) heq, congrArg (fun x ↦ (x.1.2 : ℕ)) heq⟩
    simp only [h1, h2, ↓reduceIte]

/-- Every bottom-row single-pebble puzzle `singleLightPebble u₀` with `u₀.1.1.val = 0` is of the
form `singleBottomPebble m n k` with `1 ≤ k` and `2 * k < n`. -/
lemma exists_singleBottomPebble_eq_singleLightPebble {m n : ℕ} {u₀ : LightSquare m n}
    (hu : (u₀.1.1 : ℕ) = 0) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 * k < n ∧ singleLightPebble u₀ = singleBottomPebble m n k := by
  have hpar := u₀.add_mod_two
  rw [hu, Nat.zero_add] at hpar
  have hlt : (u₀.1.2 : ℕ) < n - 1 := u₀.1.2.isLt
  refine ⟨(u₀.1.2 : ℕ) / 2 + 1, by omega, by omega, ?_⟩
  ext u
  rw [singleLightPebble_apply, singleBottomPebble_apply]
  have heq : 2 * ((u₀.1.2 : ℕ) / 2 + 1) - 1 = (u₀.1.2 : ℕ) := by omega
  split_ifs with ha hb hb
  · rfl
  · exfalso; subst ha; exact hb ⟨hu, heq.symm⟩
  · exfalso; apply ha; ext
    · exact hb.1.trans hu.symm
    · exact hb.2.trans heq
  · rfl

/-- The bottom-row puzzle equals the sum of the single-pebble puzzles over bottom-row light
squares. -/
lemma bottomRowPuzzle_eq_sum_singleLightPebble (m n : ℕ) :
    bottomRowPuzzle m n =
      ∑ u₀ ∈ Finset.univ.filter (fun u₀ : LightSquare m n ↦ (u₀.1.1 : ℕ) = 0),
        singleLightPebble u₀ := by
  ext u
  rw [bottomRowPuzzle_apply, Finset.sum_apply]
  by_cases hu : (u.1.1 : ℕ) = 0
  · have hmem : u ∈ Finset.univ.filter (fun u₀ : LightSquare m n ↦ (u₀.1.1 : ℕ) = 0) := by
      simp [hu]
    simp only [hu, ↓reduceIte]
    rw [Finset.sum_eq_single_of_mem u hmem]
    · simp
    · intro u₀ _ hne
      simp [singleLightPebble_apply, hne.symm]
  · simp only [hu, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun u₀ hu₀ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₀
    have hne : u ≠ u₀ := fun heq ↦ hu (heq ▸ hu₀)
    simp [singleLightPebble_apply, hne]

private lemma lightChasing_step {m n : ℕ} (k : ℕ) :
    ∀ p : PebblePuzzle m n, ∃ c : CheckerConfig m n,
      ∀ u : LightSquare m n, (m - 1) - k ≤ (u.1.1 : ℕ) → 0 < (u.1.1 : ℕ) →
        (p - pebbleMap m n c) u = 0 := by
  induction k with
  | zero =>
    intro p
    refine ⟨0, fun u hu _ ↦ ?_⟩
    have hlt := u.1.1.isLt
    omega
  | @succ k ih =>
    intro p
    by_cases hk : m - 1 ≤ k
    · obtain ⟨c, hc⟩ := ih p
      refine ⟨c, fun u hu hpos ↦ hc u ?_ hpos⟩
      omega
    · have hklt : k < m - 1 := by omega
      let r : ℕ := (m - 1) - (k + 1)
      by_cases hr0 : r = 0
      · obtain ⟨c, hc⟩ := ih p
        refine ⟨c, fun u _ hpos ↦ hc u ?_ hpos⟩
        omega
      · obtain ⟨c₀, hc₀⟩ := ih p
        let q : PebblePuzzle m n := p - pebbleMap m n c₀
        let δ : CheckerConfig m n := fun d ↦
          if hrow : (d.1.1 : ℕ) = r - 1 then
            q ⟨(⟨r, by omega⟩, d.1.2), by
              have hpar := d.add_mod_two
              rw [Combinatorics.Grid.rectGridParity_def]
              ext; change (r + (d.1.2 : ℕ)) % 2 = 1; omega⟩
          else 0
        refine ⟨c₀ + δ, fun u hu hpos ↦ ?_⟩
        simp only [Pi.sub_apply, map_add, Pi.add_apply]
        by_cases hgt : r < (u.1.1 : ℕ)
        · have hpeb : pebbleMap m n δ u = 0 := by
            rw [pebbleMap_apply]
            refine Finset.sum_eq_zero fun d _ ↦ ?_
            split_ifs with hadj
            · rw [Combinatorics.Grid.rectGridGraph_adj_iff] at hadj
              rcases hadj with ⟨h1, _⟩ | ⟨_, h1 | h1⟩
              · have h1' : (u.1.1 : ℕ) = (d.1.1 : ℕ) := congrArg Fin.val h1
                dsimp only [δ]
                split_ifs with hrow
                · omega
                · rfl
              · dsimp only [δ]
                split_ifs with hrow
                · omega
                · rfl
              · dsimp only [δ]
                split_ifs with hrow
                · omega
                · rfl
            · rfl
          have hq0 : q u = 0 := hc₀ u (by omega) hpos
          dsimp only [q, Pi.sub_apply] at hq0
          rw [hpeb, add_zero]
          exact hq0
        · have hur : (u.1.1 : ℕ) = r := by omega
          have hpar_u := u.add_mod_two
          let d₀ : DarkSquare m n :=
            ⟨(⟨r - 1, by omega⟩, u.1.2), by
              rw [Combinatorics.Grid.rectGridParity_def]
              ext; change ((r - 1) + (u.1.2 : ℕ)) % 2 = 0; omega⟩
          have hpeb : pebbleMap m n δ u = q u := by
            rw [pebbleMap_apply, Finset.sum_eq_single_of_mem d₀ (Finset.mem_univ d₀)]
            · have hadj : (Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)).Adj u.1 d₀.1 := by
                rw [Combinatorics.Grid.rectGridGraph_adj_iff]
                refine Or.inr ⟨rfl, Or.inr ?_⟩
                simp only [d₀, hur]; omega
              have hd0_row : (d₀.1.1 : ℕ) = r - 1 := rfl
              simp only [hadj, ↓reduceIte, δ, hd0_row, ↓reduceDIte]
              congr 1
              ext
              · simp [hur]
              · rfl
            · intro d _ hne
              split_ifs with hadj
              · dsimp only [δ]
                split_ifs with hrow
                · exfalso
                  rw [Combinatorics.Grid.rectGridGraph_adj_iff] at hadj
                  rcases hadj with ⟨h1, _⟩ | ⟨h2, _⟩
                  · have h1' : (u.1.1 : ℕ) = (d.1.1 : ℕ) := congrArg Fin.val h1
                    omega
                  · apply hne
                    ext
                    · simp only [d₀]; omega
                    · exact (congrArg Fin.val h2).symm
                · rfl
              · rfl
          dsimp only [q, Pi.sub_apply] at hpeb
          rw [hpeb]
          ring

/-- **Light chasing reduction**: for any puzzle `p : PebblePuzzle m n`, there exists a checker
configuration `c` such that `p - pebbleMap m n c` vanishes on every light square above the bottom
row (`0 < (u.1.1 : ℕ)`). -/
theorem lightChasing_reduction {m n : ℕ} (p : PebblePuzzle m n) :
    ∃ c : CheckerConfig m n,
      ∀ u : LightSquare m n, 0 < (u.1.1 : ℕ) → (p - pebbleMap m n c) u = 0 := by
  obtain ⟨c, hc⟩ := lightChasing_step (m - 1) p
  refine ⟨c, fun u hpos ↦ hc u (by omega) hpos⟩

/-- If every single-pebble puzzle in the bottom row lies in the range of `pebbleMap m n`, then
`pebbleMap m n` is surjective. -/
theorem pebbleMap_surjective_of_bottomRow (m n : ℕ)
    (h : ∀ u₀ : LightSquare m n, (u₀.1.1 : ℕ) = 0 →
      singleLightPebble u₀ ∈ Set.range (pebbleMap m n)) :
    Function.Surjective (pebbleMap m n) := by
  classical
  intro p
  obtain ⟨c₀, hc₀⟩ := lightChasing_reduction p
  let q : PebblePuzzle m n := p - pebbleMap m n c₀
  let s := Finset.univ.filter (fun u₀ : LightSquare m n ↦ (u₀.1.1 : ℕ) = 0)
  have hq : q = ∑ u₀ ∈ s, q u₀ • singleLightPebble u₀ := by
    ext u
    rw [Finset.sum_apply]
    by_cases hu : (u.1.1 : ℕ) = 0
    · have hmem : u ∈ s := by simp [s, hu]
      rw [Finset.sum_eq_single_of_mem u hmem]
      · simp
      · intro u₀ _ hne
        simp [singleLightPebble_apply, hne.symm]
    · have hu0 : q u = 0 := hc₀ u (Nat.pos_of_ne_zero hu)
      rw [hu0]
      symm
      refine Finset.sum_eq_zero fun u₀ hu₀ ↦ ?_
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hu₀
      have hne : u ≠ u₀ := fun heq ↦ hu (heq ▸ hu₀)
      simp [singleLightPebble_apply, hne]
  have hc_ex : ∀ u₀ ∈ s, ∃ c : CheckerConfig m n, pebbleMap m n c = singleLightPebble u₀ := by
    intro u₀ hu₀
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hu₀
    exact h u₀ hu₀
  choose g hg using hc_ex
  let c₁ : CheckerConfig m n := ∑ u₀ ∈ s.attach, q u₀.1 • g u₀.1 u₀.2
  refine ⟨c₀ + c₁, ?_⟩
  rw [map_add]
  have hc1_eq : pebbleMap m n c₁ = q := by
    dsimp only [c₁]
    rw [map_sum]
    trans ∑ u₀ ∈ s.attach, q u₀.1 • singleLightPebble u₀.1
    · refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
      rw [map_smul, hg u₀.1 u₀.2]
    · rw [Finset.sum_attach s (fun u₀ ↦ q u₀ • singleLightPebble u₀), ← hq]
  rw [hc1_eq]
  dsimp only [q]
  exact add_sub_cancel _ _

/-- If every bottom-row single-pebble puzzle `singleBottomPebble m n k` (`1 ≤ k`, `2 * k < n`)
lies in the range of `pebbleMap m n`, then `pebbleMap m n` is surjective. -/
theorem pebbleMap_surjective_of_singleBottomPebble (m n : ℕ)
    (h : ∀ k : ℕ, 1 ≤ k → 2 * k < n →
      singleBottomPebble m n k ∈ Set.range (pebbleMap m n)) :
    Function.Surjective (pebbleMap m n) := by
  refine pebbleMap_surjective_of_bottomRow m n fun u₀ hu₀ ↦ ?_
  obtain ⟨k, hk, hkn, hpeb⟩ := exists_singleBottomPebble_eq_singleLightPebble hu₀
  rw [hpeb]
  exact h k hk hkn

end LightChasing

section DiagonalColoring

/-- Strand consistency of a $2$-coloring `col : Fin m × Fin n → ZMod 2` of the unit squares in
an $m \times n$ billiard grid: at every interior lattice crossing `(c + 1, r + 1)` corresponding to
a dark square `(r, c)` (`(r + c) % 2 = 0`), the `/` strand preserves color from `(r, c)` to
`(r + 1, c + 1)` and the `\` strand preserves color from `(r + 1, c)` to `(r, c + 1)`. -/
def IsStrandConsistent (m n : ℕ) (col : Fin m × Fin n → ZMod 2) : Prop :=
  ∀ r c : ℕ, ∀ (hr : r + 1 < m) (hc : c + 1 < n), (r + c) % 2 = 0 →
    col (⟨r, by omega⟩, ⟨c, by omega⟩) = col (⟨r + 1, hr⟩, ⟨c + 1, hc⟩) ∧
    col (⟨r + 1, hr⟩, ⟨c, by omega⟩) = col (⟨r, by omega⟩, ⟨c + 1, hc⟩)

/-- Characterization of `IsStrandConsistent`. -/
lemma isStrandConsistent_def (m n : ℕ) (col : Fin m × Fin n → ZMod 2) :
    IsStrandConsistent m n col ↔
      ∀ r c : ℕ, ∀ (hr : r + 1 < m) (hc : c + 1 < n), (r + c) % 2 = 0 →
        col (⟨r, by omega⟩, ⟨c, by omega⟩) = col (⟨r + 1, hr⟩, ⟨c + 1, hc⟩) ∧
        col (⟨r + 1, hr⟩, ⟨c, by omega⟩) = col (⟨r, by omega⟩, ⟨c + 1, hc⟩) := Iff.rfl

/-- Checker configuration induced by a unit-square diagonal coloring `col`: place a checker at
dark square `d = (r, c)` precisely when the two diagonal strands crossing at `(c + 1, r + 1)`
have distinct colors modulo $2$. -/
def checkerOfColoring {m n : ℕ} (col : Fin m × Fin n → ZMod 2) : CheckerConfig m n :=
  fun d ↦
    col (⟨d.1.1, by have := d.1.1.isLt; omega⟩, ⟨d.1.2, by have := d.1.2.isLt; omega⟩) +
      col (⟨(d.1.1 : ℕ) + 1, by have := d.1.1.isLt; omega⟩,
        ⟨d.1.2, by have := d.1.2.isLt; omega⟩)

/-- Definitional unfolding of `checkerOfColoring`. -/
lemma checkerOfColoring_def {m n : ℕ} (col : Fin m × Fin n → ZMod 2) (d : DarkSquare m n) :
    checkerOfColoring col d =
      col (⟨d.1.1, by have := d.1.1.isLt; omega⟩, ⟨d.1.2, by have := d.1.2.isLt; omega⟩) +
        col (⟨(d.1.1 : ℕ) + 1, by have := d.1.1.isLt; omega⟩,
          ⟨d.1.2, by have := d.1.2.isLt; omega⟩) := rfl

/-- Evaluation of `checkerOfColoring` at a dark square. -/
@[simp, grind =]
lemma checkerOfColoring_apply {m n : ℕ} (col : Fin m × Fin n → ZMod 2) (d : DarkSquare m n) :
    checkerOfColoring col d =
      col (⟨d.1.1, by have := d.1.1.isLt; omega⟩, ⟨d.1.2, by have := d.1.2.isLt; omega⟩) +
        col (⟨(d.1.1 : ℕ) + 1, by have := d.1.1.isLt; omega⟩,
          ⟨d.1.2, by have := d.1.2.isLt; omega⟩) := rfl

private def downNeighbor {m n : ℕ} (u : LightSquare m n) (hr0 : 0 < (u.1.1 : ℕ)) :
    DarkSquare m n :=
  ⟨(⟨(u.1.1 : ℕ) - 1, by have := u.1.1.isLt; omega⟩, u.1.2), by
    have hpar := u.add_mod_two
    rw [Combinatorics.Grid.rectGridParity_def]
    ext; change ((u.1.1 : ℕ) - 1 + (u.1.2 : ℕ)) % 2 = 0; omega⟩

private def upNeighbor {m n : ℕ} (u : LightSquare m n) (hrm : (u.1.1 : ℕ) + 2 < m) :
    DarkSquare m n :=
  ⟨(⟨(u.1.1 : ℕ) + 1, by omega⟩, u.1.2), by
    have hpar := u.add_mod_two
    rw [Combinatorics.Grid.rectGridParity_def]
    ext; change ((u.1.1 : ℕ) + 1 + (u.1.2 : ℕ)) % 2 = 0; omega⟩

private def leftNeighbor {m n : ℕ} (u : LightSquare m n) (hc0 : 0 < (u.1.2 : ℕ)) :
    DarkSquare m n :=
  ⟨(u.1.1, ⟨(u.1.2 : ℕ) - 1, by have := u.1.2.isLt; omega⟩), by
    have hpar := u.add_mod_two
    rw [Combinatorics.Grid.rectGridParity_def]
    ext; change ((u.1.1 : ℕ) + ((u.1.2 : ℕ) - 1)) % 2 = 0; omega⟩

private def rightNeighbor {m n : ℕ} (u : LightSquare m n) (hcn : (u.1.2 : ℕ) + 2 < n) :
    DarkSquare m n :=
  ⟨(u.1.1, ⟨(u.1.2 : ℕ) + 1, by omega⟩), by
    have hpar := u.add_mod_two
    rw [Combinatorics.Grid.rectGridParity_def]
    ext; change ((u.1.1 : ℕ) + ((u.1.2 : ℕ) + 1)) % 2 = 0; omega⟩

private lemma pebbleMap_apply_eq_four_neighbors {m n : ℕ} (cfg : CheckerConfig m n)
    (u : LightSquare m n) :
    pebbleMap m n cfg u =
      (if hr0 : 0 < (u.1.1 : ℕ) then cfg (downNeighbor u hr0) else 0) +
      (if hrm : (u.1.1 : ℕ) + 2 < m then cfg (upNeighbor u hrm) else 0) +
      (if hc0 : 0 < (u.1.2 : ℕ) then cfg (leftNeighbor u hc0) else 0) +
      (if hcn : (u.1.2 : ℕ) + 2 < n then cfg (rightNeighbor u hcn) else 0) := by
  rw [pebbleMap_apply]
  let t1 (d : DarkSquare m n) : ZMod 2 :=
    if (d.1.1 : ℕ) + 1 = (u.1.1 : ℕ) ∧ d.1.2 = u.1.2 then cfg d else 0
  let t2 (d : DarkSquare m n) : ZMod 2 :=
    if (u.1.1 : ℕ) + 1 = (d.1.1 : ℕ) ∧ d.1.2 = u.1.2 then cfg d else 0
  let t3 (d : DarkSquare m n) : ZMod 2 :=
    if d.1.1 = u.1.1 ∧ (d.1.2 : ℕ) + 1 = (u.1.2 : ℕ) then cfg d else 0
  let t4 (d : DarkSquare m n) : ZMod 2 :=
    if d.1.1 = u.1.1 ∧ (u.1.2 : ℕ) + 1 = (d.1.2 : ℕ) then cfg d else 0
  have hpt : ∀ d : DarkSquare m n,
      (if (Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)).Adj u.1 d.1 then cfg d else 0) =
        t1 d + t2 d + t3 d + t4 d := by
    intro d
    by_cases hadj : (Combinatorics.Grid.rectGridGraph (m - 1) (n - 1)).Adj u.1 d.1
    · simp only [hadj, ↓reduceIte]
      rw [Combinatorics.Grid.rectGridGraph_adj_iff] at hadj
      rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
      · have ht1 : t1 d = 0 := by
          dsimp only [t1]; split_ifs with h
          · have := congrArg Fin.val h1; omega
          · rfl
        have ht2 : t2 d = 0 := by
          dsimp only [t2]; split_ifs with h
          · have := congrArg Fin.val h1; omega
          · rfl
        have ht3 : t3 d = 0 := by
          dsimp only [t3]; split_ifs with h
          · omega
          · rfl
        have ht4 : t4 d = cfg d := by
          dsimp only [t4]; split_ifs with h
          · rfl
          · exact False.elim (h ⟨h1.symm, h2⟩)
        rw [ht1, ht2, ht3, ht4]; ring
      · have ht1 : t1 d = 0 := by
          dsimp only [t1]; split_ifs with h
          · have := congrArg Fin.val h1; omega
          · rfl
        have ht2 : t2 d = 0 := by
          dsimp only [t2]; split_ifs with h
          · have := congrArg Fin.val h1; omega
          · rfl
        have ht3 : t3 d = cfg d := by
          dsimp only [t3]; split_ifs with h
          · rfl
          · exact False.elim (h ⟨h1.symm, h2⟩)
        have ht4 : t4 d = 0 := by
          dsimp only [t4]; split_ifs with h
          · omega
          · rfl
        rw [ht1, ht2, ht3, ht4]; ring
      · have ht1 : t1 d = 0 := by
          dsimp only [t1]; split_ifs with h
          · omega
          · rfl
        have ht2 : t2 d = cfg d := by
          dsimp only [t2]; split_ifs with h
          · rfl
          · exact False.elim (h ⟨h1, h2.symm⟩)
        have ht3 : t3 d = 0 := by
          dsimp only [t3]; split_ifs with h
          · have := congrArg Fin.val h2; omega
          · rfl
        have ht4 : t4 d = 0 := by
          dsimp only [t4]; split_ifs with h
          · have := congrArg Fin.val h2; omega
          · rfl
        rw [ht1, ht2, ht3, ht4]; ring
      · have ht1 : t1 d = cfg d := by
          dsimp only [t1]; split_ifs with h
          · rfl
          · exact False.elim (h ⟨h1, h2.symm⟩)
        have ht2 : t2 d = 0 := by
          dsimp only [t2]; split_ifs with h
          · omega
          · rfl
        have ht3 : t3 d = 0 := by
          dsimp only [t3]; split_ifs with h
          · have := congrArg Fin.val h2; omega
          · rfl
        have ht4 : t4 d = 0 := by
          dsimp only [t4]; split_ifs with h
          · have := congrArg Fin.val h2; omega
          · rfl
        rw [ht1, ht2, ht3, ht4]; ring
    · simp only [hadj, ↓reduceIte]
      rw [Combinatorics.Grid.rectGridGraph_adj_iff] at hadj
      have ht1 : t1 d = 0 := by
        dsimp only [t1]; split_ifs with h
        · exact False.elim (hadj (Or.inr ⟨h.2.symm, Or.inr h.1⟩))
        · rfl
      have ht2 : t2 d = 0 := by
        dsimp only [t2]; split_ifs with h
        · exact False.elim (hadj (Or.inr ⟨h.2.symm, Or.inl h.1⟩))
        · rfl
      have ht3 : t3 d = 0 := by
        dsimp only [t3]; split_ifs with h
        · exact False.elim (hadj (Or.inl ⟨h.1.symm, Or.inr h.2⟩))
        · rfl
      have ht4 : t4 d = 0 := by
        dsimp only [t4]; split_ifs with h
        · exact False.elim (hadj (Or.inl ⟨h.1.symm, Or.inl h.2⟩))
        · rfl
      rw [ht1, ht2, ht3, ht4]; ring
  simp_rw [hpt, Finset.sum_add_distrib]
  have hs1 : ∑ d : DarkSquare m n, t1 d =
      if hr0 : 0 < (u.1.1 : ℕ) then cfg (downNeighbor u hr0) else 0 := by
    by_cases hr0 : 0 < (u.1.1 : ℕ)
    · simp only [hr0, ↓reduceDIte]
      trans t1 (downNeighbor u hr0)
      · refine Finset.sum_eq_single_of_mem (downNeighbor u hr0) (Finset.mem_univ _) ?_
        intro d _ hne
        dsimp only [t1]
        split_ifs with hc
        · exfalso; apply hne; ext
          · simp only [downNeighbor]; omega
          · exact congrArg Fin.val hc.2
        · rfl
      · dsimp only [t1]
        have hcond : ((downNeighbor u hr0).1.1 : ℕ) + 1 = (u.1.1 : ℕ) ∧
            (downNeighbor u hr0).1.2 = u.1.2 := by
          refine ⟨?_, rfl⟩
          simp only [downNeighbor]; omega
        simp [hcond]
    · simp only [hr0, ↓reduceDIte]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      dsimp only [t1]
      split_ifs with hc
      · omega
      · rfl
  have hs2 : ∑ d : DarkSquare m n, t2 d =
      if hrm : (u.1.1 : ℕ) + 2 < m then cfg (upNeighbor u hrm) else 0 := by
    by_cases hrm : (u.1.1 : ℕ) + 2 < m
    · simp only [hrm, ↓reduceDIte]
      trans t2 (upNeighbor u hrm)
      · refine Finset.sum_eq_single_of_mem (upNeighbor u hrm) (Finset.mem_univ _) ?_
        intro d _ hne
        dsimp only [t2]
        split_ifs with hc
        · exfalso; apply hne; ext
          · simp only [upNeighbor]; omega
          · exact congrArg Fin.val hc.2
        · rfl
      · dsimp only [t2]
        have hcond : (u.1.1 : ℕ) + 1 = ((upNeighbor u hrm).1.1 : ℕ) ∧
            (upNeighbor u hrm).1.2 = u.1.2 := ⟨rfl, rfl⟩
        simp [hcond]
    · simp only [hrm, ↓reduceDIte]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      dsimp only [t2]
      split_ifs with hc
      · have := d.1.1.isLt; omega
      · rfl
  have hs3 : ∑ d : DarkSquare m n, t3 d =
      if hc0 : 0 < (u.1.2 : ℕ) then cfg (leftNeighbor u hc0) else 0 := by
    by_cases hc0 : 0 < (u.1.2 : ℕ)
    · simp only [hc0, ↓reduceDIte]
      trans t3 (leftNeighbor u hc0)
      · refine Finset.sum_eq_single_of_mem (leftNeighbor u hc0) (Finset.mem_univ _) ?_
        intro d _ hne
        dsimp only [t3]
        split_ifs with hc
        · exfalso; apply hne; ext
          · exact congrArg Fin.val hc.1
          · simp only [leftNeighbor]; omega
        · rfl
      · dsimp only [t3]
        have hcond : (leftNeighbor u hc0).1.1 = u.1.1 ∧
            ((leftNeighbor u hc0).1.2 : ℕ) + 1 = (u.1.2 : ℕ) := by
          refine ⟨rfl, ?_⟩
          simp only [leftNeighbor]; omega
        simp [hcond]
    · simp only [hc0, ↓reduceDIte]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      dsimp only [t3]
      split_ifs with hc
      · omega
      · rfl
  have hs4 : ∑ d : DarkSquare m n, t4 d =
      if hcn : (u.1.2 : ℕ) + 2 < n then cfg (rightNeighbor u hcn) else 0 := by
    by_cases hcn : (u.1.2 : ℕ) + 2 < n
    · simp only [hcn, ↓reduceDIte]
      trans t4 (rightNeighbor u hcn)
      · refine Finset.sum_eq_single_of_mem (rightNeighbor u hcn) (Finset.mem_univ _) ?_
        intro d _ hne
        dsimp only [t4]
        split_ifs with hc
        · exfalso; apply hne; ext
          · exact congrArg Fin.val hc.1
          · simp only [rightNeighbor]; omega
        · rfl
      · dsimp only [t4]
        have hcond : (rightNeighbor u hcn).1.1 = u.1.1 ∧
            (u.1.2 : ℕ) + 1 = ((rightNeighbor u hcn).1.2 : ℕ) := ⟨rfl, rfl⟩
        simp [hcond]
    · simp only [hcn, ↓reduceDIte]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      dsimp only [t4]
      split_ifs with hc
      · have := d.1.2.isLt; omega
      · rfl
  rw [hs1, hs2, hs3, hs4]

/-- **Tilted-square parity theorem**: for any strand-consistent $2$-coloring `col` of the
$m \times n$ unit squares and any light square `u = (r, c)`, the modulo-$2$ neighbor checker
count `pebbleMap m n (checkerOfColoring col) u` equals the sum of the boundary color jumps
along the outer edges of the $m \times n$ rectangle incident to the $2 \times 2$ block around `u`.
In particular, interior light squares automatically have an even number of neighboring
checkers. -/
theorem pebbleMap_checkerOfColoring {m n : ℕ} (col : Fin m × Fin n → ZMod 2)
    (hcol : IsStrandConsistent m n col) (u : LightSquare m n) :
    pebbleMap m n (checkerOfColoring col) u =
      (if (u.1.1 : ℕ) = 0 then
        col (⟨0, by have := u.1.1.isLt; omega⟩, ⟨u.1.2, by have := u.1.2.isLt; omega⟩) +
          col (⟨0, by have := u.1.1.isLt; omega⟩,
            ⟨(u.1.2 : ℕ) + 1, by have := u.1.2.isLt; omega⟩)
      else 0) +
      (if (u.1.1 : ℕ) + 2 = m then
        col (⟨m - 1, by have := u.1.1.isLt; omega⟩, ⟨u.1.2, by have := u.1.2.isLt; omega⟩) +
          col (⟨m - 1, by have := u.1.1.isLt; omega⟩,
            ⟨(u.1.2 : ℕ) + 1, by have := u.1.2.isLt; omega⟩)
      else 0) +
      (if (u.1.2 : ℕ) = 0 then
        col (⟨u.1.1, by have := u.1.1.isLt; omega⟩, ⟨0, by have := u.1.2.isLt; omega⟩) +
          col (⟨(u.1.1 : ℕ) + 1, by have := u.1.1.isLt; omega⟩,
            ⟨0, by have := u.1.2.isLt; omega⟩)
      else 0) +
      (if (u.1.2 : ℕ) + 2 = n then
        col (⟨u.1.1, by have := u.1.1.isLt; omega⟩, ⟨n - 1, by have := u.1.2.isLt; omega⟩) +
          col (⟨(u.1.1 : ℕ) + 1, by have := u.1.1.isLt; omega⟩,
            ⟨n - 1, by have := u.1.2.isLt; omega⟩)
      else 0) := by
  have hrlt : (u.1.1 : ℕ) < m - 1 := u.1.1.isLt
  have hclt : (u.1.2 : ℕ) < n - 1 := u.1.2.isLt
  have hpar := u.add_mod_two
  let a00 : ZMod 2 := col (⟨u.1.1, by omega⟩, ⟨u.1.2, by omega⟩)
  let a01 : ZMod 2 := col (⟨u.1.1, by omega⟩, ⟨(u.1.2 : ℕ) + 1, by omega⟩)
  let a10 : ZMod 2 := col (⟨(u.1.1 : ℕ) + 1, by omega⟩, ⟨u.1.2, by omega⟩)
  let a11 : ZMod 2 := col (⟨(u.1.1 : ℕ) + 1, by omega⟩, ⟨(u.1.2 : ℕ) + 1, by omega⟩)
  have hdown :
      (if hr0 : 0 < (u.1.1 : ℕ) then checkerOfColoring col (downNeighbor u hr0) else 0) +
        (if (u.1.1 : ℕ) = 0 then
          col (⟨0, by omega⟩, ⟨u.1.2, by omega⟩) +
            col (⟨0, by omega⟩, ⟨(u.1.2 : ℕ) + 1, by omega⟩)
        else 0) = a00 + a01 := by
    by_cases hr0 : 0 < (u.1.1 : ℕ)
    · have hne0 : (u.1.1 : ℕ) ≠ 0 := by omega
      simp only [hr0, hne0, ↓reduceDIte, ↓reduceIte, add_zero, checkerOfColoring_apply]
      obtain ⟨hdiag1, _⟩ := hcol ((u.1.1 : ℕ) - 1) u.1.2 (by omega) (by omega) (by omega)
      have hsub1 : (⟨(u.1.1 : ℕ) - 1 + 1, by omega⟩ : Fin m) = ⟨u.1.1, by omega⟩ := by
        ext; simp; omega
      have hsub2 : (⟨(downNeighbor u hr0).1.1, by omega⟩ : Fin m) =
          ⟨(u.1.1 : ℕ) - 1, by omega⟩ := by
        ext; simp [downNeighbor]
      have hsub3 : (⟨((downNeighbor u hr0).1.1 : ℕ) + 1, by omega⟩ : Fin m) =
          ⟨u.1.1, by omega⟩ := by
        ext; simp [downNeighbor]; omega
      have hc2 : (⟨(downNeighbor u hr0).1.2, by omega⟩ : Fin n) = ⟨u.1.2, by omega⟩ := by
        ext; simp [downNeighbor]
      rw [hsub2, hsub3, hc2]
      rw [hsub1] at hdiag1
      rw [hdiag1, add_comm]
    · have heq0 : (u.1.1 : ℕ) = 0 := by omega
      have hz : (⟨0, by omega⟩ : Fin m) = ⟨u.1.1, by omega⟩ := by ext; simp [heq0]
      simp only [hr0, ↓reduceDIte]
      simp only [heq0, ↓reduceIte, zero_add, hz]
      rfl
  have hup :
      (if hrm : (u.1.1 : ℕ) + 2 < m then checkerOfColoring col (upNeighbor u hrm) else 0) +
        (if (u.1.1 : ℕ) + 2 = m then
          col (⟨m - 1, by omega⟩, ⟨u.1.2, by omega⟩) +
            col (⟨m - 1, by omega⟩, ⟨(u.1.2 : ℕ) + 1, by omega⟩)
        else 0) = a10 + a11 := by
    by_cases hrm : (u.1.1 : ℕ) + 2 < m
    · have hne : (u.1.1 : ℕ) + 2 ≠ m := by omega
      simp only [hrm, hne, ↓reduceDIte, ↓reduceIte, add_zero, checkerOfColoring_apply]
      obtain ⟨_, hdiag2⟩ := hcol ((u.1.1 : ℕ) + 1) u.1.2 (by omega) (by omega) (by omega)
      have hr1 : (⟨(upNeighbor u hrm).1.1, by omega⟩ : Fin m) = ⟨(u.1.1 : ℕ) + 1, by omega⟩ := by
        ext; simp [upNeighbor]
      have hr2 : (⟨((upNeighbor u hrm).1.1 : ℕ) + 1, by omega⟩ : Fin m) =
          ⟨(u.1.1 : ℕ) + 1 + 1, by omega⟩ := by
        ext; simp [upNeighbor]
      have hc1 : (⟨(upNeighbor u hrm).1.2, by omega⟩ : Fin n) = ⟨u.1.2, by omega⟩ := by
        ext; simp [upNeighbor]
      rw [hr1, hr2, hc1, hdiag2]
    · have heq : (u.1.1 : ℕ) + 2 = m := by omega
      have hmr : (⟨m - 1, by omega⟩ : Fin m) = ⟨(u.1.1 : ℕ) + 1, by omega⟩ := by
        ext; simp; omega
      simp only [hrm, ↓reduceDIte]
      simp only [heq, ↓reduceIte, zero_add, hmr]
      rfl
  have hleft :
      (if hc0 : 0 < (u.1.2 : ℕ) then checkerOfColoring col (leftNeighbor u hc0) else 0) +
        (if (u.1.2 : ℕ) = 0 then
          col (⟨u.1.1, by omega⟩, ⟨0, by omega⟩) +
            col (⟨(u.1.1 : ℕ) + 1, by omega⟩, ⟨0, by omega⟩)
        else 0) = a00 + a10 := by
    by_cases hc0 : 0 < (u.1.2 : ℕ)
    · have hne0 : (u.1.2 : ℕ) ≠ 0 := by omega
      simp only [hc0, hne0, ↓reduceDIte, ↓reduceIte, add_zero, checkerOfColoring_apply]
      obtain ⟨hdiag1, hdiag2⟩ := hcol u.1.1 ((u.1.2 : ℕ) - 1) (by omega) (by omega) (by omega)
      have hcsub1 : (⟨(u.1.2 : ℕ) - 1 + 1, by omega⟩ : Fin n) = ⟨u.1.2, by omega⟩ := by
        ext; simp; omega
      have hr1 : (⟨(leftNeighbor u hc0).1.1, by omega⟩ : Fin m) = ⟨u.1.1, by omega⟩ := by
        ext; simp [leftNeighbor]
      have hr2 : (⟨((leftNeighbor u hc0).1.1 : ℕ) + 1, by omega⟩ : Fin m) =
          ⟨(u.1.1 : ℕ) + 1, by omega⟩ := by
        ext; simp [leftNeighbor]
      have hc1 : (⟨(leftNeighbor u hc0).1.2, by omega⟩ : Fin n) =
          ⟨(u.1.2 : ℕ) - 1, by omega⟩ := by
        ext; simp [leftNeighbor]
      rw [hr1, hr2, hc1]
      rw [hcsub1] at hdiag1 hdiag2
      rw [hdiag1, hdiag2, add_comm]
    · have heq0 : (u.1.2 : ℕ) = 0 := by omega
      have hz : (⟨0, by omega⟩ : Fin n) = ⟨u.1.2, by omega⟩ := by ext; simp [heq0]
      simp only [hc0, ↓reduceDIte]
      simp only [heq0, ↓reduceIte, zero_add, hz]
      rfl
  have hright :
      (if hcn : (u.1.2 : ℕ) + 2 < n then checkerOfColoring col (rightNeighbor u hcn) else 0) +
        (if (u.1.2 : ℕ) + 2 = n then
          col (⟨u.1.1, by omega⟩, ⟨n - 1, by omega⟩) +
            col (⟨(u.1.1 : ℕ) + 1, by omega⟩, ⟨n - 1, by omega⟩)
        else 0) = a01 + a11 := by
    by_cases hcn : (u.1.2 : ℕ) + 2 < n
    · have hne : (u.1.2 : ℕ) + 2 ≠ n := by omega
      simp only [hcn, hne, ↓reduceDIte, ↓reduceIte, add_zero, checkerOfColoring_apply]
      have hr1 : (⟨(rightNeighbor u hcn).1.1, by omega⟩ : Fin m) = ⟨u.1.1, by omega⟩ := by
        ext; simp [rightNeighbor]
      have hr2 : (⟨((rightNeighbor u hcn).1.1 : ℕ) + 1, by omega⟩ : Fin m) =
          ⟨(u.1.1 : ℕ) + 1, by omega⟩ := by
        ext; simp [rightNeighbor]
      have hc1 : (⟨(rightNeighbor u hcn).1.2, by omega⟩ : Fin n) =
          ⟨(u.1.2 : ℕ) + 1, by omega⟩ := by
        ext; simp [rightNeighbor]
      rw [hr1, hr2, hc1]
    · have heq : (u.1.2 : ℕ) + 2 = n := by omega
      have hnc : (⟨n - 1, by omega⟩ : Fin n) = ⟨(u.1.2 : ℕ) + 1, by omega⟩ := by
        ext; simp; omega
      simp only [hcn, ↓reduceDIte]
      simp only [heq, ↓reduceIte, zero_add, hnc]
      rfl
  rw [pebbleMap_apply_eq_four_neighbors]
  have hsum :
      pebbleMap m n (checkerOfColoring col) u +
        ((if (u.1.1 : ℕ) = 0 then
          col (⟨0, by omega⟩, ⟨u.1.2, by omega⟩) +
            col (⟨0, by omega⟩, ⟨(u.1.2 : ℕ) + 1, by omega⟩)
        else 0) +
        (if (u.1.1 : ℕ) + 2 = m then
          col (⟨m - 1, by omega⟩, ⟨u.1.2, by omega⟩) +
            col (⟨m - 1, by omega⟩, ⟨(u.1.2 : ℕ) + 1, by omega⟩)
        else 0) +
        (if (u.1.2 : ℕ) = 0 then
          col (⟨u.1.1, by omega⟩, ⟨0, by omega⟩) +
            col (⟨(u.1.1 : ℕ) + 1, by omega⟩, ⟨0, by omega⟩)
        else 0) +
        (if (u.1.2 : ℕ) + 2 = n then
          col (⟨u.1.1, by omega⟩, ⟨n - 1, by omega⟩) +
            col (⟨(u.1.1 : ℕ) + 1, by omega⟩, ⟨n - 1, by omega⟩)
        else 0)) = 0 := by
    rw [pebbleMap_apply_eq_four_neighbors]
    have hrearr :
        ∀ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ZMod 2,
          (x₁ + x₂ + x₃ + x₄) + (y₁ + y₂ + y₃ + y₄) =
            (x₁ + y₁) + (x₂ + y₂) + (x₃ + y₃) + (x₄ + y₄) := by
      intro x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄; ring
    rw [hrearr, hdown, hup, hleft, hright]
    have hcancel : (a00 + a01) + (a10 + a11) + (a00 + a10) + (a01 + a11) =
        (2 : ZMod 2) * (a00 + a01 + a10 + a11) := by ring
    rw [hcancel, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  have hEq : ∀ x y : ZMod 2, x + y = 0 → x = y := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y
    · rfl
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · rfl
  exact hEq _ _ (by rw [← pebbleMap_apply_eq_four_neighbors]; exact hsum)

end DiagonalColoring

end Papers.arxiv_2401_17135
