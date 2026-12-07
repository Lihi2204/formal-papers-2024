module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan van den Heuvel and Xinyi Xu, "Multi-Colouring of Kneser Graphs: Notes on Stahl's Conjecture",
arXiv:2407.05730 (v2), https://arxiv.org/abs/2407.05730v2. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MultiColoring.Kneser
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.Combinatorics.SetFamily.ErdosKoRado
import PaperLib.Combinatorics.SimpleGraph.ErdosKoRado
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Reduction of Stahl's Conjecture for Fixed Uniformity

This module formalizes the finite-reduction theorem and threshold estimates for Stahl's conjecture
on multi-colorings of Kneser graphs `SimpleGraph.kneserGraph (Fin n) k` from Jan van den Heuvel and
Xinyi Xu, *Multi-Colouring of Kneser Graphs: Notes on Stahl's Conjecture* (`arXiv:2407.05730v2`),
under standard Lean axioms:

1. **Hilton–Milner bound and explicit threshold functions**: the Hilton–Milner bound
   `Papers.arxiv_2407_05730.kneserHiltonMilnerBound`, the cubic ground-set threshold
   `Papers.arxiv_2407_05730.stahlN0`, and the rational and integer multiplicity thresholds
   `Papers.arxiv_2407_05730.stahlQ0Rat` and `Papers.arxiv_2407_05730.stahlQ0`.
2. **Large-multiplicity step inequality**: for `2 ≤ k`, `2 * k + 1 ≤ n`, `stahlQ0 n k + 1 ≤ q`, and
   `r ≤ k - 1`, every optimal `(q * k - r)`-multi-coloring of `kneserGraph (Fin n) k` contains a
   star color class centered at each element of `Fin n` with unique center, yielding
   `n + χ_{(q-1)k-r}(K(n, k)) ≤ χ_{qk-r}(K(n, k))`.
3. **Hilton–Milner ratio estimate and large-ground-set step inequality**: for `2 ≤ k` and
   `stahlN0 k + 1 ≤ n`, the ratio `α*(K(n, k)) / α(K(n, k))` is strictly smaller than
   `n / (k * (n - 2 * k + 2))`, forcing more than `(q - 1) * n` star color classes and hence
   `q + χ_{qk-r}(K(n - 1, k)) ≤ χ_{qk-r}(K(n, k))`.
4. **Finite reduction for fixed `k`**: for each fixed `k ≥ 2`, verifying
   `χ_{qk-(k-1)}(K(n, k)) = q * n - 2 * (k - 1)` at a single `q ≥ stahlQ0 n k` for each
   `2 * k ≤ n ≤ stahlN0 k` establishes Stahl's formula for all `n ≥ 2 * k`, `q ≥ 1`, and
   `r ≤ k - 1`, in explicit, existential, and uniform-threshold forms.
5. **Explicit and asymptotic upper bounds on `stahlQ0`**: the general bound
   `stahlQ0 n k < 4 ^ k * (n - 2 * k)` for `n ≥ 2 * k + 1`, together with refined bounds for
   `n ≥ c * k - 1` (`c > 2`), `n ≥ k ^ 2 + k - 1` (`< e * (n - 2 * k)`), and `n ≥ k ^ 3 + k - 1`
   (`< n / k`).
6. **Uniformity `k = 4` benchmarks and counterexample propagation**: exact evaluations of
   `stahlQ0 n 4` for `9 ≤ n ≤ 13`, the uniform bound `stahlQ0 n 4 ≤ 12` for `n ≥ 11`, the
   refined Hilton–Milner ratio threshold `n ≥ 39` at `k = 4`, the sandwich
   `124 ≤ χ_{45}(K(11, 4)) ≤ 126`, and propagation of strict upper-bound counterexamples across
   larger remainders and multiplicities.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2407_05730`:

- **Thresholds & Hilton–Milner**: `kneserHiltonMilnerBound`, `kneserHiltonMilnerBound_def`,
  `stahlN0`, `stahlN0_def`, `two_mul_add_two_le_stahlN0`, `stahlQ0Rat`, `stahlQ0Rat_def`,
  `stahlQ0`, `stahlQ0_def`, `one_le_stahlQ0`, `coe_stahlQ0_eq_floor`.
- **Large-multiplicity step**: `add_le_multiChromaticNumber_kneserGraph_of_stahlQ0_lt`,
  `exists_q0_add_le_multiChromaticNumber_kneserGraph`.
- **Hilton–Milner ratio & large-`n` step**: `kneserHiltonMilnerBound_div_indepNum_lt_rat`,
  `kneserHiltonMilnerBound_div_indepNum_lt_real`,
  `add_le_multiChromaticNumber_kneserGraph_of_stahlN0_lt`,
  `exists_n0_le_and_add_le_multiChromaticNumber_kneserGraph`.
- **Finite reduction for fixed `k`**: `multiChromaticNumber_kneserGraph_le_add_n`,
  `multiChromaticNumber_kneserGraph_eq_of_finite_check`, `exists_thresholds_stahl_for_fixed_k`,
  `exists_uniform_thresholds_stahl_for_fixed_k`.
- **Explicit & asymptotic `stahlQ0` bounds**: `stahlQ0Rat_le_formula`,
  `stahlQ0Rat_lt_mul_choose_div`, `stahlQ0_lt_four_pow_mul`, `stahlQ0_lt_of_const_mul_le`,
  `stahlQ0_lt_exp_mul`, `stahlQ0_lt_div`.
- **Uniformity `k = 4` & propagation**: `stahlQ0_four_values`, `stahlQ0_thirteen_four`,
  `stahlQ0_four_le_twelve`, `kneserHiltonMilnerBound_div_indepNum_lt_four`,
  `multiChromaticNumber_kneserGraph_11_4_45_bounds`,
  `multiChromaticNumber_kneserGraph_le_pred_propagate`.

## Source correspondence

Corresponds to `arXiv:2407.05730v2` (`intro.tex` lines 99–127 and `proof3.tex` lines 1–223):
- Definitions of `α*`, `n₀(k)`, `q₀(n, k)` (`proof3.tex:55,78,106`): `kneserHiltonMilnerBound`,
  `stahlN0`, `stahlQ0Rat`, `stahlQ0`, `one_le_stahlQ0`, `coe_stahlQ0_eq_floor`.
- Lemma 3.3 (`proof3.tex:5–7,57–101`): `add_le_multiChromaticNumber_kneserGraph_of_stahlQ0_lt`,
  `exists_q0_add_le_multiChromaticNumber_kneserGraph`.
- Lemma 3.5 (`proof3.tex:105–130`): `kneserHiltonMilnerBound_div_indepNum_lt_rat`,
  `kneserHiltonMilnerBound_div_indepNum_lt_real`.
- Lemma 3.4 (`proof3.tex:9–11,137–153`): `add_le_multiChromaticNumber_kneserGraph_of_stahlN0_lt`,
  `exists_n0_le_and_add_le_multiChromaticNumber_kneserGraph`.
- Theorem 1.8 (`intro.tex:101–110`, `proof3.tex:15–47`):
  `multiChromaticNumber_kneserGraph_le_add_n`,
  `multiChromaticNumber_kneserGraph_eq_of_finite_check`, `exists_thresholds_stahl_for_fixed_k`,
  `exists_uniform_thresholds_stahl_for_fixed_k`.
- Proposition 3.6 & (a)–(c) (`intro.tex:108–112`, `proof3.tex:159–215`): `stahlQ0Rat_le_formula`,
  `stahlQ0Rat_lt_mul_choose_div`, `stahlQ0_lt_four_pow_mul`, `stahlQ0_lt_of_const_mul_le`,
  `stahlQ0_lt_exp_mul`, `stahlQ0_lt_div`.
- Uniformity `k = 4` (`intro.tex:121–126`, `proof3.tex:133,203`): `stahlQ0_four_values`,
  `stahlQ0_thirteen_four`, `stahlQ0_four_le_twelve`,
  `kneserHiltonMilnerBound_div_indepNum_lt_four`,
  `multiChromaticNumber_kneserGraph_11_4_45_bounds`.
- Corollary 3.7 (`proof3.tex:220–222`): `multiChromaticNumber_kneserGraph_le_pred_propagate`.
-/

public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2407_05730

/-! ### 1. Hilton–Milner Bound and Finite-Reduction Threshold Functions -/

section ThresholdDefs

/-- The Hilton–Milner upper bound `(n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1` on the
cardinality of a non-star independent set in `kneserGraph (Fin n) k` for `1 ≤ k` and
`2 * k + 1 ≤ n`. -/
@[expose]
def kneserHiltonMilnerBound (n k : ℕ) : ℕ :=
  (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1

/-- Definitional unfolding of `kneserHiltonMilnerBound`. -/
theorem kneserHiltonMilnerBound_def (n k : ℕ) :
    kneserHiltonMilnerBound n k = (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 := rfl

/-- Explicit cubic ground-set threshold `k ^ 3 - k ^ 2 + 2 * k - 2` above which Kneser
multi-chromatic numbers step upward by at least `q` as `n` increases by `1`. -/
@[expose]
def stahlN0 (k : ℕ) : ℕ := k ^ 3 - k ^ 2 + 2 * k - 2

/-- Definitional unfolding of `stahlN0`. -/
theorem stahlN0_def (k : ℕ) : stahlN0 k = k ^ 3 - k ^ 2 + 2 * k - 2 := rfl

/-- For every `2 ≤ k`, the threshold `stahlN0 k` satisfies `2 * k + 2 ≤ stahlN0 k`. -/
theorem two_mul_add_two_le_stahlN0 {k : ℕ} (hk : 2 ≤ k) : 2 * k + 2 ≤ stahlN0 k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hpow : (2 + d) ^ 2 + 4 ≤ (2 + d) ^ 3 := by
    rcases d with _ | d
    · norm_num
    · calc (2 + (d + 1)) ^ 2 + 4 ≤ (2 + (d + 1)) ^ 2 * 2 := by nlinarith
        _ ≤ (2 + (d + 1)) ^ 2 * (2 + (d + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = (2 + (d + 1)) ^ 3 := by ring
  rw [stahlN0_def]; omega

/-- Unrounded rational expression underlying the multiplicity threshold `stahlQ0`. -/
@[expose]
def stahlQ0Rat (n k : ℕ) : ℚ :=
  ((k - 1 : ℕ) * (n - 2 * k + 1 : ℕ) : ℚ) / (n - k : ℕ) +
    ((k - 1 : ℕ) * (n - 2 * k : ℕ) * (n - 1 : ℕ) *
      ((n - 2).choose (k - 1) - (n - k - 1).choose (k - 1) : ℕ) : ℚ) /
      ((k : ℚ) * (n - k : ℕ) * ((n - k - 1).choose (k - 1) - 1 : ℕ))

/-- Definitional unfolding of `stahlQ0Rat`. -/
theorem stahlQ0Rat_def (n k : ℕ) :
    stahlQ0Rat n k =
      ((k - 1 : ℕ) * (n - 2 * k + 1 : ℕ) : ℚ) / (n - k : ℕ) +
        ((k - 1 : ℕ) * (n - 2 * k : ℕ) * (n - 1 : ℕ) *
          ((n - 2).choose (k - 1) - (n - k - 1).choose (k - 1) : ℕ) : ℚ) /
          ((k : ℚ) * (n - k : ℕ) * ((n - k - 1).choose (k - 1) - 1 : ℕ)) := rfl

/-- Explicit multiplicity threshold `⌊stahlQ0Rat n k⌋` for `2 ≤ k` and `2 * k + 1 ≤ n` (defaulting
to `1` outside that domain). -/
@[expose]
def stahlQ0 (n k : ℕ) : ℕ :=
  if 2 ≤ k ∧ 2 * k + 1 ≤ n then (⌊stahlQ0Rat n k⌋).toNat else 1

/-- Definitional unfolding of `stahlQ0`. -/
theorem stahlQ0_def (n k : ℕ) :
    stahlQ0 n k = if 2 ≤ k ∧ 2 * k + 1 ≤ n then (⌊stahlQ0Rat n k⌋).toNat else 1 := rfl

private lemma le_choose_sub_k_sub_one {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    k ≤ (n - k - 1).choose (k - 1) := by
  have h := Nat.choose_succ_self_right (k - 1)
  rw [Nat.sub_add_cancel hk] at h
  exact h.symm.le.trans (Nat.choose_le_choose (k - 1) (show k ≤ n - k - 1 by omega))

private lemma mul_choose_pred_eq (n k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    n * (n - 1).choose (k - 1) = n.choose k * k := by
  have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rwa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk] at h

private lemma choose_pred_split (n k : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n) :
    (n - 1).choose (k - 1) = (n - 2).choose (k - 2) + (n - 2).choose (k - 1) := by
  have h := Nat.choose_succ_succ' (n - 2) (k - 2)
  rwa [show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega] at h

private lemma mul_choose_sub_two_eq (n k : ℕ) (hk : 2 ≤ k) (hn : k ≤ n) :
    (n - 1) * (n - 2).choose (k - 1) = (n - k) * (n - 1).choose (k - 1) := by
  have hpascal := choose_pred_split n k hk (by omega)
  have habs := mul_choose_pred_eq (n - 1) (k - 1) (by omega) (by omega)
  rw [show n - 1 - 1 = n - 2 from rfl, show k - 1 - 1 = k - 2 from rfl] at habs
  have hmul : (n - 1) * (n - 1).choose (k - 1) =
      (k - 1) * (n - 1).choose (k - 1) + (n - 1) * (n - 2).choose (k - 1) := by
    calc (n - 1) * (n - 1).choose (k - 1)
        = (n - 1) * ((n - 2).choose (k - 2) + (n - 2).choose (k - 1)) := by rw [hpascal]
      _ = (n - 1) * (n - 2).choose (k - 2) + (n - 1) * (n - 2).choose (k - 1) := by rw [mul_add]
      _ = (k - 1) * (n - 1).choose (k - 1) + (n - 1) * (n - 2).choose (k - 1) := by
          rw [habs, mul_comm ((n - 1).choose (k - 1))]
  rw [show n - k = (n - 1) - (k - 1) by omega, Nat.sub_mul (n - 1) (k - 1)]; omega

private lemma one_le_stahlQ0Rat {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    1 ≤ stahlQ0Rat n k := by
  rw [stahlQ0Rat_def]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hch1 : (n - 2).choose 1 - (n - 2 - 1).choose 1 = 1 := by
      rw [Nat.choose_one_right, Nat.choose_one_right]; omega
    have hch2 : (n - 2 - 1).choose 1 - 1 = n - 4 := by rw [Nat.choose_one_right]; omega
    rw [show 2 - 1 = 1 from rfl, hch1, hch2, show n - 2 * 2 = n - 4 from rfl]
    have hn2 : (0 : ℚ) < (n - 2 : ℕ) := by exact_mod_cast (by omega : 0 < n - 2)
    have hn4 : (0 : ℚ) < (n - 4 : ℕ) := by exact_mod_cast (by omega : 0 < n - 4)
    push_cast; field_simp; exact_mod_cast (by omega : (n - 2) * 2 ≤ (n - 4 + 1) * 2 + (n - 1))
  · have hsecond : 0 ≤ ((k - 1 : ℕ) * (n - 2 * k : ℕ) * (n - 1 : ℕ) *
        ((n - 2).choose (k - 1) - (n - k - 1).choose (k - 1) : ℕ) : ℚ) /
        ((k : ℚ) * (n - k : ℕ) * ((n - k - 1).choose (k - 1) - 1 : ℕ)) := by positivity
    have hfirst : 1 ≤ ((k - 1 : ℕ) * (n - 2 * k + 1 : ℕ) : ℚ) / (n - k : ℕ) := by
      rw [one_le_div (by exact_mod_cast (by omega : 0 < n - k))]
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hnat : 2 * (3 + c) + 1 + d - (3 + c) ≤
          (3 + c - 1) * (2 * (3 + c) + 1 + d - 2 * (3 + c) + 1) := by
        rw [show 2 * (3 + c) + 1 + d - (3 + c) = 4 + c + d by omega,
          show 3 + c - 1 = 2 + c by omega,
          show 2 * (3 + c) + 1 + d - 2 * (3 + c) + 1 = 2 + d by omega]; nlinarith
      exact_mod_cast hnat
    linarith

/-- The threshold `stahlQ0 n k` is always at least `1`. -/
theorem one_le_stahlQ0 (n k : ℕ) : 1 ≤ stahlQ0 n k := by
  rw [stahlQ0_def]
  split_ifs with h
  · have hfloor : (1 : ℤ) ≤ ⌊stahlQ0Rat n k⌋ :=
      Int.le_floor.mpr (by exact_mod_cast one_le_stahlQ0Rat h.1 h.2)
    omega
  · exact le_rfl

/-- For `2 ≤ k` and `2 * k + 1 ≤ n`, `(stahlQ0 n k : ℤ)` equals `⌊stahlQ0Rat n k⌋`. -/
theorem coe_stahlQ0_eq_floor {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (stahlQ0 n k : ℤ) = ⌊stahlQ0Rat n k⌋ := by
  simp only [stahlQ0_def, hk, hn, and_self, ↓reduceIte]
  have hfloor : (1 : ℤ) ≤ ⌊stahlQ0Rat n k⌋ :=
    Int.le_floor.mpr (by exact_mod_cast one_le_stahlQ0Rat hk hn)
  exact Int.toNat_of_nonneg (by omega)

end ThresholdDefs

/-! ### 2. Large-Multiplicity Step Inequality -/

section LargeMultiplicity

private def kneserStarFamily {α : Type*} [Fintype α] [DecidableEq α] (i : α) (k : ℕ) :
    Finset (Finset α) :=
  (Finset.univ.powersetCard k).filter (fun F ↦ i ∈ F)

private lemma mem_kneserStarFamily {α : Type*} [Fintype α] [DecidableEq α]
    {i : α} {k : ℕ} {F : Finset α} : F ∈ kneserStarFamily i k ↔ F.card = k ∧ i ∈ F := by
  rw [kneserStarFamily, Finset.mem_filter, Finset.mem_powersetCard]; simp

private lemma card_kneserStarFamily {α : Type*} [Fintype α] [DecidableEq α] (i : α) {k : ℕ}
    (hk : 1 ≤ k) : (kneserStarFamily i k).card = (Fintype.card α - 1).choose (k - 1) := by
  have hbij : (kneserStarFamily i k).card =
      (((Finset.univ : Finset α).erase i).powersetCard (k - 1)).card := by
    refine Finset.card_nbij' (·.erase i) (insert i) ?_ ?_ ?_ ?_
    · intro F hF; rw [Finset.mem_coe, mem_kneserStarFamily] at hF
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨fun z hz ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1, Finset.mem_univ z⟩,
        by rw [Finset.card_erase_of_mem hF.2, hF.1]⟩
    · intro G hG; rw [Finset.mem_coe, Finset.mem_powersetCard] at hG
      have hiG : i ∉ G := fun h ↦ (Finset.mem_erase.mp (hG.1 h)).1 rfl
      rw [Finset.mem_coe, mem_kneserStarFamily]
      exact ⟨by rw [Finset.card_insert_of_notMem hiG, hG.2]; omega, Finset.mem_insert_self i G⟩
    · intro F hF; rw [Finset.mem_coe, mem_kneserStarFamily] at hF; exact Finset.insert_erase hF.2
    · intro G hG; rw [Finset.mem_coe, Finset.mem_powersetCard] at hG
      exact Finset.erase_insert fun h ↦ (Finset.mem_erase.mp (hG.1 h)).1 rfl
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ]

private lemma card_starFamily_inter_starFamily {n k : ℕ} (hk : 2 ≤ k) {i j : Fin n} (hij : i ≠ j) :
    (kneserStarFamily i k ∩ kneserStarFamily j k).card = (n - 2).choose (k - 2) := by
  have hij' : j ≠ i := hij.symm
  have hbij : (kneserStarFamily i k ∩ kneserStarFamily j k).card =
      ((((Finset.univ : Finset (Fin n)).erase i).erase j).powersetCard (k - 2)).card := by
    refine Finset.card_nbij' (fun F ↦ (F.erase i).erase j) (fun G ↦ insert i (insert j G))
      ?_ ?_ ?_ ?_
    · intro F hF
      rw [Finset.mem_coe, Finset.mem_inter, mem_kneserStarFamily, mem_kneserStarFamily] at hF
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨fun z hz ↦ ?_, by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij', hF.2.2⟩),
          Finset.card_erase_of_mem hF.1.2, hF.1.1]; rfl⟩
      obtain ⟨hzj, hzi⟩ := Finset.mem_erase.mp hz
      exact Finset.mem_erase.mpr
        ⟨hzj, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzi).1, Finset.mem_univ z⟩⟩
    · intro G hG; rw [Finset.mem_coe, Finset.mem_powersetCard] at hG
      have hjG : j ∉ G := fun h ↦ (Finset.mem_erase.mp (hG.1 h)).1 rfl
      have hi_ins : i ∉ insert j G := fun h ↦ (Finset.mem_insert.mp h).elim hij fun h' ↦
        (Finset.mem_erase.mp (Finset.erase_subset _ _ (hG.1 h'))).1 rfl
      have hcard : (insert i (insert j G)).card = k := by
        rw [Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem hjG, hG.2]; omega
      rw [Finset.mem_coe, Finset.mem_inter, mem_kneserStarFamily, mem_kneserStarFamily]
      exact ⟨⟨hcard, Finset.mem_insert_self _ _⟩,
        ⟨hcard, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩
    · intro F hF; dsimp only
      rw [Finset.mem_coe, Finset.mem_inter, mem_kneserStarFamily, mem_kneserStarFamily] at hF
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hij', hF.2.2⟩), Finset.insert_erase hF.1.2]
    · intro G hG; dsimp only; rw [Finset.mem_coe, Finset.mem_powersetCard] at hG
      have hjG : j ∉ G := fun h ↦ (Finset.mem_erase.mp (hG.1 h)).1 rfl
      have hi_ins : i ∉ insert j G := fun h ↦ (Finset.mem_insert.mp h).elim hij fun h' ↦
        (Finset.mem_erase.mp (Finset.erase_subset _ _ (hG.1 h'))).1 rfl
      rw [Finset.erase_insert hi_ins, Finset.erase_insert hjG]
  rw [hbij, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij', Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; rfl

private lemma card_inter_starFamily_le_of_isStarFamily {n k x b : ℕ} (hk : 2 ≤ k)
    (C : (kneserGraph (Fin n) k).MultiColoring (Fin x) b) (i : Fin n) (a : Fin x)
    (hstar : Set.IsStarFamily (kneserColorClassFamily C a : Set (Finset (Fin n))))
    (hsmall : kneserColorClassFamily C a ⊆ kneserStarFamily i k →
      (kneserColorClassFamily C a).card ≤ (n - 2).choose (k - 2)) :
    (kneserColorClassFamily C a ∩ kneserStarFamily i k).card ≤ (n - 2).choose (k - 2) := by
  by_cases hsub : kneserColorClassFamily C a ⊆ kneserStarFamily i k
  · rw [Finset.inter_eq_left.mpr hsub]; exact hsmall hsub
  · obtain ⟨j, hj⟩ := Set.isStarFamily_iff.mp hstar
    have hij : i ≠ j := by
      rintro rfl
      exact hsub fun F hF ↦ mem_kneserStarFamily.mpr ⟨sized_kneserColorClassFamily C a hF, hj hF⟩
    have hsub2 : kneserColorClassFamily C a ∩ kneserStarFamily i k ⊆
        kneserStarFamily i k ∩ kneserStarFamily j k := fun F hF ↦ by
      obtain ⟨hFa, hFi⟩ := Finset.mem_inter.mp hF
      exact Finset.mem_inter.mpr ⟨hFi,
        mem_kneserStarFamily.mpr ⟨sized_kneserColorClassFamily C a hFa, hj hFa⟩⟩
    exact (Finset.card_le_card hsub2).trans_eq (card_starFamily_inter_starFamily hk hij)

private lemma card_inter_starFamily_le_of_not_isStarFamily {n k x b : ℕ} (hk : 2 ≤ k)
    (hn : 2 * k + 1 ≤ n) (C : (kneserGraph (Fin n) k).MultiColoring (Fin x) b) (i : Fin n)
    (a : Fin x)
    (hnot : ¬ Set.IsStarFamily (kneserColorClassFamily C a : Set (Finset (Fin n)))) :
    (kneserColorClassFamily C a ∩ kneserStarFamily i k).card ≤
      (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) := by
  have hnot_sub : ¬ (kneserColorClassFamily C a ⊆ kneserStarFamily i k) := fun hsub ↦
    hnot (Set.isStarFamily_iff.mpr ⟨i, fun F hF ↦ (mem_kneserStarFamily.mp (hsub hF)).2⟩)
  obtain ⟨E, hE, hEi_fam⟩ := Finset.not_subset.mp hnot_sub
  have hE_card : E.card = k := sized_kneserColorClassFamily C a hE
  have hiE : i ∉ E := fun hi ↦ hEi_fam (mem_kneserStarFamily.mpr ⟨hE_card, hi⟩)
  let D : Finset (Finset (Fin n)) := (kneserStarFamily i k).filter (fun F ↦ Disjoint F E)
  have hdisj : Disjoint (kneserColorClassFamily C a ∩ kneserStarFamily i k) D :=
    Finset.disjoint_left.mpr fun _ hF₁ hF₂ ↦
      intersecting_kneserColorClassFamily (by omega) C a
        (Finset.mem_inter.mp hF₁).1 hE (Finset.mem_filter.mp hF₂).2
  have hunion_sub : (kneserColorClassFamily C a ∩ kneserStarFamily i k) ∪ D ⊆
      kneserStarFamily i k :=
    Finset.union_subset Finset.inter_subset_right (Finset.filter_subset _ _)
  have hcard_D : D.card = (n - k - 1).choose (k - 1) := by
    have hbij : D.card =
        ((((Finset.univ : Finset (Fin n)).erase i) \ E).powersetCard (k - 1)).card := by
      refine Finset.card_nbij' (·.erase i) (insert i) ?_ ?_ ?_ ?_
      · intro F hF; rw [Finset.mem_coe] at hF
        obtain ⟨hFi, hFE⟩ := Finset.mem_filter.mp hF
        obtain ⟨hFk, hiF⟩ := mem_kneserStarFamily.mp hFi
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨fun z hz ↦ ?_, by rw [Finset.card_erase_of_mem hiF, hFk]⟩
        obtain ⟨hzi, hzF⟩ := Finset.mem_erase.mp hz
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzi, Finset.mem_univ z⟩,
          Finset.disjoint_left.mp hFE hzF⟩
      · intro G hG; rw [Finset.mem_coe, Finset.mem_powersetCard] at hG
        have hiG : i ∉ G := fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hG.1 h)).1).1 rfl
        have hGE : Disjoint G E :=
          Finset.disjoint_left.mpr fun z hzG hzE ↦ (Finset.mem_sdiff.mp (hG.1 hzG)).2 hzE
        rw [Finset.mem_coe]
        exact Finset.mem_filter.mpr ⟨mem_kneserStarFamily.mpr
          ⟨by rw [Finset.card_insert_of_notMem hiG, hG.2]; omega, Finset.mem_insert_self i G⟩,
          Finset.disjoint_insert_left.mpr ⟨hiE, hGE⟩⟩
      · intro F hF; rw [Finset.mem_coe] at hF
        exact Finset.insert_erase (mem_kneserStarFamily.mp (Finset.mem_filter.mp hF).1).2
      · intro G hG; rw [Finset.mem_coe, Finset.mem_powersetCard] at hG
        exact Finset.erase_insert fun h ↦
          (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hG.1 h)).1).1 rfl
    have hE_sub : E ⊆ (Finset.univ : Finset (Fin n)).erase i := fun z hz ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hiE (h ▸ hz), Finset.mem_univ z⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hE_sub,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, hE_card,
      show n - 1 - k = n - k - 1 by omega]
  have htot := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj, hcard_D, card_kneserStarFamily i (by omega),
    Fintype.card_fin] at htot; omega

private lemma sum_card_inter_starFamily {n k x b : ℕ} (hk : 1 ≤ k)
    (C : (kneserGraph (Fin n) k).MultiColoring (Fin x) b) (i : Fin n) :
    ∑ a : Fin x, (kneserColorClassFamily C a ∩ kneserStarFamily i k).card =
      b * (n - 1).choose (k - 1) := by
  calc ∑ a : Fin x, (kneserColorClassFamily C a ∩ kneserStarFamily i k).card
      = ∑ a : Fin x, ∑ F ∈ kneserStarFamily i k,
          if F ∈ kneserColorClassFamily C a then 1 else 0 :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    _ = ∑ F ∈ kneserStarFamily i k, ∑ a : Fin x,
          if F ∈ kneserColorClassFamily C a then 1 else 0 := Finset.sum_comm
    _ = ∑ _F ∈ kneserStarFamily i k, b := Finset.sum_congr rfl fun F hF ↦ by
        have hFk : F.card = k := (mem_kneserStarFamily.mp hF).1
        have hiff : ∀ a : Fin x, F ∈ kneserColorClassFamily C a ↔ a ∈ C ⟨F, hFk⟩ := fun a ↦ by
          rw [mem_kneserColorClassFamily]; exact ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨hFk, ha⟩⟩
        simp_rw [hiff]; rw [← Finset.card_filter, Finset.filter_univ_mem, C.card_apply]
    _ = b * (n - 1).choose (k - 1) := by
        rw [Finset.sum_const, card_kneserStarFamily i hk, Fintype.card_fin, Nat.nsmul_eq_mul,
          Nat.mul_comm]

private lemma multiColorable_of_subset_finset {V α : Type*} {G : SimpleGraph V} {k : ℕ}
    (C : G.MultiColoring α k) (U : Finset α) (hU : ∀ v, C v ⊆ U) :
    G.MultiColorable U.card k := by
  classical
  let S (v : V) : Finset U := U.attach.filter (fun u ↦ u.1 ∈ C v)
  have hmap (v : V) : (S v).map (Function.Embedding.subtype _) = C v := by
    ext a
    simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨_, _, ha, heq⟩ ↦ heq ▸ ha, fun ha ↦ ⟨a, hU v ha, ha, rfl⟩⟩
  let CU : G.MultiColoring U k :=
    { colorSet := S
      card_colorSet := fun v ↦ by
        rw [← Finset.card_map (Function.Embedding.subtype _), hmap, C.card_apply]
      disjoint_of_adj := fun hadj ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_attach, true_and] at hu₁ hu₂
        exact Finset.disjoint_left.mp (C.disjoint hadj) hu₁ hu₂ }
  exact ⟨Fintype.card_coe U ▸ MultiColoring.recolorOfEquiv (Fintype.equivFin U) CU⟩

private lemma exists_large_star_colorClass_centered {n k q r x : ℕ} (hk : 2 ≤ k)
    (hn : 2 * k + 1 ≤ n) (hq : stahlQ0 n k + 1 ≤ q) (hr : r ≤ k - 1) (hx : x ≤ q * n - 2 * r)
    (C : (kneserGraph (Fin n) k).MultiColoring (Fin x) (q * k - r)) (i : Fin n) :
    ∃ a : Fin x, kneserColorClassFamily C a ⊆ kneserStarFamily i k ∧
      (n - 2).choose (k - 2) < (kneserColorClassFamily C a).card := by
  by_contra! hsmall
  have hq1 : 1 ≤ q := by have := one_le_stahlQ0 n k; omega
  let P : Fin x → Prop := fun a ↦
    Set.IsStarFamily (kneserColorClassFamily C a : Set (Finset (Fin n)))
  set S := Finset.univ.filter P
  set T := Finset.univ.filter (fun a ↦ ¬ P a)
  set s := S.card
  set y := x - s
  have hcard_tot : s + T.card = x := by
    simpa [s, S, T] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin x))) P
  have hT_card : T.card = y := by omega
  have hB_ge : k ≤ (n - k - 1).choose (k - 1) := le_choose_sub_k_sub_one (by omega) hn
  have hB_le_A2 : (n - k - 1).choose (k - 1) ≤ (n - 2).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  have hB_le_A1 : (n - k - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  have habs_n := mul_choose_pred_eq n k (by omega) (by omega)
  have habs_n1 := mul_choose_pred_eq (n - 1) (k - 1) (by omega) (by omega)
  rw [show n - 1 - 1 = n - 2 from rfl, show k - 1 - 1 = k - 2 from rfl] at habs_n1
  have hr_qk : r ≤ q * k := (hr.trans (by omega : k - 1 ≤ k)).trans (Nat.le_mul_of_pos_left k hq1)
  have h2r_qn : 2 * r ≤ q * n := by have := Nat.le_mul_of_pos_left n hq1; omega
  have hhm := choose_mul_le_add_hiltonMilner_of_multiColoring (by omega : 1 ≤ k) (by omega) C
  have hhm_k : n * (n - 1).choose (k - 1) * (q * k - r) ≤
      k * (s * (n - 1).choose (k - 1) +
        y * ((n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1)) := by
    rw [show n * (n - 1).choose (k - 1) * (q * k - r) = n.choose k * (q * k - r) * k by
      rw [habs_n]; ring, mul_comm k]
    exact Nat.mul_le_mul_right k hhm
  set A₁ : ℚ := ((n - 1).choose (k - 1) : ℚ)
  set A₂ : ℚ := ((n - 2).choose (k - 1) : ℚ)
  set B : ℚ := ((n - k - 1).choose (k - 1) : ℚ)
  set C₂ : ℚ := ((n - 2).choose (k - 2) : ℚ)
  have hxy_rat : (s : ℚ) + (y : ℚ) ≤ (q : ℚ) * n - 2 * r := by
    have hqcast : ((s + y : ℕ) : ℚ) ≤ ((q * n - 2 * r : ℕ) : ℚ) := by
      exact_mod_cast (show s + y ≤ q * n - 2 * r by omega)
    simpa [Nat.cast_sub h2r_qn] using hqcast
  have heq1 : (k : ℚ) * y * (B - 1) ≤ (r : ℚ) * (n - 2 * k : ℕ) * A₁ := by
    have hhm_q : (n : ℚ) * A₁ * ((q : ℚ) * k - r) ≤
        (k : ℚ) * ((s : ℚ) * A₁ + (y : ℚ) * (A₁ - B + 1)) := by
      have hcast : ((n * (n - 1).choose (k - 1) * (q * k - r) : ℕ) : ℚ) ≤
          ((k * (s * (n - 1).choose (k - 1) +
            y * ((n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1)) : ℕ) : ℚ) := by
        exact_mod_cast hhm_k
      simpa [A₁, B, Nat.cast_sub hr_qk, Nat.cast_sub hB_le_A1] using hcast
    have hstep : (k : ℚ) * (((s : ℚ) + y) * A₁) ≤ (k : ℚ) * (((q : ℚ) * n - 2 * r) * A₁) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxy_rat (by positivity)) (by positivity)
    rw [show ((n - 2 * k : ℕ) : ℚ) = (n : ℚ) - 2 * k by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl]
    linarith
  have hsum_inter : (q * k - r) * (n - 1).choose (k - 1) ≤
      s * (n - 2).choose (k - 2) + y * ((n - 1).choose (k - 1) - (n - k - 1).choose (k - 1)) := by
    rw [← sum_card_inter_starFamily (by omega : 1 ≤ k) C i,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ P]
    refine Nat.add_le_add ?_ ?_
    · refine (Finset.sum_le_sum fun a ha ↦ card_inter_starFamily_le_of_isStarFamily hk C i a
        (Finset.mem_filter.mp ha).2 (hsmall a)).trans_eq ?_
      rw [Finset.sum_const, Nat.nsmul_eq_mul]
    · refine (Finset.sum_le_sum fun a ha ↦ card_inter_starFamily_le_of_not_isStarFamily hk hn C i a
        (Finset.mem_filter.mp ha).2).trans_eq ?_
      rw [Finset.sum_const, Nat.nsmul_eq_mul, hT_card]
  have hpascal_q : A₁ = C₂ + A₂ := by
    dsimp only [A₁, C₂, A₂]; exact_mod_cast choose_pred_split n k hk (by omega)
  have habs_n1_q : ((n - 1 : ℕ) : ℚ) * C₂ = ((k - 1 : ℕ) : ℚ) * A₁ := by
    dsimp only [C₂, A₁]; rw [mul_comm ((k - 1 : ℕ) : ℚ)]; exact_mod_cast habs_n1
  have heq2 : ((q : ℚ) * (n - k : ℕ) - (r : ℚ) * (n - 2 * k + 1 : ℕ)) * C₂ ≤
      (k - 1 : ℕ) * (y : ℚ) * (A₂ - B) := by
    have hsum_q : ((q : ℚ) * k - r) * A₁ ≤ (s : ℚ) * C₂ + (y : ℚ) * (A₁ - B) := by
      have hcast : (((q * k - r) * (n - 1).choose (k - 1) : ℕ) : ℚ) ≤
          ((s * (n - 2).choose (k - 2) +
            y * ((n - 1).choose (k - 1) - (n - k - 1).choose (k - 1)) : ℕ) : ℚ) := by
        exact_mod_cast hsum_inter
      simpa [A₁, C₂, B, Nat.cast_sub hr_qk, Nat.cast_sub hB_le_A1] using hcast
    have hstep1 : ((q : ℚ) * k - r) * A₁ ≤ ((q : ℚ) * n - 2 * r) * C₂ + (y : ℚ) * (A₂ - B) := by
      linarith [mul_le_mul_of_nonneg_right hxy_rat (by positivity : (0 : ℚ) ≤ C₂),
        show (y : ℚ) * (A₁ - B) = (y : ℚ) * C₂ + (y : ℚ) * (A₂ - B) by rw [hpascal_q]; ring]
    have hstep2 := mul_le_mul_of_nonneg_left hstep1 (by positivity : (0 : ℚ) ≤ (k - 1 : ℕ))
    have hlhs : ((k - 1 : ℕ) : ℚ) * (((q : ℚ) * k - r) * A₁) =
        ((q : ℚ) * k - r) * ((n - 1 : ℕ) : ℚ) * C₂ := by
      rw [mul_assoc ((q : ℚ) * k - r), habs_n1_q]; ring
    rw [show ((n - k : ℕ) : ℚ) = (n : ℚ) - k by rw [Nat.cast_sub (by omega)],
      show ((n - 2 * k + 1 : ℕ) : ℚ) = (n : ℚ) - 2 * k + 1 by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; rfl,
      show ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 by rw [Nat.cast_sub (by omega)]; simp]
    rw [hlhs, show ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 by rw [Nat.cast_sub (by omega)]; simp,
      show ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 by rw [Nat.cast_sub (by omega)]; simp] at hstep2
    linarith
  have hB1_pos : (0 : ℚ) < B - 1 := by
    have : (2 : ℚ) ≤ B := by dsimp only [B]; exact_mod_cast (hk.trans hB_ge)
    linarith
  have hk_pos : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hC2_pos : (0 : ℚ) < C₂ := by
    dsimp only [C₂]; exact_mod_cast Nat.choose_pos (n := n - 2) (k := k - 2) (by omega)
  have hA2B_nn : (0 : ℚ) ≤ A₂ - B :=
    sub_nonneg.mpr (by dsimp only [A₂, B]; exact_mod_cast hB_le_A2)
  have hcomb : (((q : ℚ) * (n - k : ℕ) - (r : ℚ) * (n - 2 * k + 1 : ℕ)) *
      ((k : ℚ) * (B - 1))) * C₂ ≤
      ((r : ℚ) * (n - 2 * k : ℕ) * (n - 1 : ℕ) * (A₂ - B)) * C₂ := by
    calc (((q : ℚ) * (n - k : ℕ) - (r : ℚ) * (n - 2 * k + 1 : ℕ)) * ((k : ℚ) * (B - 1))) * C₂
        = (((q : ℚ) * (n - k : ℕ) - (r : ℚ) * (n - 2 * k + 1 : ℕ)) * C₂) *
            ((k : ℚ) * (B - 1)) := by ring
      _ ≤ ((k - 1 : ℕ) * (y : ℚ) * (A₂ - B)) * ((k : ℚ) * (B - 1)) :=
          mul_le_mul_of_nonneg_right heq2 (by positivity)
      _ = ((k - 1 : ℕ) * (A₂ - B)) * ((k : ℚ) * y * (B - 1)) := by ring
      _ ≤ ((k - 1 : ℕ) * (A₂ - B)) * ((r : ℚ) * (n - 2 * k : ℕ) * A₁) :=
          mul_le_mul_of_nonneg_left heq1 (by positivity)
      _ = (r : ℚ) * (n - 2 * k : ℕ) * (((k - 1 : ℕ) : ℚ) * A₁) * (A₂ - B) := by ring
      _ = ((r : ℚ) * (n - 2 * k : ℕ) * (n - 1 : ℕ) * (A₂ - B)) * C₂ := by rw [← habs_n1_q]; ring
  have hcomb' := le_of_mul_le_mul_right hcomb hC2_pos
  have hr_le_k1 : (r : ℚ) ≤ (k - 1 : ℕ) := by exact_mod_cast hr
  have hcomb_k1 : (q : ℚ) * ((k : ℚ) * (n - k : ℕ) * (B - 1)) ≤
      ((k - 1 : ℕ) * (n - 2 * k + 1 : ℕ)) * ((k : ℚ) * (B - 1)) +
        (k - 1 : ℕ) * (n - 2 * k : ℕ) * (n - 1 : ℕ) * (A₂ - B) := by
    linarith [mul_le_mul_of_nonneg_right hr_le_k1
        (by positivity : 0 ≤ (n - 2 * k + 1 : ℕ) * ((k : ℚ) * (B - 1))),
      mul_le_mul_of_nonneg_right hr_le_k1
        (by positivity : 0 ≤ (n - 2 * k : ℕ) * (n - 1 : ℕ) * (A₂ - B))]
  have hnk_pos : (0 : ℚ) < (n - k : ℕ) := by exact_mod_cast (by omega : 0 < n - k)
  have hq_le : (q : ℚ) ≤ stahlQ0Rat n k := by
    rw [stahlQ0Rat_def,
      show (((n - k - 1).choose (k - 1) - 1 : ℕ) : ℚ) = B - 1 by
        dsimp only [B]; rw [Nat.cast_sub (by omega : 1 ≤ (n - k - 1).choose (k - 1))]; simp,
      show (((n - 2).choose (k - 1) - (n - k - 1).choose (k - 1) : ℕ) : ℚ) = A₂ - B by
        dsimp only [A₂, B]; rw [Nat.cast_sub hB_le_A2]]
    rw [← le_div_iff₀ (by positivity : (0 : ℚ) < (k : ℚ) * (n - k : ℕ) * (B - 1))] at hcomb_k1
    exact hcomb_k1.trans_eq (by field_simp)
  have hlt_succ := Int.lt_floor_add_one (stahlQ0Rat n k)
  rw [← coe_stahlQ0_eq_floor hk hn] at hlt_succ; push_cast at hlt_succ
  linarith [show (stahlQ0 n k : ℚ) + 1 ≤ (q : ℚ) by exact_mod_cast hq]

/-- For `2 ≤ k`, `2 * k + 1 ≤ n`, `stahlQ0 n k + 1 ≤ q`, and `r ≤ k - 1`, increasing `q - 1` to
`q` increases `(kneserGraph (Fin n) k).multiChromaticNumber` by at least `n`. -/
theorem add_le_multiChromaticNumber_kneserGraph_of_stahlQ0_lt {n k q r : ℕ}
    (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (hq : stahlQ0 n k + 1 ≤ q) (hr : r ≤ k - 1) :
    n + (kneserGraph (Fin n) k).multiChromaticNumber ((q - 1) * k - r) ≤
      (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) := by
  have hq1 : 1 ≤ q := by have := one_le_stahlQ0 n k; omega
  set x := (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r)
  have hx : x ≤ q * n - 2 * r := multiChromaticNumber_kneserGraph_le (by omega) (by omega) hq1 hr
  obtain ⟨C⟩ := (kneserGraph (Fin n) k).multiChromaticNumber_spec (q * k - r)
  choose f hf_sub hf_gt using exists_large_star_colorClass_centered hk hn hq hr hx C
  have hf_inj : Function.Injective f := fun i₁ i₂ hfi ↦ by
    by_contra hne
    have hsub : kneserColorClassFamily C (f i₁) ⊆
        kneserStarFamily i₁ k ∩ kneserStarFamily i₂ k := fun F hF ↦
      Finset.mem_inter.mpr ⟨hf_sub i₁ hF, hf_sub i₂ (hfi ▸ hF)⟩
    exact absurd (hf_gt i₁)
      (not_lt_of_ge ((Finset.card_le_card hsub).trans_eq (card_starFamily_inter_starFamily hk hne)))
  let R : Finset (Fin x) := Finset.univ.image f
  have hR_card : R.card = n := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hn_le_x : n ≤ x := by have := R.card_le_univ; rwa [hR_card, Fintype.card_fin] at this
  have hsdiff_ge : ∀ S : {s : Finset (Fin n) // s.card = k},
      (q - 1) * k - r ≤ (C S \ R).card := fun S ↦ by
    have hinter_sub : C S ∩ R ⊆ S.1.image f := fun a ha ↦ by
      obtain ⟨haC, haR⟩ := Finset.mem_inter.mp ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp haR
      exact Finset.mem_image_of_mem f
        (mem_kneserStarFamily.mp (hf_sub i (mem_kneserColorClassFamily.mpr ⟨S.2, haC⟩))).2
    have hinter_le : (C S ∩ R).card ≤ k :=
      (Finset.card_le_card hinter_sub).trans (Finset.card_image_le.trans_eq S.2)
    have hunion : (C S \ R).card + (C S ∩ R).card = q * k - r := by
      rw [Finset.card_sdiff_add_card_inter, C.card_apply]
    have hsub_k : (q - 1) * k = q * k - k := by rw [Nat.sub_mul, one_mul]
    omega
  choose T hT_sub hT_card using fun S ↦ Finset.exists_subset_card_eq (hsdiff_ge S)
  let C' := C.ofSubset T (fun S ↦ (hT_sub S).trans Finset.sdiff_subset) hT_card
  let U : Finset (Fin x) := Finset.univ \ R
  have hU_card : U.card = x - n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin,
      hR_card]
  have hle : (kneserGraph (Fin n) k).multiChromaticNumber ((q - 1) * k - r) ≤ x - n :=
    multiChromaticNumber_le <| hU_card ▸ multiColorable_of_subset_finset C' U fun S a ha ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, (Finset.mem_sdiff.mp (hT_sub S ha)).2⟩
  omega

/-- Existential form of the large-multiplicity Kneser step inequality: for all `2 ≤ k` and
`2 * k + 1 ≤ n`, there exists `q₀ : ℕ` such that for all `q₀ + 1 ≤ q` and `r ≤ k - 1`,
`n + (kneserGraph (Fin n) k).multiChromaticNumber ((q - 1) * k - r) ≤
(kneserGraph (Fin n) k).multiChromaticNumber (q * k - r)`. -/
theorem exists_q0_add_le_multiChromaticNumber_kneserGraph {n k : ℕ}
    (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    ∃ q₀ : ℕ, ∀ ⦃q r : ℕ⦄, q₀ + 1 ≤ q → r ≤ k - 1 →
      n + (kneserGraph (Fin n) k).multiChromaticNumber ((q - 1) * k - r) ≤
        (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) :=
  ⟨stahlQ0 n k, fun _ _ hq hr ↦ add_le_multiChromaticNumber_kneserGraph_of_stahlQ0_lt hk hn hq hr⟩

end LargeMultiplicity

/-! ### 3. Hilton–Milner Ratio Estimate and Large-Ground-Set Step Inequality -/

section LargeGroundSet

private lemma choose_div_choose_eq_prod {a b m : ℕ} (ha : m ≤ a) (hb : m ≤ b) :
    (a.choose m : ℚ) / (b.choose m : ℚ) =
      ∏ i ∈ Finset.range m, ((a - i : ℕ) : ℚ) / ((b - i : ℕ) : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih (by omega) (by omega)]
    have ha_q : (a.choose (m + 1) : ℚ) * (m + 1 : ℕ) = (a.choose m : ℚ) * (a - m : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq a m
    have hb_q : (b.choose (m + 1) : ℚ) * (m + 1 : ℕ) = (b.choose m : ℚ) * (b - m : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq b m
    have hbm_ne : (b.choose m : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : m ≤ b)).ne'
    have hbm1_ne : (b.choose (m + 1) : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hb).ne'
    have hsub_ne : ((b - m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : b - m ≠ 0)
    rw [div_mul_div_comm, div_eq_div_iff hbm1_ne (mul_ne_zero hbm_ne hsub_ne)]
    calc (a.choose (m + 1) : ℚ) * ((b.choose m : ℚ) * (b - m : ℕ))
        = (a.choose (m + 1) : ℚ) * ((b.choose (m + 1) : ℚ) * (m + 1 : ℕ)) := by rw [hb_q]
      _ = ((a.choose (m + 1) : ℚ) * (m + 1 : ℕ)) * (b.choose (m + 1) : ℚ) := by ring
      _ = (a.choose m : ℚ) * (a - m : ℕ) * (b.choose (m + 1) : ℚ) := by rw [ha_q]

private lemma one_sub_mul_le_one_sub_pow_rat {t : ℚ} (ht1 : t ≤ 1) (m : ℕ) :
    1 - (m : ℚ) * t ≤ (1 - t) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hstep : (1 - (m : ℚ) * t) * (1 - t) ≤ (1 - t) ^ m * (1 - t) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (m : ℚ) * t ^ 2 := by positivity
    linarith [show (1 - (m : ℚ) * t) * (1 - t) = 1 - ((m : ℚ) + 1) * t + (m : ℚ) * t ^ 2 by ring]

private lemma inv_choose_lt_two_mul_sub_two_div {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    1 / ((n - 1).choose (k - 1) : ℚ) <
      (2 * k - 2 : ℕ) / ((k : ℚ) * (n - 2 * k + 2 : ℕ)) := by
  induction k, hk using Nat.le_induction generalizing n with
  | base =>
    rw [show 2 - 1 = 1 from rfl, Nat.choose_one_right, show 2 * 2 - 2 = 2 from rfl]
    have hn1 : (0 : ℚ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hn2 : (0 : ℚ) < (n - 2 * 2 + 2 : ℕ) := by exact_mod_cast (by omega : 0 < n - 2 * 2 + 2)
    rw [div_lt_div_iff₀ hn1 (by positivity)]
    exact_mod_cast (show 1 * (2 * (n - 2 * 2 + 2)) < 2 * (n - 1) by omega)
  | succ k hk ih =>
    have ih_n := ih (n := n) (by omega)
    have hstep_nat : (n - 1).choose k * k = (n - 1).choose (k - 1) * (n - k) := by
      have h := Nat.choose_succ_right_eq (n - 1) (k - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ k), show n - 1 - (k - 1) = n - k by omega] at h
    have hstep_q : ((n - 1).choose k : ℚ) * k = ((n - 1).choose (k - 1) : ℚ) * (n - k : ℕ) := by
      exact_mod_cast hstep_nat
    have hch_pos : (0 : ℚ) < ((n - 1).choose (k - 1) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
    have hchk_pos : (0 : ℚ) < ((n - 1).choose k : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ n - 1)
    have hk_pos : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
    have hnk_pos : (0 : ℚ) < (n - k : ℕ) := by exact_mod_cast (by omega : 0 < n - k)
    have hid : 1 / ((n - 1).choose k : ℚ) =
        ((k : ℚ) / (n - k : ℕ)) * (1 / ((n - 1).choose (k - 1) : ℚ)) := by
      field_simp; linarith [hstep_q]
    rw [show k + 1 - 1 = k from rfl, hid]
    refine (mul_lt_mul_of_pos_left ih_n (by positivity)).trans_le ?_
    have hn2k2_pos : (0 : ℚ) < (n - 2 * k + 2 : ℕ) := by
      exact_mod_cast (by omega : 0 < n - 2 * k + 2)
    have hn2k_pos : (0 : ℚ) < (n - 2 * (k + 1) + 2 : ℕ) := by
      exact_mod_cast (by omega : 0 < n - 2 * (k + 1) + 2)
    have hsimp : ((k : ℚ) / (n - k : ℕ)) * ((2 * k - 2 : ℕ) / ((k : ℚ) * (n - 2 * k + 2 : ℕ))) =
        (2 * k - 2 : ℕ) / ((n - k : ℕ) * (n - 2 * k + 2 : ℕ)) := by field_simp
    rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 2 * (2 + d) - 2 = 2 + 2 * d by omega,
      show 2 * (2 + d + 1) - 2 = 4 + 2 * d by omega,
      show 2 * (2 + d + 1) + 1 + m - 2 * (2 + d + 1) + 2 = 3 + m by omega,
      show 2 * (2 + d + 1) + 1 + m - (2 + d) = 5 + d + m by omega,
      show 2 * (2 + d + 1) + 1 + m - 2 * (2 + d) + 2 = 5 + m by omega]
    push_cast
    have hgap : 0 ≤ 82 + 46 * (d : ℚ) + 4 * (d : ℚ) ^ 2 + (34 + 16 * (d : ℚ)) * m +
        (4 + 2 * (d : ℚ)) * (m : ℚ) ^ 2 := by positivity
    linarith [show (4 + 2 * (d : ℚ)) * ((5 + d + m) * (5 + m)) -
        (2 + 2 * d) * (2 + d + 1) * (3 + m) =
        82 + 46 * d + 4 * d ^ 2 + (34 + 16 * d) * m + (4 + 2 * d) * m ^ 2 by ring]

/-- Rational Hilton–Milner ratio bound: for `2 ≤ k` and `stahlN0 k + 1 ≤ n`,
`(kneserHiltonMilnerBound n k : ℚ) / (kneserGraph (Fin n) k).indepNum <
(n : ℚ) / (k * (n - 2 * k + 2 : ℕ))`. -/
theorem kneserHiltonMilnerBound_div_indepNum_lt_rat {n k : ℕ} (hk : 2 ≤ k)
    (hn : stahlN0 k + 1 ≤ n) :
    (kneserHiltonMilnerBound n k : ℚ) / (kneserGraph (Fin n) k).indepNum <
      (n : ℚ) / ((k : ℚ) * (n - 2 * k + 2 : ℕ)) := by
  have hn2k : 2 * k + 3 ≤ n := by have := two_mul_add_two_le_stahlN0 hk; omega
  rw [indepNum_kneserGraph (by omega : 1 ≤ k) (by simpa using (by omega : 2 * k ≤ n)),
    Fintype.card_fin, kneserHiltonMilnerBound_def]
  have hB_le : (n - k - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  have hA_pos : (0 : ℚ) < ((n - 1).choose (k - 1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (n := n - 1) (k := k - 1) (by omega)
  have hsplit : (((n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 : ℕ) : ℚ) /
      ((n - 1).choose (k - 1) : ℚ) =
      1 - ((n - k - 1).choose (k - 1) : ℚ) / ((n - 1).choose (k - 1) : ℚ) +
        1 / ((n - 1).choose (k - 1) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_sub hB_le, Nat.cast_one]; field_simp
  rw [hsplit]
  have hpos_nk1 : (0 : ℚ) < (n - k + 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - k + 1)
  have hk_le : (k : ℚ) ≤ (n - k + 1 : ℕ) := by exact_mod_cast (by omega : k ≤ n - k + 1)
  have hprod_ge : (1 - (k : ℚ) / (n - k + 1 : ℕ)) ^ (k - 1) ≤
      ((n - k - 1).choose (k - 1) : ℚ) / ((n - 1).choose (k - 1) : ℚ) := by
    rw [choose_div_choose_eq_prod (by omega) (by omega)]
    calc (1 - (k : ℚ) / (n - k + 1 : ℕ)) ^ (k - 1)
        = ∏ _i ∈ Finset.range (k - 1), (1 - (k : ℚ) / (n - k + 1 : ℕ)) := by simp
      _ ≤ ∏ i ∈ Finset.range (k - 1), (((n - k - 1 - i : ℕ) : ℚ) / (n - 1 - i : ℕ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr ((div_le_one hpos_nk1).mpr hk_le))
            fun i hi ↦ ?_
          have hi' : i < k - 1 := Finset.mem_range.mp hi
          have h1 : (((n - k - 1 - i : ℕ) : ℚ) / (n - 1 - i : ℕ)) =
              1 - (k : ℚ) / (n - 1 - i : ℕ) := by
            have hpos : ((n - 1 - i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : n - 1 - i ≠ 0)
            have hsub_q : ((n - k - 1 - i : ℕ) : ℚ) + k = (n - 1 - i : ℕ) := by
              exact_mod_cast (show (n - k - 1 - i) + k = n - 1 - i by omega)
            field_simp; linarith
          rw [h1]
          exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) hpos_nk1
            (by exact_mod_cast (by omega : n - k + 1 ≤ n - 1 - i))) 1
  have hbern : 1 - 1 / (k : ℚ) ≤ (1 - (k : ℚ) / (n - k + 1 : ℕ)) ^ (k - 1) := by
    have hb := one_sub_mul_le_one_sub_pow_rat ((div_le_one hpos_nk1).mpr hk_le) (k - 1)
    refine (sub_le_sub_left ?_ 1).trans hb
    rw [← mul_div_assoc, div_le_div_iff₀ hpos_nk1 (by positivity)]
    have hnat : (k - 1) * k * k ≤ 1 * (n - k + 1) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [stahlN0_def] at hn
      have hlhs : (2 + d - 1) * (2 + d) * (2 + d) = (2 + d) ^ 3 - (2 + d) ^ 2 := by
        rw [show 2 + d - 1 = 1 + d by omega]; exact eq_tsub_of_add_eq (by ring)
      omega
    exact_mod_cast hnat
  have hinv := inv_choose_lt_two_mul_sub_two_div (n := n) hk (by omega)
  have hsum_eq : 1 / (k : ℚ) + (2 * k - 2 : ℕ) / ((k : ℚ) * (n - 2 * k + 2 : ℕ)) =
      (n : ℚ) / ((k : ℚ) * (n - 2 * k + 2 : ℕ)) := by
    have hk_ne : (k : ℚ) ≠ 0 := by positivity
    have hden_ne : ((n - 2 * k + 2 : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : n - 2 * k + 2 ≠ 0)
    have hadd_q : ((n - 2 * k + 2 : ℕ) : ℚ) + (2 * k - 2 : ℕ) = n := by
      exact_mod_cast (show (n - 2 * k + 2) + (2 * k - 2) = n by omega)
    field_simp; linarith
  linarith

/-- Real Hilton–Milner ratio bound: for `2 ≤ k` and `stahlN0 k + 1 ≤ n`,
`(kneserHiltonMilnerBound n k : ℝ) / (kneserGraph (Fin n) k).indepNum <
(n : ℝ) / (k * (n - 2 * k + 2 : ℕ))`. -/
theorem kneserHiltonMilnerBound_div_indepNum_lt_real {n k : ℕ} (hk : 2 ≤ k)
    (hn : stahlN0 k + 1 ≤ n) :
    (kneserHiltonMilnerBound n k : ℝ) / (kneserGraph (Fin n) k).indepNum <
      (n : ℝ) / ((k : ℝ) * (n - 2 * k + 2 : ℕ)) := by
  simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] using
    (Rat.cast_lt (K := ℝ)).mpr (kneserHiltonMilnerBound_div_indepNum_lt_rat hk hn)

private lemma add_le_multiChromaticNumber_kneserGraph_of_hiltonMilner_lt {n k q r : ℕ}
    (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (hq : 1 ≤ q) (hr : r ≤ k - 1)
    (hhm_lt : (kneserHiltonMilnerBound n k : ℚ) / (kneserGraph (Fin n) k).indepNum <
      (n : ℚ) / ((k : ℚ) * (n - 2 * k + 2 : ℕ))) :
    q + (kneserGraph (Fin (n - 1)) k).multiChromaticNumber (q * k - r) ≤
      (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) := by
  set b := q * k - r
  set x := (kneserGraph (Fin n) k).multiChromaticNumber b
  have hx : x ≤ q * n - 2 * r := multiChromaticNumber_kneserGraph_le (by omega) (by omega) hq hr
  obtain ⟨C⟩ := (kneserGraph (Fin n) k).multiChromaticNumber_spec b
  set s := (Finset.univ.filter (fun a : Fin x ↦
    Set.IsStarFamily (kneserColorClassFamily C a : Set (Finset (Fin n))))).card
  have hs_le_x : s ≤ x := by
    simpa [s] using (Finset.univ.filter (fun a : Fin x ↦
      Set.IsStarFamily (kneserColorClassFamily C a : Set (Finset (Fin n))))).card_le_univ
  have hstar_gt : (q - 1) * n < s := by
    by_contra! hs_le
    have hinc := choose_mul_le_add_hiltonMilner_of_multiColoring (by omega : 1 ≤ k) (by omega) C
    have habs := mul_choose_pred_eq n k (by omega) (by omega)
    have hinc_k : n * (n - 1).choose (k - 1) * b ≤
        k * (s * (n - 1).choose (k - 1) + (x - s) * kneserHiltonMilnerBound n k) := by
      rw [kneserHiltonMilnerBound_def,
        show n * (n - 1).choose (k - 1) * b = n.choose k * b * k by rw [habs]; ring, mul_comm k]
      exact Nat.mul_le_mul_right k hinc
    set α : ℚ := ((n - 1).choose (k - 1) : ℚ)
    set αs : ℚ := (kneserHiltonMilnerBound n k : ℚ)
    have hB_ge : k ≤ (n - k - 1).choose (k - 1) := le_choose_sub_k_sub_one (by omega) hn
    have hB_le : (n - k - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
      Nat.choose_le_choose (k - 1) (by omega)
    have hαs_le_α : αs ≤ α := by
      dsimp only [α, αs]; rw [kneserHiltonMilnerBound_def]
      exact_mod_cast (by omega : (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 ≤
        (n - 1).choose (k - 1))
    have hr_qk : r ≤ q * k := (hr.trans (by omega : k - 1 ≤ k)).trans (Nat.le_mul_of_pos_left k hq)
    have h2r_qn : 2 * r ≤ q * n := by have := Nat.le_mul_of_pos_left n hq; omega
    have hinc_q : (n : ℚ) * α * ((q : ℚ) * k - r) ≤
        (k : ℚ) * ((s : ℚ) * α + ((x : ℚ) - s) * αs) := by
      have hcast : ((n * (n - 1).choose (k - 1) * b : ℕ) : ℚ) ≤
          ((k * (s * (n - 1).choose (k - 1) +
            (x - s) * kneserHiltonMilnerBound n k) : ℕ) : ℚ) := by exact_mod_cast hinc_k
      simpa [b, α, αs, Nat.cast_sub hr_qk, Nat.cast_sub hs_le_x] using hcast
    have hx_q : (x : ℚ) ≤ (q : ℚ) * n - 2 * r := by
      have hcast : (x : ℚ) ≤ ((q * n - 2 * r : ℕ) : ℚ) := by exact_mod_cast hx
      simpa [Nat.cast_sub h2r_qn] using hcast
    have hs_q : (s : ℚ) ≤ ((q : ℚ) - 1) * n := by
      have hcast : (s : ℚ) ≤ (((q - 1) * n : ℕ) : ℚ) := by exact_mod_cast hs_le
      simpa [Nat.cast_sub hq] using hcast
    have hstep1 : (s : ℚ) * α + ((x : ℚ) - s) * αs ≤
        ((q : ℚ) - 1) * n * α + ((n : ℚ) - 2 * r) * αs := by
      linarith [mul_le_mul_of_nonneg_right hx_q (by positivity : 0 ≤ αs),
        mul_le_mul_of_nonneg_right hs_q (sub_nonneg.mpr hαs_le_α)]
    have hstep2 : (n : ℚ) * ((k : ℚ) - r) * α ≤ (k : ℚ) * ((n : ℚ) - 2 * r) * αs := by
      linarith [mul_le_mul_of_nonneg_left hstep1 (by positivity : (0 : ℚ) ≤ k)]
    have hα_pos : (0 : ℚ) < α := by
      dsimp only [α]; exact_mod_cast Nat.choose_pos (n := n - 1) (k := k - 1) (by omega)
    have hn2r_pos : (0 : ℚ) < (n : ℚ) - 2 * r := by
      have hcast : (2 * (r : ℚ)) < (n : ℚ) := by exact_mod_cast (by omega : 2 * r < n)
      linarith
    have hn2k2_pos : (0 : ℚ) < (n - 2 * k + 2 : ℕ) := by
      exact_mod_cast (by omega : 0 < n - 2 * k + 2)
    have hge1 : (n : ℚ) * ((k : ℚ) - r) / ((k : ℚ) * ((n : ℚ) - 2 * r)) ≤ αs / α := by
      rw [div_le_div_iff₀ (by positivity) hα_pos]; linarith
    have hge2 : (n : ℚ) / ((k : ℚ) * (n - 2 * k + 2 : ℕ)) ≤
        (n : ℚ) * ((k : ℚ) - r) / ((k : ℚ) * ((n : ℚ) - 2 * r)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),
        show ((n - 2 * k + 2 : ℕ) : ℚ) = (n : ℚ) - 2 * k + 2 by
          rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; rfl]
      have hr1 : (r : ℚ) + 1 ≤ k := by exact_mod_cast (show r + 1 ≤ k by omega)
      have hn1 : 2 * (k : ℚ) ≤ n := by exact_mod_cast (show 2 * k ≤ n by omega)
      have hgap : 0 ≤ ((k : ℚ) - 1 - r) * ((n : ℚ) - 2 * k) :=
        mul_nonneg (by linarith) (by linarith)
      have hrhs_nn : 0 ≤ (n : ℚ) * k * (((k : ℚ) - 1 - r) * ((n : ℚ) - 2 * k)) :=
        mul_nonneg (by positivity) hgap
      linarith [show (n : ℚ) * ((k : ℚ) - r) * ((k : ℚ) * ((n : ℚ) - 2 * k + 2)) -
          (n : ℚ) * ((k : ℚ) * ((n : ℚ) - 2 * r)) =
          (n : ℚ) * k * (((k : ℚ) - 1 - r) * ((n : ℚ) - 2 * k)) by ring]
    rw [indepNum_kneserGraph (by omega : 1 ≤ k) (by simpa using (by omega : 2 * k ≤ n)),
      Fintype.card_fin] at hhm_lt
    linarith
  have hle := multiChromaticNumber_le <|
    multiColorable_kneserGraph_pred_of_lt_card_isStarFamily (by omega) (by omega) C hstar_gt
  have hq_le_s : q ≤ s := by
    rcases eq_or_lt_of_le hq with rfl | hq2
    · omega
    · have : q - 1 ≤ (q - 1) * n := Nat.le_mul_of_pos_right _ (by omega); omega
  omega

/-- For `2 ≤ k`, `stahlN0 k + 1 ≤ n`, `1 ≤ q`, and `r ≤ k - 1`, increasing the ground-set size from
`n - 1` to `n` increases `(kneserGraph (Fin n) k).multiChromaticNumber (q * k - r)` by at least
`q`. -/
theorem add_le_multiChromaticNumber_kneserGraph_of_stahlN0_lt {n k q r : ℕ}
    (hk : 2 ≤ k) (hn : stahlN0 k + 1 ≤ n) (hq : 1 ≤ q) (hr : r ≤ k - 1) :
    q + (kneserGraph (Fin (n - 1)) k).multiChromaticNumber (q * k - r) ≤
      (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) :=
  add_le_multiChromaticNumber_kneserGraph_of_hiltonMilner_lt hk
    (by have := two_mul_add_two_le_stahlN0 hk; omega) hq hr
    (kneserHiltonMilnerBound_div_indepNum_lt_rat hk hn)

/-- Existential form of the large-ground-set Kneser step inequality: for every `2 ≤ k`, there
exists `n₀ ≤ k ^ 3 - k ^ 2 + 2 * k - 2` such that for all `n₀ + 1 ≤ n`, `1 ≤ q`, and `r ≤ k - 1`,
`q + (kneserGraph (Fin (n - 1)) k).multiChromaticNumber (q * k - r) ≤
(kneserGraph (Fin n) k).multiChromaticNumber (q * k - r)`. -/
theorem exists_n0_le_and_add_le_multiChromaticNumber_kneserGraph {k : ℕ} (hk : 2 ≤ k) :
    ∃ n₀ ≤ k ^ 3 - k ^ 2 + 2 * k - 2, ∀ ⦃n q r : ℕ⦄, n₀ + 1 ≤ n → 1 ≤ q → r ≤ k - 1 →
      q + (kneserGraph (Fin (n - 1)) k).multiChromaticNumber (q * k - r) ≤
        (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) :=
  ⟨stahlN0 k, le_rfl, fun _ _ _ hn hq hr ↦
    add_le_multiChromaticNumber_kneserGraph_of_stahlN0_lt hk hn hq hr⟩

end LargeGroundSet

/-! ### 4. Reduction of Fixed-Uniformity Stahl Conjecture to Finitely Many Instances -/

section FiniteReduction

/-- Subadditive multiplicity step for Kneser multi-chromatic numbers: for `2 ≤ q` and `r ≤ k - 1`,
`(kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) ≤
n + (kneserGraph (Fin n) k).multiChromaticNumber ((q - 1) * k - r)`. -/
theorem multiChromaticNumber_kneserGraph_le_add_n {n k q r : ℕ} (hq : 2 ≤ q) (hr : r ≤ k - 1) :
    (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) ≤
      n + (kneserGraph (Fin n) k).multiChromaticNumber ((q - 1) * k - r) := by
  have hr_le : r ≤ (q - 1) * k :=
    (hr.trans (Nat.sub_le k 1)).trans (Nat.le_mul_of_pos_left k (by omega))
  have hadd : k + ((q - 1) * k - r) = q * k - r := by
    have hqk : k + (q - 1) * k = q * k := by
      rw [Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left k (by omega : 0 < q); omega
    omega
  rw [← hadd]
  exact multiChromaticNumber_le <| (kneserGraph_multiColorable_self n k).add
    ((kneserGraph (Fin n) k).multiChromaticNumber_spec ((q - 1) * k - r))

/-- Explicit finite-reduction theorem for Stahl's conjecture at fixed uniformity `k ≥ 2`: if for
every `2 * k ≤ n ≤ stahlN0 k` there exists `q ≥ stahlQ0 n k` attaining
`(kneserGraph (Fin n) k).multiChromaticNumber (q * k - (k - 1)) = q * n - 2 * (k - 1)`, then
`(kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) = q * n - 2 * r` holds for all
`2 * k ≤ n`, `1 ≤ q`, and `r ≤ k - 1`. -/
theorem multiChromaticNumber_kneserGraph_eq_of_finite_check {k : ℕ} (hk : 2 ≤ k)
    (hcheck : ∀ n, 2 * k ≤ n → n ≤ stahlN0 k → ∃ q ≥ stahlQ0 n k,
      (kneserGraph (Fin n) k).multiChromaticNumber (q * k - (k - 1)) = q * n - 2 * (k - 1)) :
    ∀ ⦃n q r : ℕ⦄, 2 * k ≤ n → 1 ≤ q → r ≤ k - 1 →
      (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) = q * n - 2 * r := by
  have hsmall_n : ∀ {n : ℕ}, 2 * k ≤ n → n ≤ stahlN0 k → ∀ {q r : ℕ}, 1 ≤ q → r ≤ k - 1 →
      (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) = q * n - 2 * r := by
    intro n hn_low hn_high q r hq hr
    rcases eq_or_lt_of_le hn_low with h2k | hn2k1
    · subst h2k; exact multiChromaticNumber_kneserGraph_two_mul (by omega) hq hr
    · obtain ⟨q₀, hq₀_ge, hq₀_eq⟩ := hcheck n hn_low hn_high
      have hq₀_pos : 1 ≤ q₀ := (one_le_stahlQ0 n k).trans hq₀_ge
      have hq₀_all_r : (kneserGraph (Fin n) k).multiChromaticNumber (q₀ * k - r) =
          q₀ * n - 2 * r :=
        multiChromaticNumber_kneserGraph_eq_of_r_eq_pred (by omega) hn_low hq₀_pos hq₀_eq hr
      rcases le_or_gt q q₀ with hq_le | hq_gt
      · have hdown : ∀ d, d < q₀ →
            (kneserGraph (Fin n) k).multiChromaticNumber ((q₀ - d) * k - r) =
              (q₀ - d) * n - 2 * r := by
          intro d hd
          induction d with
          | zero => simpa using hq₀_all_r
          | succ d ih =>
            have hup := multiChromaticNumber_kneserGraph_le (n := n) (k := k) (q := q₀ - (d + 1))
              (r := r) (by omega) hn_low (by omega) hr
            have hstep := multiChromaticNumber_kneserGraph_le_add_n (n := n) (k := k)
              (q := q₀ - d) (r := r) (by omega) hr
            rw [show q₀ - d - 1 = q₀ - (d + 1) by omega, ih (by omega)] at hstep
            have := Nat.le_mul_of_pos_left n (by omega : 0 < q₀ - (d + 1))
            have hmul_sub : (q₀ - d) * n = n + (q₀ - (d + 1)) * n := by
              rw [show q₀ - d = 1 + (q₀ - (d + 1)) by omega, add_mul, one_mul]
            omega
        simpa [show q₀ - (q₀ - q) = q by omega] using hdown (q₀ - q) (by omega)
      · have hup_ind : ∀ d,
            (kneserGraph (Fin n) k).multiChromaticNumber ((q₀ + d) * k - r) =
              (q₀ + d) * n - 2 * r := by
          intro d
          induction d with
          | zero => simpa using hq₀_all_r
          | succ d ih =>
            have hup := multiChromaticNumber_kneserGraph_le (n := n) (k := k) (q := q₀ + (d + 1))
              (r := r) (by omega) hn_low (by omega) hr
            have hlow := add_le_multiChromaticNumber_kneserGraph_of_stahlQ0_lt hk hn2k1
              (q := q₀ + (d + 1)) (by omega) hr
            rw [show q₀ + (d + 1) - 1 = q₀ + d by omega, ih] at hlow
            have := Nat.le_mul_of_pos_left n (by omega : 0 < q₀ + d)
            have : (q₀ + (d + 1)) * n = n + (q₀ + d) * n := by ring
            omega
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hq_gt)
        exact hup_ind d
  intro n q r hn hq hr
  rcases le_or_gt n (stahlN0 k) with hn_le | hn_gt
  · exact hsmall_n hn hn_le hq hr
  · have hn0_ge : 2 * k ≤ stahlN0 k := by have := two_mul_add_two_le_stahlN0 hk; omega
    have hlarge_n : ∀ d,
        (kneserGraph (Fin (stahlN0 k + d)) k).multiChromaticNumber (q * k - r) =
          q * (stahlN0 k + d) - 2 * r := by
      intro d
      induction d with
      | zero => simpa using hsmall_n hn0_ge le_rfl hq hr
      | succ d ih =>
        have hup := multiChromaticNumber_kneserGraph_le (n := stahlN0 k + (d + 1)) (k := k)
          (q := q) (r := r) (by omega) (by omega) hq hr
        have hlow := add_le_multiChromaticNumber_kneserGraph_of_stahlN0_lt hk
          (n := stahlN0 k + (d + 1)) (by omega) hq hr
        rw [show stahlN0 k + (d + 1) - 1 = stahlN0 k + d by omega, ih] at hlow
        have := Nat.le_mul_of_pos_left (stahlN0 k + d) hq
        have : q * (stahlN0 k + (d + 1)) = q + q * (stahlN0 k + d) := by ring
        omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hn_gt)
    exact hlarge_n d

/-- Existential finite-reduction theorem for fixed `2 ≤ k`: there exist thresholds `n₀ : ℕ` and
`q₀ : ℕ → ℕ` such that verifying Stahl's conjecture at `(n, k, q, k - 1)` for at least one
`q ≥ q₀ n` at each `2 * k ≤ n ≤ n₀` implies Stahl's conjecture for `k` and all `2 * k ≤ n`,
`1 ≤ q`, and `r ≤ k - 1`. -/
theorem exists_thresholds_stahl_for_fixed_k {k : ℕ} (hk : 2 ≤ k) :
    ∃ (n₀ : ℕ) (q₀ : ℕ → ℕ),
      (∀ n, 2 * k ≤ n → n ≤ n₀ → ∃ q ≥ q₀ n,
        (kneserGraph (Fin n) k).multiChromaticNumber (q * k - (k - 1)) = q * n - 2 * (k - 1)) →
      ∀ ⦃n q r : ℕ⦄, 2 * k ≤ n → 1 ≤ q → r ≤ k - 1 →
        (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) = q * n - 2 * r :=
  ⟨stahlN0 k, fun n ↦ stahlQ0 n k, multiChromaticNumber_kneserGraph_eq_of_finite_check hk⟩

/-- Uniform-threshold finite-reduction theorem for fixed `2 ≤ k`: there exist natural numbers `n₀`
and `q₀'` (independent of `n`) such that verifying Stahl's conjecture at `(n, k, q, k - 1)` for at
least one `q ≥ q₀'` at each `2 * k ≤ n ≤ n₀` implies Stahl's conjecture for `k` and all
`2 * k ≤ n`, `1 ≤ q`, and `r ≤ k - 1`. -/
theorem exists_uniform_thresholds_stahl_for_fixed_k {k : ℕ} (hk : 2 ≤ k) :
    ∃ n₀ q₀' : ℕ,
      (∀ n, 2 * k ≤ n → n ≤ n₀ → ∃ q ≥ q₀',
        (kneserGraph (Fin n) k).multiChromaticNumber (q * k - (k - 1)) = q * n - 2 * (k - 1)) →
      ∀ ⦃n q r : ℕ⦄, 2 * k ≤ n → 1 ≤ q → r ≤ k - 1 →
        (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) = q * n - 2 * r := by
  refine ⟨stahlN0 k, (Finset.Icc (2 * k) (stahlN0 k)).sup (fun n ↦ stahlQ0 n k), fun hcheck ↦ ?_⟩
  refine multiChromaticNumber_kneserGraph_eq_of_finite_check hk fun n hn_low hn_high ↦ ?_
  obtain ⟨q, hq, heq⟩ := hcheck n hn_low hn_high
  exact ⟨q, (Finset.le_sup (f := fun m ↦ stahlQ0 m k)
    (Finset.mem_Icc.mpr ⟨hn_low, hn_high⟩)).trans hq, heq⟩

end FiniteReduction

/-! ### 5. Explicit Exponential and Asymptotic Upper Bounds on the Multiplicity Threshold -/

section ThresholdBounds

/-- Algebraic upper bound on `stahlQ0Rat n k` in terms of the binomial ratio
`((n - 1).choose (k - 1) : ℚ) / (n - k - 1).choose (k - 1)` for `2 ≤ k` and `2 * k + 1 ≤ n`. -/
theorem stahlQ0Rat_le_formula {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    stahlQ0Rat n k ≤
      (n - 2 * k : ℕ) * (((n - 1).choose (k - 1) : ℚ) / (n - k - 1).choose (k - 1)) -
        (n - 2 * k : ℕ) + (k - 1 : ℕ) / (n - k : ℕ) := by
  rw [stahlQ0Rat_def]
  set A₁ : ℚ := ((n - 1).choose (k - 1) : ℚ)
  set A₂ : ℚ := ((n - 2).choose (k - 1) : ℚ)
  set B : ℚ := ((n - k - 1).choose (k - 1) : ℚ)
  have hB_ge : k ≤ (n - k - 1).choose (k - 1) := le_choose_sub_k_sub_one (by omega) hn
  have hB_le_A2 : (n - k - 1).choose (k - 1) ≤ (n - 2).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  have habs_q : ((n - 1 : ℕ) : ℚ) * A₂ = ((n - k : ℕ) : ℚ) * A₁ := by
    dsimp only [A₁, A₂]; exact_mod_cast mul_choose_sub_two_eq n k hk (by omega)
  have hB_pos : (0 : ℚ) < B := by
    dsimp only [B]; exact_mod_cast (by omega : 0 < (n - k - 1).choose (k - 1))
  have hB1_pos : (0 : ℚ) < B - 1 := by
    have : (2 : ℚ) ≤ B := by dsimp only [B]; exact_mod_cast (hk.trans hB_ge)
    linarith
  have hk_pos : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hnk_pos : (0 : ℚ) < (n - k : ℕ) := by exact_mod_cast (by omega : 0 < n - k)
  rw [show (((n - k - 1).choose (k - 1) - 1 : ℕ) : ℚ) = B - 1 by
      dsimp only [B]; rw [Nat.cast_sub (by omega : 1 ≤ (n - k - 1).choose (k - 1))]; simp,
    show (((n - 2).choose (k - 1) - (n - k - 1).choose (k - 1) : ℕ) : ℚ) = A₂ - B by
      dsimp only [A₂, B]; rw [Nat.cast_sub hB_le_A2]]
  have hA2B_nn : 0 ≤ A₂ - B :=
    sub_nonneg.mpr (by dsimp only [A₂, B]; exact_mod_cast hB_le_A2)
  have hkB : ((k - 1 : ℕ) : ℚ) * B ≤ (k : ℚ) * (B - 1) := by
    have hkB_ge : (k : ℚ) ≤ B := by dsimp only [B]; exact_mod_cast hB_ge
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; linarith
  have hterm2 : ((k - 1 : ℕ) * (n - 2 * k : ℕ) * (n - 1 : ℕ) * (A₂ - B)) /
      ((k : ℚ) * (n - k : ℕ) * (B - 1)) ≤
      ((n - 2 * k : ℕ) * (n - 1 : ℕ) * (A₂ - B)) / ((n - k : ℕ) * B) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hkB
      (by positivity : 0 ≤ (n - 2 * k : ℕ) * (n - 1 : ℕ) * (A₂ - B))
    linarith [show ((k - 1 : ℕ) * (n - 2 * k : ℕ) * (n - 1 : ℕ) * (A₂ - B)) *
        ((n - k : ℕ) * B) = ((n - 2 * k : ℕ) * (n - 1 : ℕ) * (A₂ - B)) *
        (((k - 1 : ℕ) : ℚ) * B) * (n - k : ℕ) by ring,
      show ((n - 2 * k : ℕ) * (n - 1 : ℕ) * (A₂ - B)) * ((k : ℚ) * (n - k : ℕ) * (B - 1)) =
        ((n - 2 * k : ℕ) * (n - 1 : ℕ) * (A₂ - B)) * ((k : ℚ) * (B - 1)) * (n - k : ℕ) by ring,
      mul_le_mul_of_nonneg_right hmul hnk_pos.le]
  have hid_eq : ((k - 1 : ℕ) * (n - 2 * k + 1 : ℕ) : ℚ) / (n - k : ℕ) +
      ((n - 2 * k : ℕ) * (n - 1 : ℕ) * (A₂ - B)) / ((n - k : ℕ) * B) =
      (n - 2 * k : ℕ) * (A₁ / B) - (n - 2 * k : ℕ) + (k - 1 : ℕ) / (n - k : ℕ) := by
    have hmul_A2 : (n - 2 * k : ℕ) * (n - 1 : ℕ) * (A₂ - B) =
        (n - 2 * k : ℕ) * (((n - k : ℕ) : ℚ) * A₁ - ((n - 1 : ℕ) : ℚ) * B) := by
      rw [mul_assoc, mul_sub, habs_q]
    rw [hmul_A2]
    field_simp
    rw [show ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 by rw [Nat.cast_sub (by omega)]; simp,
      show ((n - k : ℕ) : ℚ) = (n : ℚ) - k by rw [Nat.cast_sub (by omega)],
      show ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 by rw [Nat.cast_sub (by omega)]; simp,
      show ((n - 2 * k : ℕ) : ℚ) = (n : ℚ) - 2 * k by rw [Nat.cast_sub (by omega)]; push_cast; rfl,
      show ((n - 2 * k + 1 : ℕ) : ℚ) = (n : ℚ) - 2 * k + 1 by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; rfl]
    ring
  linarith

/-- Strict upper bound `stahlQ0Rat n k < (n - 2 * k) * ((n - 1).choose (k - 1) /
(n - k - 1).choose (k - 1))` for `2 ≤ k` and `2 * k + 1 ≤ n`. -/
theorem stahlQ0Rat_lt_mul_choose_div {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    stahlQ0Rat n k <
      (n - 2 * k : ℕ) * (((n - 1).choose (k - 1) : ℚ) / (n - k - 1).choose (k - 1)) := by
  have hle := stahlQ0Rat_le_formula hk hn
  have hnk_pos : (0 : ℚ) < (n - k : ℕ) := by exact_mod_cast (by omega : 0 < n - k)
  have hfrac_lt : ((k - 1 : ℕ) : ℚ) / (n - k : ℕ) < 1 :=
    (div_lt_one hnk_pos).mpr (by exact_mod_cast (by omega : k - 1 < n - k))
  have hn2k_ge : (1 : ℚ) ≤ (n - 2 * k : ℕ) := by exact_mod_cast (by omega : 1 ≤ n - 2 * k)
  linarith

private lemma choose_ratio_eq_prod_one_add {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (((n - 1).choose (k - 1) : ℚ) / (n - k - 1).choose (k - 1)) =
      ∏ i ∈ Finset.range (k - 1), (1 + (k : ℚ) / (n - k - 1 - i : ℕ)) := by
  rw [choose_div_choose_eq_prod (by omega) (by omega)]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi' : i < k - 1 := Finset.mem_range.mp hi
  have hden_ne : ((n - k - 1 - i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : n - k - 1 - i ≠ 0)
  have hadd_q : ((n - k - 1 - i : ℕ) : ℚ) + k = (n - 1 - i : ℕ) := by
    exact_mod_cast (show (n - k - 1 - i) + k = n - 1 - i by omega)
  field_simp; linarith

/-- Explicit exponential upper bound on the multiplicity threshold: for `2 ≤ k` and
`2 * k + 1 ≤ n`, `stahlQ0 n k < 4 ^ k * (n - 2 * k)`. -/
theorem stahlQ0_lt_four_pow_mul {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    stahlQ0 n k < 4 ^ k * (n - 2 * k) := by
  suffices hq : (stahlQ0 n k : ℚ) < ((4 ^ k * (n - 2 * k) : ℕ) : ℚ) by exact_mod_cast hq
  have hfl : (stahlQ0 n k : ℚ) ≤ stahlQ0Rat n k := by
    have h := Int.floor_le (stahlQ0Rat n k)
    rwa [← coe_stahlQ0_eq_floor hk hn] at h
  have hrat_lt := stahlQ0Rat_lt_mul_choose_div hk hn
  have hmono : (((n - 1).choose (k - 1) : ℚ) / (n - k - 1).choose (k - 1)) ≤
      (((2 * k).choose (k - 1) : ℚ) / k.choose (k - 1)) := by
    have h1 := choose_ratio_eq_prod_one_add hk hn
    have h2 := choose_ratio_eq_prod_one_add (n := 2 * k + 1) hk le_rfl
    rw [show 2 * k + 1 - 1 = 2 * k by omega, show 2 * k + 1 - k - 1 = k by omega] at h2
    rw [h1, h2]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
    have hi' : i < k - 1 := Finset.mem_range.mp hi
    exact add_le_add_right (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast (by omega : 0 < k - i))
      (by exact_mod_cast (by omega : k - i ≤ n - k - 1 - i))) 1
  have hkch : k.choose (k - 1) = k := by
    have h := Nat.choose_succ_self_right (k - 1); rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  have hmid_le : (2 * k).choose (k - 1) ≤ 4 ^ k := by
    calc (2 * k).choose (k - 1)
        ≤ ∑ m ∈ Finset.range (2 * k + 1), (2 * k).choose m :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (2 * k) := Nat.sum_range_choose (2 * k)
      _ = 4 ^ k := by rw [pow_mul]; norm_num
  have hratio_le : (((2 * k).choose (k - 1) : ℚ) / k.choose (k - 1)) ≤ (4 ^ k : ℕ) := by
    rw [hkch]
    exact (div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ k))).trans
      (by exact_mod_cast hmid_le)
  have hprod_le : (n - 2 * k : ℕ) *
      (((n - 1).choose (k - 1) : ℚ) / (n - k - 1).choose (k - 1)) ≤
      ((4 ^ k * (n - 2 * k) : ℕ) : ℚ) :=
    (mul_le_mul_of_nonneg_left (hmono.trans hratio_le)
      (by positivity : (0 : ℚ) ≤ (n - 2 * k : ℕ))).trans_eq
      (by rw [mul_comm, ← Nat.cast_mul])
  exact (hfl.trans_lt hrat_lt).trans_le hprod_le

/-- Linear-regime upper bound on `stahlQ0`: if `2 ≤ k`, `2 * k + 1 ≤ n`, `2 < c`, and
`c * k - 1 ≤ n`, then `(stahlQ0 n k : ℝ) < (n - 2 * k : ℕ) * ((c - 1) / (c - 2)) ^ (k - 1)`. -/
theorem stahlQ0_lt_of_const_mul_le {n k : ℕ} {c : ℝ} (hk : 2 ≤ k) (hn2k : 2 * k + 1 ≤ n)
    (hc : 2 < c) (hn : c * k - 1 ≤ (n : ℝ)) :
    (stahlQ0 n k : ℝ) < (n - 2 * k : ℕ) * ((c - 1) / (c - 2)) ^ (k - 1) := by
  have hfl : (stahlQ0 n k : ℝ) ≤ (stahlQ0Rat n k : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (Int.floor_le (stahlQ0Rat n k))
    rw [← coe_stahlQ0_eq_floor hk hn2k] at h; simpa using h
  have hrat_lt : (stahlQ0Rat n k : ℝ) <
      (n - 2 * k : ℕ) * (((n - 1).choose (k - 1) : ℝ) / (n - k - 1).choose (k - 1)) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (stahlQ0Rat_lt_mul_choose_div hk hn2k)
    push_cast at h; exact h
  have hprod_eq : (((n - 1).choose (k - 1) : ℝ) / (n - k - 1).choose (k - 1)) =
      ∏ i ∈ Finset.range (k - 1), (1 + (k : ℝ) / (n - k - 1 - i : ℕ)) := by
    have h := congrArg ((↑) : ℚ → ℝ) (choose_ratio_eq_prod_one_add hk hn2k)
    push_cast at h; exact h
  have hprod_le : ∏ i ∈ Finset.range (k - 1), (1 + (k : ℝ) / (n - k - 1 - i : ℕ)) ≤
      ((c - 1) / (c - 2)) ^ (k - 1) := by
    calc ∏ i ∈ Finset.range (k - 1), (1 + (k : ℝ) / (n - k - 1 - i : ℕ))
        ≤ ∏ _i ∈ Finset.range (k - 1), ((c - 1) / (c - 2)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
          have hi' : i + 2 ≤ k := by have := Finset.mem_range.mp hi; omega
          have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          have hc2_pos : 0 < c - 2 := by linarith
          have hden_ge : (c - 2) * k ≤ (n - k - 1 - i : ℕ) := by
            have hcast : ((n - k - 1 - i : ℕ) : ℝ) = (n : ℝ) - k - 1 - i := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
              push_cast; ring
            have hi_r : (i : ℝ) ≤ (k : ℝ) - 2 := by
              have : ((i + 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast hi'
              push_cast at this; linarith
            rw [hcast]; linarith
          refine (add_le_add_right
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge) 1).trans_eq ?_
          field_simp; ring
      _ = ((c - 1) / (c - 2)) ^ (k - 1) := by simp [div_pow]
  have hmul_le := hprod_eq ▸ mul_le_mul_of_nonneg_left hprod_le
    (by positivity : (0 : ℝ) ≤ (n - 2 * k : ℕ))
  linarith

/-- Quadratic-regime upper bound on `stahlQ0`: for `2 ≤ k` and `k ^ 2 + k - 1 ≤ n`,
`(stahlQ0 n k : ℝ) < Real.exp 1 * (n - 2 * k : ℕ)`. -/
theorem stahlQ0_lt_exp_mul {n k : ℕ} (hk : 2 ≤ k) (hn : k ^ 2 + k - 1 ≤ n) :
    (stahlQ0 n k : ℝ) < Real.exp 1 * (n - 2 * k : ℕ) := by
  have hn2k : 2 * k + 1 ≤ n := by
    have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk; have : k ^ 2 = k * k := sq k; omega
  have hc_lt : 2 < (k : ℝ) + 1 := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
  have hn_c : ((k : ℝ) + 1) * k - 1 ≤ (n : ℝ) := by
    have hnat : ((k ^ 2 + k - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_sub (by nlinarith : 1 ≤ k ^ 2 + k)] at hnat
    push_cast at hnat; linarith
  have h1 := stahlQ0_lt_of_const_mul_le hk hn2k hc_lt hn_c
  have hexp : (((k : ℝ) + 1 - 1) / ((k : ℝ) + 1 - 2)) ^ (k - 1) < Real.exp 1 := by
    have hk1_pos : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hrew : ((k : ℝ) + 1 - 1) / ((k : ℝ) + 1 - 2) = ((k - 1 : ℕ) : ℝ)⁻¹ + 1 := by
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hne : (k : ℝ) - 1 ≠ 0 := by linarith
      rw [hcast]; field_simp; ring
    rw [hrew]
    have hlt_base : ((k - 1 : ℕ) : ℝ)⁻¹ + 1 < Real.exp (((k - 1 : ℕ) : ℝ)⁻¹) :=
      Real.add_one_lt_exp (inv_ne_zero hk1_pos.ne')
    calc (((k - 1 : ℕ) : ℝ)⁻¹ + 1) ^ (k - 1)
        < (Real.exp (((k - 1 : ℕ) : ℝ)⁻¹)) ^ (k - 1) :=
          pow_lt_pow_left₀ hlt_base (by positivity) (by omega)
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_inv_cancel₀ hk1_pos.ne']
  have hn2k_pos : (0 : ℝ) < (n - 2 * k : ℕ) := by exact_mod_cast (by omega : 0 < n - 2 * k)
  exact (h1.trans (mul_lt_mul_of_pos_left hexp hn2k_pos)).trans_eq (mul_comm _ _)

/-- Cubic-regime upper bound on `stahlQ0`: for `2 ≤ k` and `k ^ 3 + k - 1 ≤ n`,
`(stahlQ0 n k : ℚ) < (n : ℚ) / k`. -/
theorem stahlQ0_lt_div {n k : ℕ} (hk : 2 ≤ k) (hn : k ^ 3 + k - 1 ≤ n) :
    (stahlQ0 n k : ℚ) < (n : ℚ) / k := by
  have hn2k : 2 * k + 1 ≤ n := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h23 : (2 + d) ^ 2 ≤ (2 + d) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have : 2 * (2 + d) + 2 ≤ (2 + d) ^ 3 + (2 + d) := by nlinarith
    omega
  have hfl : (stahlQ0 n k : ℚ) ≤ stahlQ0Rat n k := by
    have h := Int.floor_le (stahlQ0Rat n k)
    rwa [← coe_stahlQ0_eq_floor hk hn2k] at h
  have hform := stahlQ0Rat_le_formula hk hn2k
  have hk_pos : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2_gt1 : (1 : ℚ) < (k : ℚ) ^ 2 := by nlinarith [show (2 : ℚ) ≤ k by exact_mod_cast hk]
  have hk2_sub1_pos : (0 : ℚ) < (k : ℚ) ^ 2 - 1 := by linarith
  have hprod_le : (((n - 1).choose (k - 1) : ℚ) / (n - k - 1).choose (k - 1)) ≤
      ((k : ℚ) ^ 2 / ((k : ℚ) ^ 2 - 1)) ^ (k - 1) := by
    rw [choose_ratio_eq_prod_one_add hk hn2k]
    calc ∏ i ∈ Finset.range (k - 1), (1 + (k : ℚ) / (n - k - 1 - i : ℕ))
        ≤ ∏ _i ∈ Finset.range (k - 1), ((k : ℚ) ^ 2 / ((k : ℚ) ^ 2 - 1)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
          have hi' : i < k - 1 := Finset.mem_range.mp hi
          have hden_ge : k * (k ^ 2 - 1) ≤ n - k - 1 - i := by
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
            rw [Nat.sub_eq_of_eq_add (by ring : (2 + d) ^ 2 = 3 + 4 * d + d ^ 2 + 1)]
            have hcub : (2 + d) * (3 + 4 * d + d ^ 2) + (2 + d) + 1 = (2 + d) ^ 3 + 1 := by ring
            omega
          have hden_q : (k : ℚ) * ((k : ℚ) ^ 2 - 1) ≤ (n - k - 1 - i : ℕ) := by
            have hcast : ((k * (k ^ 2 - 1) : ℕ) : ℚ) ≤ (n - k - 1 - i : ℕ) := by
              exact_mod_cast hden_ge
            rw [Nat.cast_mul, Nat.cast_sub (by nlinarith : 1 ≤ k ^ 2)] at hcast
            simpa using hcast
          refine (add_le_add_right
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_q) 1).trans_eq ?_
          field_simp; ring
      _ = ((k : ℚ) ^ 2 / ((k : ℚ) ^ 2 - 1)) ^ (k - 1) := by simp [div_pow]
  have hpow_lt : ((k : ℚ) ^ 2 / ((k : ℚ) ^ 2 - 1)) ^ (k - 1) < 1 + 1 / (k : ℚ) := by
    have hbern := one_sub_mul_le_one_sub_pow_rat (t := 1 / (k : ℚ) ^ 2)
      ((div_le_one (by positivity)).mpr hk2_gt1.le) (k - 1)
    rw [show 1 - 1 / (k : ℚ) ^ 2 = ((k : ℚ) ^ 2 - 1) / (k : ℚ) ^ 2 by field_simp,
      show 1 - ((k - 1 : ℕ) : ℚ) * (1 / (k : ℚ) ^ 2) =
        ((k : ℚ) ^ 2 - k + 1) / (k : ℚ) ^ 2 by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; field_simp; ring] at hbern
    have hquad_pos : (0 : ℚ) < (k : ℚ) ^ 2 - k + 1 := by
      have : (2 : ℚ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hinv_le : ((k : ℚ) ^ 2 / ((k : ℚ) ^ 2 - 1)) ^ (k - 1) ≤
        (k : ℚ) ^ 2 / ((k : ℚ) ^ 2 - k + 1) := by
      rw [show (((k : ℚ) ^ 2 - 1) / (k : ℚ) ^ 2) ^ (k - 1) =
        (((k : ℚ) ^ 2 / ((k : ℚ) ^ 2 - 1)) ^ (k - 1))⁻¹ by rw [← inv_pow, inv_div]] at hbern
      have hle' := inv_anti₀ (by positivity : (0 : ℚ) < ((k : ℚ) ^ 2 - k + 1) / (k : ℚ) ^ 2) hbern
      rwa [inv_inv, inv_div] at hle'
    refine hinv_le.trans_lt ?_
    rw [show 1 + 1 / (k : ℚ) = ((k : ℚ) + 1) / k by field_simp, div_lt_div_iff₀ hquad_pos hk_pos]
    linarith [show ((k : ℚ) + 1) * ((k : ℚ) ^ 2 - k + 1) - (k : ℚ) ^ 2 * k = 1 by ring]
  have hn2k_pos : (0 : ℚ) < (n - 2 * k : ℕ) := by exact_mod_cast (by omega : 0 < n - 2 * k)
  have hlt1 := mul_lt_mul_of_pos_left (hprod_le.trans_lt hpow_lt) hn2k_pos
  have hnk_pos : (0 : ℚ) < (n - k : ℕ) := by exact_mod_cast (by omega : 0 < n - k)
  have hfrac_lt : ((k - 1 : ℕ) : ℚ) / (n - k : ℕ) < 1 :=
    (div_lt_one hnk_pos).mpr (by exact_mod_cast (by omega : k - 1 < n - k))
  have hid : (n - 2 * k : ℕ) * (1 + 1 / (k : ℚ)) - (n - 2 * k : ℕ) + 2 = (n : ℚ) / k := by
    rw [show ((n - 2 * k : ℕ) : ℚ) = (n : ℚ) - 2 * k by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl]
    field_simp; ring
  linarith

end ThresholdBounds

/-! ### 6. Uniformity-Four Benchmarks and Counterexample Propagation -/

section UniformityFourAndPropagation

private lemma six_mul_choose_three (m : ℕ) : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  rcases lt_or_ge m 3 with hm | hm
  · match m with | 0 | 1 | 2 => rfl
  · have h1 := mul_choose_pred_eq m 3 (by omega) (by omega)
    have h2 := mul_choose_pred_eq (m - 1) 2 (by omega) (by omega)
    rw [show m - 1 - 1 = m - 2 from rfl, Nat.choose_one_right] at h2
    calc 6 * m.choose 3 = 2 * (m.choose 3 * 3) := by ring
      _ = m * ((m - 1).choose 2 * 2) := by rw [← h1]; ring
      _ = m * (m - 1) * (m - 2) := by rw [← h2]; ring

/-- Exact values of `stahlQ0 n 4` for `n = 9, 10, 11, 12`: `stahlQ0 9 4 = 13`,
`stahlQ0 10 4 = 13`, `stahlQ0 11 4 = 12`, and `stahlQ0 12 4 = 12`. -/
theorem stahlQ0_four_values :
    stahlQ0 9 4 = 13 ∧ stahlQ0 10 4 = 13 ∧ stahlQ0 11 4 = 12 ∧ stahlQ0 12 4 = 12 := by
  norm_num [stahlQ0_def, stahlQ0Rat_def, Nat.choose]

/-- Exact value `stahlQ0 13 4 = 11`, witnessing that `stahlQ0 n 4` drops strictly below `12` once
`13 ≤ n`. -/
theorem stahlQ0_thirteen_four : stahlQ0 13 4 = 11 := by
  norm_num [stahlQ0_def, stahlQ0Rat_def, Nat.choose]

/-- For every `11 ≤ n`, the multiplicity threshold at uniformity `k = 4` satisfies
`stahlQ0 n 4 ≤ 12`. -/
theorem stahlQ0_four_le_twelve {n : ℕ} (hn : 11 ≤ n) : stahlQ0 n 4 ≤ 12 := by
  suffices hlt : stahlQ0Rat n 4 < 13 by
    have hfl : (stahlQ0 n 4 : ℤ) < 13 := by
      rw [coe_stahlQ0_eq_floor (by omega) (by omega), Int.floor_lt]; simpa using hlt
    omega
  rw [stahlQ0Rat_def]
  have hch_le : (n - 5).choose 3 ≤ (n - 2).choose 3 := Nat.choose_le_choose 3 (by omega)
  have hch_ge : 4 ≤ (n - 5).choose 3 :=
    le_choose_sub_k_sub_one (n := n) (k := 4) (by omega) (by omega)
  have hc2 : 6 * ((n - 2).choose 3 : ℚ) = ((n - 2 : ℕ) : ℚ) * (n - 3 : ℕ) * (n - 4 : ℕ) := by
    have h := six_mul_choose_three (n - 2)
    rw [show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega] at h
    exact_mod_cast h
  have hc5 : 6 * ((n - 5).choose 3 : ℚ) = ((n - 5 : ℕ) : ℚ) * (n - 6 : ℕ) * (n - 7 : ℕ) := by
    have h := six_mul_choose_three (n - 5)
    rw [show n - 5 - 1 = n - 6 by omega, show n - 5 - 2 = n - 7 by omega] at h
    exact_mod_cast h
  rw [show 4 - 1 = 3 from rfl, show n - 4 - 1 = n - 5 by omega,
    show n - 2 * 4 + 1 = n - 7 by omega, show n - 2 * 4 = n - 8 from rfl,
    Nat.cast_sub hch_le, Nat.cast_sub (by omega : 1 ≤ (n - 5).choose 3), Nat.cast_one]
  have hn4_pos : (0 : ℚ) < (n - 4 : ℕ) := by exact_mod_cast (by omega : 0 < n - 4)
  have hden_pos : (0 : ℚ) < ((n - 5).choose 3 : ℚ) - 1 := by
    have : (4 : ℚ) ≤ ((n - 5).choose 3 : ℚ) := by exact_mod_cast hch_ge
    linarith
  norm_num1
  have hrew : 3 * ((n - 7 : ℕ) : ℚ) / (n - 4 : ℕ) +
      3 * (n - 8 : ℕ) * (n - 1 : ℕ) * (((n - 2).choose 3 : ℚ) - ((n - 5).choose 3 : ℚ)) /
        (4 * (n - 4 : ℕ) * (((n - 5).choose 3 : ℚ) - 1)) =
      (12 * (n - 7 : ℕ) * (6 * ((n - 5).choose 3 : ℚ) - 6) +
        3 * (n - 8 : ℕ) * (n - 1 : ℕ) *
          (6 * ((n - 2).choose 3 : ℚ) - 6 * ((n - 5).choose 3 : ℚ))) /
        (4 * (n - 4 : ℕ) * (6 * (((n - 5).choose 3 : ℚ) - 1))) := by field_simp; ring
  rw [hrew, div_lt_iff₀ (by positivity), hc2, hc5,
    show 6 * (((n - 5).choose 3 : ℚ) - 1) =
      ((n - 5 : ℕ) : ℚ) * (n - 6 : ℕ) * (n - 7 : ℕ) - 6 by linarith [hc5]]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 11 + d - 1 = 10 + d by omega, show 11 + d - 2 = 9 + d by omega,
    show 11 + d - 3 = 8 + d by omega, show 11 + d - 4 = 7 + d by omega,
    show 11 + d - 5 = 6 + d by omega, show 11 + d - 6 = 5 + d by omega,
    show 11 + d - 7 = 4 + d by omega, show 11 + d - 8 = 3 + d by omega]
  push_cast
  have hgap : 0 < 1464 + 2438 * (d : ℚ) + 1175 * (d : ℚ) ^ 2 + 214 * (d : ℚ) ^ 3 +
      13 * (d : ℚ) ^ 4 := by positivity
  linarith [show 13 * (4 * (7 + (d : ℚ)) * ((6 + d) * (5 + d) * (4 + d) - 6)) -
      (12 * (4 + (d : ℚ)) * ((6 + d) * (5 + d) * (4 + d) - 6) +
        3 * (3 + d) * (10 + d) * ((9 + d) * (8 + d) * (7 + d) - (6 + d) * (5 + d) * (4 + d))) =
      1464 + 2438 * (d : ℚ) + 1175 * (d : ℚ) ^ 2 + 214 * (d : ℚ) ^ 3 + 13 * (d : ℚ) ^ 4 by ring]

/-- Refined Hilton–Milner ratio bound at uniformity `k = 4`: the strict inequality
`(kneserHiltonMilnerBound n 4 : ℚ) / (kneserGraph (Fin n) 4).indepNum < (n : ℚ) / (4 * (n - 6))`
already holds for all `39 ≤ n` (improving `stahlN0 4 + 1 = 55`). -/
theorem kneserHiltonMilnerBound_div_indepNum_lt_four {n : ℕ} (hn : 39 ≤ n) :
    (kneserHiltonMilnerBound n 4 : ℚ) / (kneserGraph (Fin n) 4).indepNum <
      (n : ℚ) / (4 * (n - 6 : ℕ)) := by
  rw [indepNum_kneserGraph (by omega : 1 ≤ 4) (by simpa using (by omega : 2 * 4 ≤ n)),
    Fintype.card_fin, kneserHiltonMilnerBound_def, show 4 - 1 = 3 from rfl,
    show n - 4 - 1 = n - 5 by omega]
  have hch_le : (n - 5).choose 3 ≤ (n - 1).choose 3 := Nat.choose_le_choose 3 (by omega)
  have hA_pos : (0 : ℚ) < ((n - 1).choose 3 : ℚ) := by
    exact_mod_cast Nat.choose_pos (n := n - 1) (k := 3) (by omega)
  have hn6_pos : (0 : ℚ) < (n - 6 : ℕ) := by exact_mod_cast (by omega : 0 < n - 6)
  rw [div_lt_div_iff₀ hA_pos (by positivity), Nat.cast_add, Nat.cast_sub hch_le, Nat.cast_one]
  have hc1 : 6 * ((n - 1).choose 3 : ℚ) = ((n - 1 : ℕ) : ℚ) * (n - 2 : ℕ) * (n - 3 : ℕ) := by
    have h := six_mul_choose_three (n - 1)
    rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega] at h
    exact_mod_cast h
  have hc5 : 6 * ((n - 5).choose 3 : ℚ) = ((n - 5 : ℕ) : ℚ) * (n - 6 : ℕ) * (n - 7 : ℕ) := by
    have h := six_mul_choose_three (n - 5)
    rw [show n - 5 - 1 = n - 6 by omega, show n - 5 - 2 = n - 7 by omega] at h
    exact_mod_cast h
  suffices h6 : 4 * (n - 6 : ℕ) * (6 * ((n - 1).choose 3 : ℚ) - 6 * ((n - 5).choose 3 : ℚ) + 6) <
      (n : ℚ) * (6 * ((n - 1).choose 3 : ℚ)) by linarith
  rw [hc1, hc5]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 39 + d - 1 = 38 + d by omega, show 39 + d - 2 = 37 + d by omega,
    show 39 + d - 3 = 36 + d by omega, show 39 + d - 5 = 34 + d by omega,
    show 39 + d - 6 = 33 + d by omega, show 39 + d - 7 = 32 + d by omega]
  push_cast
  have hgap : 0 < 31248 + 40998 * (d : ℚ) + 3491 * (d : ℚ) ^ 2 + 102 * (d : ℚ) ^ 3 +
      (d : ℚ) ^ 4 := by positivity
  linarith [show (39 + (d : ℚ)) * ((38 + d) * (37 + d) * (36 + d)) -
      4 * (33 + d) * ((38 + d) * (37 + d) * (36 + d) - (34 + d) * (33 + d) * (32 + d) + 6) =
      31248 + 40998 * (d : ℚ) + 3491 * (d : ℚ) ^ 2 + 102 * (d : ℚ) ^ 3 + (d : ℚ) ^ 4 by ring]

/-- Lower and upper bounds on the first open benchmark at uniformity `k = 4`:
`124 ≤ (kneserGraph (Fin 11) 4).multiChromaticNumber 45 ≤ 126`. -/
theorem multiChromaticNumber_kneserGraph_11_4_45_bounds :
    124 ≤ (kneserGraph (Fin 11) 4).multiChromaticNumber 45 ∧
      (kneserGraph (Fin 11) 4).multiChromaticNumber 45 ≤ 126 :=
  ⟨by simpa using sub_div_le_multiChromaticNumber_kneserGraph (n := 11) (k := 4) (q := 12) (r := 3)
        (by omega) (by omega) (by omega) (by omega),
   by simpa using multiChromaticNumber_kneserGraph_le (n := 11) (k := 4) (q := 12) (r := 3)
        (by omega) (by omega) (by omega) (by omega)⟩

/-- Counterexample propagation across larger remainders and multiplicities: if
`(kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) ≤ q * n - 2 * r - 1` holds for some
`2 ≤ k`, `2 * k + 1 ≤ n`, `1 ≤ q`, and `r ≤ k - 1`, then
`(kneserGraph (Fin n) k).multiChromaticNumber (q' * k - r') ≤ q' * n - 2 * r' - 1` holds for all
`r ≤ r' ≤ k - 1` and `q + r' - r ≤ q'`. -/
theorem multiChromaticNumber_kneserGraph_le_pred_propagate {n q k r r' q' : ℕ}
    (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (hq : 1 ≤ q) (hr : r ≤ k - 1)
    (hce : (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) ≤ q * n - 2 * r - 1)
    (hrr' : r ≤ r') (hr' : r' ≤ k - 1) (hqq' : q + r' - r ≤ q') :
    (kneserGraph (Fin n) k).multiChromaticNumber (q' * k - r') ≤ q' * n - 2 * r' - 1 := by
  have hr_bound : 2 * r + 1 ≤ q * n := by have := Nat.le_mul_of_pos_left n hq; omega
  have h₁ : (kneserGraph (Fin n) k).MultiColorable (q * n - 2 * r - 1) (q * k - r) :=
    multiChromaticNumber_le_iff.mp hce
  have h₂ : (kneserGraph (Fin n) k).MultiColorable ((r' - r) * (n - 2)) ((r' - r) * (k - 1)) :=
    ((kneserGraph_multiColorable_self n k).sub_two_pred hk (by omega)).nsmul (r' - r)
  have h₃ : (kneserGraph (Fin n) k).MultiColorable
      ((q' - (q + r' - r)) * n) ((q' - (q + r' - r)) * k) :=
    (kneserGraph_multiColorable_self n k).nsmul (q' - (q + r' - r))
  have hcomb := (h₁.add h₂).add h₃
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrr'
  rw [show q + (r + d) - r = q + d by omega] at hqq' hcomb
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hqq'
  have hcol_eq : (q * n - 2 * r - 1) + (r + d - r) * (n - 2) + (q + d + m - (q + d)) * n =
      (q + d + m) * n - 2 * (r + d) - 1 := by
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.mul_sub]
    have hdn : d * 2 ≤ d * n := Nat.mul_le_mul_left d (by omega)
    have hring : q * n + d * n + m * n = (q + d + m) * n := by ring
    omega
  have hmul_eq : (q * k - r) + (r + d - r) * (k - 1) + (q + d + m - (q + d)) * k =
      (q + d + m) * k - (r + d) := by
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.mul_sub, mul_one]
    have hdk : d ≤ d * k := Nat.le_mul_of_pos_right d (by omega)
    have hrqk : r ≤ q * k := ((Nat.le_add_right r d).trans (hr'.trans (Nat.sub_le k 1))).trans
      (Nat.le_mul_of_pos_left k hq)
    have hring : q * k + d * k + m * k = (q + d + m) * k := by ring
    omega
  rw [hcol_eq, hmul_eq] at hcomb
  exact multiChromaticNumber_le hcomb

end UniformityFourAndPropagation

end Papers.arxiv_2407_05730
