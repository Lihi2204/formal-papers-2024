module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Künnemann, Marco Patrignani, Ethan
   Cecchetti, "Computationally Bounded Robust Compilation and Universally Composable Security",
   arXiv:2401.15041v1, https://arxiv.org/abs/2401.15041, DOI:
   https://doi.org/10.1109/CSF61375.2024.00024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Negligible.InversePolynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Indistinguishability of Binary Ensembles and Extended-Real Weights

Formalizes Definition 2 (`def:indist`) of Künnemann, Patrignani, and Cecchetti,
*Computationally Bounded Robust Compilation and Universally Composable Security*
(`arXiv:2401.15041v1`), together with its exact equivalence to `Cslib.Crypto.Negligible` over
`Cslib.Crypto.Game` (`PMF Bool`) and its extended-nonnegative-real generalization `WeightIndist`
used to define computational and statistical indistinguishability on arbitrary sets of traces
without totalization artifacts.

## Main definitions

* `Papers.arxiv_2401_15041.EnsembleIndist`: Definition 2 (`def:indist`), indistinguishability
  `X ≈ Y` of ensembles of binary probability distributions (`ℕ → Cslib.Crypto.Game`).
* `Papers.arxiv_2401_15041.WeightIndist`: extended-nonnegative-real indistinguishability using
  `edist` on `ℕ → ℝ≥0∞`, agreeing with `EnsembleIndist` on `Cslib.Crypto.Game` ensembles.

## Main results

* `Papers.arxiv_2401_15041.ensembleIndist_iff_negligible`: exact equivalence between
  `EnsembleIndist` and `Cslib.Crypto.Negligible` of `Cslib.Crypto.Game.advantage`.
* `Papers.arxiv_2401_15041.ensembleIndist_refl`, `ensembleIndist_symm`, `ensembleIndist_trans`:
  equivalence-relation properties of `EnsembleIndist`.
* `Papers.arxiv_2401_15041.weightIndist_refl`, `weightIndist_symm`, `weightIndist_trans`:
  equivalence-relation properties of `WeightIndist`.
* `Papers.arxiv_2401_15041.weightIndist_of_game_iff`: exact agreement between `WeightIndist`
  evaluated at `true` and `EnsembleIndist`.
* `Papers.arxiv_2401_15041.forall_ensembleIndist_iff_gameIndistinguishable`: exact agreement
  with `Cslib.Crypto.Game.Indistinguishable`.
-/

public section

namespace Papers.arxiv_2401_15041

open Filter Cslib.Crypto
open scoped ENNReal NNReal

/-- **Definition 2** (`def:indist`, `main.tex:444-450`): Two ensembles of binary probability
distributions `X, Y : ℕ → Cslib.Crypto.Game` are *indistinguishable* (`X ≈ Y`) if for every
`c : ℕ`, there exists `N : ℕ` such that for all `n > N`,
`|(X n true).toReal - (Y n true).toReal| < (n : ℝ) ^ (-(c : ℤ))`. -/
def EnsembleIndist (X Y : ℕ → Cslib.Crypto.Game) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n > N,
    |(X n true).toReal - (Y n true).toReal| < (n : ℝ) ^ (-(c : ℤ))

/-- Semantic characterization of `EnsembleIndist`. -/
theorem ensembleIndist_iff {X Y : ℕ → Cslib.Crypto.Game} :
    EnsembleIndist X Y ↔
      ∀ c : ℕ, ∃ N : ℕ, ∀ n > N,
        |(X n true).toReal - (Y n true).toReal| < (n : ℝ) ^ (-(c : ℤ)) :=
  Iff.rfl

/-- Definition 2 (`EnsembleIndist`) is equivalent to `Cslib.Crypto.Negligible` applied to the
Boolean game advantage `Cslib.Crypto.Game.advantage`. -/
theorem ensembleIndist_iff_negligible {X Y : ℕ → Cslib.Crypto.Game} :
    EnsembleIndist X Y ↔ Negligible (fun n ↦ Game.advantage (X n) (Y n)) := by
  rw [negligible_iff_eventually_lt_inv_pow]
  constructor
  · intro h c
    obtain ⟨N, hN⟩ := h c
    refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
    have hgt : n > N := by omega
    have hlt := hN n hgt
    have hcoe : (Game.advantage (X n) (Y n) : ℝ) < (1 / (n : ℝ≥0) ^ c : ℝ≥0) := by
      rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
      simpa [zpow_neg, zpow_natCast, one_div] using hlt
    exact NNReal.coe_lt_coe.mp hcoe
  · intro h c
    obtain ⟨M, hM⟩ := eventually_atTop.mp (h c)
    refine ⟨M, fun n hn ↦ ?_⟩
    have hge : n ≥ M := by omega
    have hlt := NNReal.coe_lt_coe.mpr (hM n hge)
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at hlt
    simpa [zpow_neg, zpow_natCast, one_div] using hlt

/-- `EnsembleIndist` is reflexive. -/
theorem ensembleIndist_refl (X : ℕ → Cslib.Crypto.Game) : EnsembleIndist X X :=
  ensembleIndist_iff_negligible.mpr (by simp)

/-- `EnsembleIndist` is symmetric. -/
theorem ensembleIndist_symm {X Y : ℕ → Cslib.Crypto.Game} (h : EnsembleIndist X Y) :
    EnsembleIndist Y X := by
  rw [ensembleIndist_iff_negligible] at h ⊢
  exact h.congr fun n ↦ Game.advantage_comm (X n) (Y n)

/-- `EnsembleIndist` is transitive. -/
theorem ensembleIndist_trans {X Y Z : ℕ → Cslib.Crypto.Game}
    (hXY : EnsembleIndist X Y) (hYZ : EnsembleIndist Y Z) : EnsembleIndist X Z := by
  rw [ensembleIndist_iff_negligible] at hXY hYZ ⊢
  exact negligible_of_le (hXY.add hYZ) fun n ↦ Game.advantage_triangle (X n) (Y n) (Z n)

/-- Universal `EnsembleIndist` over an admissible class of adversaries/environments coincides
with `Cslib.Crypto.Game.Indistinguishable`. -/
theorem forall_ensembleIndist_iff_gameIndistinguishable {Env : Type*}
    (exec1 exec2 : Env → ℕ → Cslib.Crypto.Game) (Admissible : Env → Prop) :
    (∀ Z, Admissible Z → EnsembleIndist (exec1 Z) (exec2 Z)) ↔
      Game.Indistinguishable exec1 exec2 Admissible := by
  constructor
  · intro h Z hZ
    exact ensembleIndist_iff_negligible.mp (h Z hZ)
  · intro h Z hZ
    exact ensembleIndist_iff_negligible.mpr (h Z hZ)

/-- Symmetric truncated-difference distance on `ℝ≥0∞`, coinciding with `|x.toReal - y.toReal|`
on finite values and equaling `⊤` between `⊤` and any finite value. -/
def ennDiff (x y : ℝ≥0∞) : ℝ≥0∞ :=
  (x - y) ⊔ (y - x)

/-- For finite `x` and any `d`, `ennDiff (x + d) x = d`. -/
theorem ennDiff_add_right_self {x : ℝ≥0∞} (hx : x ≠ ⊤) (d : ℝ≥0∞) :
    ennDiff (x + d) x = d := by
  have hle : x ≤ x + d := le_self_add
  rw [ennDiff, tsub_eq_zero_of_le hle, max_eq_left zero_le, add_comm,
    ENNReal.add_sub_cancel_right hx]

private theorem ennDiff_self (x : ℝ≥0∞) : ennDiff x x = 0 := by
  simp [ennDiff]

private theorem ennDiff_comm (x y : ℝ≥0∞) : ennDiff x y = ennDiff y x :=
  sup_comm _ _

private theorem tsub_le_tsub_add_tsub_ennreal (a b c : ℝ≥0∞) : a - c ≤ (a - b) + (b - c) := by
  refine tsub_le_iff_right.mpr ?_
  calc a ≤ (a - b) + b := le_tsub_add
    _ ≤ (a - b) + ((b - c) + c) := by gcongr; exact le_tsub_add
    _ = (a - b) + (b - c) + c := (add_assoc _ _ _).symm

private theorem ennDiff_triangle (x y z : ℝ≥0∞) : ennDiff x z ≤ ennDiff x y + ennDiff y z := by
  refine sup_le ?_ ?_
  · calc x - z ≤ (x - y) + (y - z) := tsub_le_tsub_add_tsub_ennreal x y z
      _ ≤ ennDiff x y + ennDiff y z := add_le_add le_sup_left le_sup_left
  · calc z - x ≤ (z - y) + (y - x) := tsub_le_tsub_add_tsub_ennreal z y x
      _ = (y - x) + (z - y) := add_comm _ _
      _ ≤ ennDiff x y + ennDiff y z := add_le_add le_sup_right le_sup_right

private theorem ennDiff_ne_top {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) : ennDiff x y ≠ ⊤ := by
  unfold ennDiff
  exact (max_lt (lt_of_le_of_lt tsub_le_self hx.lt_top)
    (lt_of_le_of_lt tsub_le_self hy.lt_top)).ne

private theorem toReal_ennDiff {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    (ennDiff x y).toReal = |x.toReal - y.toReal| := by
  rcases le_total x y with h | h
  · have hsub : x - y = 0 := tsub_eq_zero_of_le h
    have hreal : x.toReal ≤ y.toReal := ENNReal.toReal_mono hy h
    rw [ennDiff, hsub, max_eq_right zero_le, ENNReal.toReal_sub_of_le h hy,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hreal)]
  · have hsub : y - x = 0 := tsub_eq_zero_of_le h
    have hreal : y.toReal ≤ x.toReal := ENNReal.toReal_mono hx h
    rw [ennDiff, hsub, max_eq_left zero_le, ENNReal.toReal_sub_of_le h hx,
      abs_of_nonneg (sub_nonneg.mpr hreal)]

/-- Extended-nonnegative-real indistinguishability for sequences `X, Y : ℕ → ℝ≥0∞`: for every
`c : ℕ`, there exists `N : ℕ` such that for all `n > N`,
`ennDiff (X n) (Y n) < ((n : ℝ≥0∞) ^ c)⁻¹`. Using `ennDiff` in `ℝ≥0∞` avoids totalization
collisions (`⊤.toReal = 0`) on arbitrary trace sets while matching `EnsembleIndist` identically
on `PMF Bool` ensembles. -/
def WeightIndist (X Y : ℕ → ℝ≥0∞) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n > N, ennDiff (X n) (Y n) < ((n : ℝ≥0∞) ^ c)⁻¹

/-- Semantic characterization of `WeightIndist`. -/
theorem weightIndist_iff {X Y : ℕ → ℝ≥0∞} :
    WeightIndist X Y ↔
      ∀ c : ℕ, ∃ N : ℕ, ∀ n > N, ennDiff (X n) (Y n) < ((n : ℝ≥0∞) ^ c)⁻¹ :=
  Iff.rfl

/-- `WeightIndist` is reflexive on all extended-real weight sequences. -/
theorem weightIndist_refl (X : ℕ → ℝ≥0∞) : WeightIndist X X := by
  intro c
  refine ⟨0, fun n _ ↦ ?_⟩
  rw [ennDiff_self]
  exact ENNReal.inv_pos.mpr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))

/-- `WeightIndist` is symmetric. -/
theorem weightIndist_symm {X Y : ℕ → ℝ≥0∞} (h : WeightIndist X Y) : WeightIndist Y X := by
  intro c
  obtain ⟨N, hN⟩ := h c
  exact ⟨N, fun n hn ↦ by simpa [ennDiff_comm] using hN n hn⟩

/-- `WeightIndist` is transitive on all extended-real weight sequences. -/
theorem weightIndist_trans {X Y Z : ℕ → ℝ≥0∞}
    (hXY : WeightIndist X Y) (hYZ : WeightIndist Y Z) : WeightIndist X Z := by
  intro c
  obtain ⟨N₁, hN₁⟩ := hXY (c + 1)
  obtain ⟨N₂, hN₂⟩ := hYZ (c + 1)
  refine ⟨max (max N₁ N₂) 2, fun n hn ↦ ?_⟩
  have h1 : n > N₁ := lt_of_le_of_lt ((le_max_left N₁ N₂).trans (le_max_left _ 2)) hn
  have h2 : n > N₂ := lt_of_le_of_lt ((le_max_right N₁ N₂).trans (le_max_left _ 2)) hn
  have hn2 : 2 < n := lt_of_le_of_lt (le_max_right _ 2) hn
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hpow0 : (n : ℝ≥0∞) ^ c ≠ 0 := pow_ne_zero c hn0
  have hpowtop : (n : ℝ≥0∞) ^ c ≠ ⊤ := ENNReal.pow_ne_top hntop
  have hlt1 := hN₁ n h1
  have hlt2 := hN₂ n h2
  have hsum_lt : ennDiff (X n) (Y n) + ennDiff (Y n) (Z n) <
      ((n : ℝ≥0∞) ^ (c + 1))⁻¹ + ((n : ℝ≥0∞) ^ (c + 1))⁻¹ :=
    ENNReal.add_lt_add hlt1 hlt2
  have htwo_le : ((n : ℝ≥0∞) ^ (c + 1))⁻¹ + ((n : ℝ≥0∞) ^ (c + 1))⁻¹ ≤ ((n : ℝ≥0∞) ^ c)⁻¹ := by
    rw [← two_mul, pow_succ, ENNReal.mul_inv (Or.inl hpow0) (Or.inl hpowtop),
      mul_comm (((n : ℝ≥0∞) ^ c)⁻¹), ← mul_assoc]
    have h2div : (2 : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact ENNReal.div_le_of_le_mul (by simpa using (show (2 : ℝ≥0∞) ≤ n by exact_mod_cast hn2.le))
    calc (2 : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) ^ c)⁻¹
        ≤ 1 * ((n : ℝ≥0∞) ^ c)⁻¹ := by gcongr
      _ = ((n : ℝ≥0∞) ^ c)⁻¹ := one_mul _
  exact (ennDiff_triangle (X n) (Y n) (Z n)).trans_lt (hsum_lt.trans_le htwo_le)

/-- On Boolean probability ensembles (`ℕ → Cslib.Crypto.Game`), `WeightIndist` applied to the
probability of outputting `true` coincides exactly with `EnsembleIndist` (Definition 2). -/
theorem weightIndist_of_game_iff {X Y : ℕ → Cslib.Crypto.Game} :
    WeightIndist (fun n ↦ X n true) (fun n ↦ Y n true) ↔ EnsembleIndist X Y := by
  constructor
  · intro h c
    obtain ⟨N, hN⟩ := h c
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := hN n hn
    have hX : X n true ≠ ⊤ := PMF.apply_ne_top (X n) true
    have hY : Y n true ≠ ⊤ := PMF.apply_ne_top (Y n) true
    have hpow_ne_top : ((n : ℝ≥0∞) ^ c)⁻¹ ≠ ⊤ := by
      rw [ENNReal.inv_ne_top]
      exact pow_ne_zero c (by exact_mod_cast (by omega : n ≠ 0))
    have hreal : (ennDiff (X n true) (Y n true)).toReal < (((n : ℝ≥0∞) ^ c)⁻¹).toReal :=
      (ENNReal.toReal_lt_toReal (ennDiff_ne_top hX hY) hpow_ne_top).mpr hlt
    rw [toReal_ennDiff hX hY, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_natCast] at hreal
    simpa [zpow_neg, zpow_natCast] using hreal
  · intro h c
    obtain ⟨N, hN⟩ := h c
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := hN n hn
    have hX : X n true ≠ ⊤ := PMF.apply_ne_top (X n) true
    have hY : Y n true ≠ ⊤ := PMF.apply_ne_top (Y n) true
    have hpow_ne_top : ((n : ℝ≥0∞) ^ c)⁻¹ ≠ ⊤ := by
      rw [ENNReal.inv_ne_top]
      exact pow_ne_zero c (by exact_mod_cast (by omega : n ≠ 0))
    rw [← ENNReal.toReal_lt_toReal (ennDiff_ne_top hX hY) hpow_ne_top,
      toReal_ennDiff hX hY, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]
    simpa [zpow_neg, zpow_natCast] using hlt

/-- On Boolean probability ensembles, `WeightIndist` coincides with `Cslib.Crypto.Negligible` of
`Cslib.Crypto.Game.advantage`. -/
theorem weightIndist_of_game_iff_negligible {X Y : ℕ → Cslib.Crypto.Game} :
    WeightIndist (fun n ↦ X n true) (fun n ↦ Y n true) ↔
      Negligible (fun n ↦ Game.advantage (X n) (Y n)) :=
  weightIndist_of_game_iff.trans ensembleIndist_iff_negligible

end Papers.arxiv_2401_15041
