module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Cebra, Alexander Strang, "The
   Almost Sure Evolution of Hierarchy Among Similar Competitors", arXiv:2402.06005 (v1),
   https://arxiv.org/abs/2402.06005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import Papers.arxiv_2402_06005.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Example Games, 1D Bimatrix Performance, and Random Fourier Functions

Table 2 bimatrix games (`pdPayoff`, `stagHuntPayoff`, `chickenPayoff`), 1D mixed-strategy
performance (`bimatrixExpectedAdvantage`, `symBimatrixPerf`), and random Fourier performance
functions (`randomFourierMode`, `randomFourierPerformance`) from Cebra and Strang
(`arXiv:2402.06005v1`, `main.tex:451-479, 1347, 1368, 1397, 1405-1413`).
-/

public section
namespace Papers.arxiv_2402_06005
open Filter MeasureTheory SimpleGraph Topology
open scoped BigOperators InnerProductSpace Matrix

section BimatrixGames
open Convexity (StdSimplex)
open GameTheory (IsNashEquilibrium IsMixedNashEquilibrium mixedPayoff)

/-- Two-strategy probability distribution `(p, 1 - p)` in `Convexity.StdSimplex ℝ (Fin 2)`. -/
noncomputable def twoStrategySimplex (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : StdSimplex ℝ (Fin 2) :=
  StdSimplex.duple (0 : Fin 2) (1 : Fin 2) hp0 (sub_nonneg.mpr hp1) (add_sub_cancel p 1)
theorem twoStrategySimplex_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoStrategySimplex p hp0 hp1 = StdSimplex.duple (0 : Fin 2) (1 : Fin 2) hp0
      (sub_nonneg.mpr hp1) (add_sub_cancel p 1) := by unfold twoStrategySimplex; rfl
@[simp] theorem twoStrategySimplex_weights_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoStrategySimplex p hp0 hp1).weights 0 = p := by rw [twoStrategySimplex_def]; simp
@[simp] theorem twoStrategySimplex_weights_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoStrategySimplex p hp0 hp1).weights 1 = 1 - p := by rw [twoStrategySimplex_def]; simp
private lemma stdSimplex_fin2_eq {s t : StdSimplex ℝ (Fin 2)} (h : s.weights 0 = t.weights 0) :
    s = t := by
  have := s.total_fin_two; have := t.total_fin_two; ext b; fin_cases b <;> dsimp <;> linarith
private lemma fin2_simplex_eq {σ τ : Fin 2 → StdSimplex ℝ (Fin 2)}
    (h0 : (σ 0).weights 0 = (τ 0).weights 0) (h1 : (σ 1).weights 0 = (τ 1).weights 0) :
    σ = τ := funext fun i ↦ stdSimplex_fin2_eq (by fin_cases i <;> assumption)
private lemma eq_of_le_imp {a b : ℝ} (h : a ≤ b) (hn : a < b → False) : a = b :=
  le_antisymm h (not_lt.mp hn)
private lemma fin2_pair_cases (a : Fin 2 → Fin 2) :
    a = ![0, 0] ∨ a = ![0, 1] ∨ a = ![1, 0] ∨ a = ![1, 1] := by
  rcases (by omega : a 0 = 0 ∨ a 0 = 1) with h0 | h0 <;> rcases (by omega : a 1 = 0 ∨ a 1 = 1)
    with h1 | h1 <;> simp [funext_iff, Fin.forall_fin_two, h0, h1]
theorem eq_twoStrategySimplex (τ : StdSimplex ℝ (Fin 2)) :
    τ = twoStrategySimplex (τ.weights 0) (τ.weights_nonneg 0) (τ.weights_apply_le_one 0) :=
  stdSimplex_fin2_eq (by simp)

/-- Explicit `2 × 2` real matrix `[[a, b], [c, d]]`. -/
def bimatrix2x2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
theorem bimatrix2x2_def (a b c d : ℝ) : bimatrix2x2 a b c d = Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) := by
  unfold bimatrix2x2; rfl
@[simp] theorem bimatrix2x2_apply (a b c d : ℝ) (i j : Fin 2) : bimatrix2x2 a b c d i j =
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) := by
  rw [bimatrix2x2_def]; rfl
/-- Symmetric two-player normal-form payoff on `Fin 2 → Fin 2` with payoff matrix `A`. -/
def symBimatrixPayoff (A : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) (a : Fin 2 → Fin 2) : ℝ :=
  A (a i) (a (1 - i))
theorem symBimatrixPayoff_def (A : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) (a : Fin 2 → Fin 2) :
    symBimatrixPayoff A i a = A (a i) (a (1 - i)) := by unfold symBimatrixPayoff; rfl
@[simp] theorem symBimatrixPayoff_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → Fin 2) :
    symBimatrixPayoff A 0 a = A (a 0) (a 1) := by rw [symBimatrixPayoff_def]; simp
@[simp] theorem symBimatrixPayoff_one (A : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → Fin 2) :
    symBimatrixPayoff A 1 a = A (a 1) (a 0) := by rw [symBimatrixPayoff_def]; simp

private lemma isNashEquilibrium_symBimatrix_iff (A : Matrix (Fin 2) (Fin 2) ℝ)
    (a : Fin 2 → Fin 2) : IsNashEquilibrium (symBimatrixPayoff A) a ↔
      (A (1 - a 0) (a 1) ≤ A (a 0) (a 1) ∧ A (1 - a 1) (a 0) ≤ A (a 1) (a 0)) := by
  rw [GameTheory.isNashEquilibrium_iff]; refine ⟨fun h ↦ ⟨by simpa using h 0 (1 - a 0),
    by simpa using h 1 (1 - a 1)⟩, fun ⟨h0, h1⟩ i y ↦ ?_⟩
  rcases fin2_pair_cases a with rfl | rfl | rfl | rfl <;> fin_cases i <;> fin_cases y <;> simp_all
private lemma mixedPayoff_symBimatrix_single (A : Matrix (Fin 2) (Fin 2) ℝ)
    (σ : Fin 2 → StdSimplex ℝ (Fin 2)) (i b : Fin 2) :
    mixedPayoff (symBimatrixPayoff A) i (Function.update σ i (.single b)) =
      (σ (1 - i)).weights 0 * A b 0 + (1 - (σ (1 - i)).weights 0) * A b 1 := by
  have hw (k : Fin 2) : (σ k).weights 1 = 1 - (σ k).weights 0 := by linarith [(σ k).total_fin_two]
  have hp (d : Fin 2) : Function.update (Function.update σ i (.single b)) (1 - i) (.single d) =
      fun k ↦ .single (if k = i then b else d) := by ext k c; fin_cases i <;> fin_cases k <;> simp
  rw [show Function.update σ i (.single b) = Function.update (Function.update σ i (.single b))
    (1 - i) (σ (1 - i)) by ext k c; fin_cases i <;> fin_cases k <;> simp,
    GameTheory.mixedPayoff_update_any_eq_sum (symBimatrixPayoff A) i (1 - i), Fin.sum_univ_two,
    hp 0, hp 1]
  fin_cases i <;> simp [GameTheory.mixedPayoff_single, hw]
private def symDiff (A : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ) : ℝ :=
  q * (A 0 0 - A 1 0) + (1 - q) * (A 0 1 - A 1 1)
private lemma isMixedNashEquilibrium_symBimatrix_iff (A : Matrix (Fin 2) (Fin 2) ℝ)
    (σ : Fin 2 → StdSimplex ℝ (Fin 2)) : IsMixedNashEquilibrium (symBimatrixPayoff A) σ ↔
      ((0 < (σ 0).weights 0 → 0 ≤ symDiff A ((σ 1).weights 0)) ∧
       ((σ 0).weights 0 < 1 → symDiff A ((σ 1).weights 0) ≤ 0)) ∧
      ((0 < (σ 1).weights 0 → 0 ≤ symDiff A ((σ 0).weights 0)) ∧
       ((σ 1).weights 0 < 1 → symDiff A ((σ 0).weights 0) ≤ 0)) := by
  have hi (i : Fin 2) : (∀ a b : Fin 2, 0 < (σ i).weights a →
      mixedPayoff (symBimatrixPayoff A) i (Function.update σ i (.single b)) ≤
      mixedPayoff (symBimatrixPayoff A) i (Function.update σ i (.single a))) ↔
      ((0 < (σ i).weights 0 → 0 ≤ symDiff A ((σ (1 - i)).weights 0)) ∧
       ((σ i).weights 0 < 1 → symDiff A ((σ (1 - i)).weights 0) ≤ 0)) := by
    have hw1 : 0 < (σ i).weights 1 ↔ (σ i).weights 0 < 1 := by
      have := (σ i).total_fin_two; constructor <;> intro <;> linarith
    simp only [Fin.forall_fin_two, hw1, mixedPayoff_symBimatrix_single, symDiff, mul_sub,
      sub_mul]
    exact ⟨fun ⟨⟨_, ha⟩, ⟨hb, _⟩⟩ ↦ ⟨fun h ↦ by linarith [ha h], fun h ↦ by linarith [hb h]⟩,
      fun ⟨ha, hb⟩ ↦ ⟨⟨fun _ ↦ le_rfl, fun h ↦ by linarith [ha h]⟩,
        ⟨fun h ↦ by linarith [hb h], fun _ ↦ le_rfl⟩⟩⟩
  rw [GameTheory.isMixedNashEquilibrium_iff_support, Fin.forall_fin_two, hi 0, hi 1]; simp

/-- Table 2 Prisoner's Dilemma payoff `[[(2,2), (0,3)], [(3,0), (1,1)]]` (`main.tex:460-463`). -/
def pdPayoff (i : Fin 2) (a : Fin 2 → Fin 2) : ℝ := symBimatrixPayoff (bimatrix2x2 2 0 3 1) i a
theorem pdPayoff_def (i : Fin 2) (a : Fin 2 → Fin 2) :
    pdPayoff i a = symBimatrixPayoff (bimatrix2x2 2 0 3 1) i a := by unfold pdPayoff; rfl
theorem pdPayoff_eq_prisonersDilemmaPayoff : pdPayoff = GameTheory.prisonersDilemmaPayoff := by
  ext i a; rcases fin2_pair_cases a with rfl | rfl | rfl | rfl <;> fin_cases i <;>
    simp [pdPayoff_def, GameTheory.prisonersDilemmaPayoff_zero,
      GameTheory.prisonersDilemmaPayoff_one] <;> norm_num
/-- Mutual defection `(1, 1)` is the unique pure Nash equilibrium of the Prisoner's Dilemma. -/
theorem pdPayoff_pure_ne_iff (a : Fin 2 → Fin 2) :
    IsNashEquilibrium pdPayoff a ↔ a = fun _ ↦ 1 := by
  rw [pdPayoff_eq_prisonersDilemmaPayoff]
  exact GameTheory.isNashEquilibrium_prisonersDilemma_iff a
/-- Refutation of `main.tex:1368`: always cooperating `(0, 0)` is not a pure Nash equilibrium. -/
theorem pdPayoff_not_pure_ne_cooperate : ¬ IsNashEquilibrium pdPayoff (fun _ ↦ 0) := by
  rw [pdPayoff_eq_prisonersDilemmaPayoff]
  exact GameTheory.not_isNashEquilibrium_const_zero_prisonersDilemma
/-- Mutual defection is the unique mixed Nash equilibrium of the Prisoner's Dilemma. -/
theorem pdPayoff_mixed_ne_iff (σ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium pdPayoff σ ↔ σ = fun _ ↦ StdSimplex.single 1 := by
  rw [show pdPayoff = _ from funext fun i ↦ funext (pdPayoff_def i),
    isMixedNashEquilibrium_symBimatrix_iff]; simp only [symDiff, bimatrix2x2_apply]
  refine ⟨?_, fun h ↦ by subst h; simp⟩; rintro ⟨⟨h0a, _⟩, ⟨h1a, _⟩⟩; norm_num at h0a h1a
  exact fin2_simplex_eq (by simp [le_antisymm h0a ((σ 0).weights_nonneg 0)])
    (by simp [le_antisymm h1a ((σ 1).weights_nonneg 0)])

/-- Table 2 Stag Hunt payoff `[[(6,6), (1,3)], [(3,1), (2,2)]]` (`main.tex:464-467`). -/
def stagHuntPayoff (i : Fin 2) (a : Fin 2 → Fin 2) : ℝ :=
  symBimatrixPayoff (bimatrix2x2 6 1 3 2) i a
theorem stagHuntPayoff_def (i : Fin 2) (a : Fin 2 → Fin 2) :
    stagHuntPayoff i a = symBimatrixPayoff (bimatrix2x2 6 1 3 2) i a := by
  unfold stagHuntPayoff; rfl
/-- Stag Hunt has exactly two pure Nash equilibria: `(0, 0)` (Stag) and `(1, 1)` (Hare). -/
theorem stagHuntPayoff_pure_ne_iff (a : Fin 2 → Fin 2) :
    IsNashEquilibrium stagHuntPayoff a ↔ (a = fun _ ↦ 0) ∨ (a = fun _ ↦ 1) := by
  rw [show stagHuntPayoff = _ from funext fun i ↦ funext (stagHuntPayoff_def i),
    isNashEquilibrium_symBimatrix_iff]; rcases fin2_pair_cases a with rfl | rfl | rfl | rfl
    <;> simp [funext_iff, Fin.forall_fin_two]; norm_num
/-- Mixed Nash equilibria of Stag Hunt: `(0, 0)`, `(1, 1)`, or symmetric Stag weight `1 / 4`
(`0.25`, `main.tex:1368`). -/
theorem stagHuntPayoff_mixed_ne_iff (σ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium stagHuntPayoff σ ↔
      σ = (fun _ ↦ StdSimplex.single 0) ∨ σ = (fun _ ↦ StdSimplex.single 1) ∨
      σ = (fun _ ↦ twoStrategySimplex (1 / 4) (by norm_num) (by norm_num)) := by
  rw [show stagHuntPayoff = _ from funext fun i ↦ funext (stagHuntPayoff_def i),
    isMixedNashEquilibrium_symBimatrix_iff]; simp only [symDiff, bimatrix2x2_apply]
  refine ⟨?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> simp <;> norm_num⟩
  rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩; norm_num at h0a h0b h1a h1b
  rcases eq_or_lt_of_le ((σ 0).weights_nonneg 0) with hpz | hppos
  · exact Or.inr (Or.inl (fin2_simplex_eq (by simp [← hpz])
      (by simp [eq_of_le_imp ((σ 1).weights_nonneg 0) fun h ↦ by linarith [h1a h]])))
  · rcases eq_or_lt_of_le ((σ 0).weights_apply_le_one 0) with hpone | hplt1
    · exact Or.inl (fin2_simplex_eq (by simp [hpone])
        (by simp [eq_of_le_imp ((σ 1).weights_apply_le_one 0) fun h ↦ by linarith [h1b h]]))
    · exact Or.inr (Or.inr (fin2_simplex_eq
        (by simp; linarith [h1a (by linarith [h0a hppos]), h1b (by linarith [h0b hplt1])])
        (by simp; linarith [h0a hppos, h0b hplt1])))
theorem stagHuntPayoff_mixed_ne : IsMixedNashEquilibrium stagHuntPayoff
    (fun _ ↦ twoStrategySimplex (1 / 4) (by norm_num) (by norm_num)) :=
  (stagHuntPayoff_mixed_ne_iff _).mpr (Or.inr (Or.inr rfl))

/-- Table 2 Chicken payoff `[[(1000,1000), (999,1001)], [(1001,999), (0,0)]]`
(`main.tex:468-471`). -/
def chickenPayoff (i : Fin 2) (a : Fin 2 → Fin 2) : ℝ :=
  symBimatrixPayoff (bimatrix2x2 1000 999 1001 0) i a
theorem chickenPayoff_def (i : Fin 2) (a : Fin 2 → Fin 2) :
    chickenPayoff i a = symBimatrixPayoff (bimatrix2x2 1000 999 1001 0) i a := by
  unfold chickenPayoff; rfl
/-- The pure Nash equilibria of Chicken are the asymmetric profiles `(0, 1)` and `(1, 0)`. -/
theorem chickenPayoff_pure_ne_iff (a : Fin 2 → Fin 2) :
    IsNashEquilibrium chickenPayoff a ↔ a 0 ≠ a 1 := by
  rw [show chickenPayoff = _ from funext fun i ↦ funext (chickenPayoff_def i),
    isNashEquilibrium_symBimatrix_iff]
  rcases fin2_pair_cases a with rfl | rfl | rfl | rfl <;> simp <;> norm_num
/-- Refutation of `main.tex:1368`: always staying straight `(1, 1)` is not a pure NE. -/
theorem chickenPayoff_not_pure_ne_stay : ¬ IsNashEquilibrium chickenPayoff (fun _ ↦ 1) := by
  rw [chickenPayoff_pure_ne_iff]; simp
/-- Always swerving `(0, 0)` is likewise not a pure NE of Chicken. -/
theorem chickenPayoff_not_pure_ne_swerve : ¬ IsNashEquilibrium chickenPayoff (fun _ ↦ 0) := by
  rw [chickenPayoff_pure_ne_iff]; simp
/-- Mixed Nash equilibria of Chicken: `(0, 1)`, `(1, 0)`, and the symmetric mixed equilibrium
swerving with probability `999 / 1000` (`0.999`, `main.tex:1368`). -/
theorem chickenPayoff_mixed_ne_iff (σ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium chickenPayoff σ ↔
      (σ 0 = StdSimplex.single 0 ∧ σ 1 = StdSimplex.single 1) ∨
      (σ 0 = StdSimplex.single 1 ∧ σ 1 = StdSimplex.single 0) ∨
      σ = (fun _ ↦ twoStrategySimplex (999 / 1000) (by norm_num) (by norm_num)) := by
  rw [show chickenPayoff = _ from funext fun i ↦ funext (chickenPayoff_def i),
    isMixedNashEquilibrium_symBimatrix_iff]; simp only [symDiff, bimatrix2x2_apply]
  refine ⟨?_, fun h ↦ by rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | rfl <;> simp_all <;> norm_num⟩
  rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩; norm_num at h0a h0b h1a h1b
  rcases eq_or_lt_of_le ((σ 0).weights_nonneg 0) with hpz | hppos
  · exact Or.inr (Or.inl ⟨stdSimplex_fin2_eq (by simp [← hpz]), stdSimplex_fin2_eq
      (by simp [eq_of_le_imp ((σ 1).weights_apply_le_one 0) fun h ↦ by linarith [h1b h]])⟩)
  · rcases eq_or_lt_of_le ((σ 0).weights_apply_le_one 0) with hpone | hplt1
    · exact Or.inl ⟨stdSimplex_fin2_eq (by simp [hpone]), stdSimplex_fin2_eq
        (by simp [eq_of_le_imp ((σ 1).weights_nonneg 0) fun h ↦ by linarith [h1a h]])⟩
    · exact Or.inr (Or.inr (fin2_simplex_eq
        (by simp; linarith [h1a (by linarith [h0b hplt1]), h1b (by linarith [h0a hppos])])
        (by simp; linarith [h0a hppos, h0b hplt1])))
theorem chickenPayoff_mixed_ne : IsMixedNashEquilibrium chickenPayoff
    (fun _ ↦ twoStrategySimplex (999 / 1000) (by norm_num) (by norm_num)) :=
  (chickenPayoff_mixed_ne_iff _).mpr (Or.inr (Or.inr rfl))
theorem chickenPayoff_unique_symmetric_mixed_ne {τ : StdSimplex ℝ (Fin 2)}
    (h : IsMixedNashEquilibrium chickenPayoff (fun _ ↦ τ)) :
    τ = twoStrategySimplex (999 / 1000) (by norm_num) (by norm_num) := by
  rcases (chickenPayoff_mixed_ne_iff _).mp h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | heq <;> first
    | exact congr_fun heq 0
    | exact absurd (congr_arg (fun s ↦ s.weights 0) (h0.symm.trans h1)) (by simp)

end BimatrixGames

section OneDimBimatrixPerformance

/-- Expected payoff of player `0` using `(x, 1 - x)` against player `1` using `(y, 1 - y)`. -/
def bimatrixMixedPayoff0 (u : Fin 2 → (Fin 2 → Fin 2) → ℝ) (x y : ℝ) : ℝ :=
  x * y * u 0 ![0, 0] + x * (1 - y) * u 0 ![0, 1] +
    (1 - x) * y * u 0 ![1, 0] + (1 - x) * (1 - y) * u 0 ![1, 1]
theorem bimatrixMixedPayoff0_def (u : Fin 2 → (Fin 2 → Fin 2) → ℝ) (x y : ℝ) :
    bimatrixMixedPayoff0 u x y = x * y * u 0 ![0, 0] + x * (1 - y) * u 0 ![0, 1] +
      (1 - x) * y * u 0 ![1, 0] + (1 - x) * (1 - y) * u 0 ![1, 1] := by
  unfold bimatrixMixedPayoff0; rfl
theorem bimatrixMixedPayoff0_eq_mixedPayoff (u : Fin 2 → (Fin 2 → Fin 2) → ℝ)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    bimatrixMixedPayoff0 u x y = GameTheory.mixedPayoff u 0
      ![twoStrategySimplex x hx0 hx1, twoStrategySimplex y hy0 hy1] := by
  rw [bimatrixMixedPayoff0_def, GameTheory.mixedPayoff_apply, show (Finset.univ : Finset
    (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} by ext a; rcases fin2_pair_cases a
      with rfl | rfl | rfl | rfl <;> simp]
  simp [Finset.sum_insert, Fin.prod_univ_two]; ring
/-- Pairwise expected payoff advantage of `(x, 1 - x)` vs `(y, 1 - y)`. -/
def bimatrixExpectedAdvantage (u : Fin 2 → (Fin 2 → Fin 2) → ℝ) (x y : ℝ) : ℝ :=
  bimatrixMixedPayoff0 u x y - bimatrixMixedPayoff0 u y x
theorem bimatrixExpectedAdvantage_def (u : Fin 2 → (Fin 2 → Fin 2) → ℝ) (x y : ℝ) :
    bimatrixExpectedAdvantage u x y =
      bimatrixMixedPayoff0 u x y - bimatrixMixedPayoff0 u y x := by
  unfold bimatrixExpectedAdvantage; rfl
theorem bimatrixExpectedAdvantage_eq_linear_diff (u : Fin 2 → (Fin 2 → Fin 2) → ℝ) (x y : ℝ) :
    bimatrixExpectedAdvantage u x y =
      (u 0 ![0, 1] - u 0 ![1, 0]) * x - (u 0 ![0, 1] - u 0 ![1, 0]) * y := by
  rw [bimatrixExpectedAdvantage_def, bimatrixMixedPayoff0_def, bimatrixMixedPayoff0_def]; ring
theorem bimatrixExpectedAdvantage_isSkewSymmetric (u : Fin 2 → (Fin 2 → Fin 2) → ℝ) :
    IsSkewSymmetric (bimatrixExpectedAdvantage u) := by
  rw [isSkewSymmetric_iff]; intro x y; simp only [bimatrixExpectedAdvantage_eq_linear_diff]; ring
theorem bimatrixExpectedAdvantage_isPerfectlyTransitiveNetwork
    (u : Fin 2 → (Fin 2 → Fin 2) → ℝ) {V : Type*} (G : SimpleGraph V) (X : V → ℝ) :
    IsPerfectlyTransitiveNetwork G X (bimatrixExpectedAdvantage u) :=
  (isPerfectlyTransitiveNetwork_iff G X _).mpr ⟨fun t ↦ (u 0 ![0, 1] - u 0 ![1, 0]) * t,
    fun i j _ ↦ bimatrixExpectedAdvantage_eq_linear_diff u (X i) (X j)⟩
/-- Skew-symmetrized 1D mixed-strategy performance (`main.tex:1347, 1397`). -/
def symBimatrixPerf (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) : ℝ :=
  (![x, 1 - x] ⬝ᵥ A *ᵥ ![y, 1 - y]) - (![y, 1 - y] ⬝ᵥ A *ᵥ ![x, 1 - x])
theorem symBimatrixPerf_def (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) : symBimatrixPerf A x y =
    (![x, 1 - x] ⬝ᵥ A *ᵥ ![y, 1 - y]) - (![y, 1 - y] ⬝ᵥ A *ᵥ ![x, 1 - x]) := by
  unfold symBimatrixPerf; rfl
theorem symBimatrixPerf_eq_bimatrixExpectedAdvantage (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    symBimatrixPerf A x y = bimatrixExpectedAdvantage (symBimatrixPayoff A) x y := by
  rw [symBimatrixPerf_def, bimatrixExpectedAdvantage_def, bimatrixMixedPayoff0_def,
    bimatrixMixedPayoff0_def]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
theorem symBimatrixPerf_eq_linear_diff (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    symBimatrixPerf A x y = (A 0 1 - A 1 0) * x - (A 0 1 - A 1 0) * y := by
  rw [symBimatrixPerf_eq_bimatrixExpectedAdvantage, bimatrixExpectedAdvantage_eq_linear_diff]
  simp
theorem symBimatrixPerf_isSkewSymmetric (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSkewSymmetric (symBimatrixPerf A) := by
  rw [isSkewSymmetric_iff]; intro x y; simp only [symBimatrixPerf_eq_linear_diff]; ring
theorem symBimatrixPerf_isPerfectlyTransitiveNetwork (A : Matrix (Fin 2) (Fin 2) ℝ)
    {V : Type*} (G : SimpleGraph V) (X : V → ℝ) :
    IsPerfectlyTransitiveNetwork G X (symBimatrixPerf A) :=
  (isPerfectlyTransitiveNetwork_iff G X _).mpr ⟨fun t ↦ (A 0 1 - A 1 0) * t,
    fun i j _ ↦ symBimatrixPerf_eq_linear_diff A (X i) (X j)⟩
/-- Skew-symmetric 1D quadratic performance is perfectly transitive (`main.tex:1347`). -/
theorem oneDimQuadratic_isPerfectlyTransitiveNetwork (g hxx hxy : ℝ)
    (hskew : IsSkewSymmetric fun x y : ℝ ↦
      g * (x - y) + (1 / 2 : ℝ) * hxx * (x ^ 2 - y ^ 2) + hxy * x * y)
    {V : Type*} (G : SimpleGraph V) (X : V → ℝ) :
    IsPerfectlyTransitiveNetwork G X (fun x y : ℝ ↦
      g * (x - y) + (1 / 2 : ℝ) * hxx * (x ^ 2 - y ^ 2) + hxy * x * y) := by
  rw [isSkewSymmetric_iff] at hskew; rw [isPerfectlyTransitiveNetwork_iff]
  have hxy0 : hxy = 0 := by linarith [hskew 1 1]
  refine ⟨fun t ↦ g * t + (1 / 2 : ℝ) * hxx * t ^ 2, fun i j _ ↦ ?_⟩; rw [hxy0]; ring

end OneDimBimatrixPerformance

section RandomFourierPerformance

private lemma abs_mul_le_of_le_one {x y B : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ B) : |x * y| ≤ B := by
  rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
private lemma abs_mul2_le {s₁ s₂ : ℝ} (x : ℝ) {B : ℝ} (h1 : |s₁| ≤ 1) (h2 : |s₂| ≤ 1)
    (hx : |x| ≤ B) : |s₁ * s₂ * x| ≤ B := by
  rw [mul_assoc]; exact abs_mul_le_of_le_one h1 (abs_mul_le_of_le_one h2 hx)

/-- Cubic remainder constant for one trigonometric product mode of frequency scale `R`. -/
noncomputable def trigQuadErrorConst (R : ℝ) : ℝ :=
  (2 + 2 * R + 2 * R ^ 2) * (R ^ 4 / 12 + R ^ 3 / 6) + (R ^ 4 / 2 + R ^ 3)
theorem trigQuadErrorConst_def (R : ℝ) : trigQuadErrorConst R =
    (2 + 2 * R + 2 * R ^ 2) * (R ^ 4 / 12 + R ^ 3 / 6) + (R ^ 4 / 2 + R ^ 3) := by
  unfold trigQuadErrorConst; rfl
theorem trigQuadErrorConst_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ trigQuadErrorConst R := by
  rw [trigQuadErrorConst_def]; positivity
private noncomputable def trigQuadPoly (A B a b : ℝ) : ℝ :=
  Real.sin A * Real.cos B + (Real.cos A * Real.cos B * a - Real.sin A * Real.sin B * b) -
    (1 / 2 : ℝ) * Real.sin A * Real.cos B * (a ^ 2 + b ^ 2) - Real.cos A * Real.sin B * a * b
private lemma abs_trig_lin_rem_le (u v t R d : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hR : 0 ≤ R) (hd2 : d ≤ 2) (ht : |t| ≤ R * d) :
    |u * (Real.cos t - (1 - t ^ 2 / 2)) + v * (Real.sin t - t)| ≤
      (R ^ 4 / 12 + R ^ 3 / 6) * d ^ 3 := by
  have hcos : |Real.cos t - (1 - t ^ 2 / 2)| ≤ |t| ^ 4 / 24 := by
    have hsin2 : Real.sin (t / 2) ^ 2 = 1 / 2 - Real.cos t / 2 := by
      simpa [mul_div_cancel₀] using Real.sin_sq_eq_half_sub (x := t / 2)
    rw [show Real.cos t - (1 - t ^ 2 / 2) = 2 * (t / 2 - Real.sin (t / 2)) *
        (t / 2 + Real.sin (t / 2)) by linarith [hsin2],
      abs_mul, abs_mul, abs_two]
    have hsum : |t / 2 + Real.sin (t / 2)| ≤ |t| := by
      have h1 := abs_add_le (t / 2) (Real.sin (t / 2))
      have h2 := Real.abs_sin_le_abs (x := t / 2)
      rw [abs_div, abs_two] at h1 h2
      linarith
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sub_sin_le _) (by norm_num))
      hsum (abs_nonneg _) (by positivity)).trans_eq (by simp [abs_div]; ring)
  have ht3 : |t| ^ 3 ≤ (R * d) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) ht 3
  have ht2 : |t| ≤ 2 * R := ht.trans (by nlinarith)
  have hc : |Real.cos t - (1 - t ^ 2 / 2)| ≤ (R ^ 4 / 12) * d ^ 3 := hcos.trans <|
    (div_le_div_of_nonneg_right ((show |t| ^ 4 = |t| * |t| ^ 3 by ring).le.trans
      (mul_le_mul ht2 ht3 (by positivity) (by positivity)))
      (by norm_num)).trans_eq (by ring)
  have hs : |Real.sin t - t| ≤ (R ^ 3 / 6) * d ^ 3 := by
    rw [abs_sub_comm]; exact (Real.abs_sub_sin_le t).trans <|
      (div_le_div_of_nonneg_right ht3 (by norm_num)).trans_eq (by ring)
  exact ((abs_add_le _ _).trans (add_le_add (abs_mul_le_of_le_one hu hc)
    (abs_mul_le_of_le_one hv hs))).trans_eq (by ring)
private lemma abs_sin_cos_sub_trigQuadPoly_le (A B a b R d : ℝ)
    (hR : 0 ≤ R) (hd0 : 0 ≤ d) (hd2 : d ≤ 2) (ha : |a| ≤ R * d) (hb : |b| ≤ R * d) :
    |Real.sin (A + a) * Real.cos (B + b) - trigQuadPoly A B a b| ≤
      trigQuadErrorConst R * d ^ 3 := by
  let ps := Real.sin A * (1 - a ^ 2 / 2) + Real.cos A * a
  let rs := Real.sin A * (Real.cos a - (1 - a ^ 2 / 2)) + Real.cos A * (Real.sin a - a)
  let pc := Real.cos B * (1 - b ^ 2 / 2) - Real.sin B * b
  let rc := Real.cos B * (Real.cos b - (1 - b ^ 2 / 2)) + (-Real.sin B) * (Real.sin b - b)
  have hrs := abs_trig_lin_rem_le (Real.sin A) (Real.cos A) a R d
    (Real.abs_sin_le_one A) (Real.abs_cos_le_one A) hR hd2 ha
  have hrc := abs_trig_lin_rem_le (Real.cos B) (-Real.sin B) b R d
    (Real.abs_cos_le_one B) (by simpa using Real.abs_sin_le_one B) hR hd2 hb
  have ha2 : |a| ≤ 2 * R := ha.trans (by nlinarith)
  have hps : |ps| ≤ 1 + 2 * R + 2 * R ^ 2 := by
    linarith [abs_add_le (Real.sin A * (1 - a ^ 2 / 2)) (Real.cos A * a),
      abs_mul_le_of_le_one (Real.abs_sin_le_one A) (show |1 - a ^ 2 / 2| ≤ 1 + 2 * R ^ 2 from
        abs_le.mpr ⟨by nlinarith [sq_abs a, pow_le_pow_left₀ (abs_nonneg a) ha2 2],
          by nlinarith [sq_nonneg R]⟩),
      abs_mul_le_of_le_one (Real.abs_cos_le_one A) ha2]
  have hc {u v : ℝ} (hu : |u| ≤ R * d) (hv : |v| ≤ R * d) :
      |u * v ^ 2 / 2| ≤ (R ^ 3 / 2) * d ^ 3 :=
    (by simp [abs_div, abs_mul, abs_pow] : |u * v ^ 2 / 2| = |u| * |v| ^ 2 / 2).trans_le <|
      (div_le_div_of_nonneg_right (mul_le_mul hu (pow_le_pow_left₀ (abs_nonneg _) hv 2)
        (by positivity) (by positivity)) (by norm_num)).trans_eq (by ring)
  have b1 : |a ^ 2 * b ^ 2 / 4| ≤ (R ^ 4 / 2) * d ^ 3 := by
    rw [show a ^ 2 * b ^ 2 / 4 = (a / 2) * (a * b ^ 2 / 2) by ring, abs_mul]
    exact (mul_le_mul (by rw [abs_div, abs_two]; linarith) (hc ha hb)
      (abs_nonneg _) hR).trans_eq (by ring)
  have hpoly : |ps * pc - trigQuadPoly A B a b| ≤ (R ^ 4 / 2 + R ^ 3) * d ^ 3 := by
    rw [show ps * pc - trigQuadPoly A B a b = (Real.sin A * Real.cos B * (a ^ 2 * b ^ 2 / 4) -
      Real.cos A * Real.cos B * (a * b ^ 2 / 2)) + Real.sin A * Real.sin B * (b * a ^ 2 / 2)
        by dsimp [ps, pc, trigQuadPoly]; ring]
    refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
    linarith [abs_mul2_le _ (Real.abs_sin_le_one A) (Real.abs_cos_le_one B) b1,
      abs_mul2_le _ (Real.abs_cos_le_one A) (Real.abs_cos_le_one B) (hc ha hb),
      abs_mul2_le _ (Real.abs_sin_le_one A) (Real.abs_sin_le_one B) (hc hb ha)]
  rw [show Real.sin (A + a) * Real.cos (B + b) - trigQuadPoly A B a b = Real.cos (B + b) * rs +
    ps * rc + (ps * pc - trigQuadPoly A B a b) by
      rw [Real.sin_add, Real.cos_add]; dsimp [ps, rs, pc, rc]; ring]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans <|
    (add_le_add (add_le_add (abs_mul_le_of_le_one (Real.abs_cos_le_one _) hrs)
      ((abs_mul ps rc).trans_le (mul_le_mul hps hrc (abs_nonneg _) (by positivity))))
      hpoly).trans_eq (by rw [trigQuadErrorConst_def]; ring)
private lemma sum_ite_pair_diff {T : ℕ} (i j : Fin T) (K : ℝ) (u v : Fin T → ℝ) :
    ∑ r : Fin T, (∑ s : Fin T, K * ((if r = j ∧ s = i then (1 : ℝ) else 0) -
      (if r = i ∧ s = j then (1 : ℝ) else 0)) * v s) * u r = K * (u j * v i - u i * v j) := by
  simp only [mul_sub, sub_mul, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_mul, ← Fintype.sum_prod_type', ← Prod.mk.injEq, Prod.eta,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

section ModeDefs
variable {T : ℕ} (k : ℕ) (α φ : ℝ) (i j : Fin T)

/-- Single skew-symmetric Fourier interaction mode (`main.tex:1405-1409`). -/
noncomputable def randomFourierMode (x y : EuclideanSpace ℝ (Fin T)) : ℝ :=
  (α / ((k : ℝ) ^ 2)) *
    (Real.sin (2 * Real.pi * k * (x i - φ)) * Real.cos (2 * Real.pi * k * (y j - φ)) -
     Real.sin (2 * Real.pi * k * (y i - φ)) * Real.cos (2 * Real.pi * k * (x j - φ)))
theorem randomFourierMode_def (x y : EuclideanSpace ℝ (Fin T)) :
    randomFourierMode k α φ i j x y = (α / ((k : ℝ) ^ 2)) *
      (Real.sin (2 * Real.pi * k * (x i - φ)) * Real.cos (2 * Real.pi * k * (y j - φ)) -
       Real.sin (2 * Real.pi * k * (y i - φ)) * Real.cos (2 * Real.pi * k * (x j - φ))) := by
  unfold randomFourierMode; rfl
theorem randomFourierMode_isSkewSymmetric : IsSkewSymmetric (randomFourierMode k α φ i j) := by
  rw [isSkewSymmetric_iff]; intro x y; rw [randomFourierMode_def, randomFourierMode_def]; ring
theorem randomFourierMode_continuous : Continuous fun p : EuclideanSpace ℝ (Fin T) ×
    EuclideanSpace ℝ (Fin T) ↦ randomFourierMode k α φ i j p.1 p.2 := by
  simp only [randomFourierMode_def]; fun_prop
theorem randomFourierMode_abs_le (x y : EuclideanSpace ℝ (Fin T)) :
    |randomFourierMode k α φ i j x y| ≤ 2 * |α| / ((k : ℝ) ^ 2) := by
  rw [randomFourierMode_def, abs_mul, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
  have hsc (a b : ℝ) := abs_mul_le_of_le_one (Real.abs_sin_le_one a) (Real.abs_cos_le_one b)
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hsc _ _) (hsc _ _)))
    (div_nonneg (abs_nonneg _) (sq_nonneg _))).trans_eq (by ring)

/-- Gradient vector at `z` of `randomFourierMode`. -/
noncomputable def randomFourierModeGrad (z : EuclideanSpace ℝ (Fin T)) :
    EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun t : Fin T ↦ (α / ((k : ℝ) ^ 2)) * (2 * Real.pi * k) *
    ((if t = i then Real.cos (2 * Real.pi * k * (z i - φ)) *
        Real.cos (2 * Real.pi * k * (z j - φ)) else 0) +
     (if t = j then Real.sin (2 * Real.pi * k * (z i - φ)) *
        Real.sin (2 * Real.pi * k * (z j - φ)) else 0))
@[simp] theorem randomFourierModeGrad_apply (z : EuclideanSpace ℝ (Fin T)) (t : Fin T) :
    randomFourierModeGrad k α φ i j z t = (α / ((k : ℝ) ^ 2)) * (2 * Real.pi * k) *
      ((if t = i then Real.cos (2 * Real.pi * k * (z i - φ)) *
          Real.cos (2 * Real.pi * k * (z j - φ)) else 0) +
       (if t = j then Real.sin (2 * Real.pi * k * (z i - φ)) *
          Real.sin (2 * Real.pi * k * (z j - φ)) else 0)) := by
  unfold randomFourierModeGrad; rfl
/-- Pure second-derivative matrix `H_xx` at `z` of `randomFourierMode`. -/
noncomputable def randomFourierModeHessXX (z : EuclideanSpace ℝ (Fin T)) :
    Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun r s ↦ if r = s then (α / ((k : ℝ) ^ 2)) * ((2 * Real.pi * k) ^ 2) *
    Real.sin (2 * Real.pi * k * (z i - φ)) * Real.cos (2 * Real.pi * k * (z j - φ)) *
    ((if r = j then (1 : ℝ) else 0) - (if r = i then (1 : ℝ) else 0)) else 0
@[simp] theorem randomFourierModeHessXX_apply (z : EuclideanSpace ℝ (Fin T)) (r s : Fin T) :
    randomFourierModeHessXX k α φ i j z r s =
      if r = s then (α / ((k : ℝ) ^ 2)) * ((2 * Real.pi * k) ^ 2) *
        Real.sin (2 * Real.pi * k * (z i - φ)) * Real.cos (2 * Real.pi * k * (z j - φ)) *
        ((if r = j then (1 : ℝ) else 0) - (if r = i then (1 : ℝ) else 0)) else 0 := by
  unfold randomFourierModeHessXX; rfl
/-- Mixed second-derivative matrix `H_xy` at `z` of `randomFourierMode`. -/
noncomputable def randomFourierModeHessXY (z : EuclideanSpace ℝ (Fin T)) :
    Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun r s ↦ (α / ((k : ℝ) ^ 2)) * ((2 * Real.pi * k) ^ 2) *
    Real.cos (2 * Real.pi * k * (z i - φ)) * Real.sin (2 * Real.pi * k * (z j - φ)) *
    ((if r = j ∧ s = i then (1 : ℝ) else 0) - (if r = i ∧ s = j then (1 : ℝ) else 0))
@[simp] theorem randomFourierModeHessXY_apply (z : EuclideanSpace ℝ (Fin T)) (r s : Fin T) :
    randomFourierModeHessXY k α φ i j z r s =
      (α / ((k : ℝ) ^ 2)) * ((2 * Real.pi * k) ^ 2) * Real.cos (2 * Real.pi * k * (z i - φ)) *
        Real.sin (2 * Real.pi * k * (z j - φ)) *
        ((if r = j ∧ s = i then (1 : ℝ) else 0) - (if r = i ∧ s = j then (1 : ℝ) else 0)) := by
  unfold randomFourierModeHessXY; rfl
theorem randomFourierModeHessXX_isSymm (z : EuclideanSpace ℝ (Fin T)) :
    (randomFourierModeHessXX k α φ i j z).IsSymm := by
  ext r s; simp only [Matrix.transpose_apply, randomFourierModeHessXX_apply]
  by_cases h : r = s <;> simp [h, ne_comm]
theorem randomFourierModeHessXY_skew (z : EuclideanSpace ℝ (Fin T)) :
    (randomFourierModeHessXY k α φ i j z)ᵀ = -randomFourierModeHessXY k α φ i j z := by
  ext r s; simp only [Matrix.transpose_apply, Matrix.neg_apply, randomFourierModeHessXY_apply,
    and_comm]; ring

private lemma localQuadraticModel_mode_eq (z x y : EuclideanSpace ℝ (Fin T)) :
    localQuadraticModel z (randomFourierModeGrad k α φ i j z)
      (randomFourierModeHessXX k α φ i j z) (randomFourierModeHessXY k α φ i j z) x y =
      (α / ((k : ℝ) ^ 2)) *
        (trigQuadPoly (2 * Real.pi * k * (z i - φ)) (2 * Real.pi * k * (z j - φ))
          (2 * Real.pi * k * (x i - z i)) (2 * Real.pi * k * (y j - z j)) -
         trigQuadPoly (2 * Real.pi * k * (z i - φ)) (2 * Real.pi * k * (z j - φ))
          (2 * Real.pi * k * (y i - z i)) (2 * Real.pi * k * (x j - z j))) := by
  rw [localQuadraticModel_def, show x - y = (x - z) - (y - z) by simp]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, randomFourierModeGrad_apply, randomFourierModeHessXX_apply,
    randomFourierModeHessXY_apply]
  rw [sum_ite_pair_diff i j _ (fun r ↦ (x - z) r) (fun s ↦ (y - z) s)]
  simp only [PiLp.sub_apply, mul_add, mul_sub, sub_mul, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, trigQuadPoly]; ring

/-- Explicit cubic remainder bound for `randomFourierMode` on `Metric.ball z 1`. -/
theorem randomFourierMode_quadratic_error_le (z : EuclideanSpace ℝ (Fin T)) :
    ∀ x ∈ Metric.ball z 1, ∀ y ∈ Metric.ball z 1,
      |randomFourierMode k α φ i j x y - localQuadraticModel z (randomFourierModeGrad k α φ i j z)
        (randomFourierModeHessXX k α φ i j z) (randomFourierModeHessXY k α φ i j z) x y| ≤
        (2 * (|α| / ((k : ℝ) ^ 2)) * trigQuadErrorConst (2 * Real.pi * k)) *
          (‖x - z‖ + ‖y - z‖) ^ 3 := by
  intro x hx y hy; rw [randomFourierMode_def, localQuadraticModel_mode_eq]
  set ω := 2 * Real.pi * k; set d := ‖x - z‖ + ‖y - z‖
  have hω : 0 ≤ ω := by dsimp [ω]; positivity
  have hd2 : d ≤ 2 := by simp only [Metric.mem_ball, dist_eq_norm] at hx hy; linarith
  have hc (w : EuclideanSpace ℝ (Fin T)) (t : Fin T) (hw : ‖w - z‖ ≤ d) :
      |ω * (w t - z t)| ≤ ω * d := by
    rw [abs_mul, abs_of_nonneg hω, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (w - z) t).trans hw) hω
  have hb {w₁ w₂ : EuclideanSpace ℝ (Fin T)} (h1 : ‖w₁ - z‖ ≤ d) (h2 : ‖w₂ - z‖ ≤ d) :=
    abs_sin_cos_sub_trigQuadPoly_le (ω * (z i - φ)) (ω * (z j - φ)) (ω * (w₁ i - z i))
      (ω * (w₂ j - z j)) ω d hω (by positivity) hd2 (hc w₁ i h1) (hc w₂ j h2)
  have harg (t : Fin T) (w : EuclideanSpace ℝ (Fin T)) :
      2 * Real.pi * k * (w t - φ) = ω * (z t - φ) + ω * (w t - z t) := by dsimp [ω]; ring
  rw [harg i x, harg j y, harg i y, harg j x, ← mul_sub, abs_mul, abs_div,
    abs_of_nonneg (sq_nonneg (k : ℝ)), sub_sub_sub_comm]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
    (hb (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
    (hb (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _)))))
    (div_nonneg (abs_nonneg _) (sq_nonneg _))).trans_eq (by ring)
theorem randomFourierMode_isQuadraticallyApproximableAt (z : EuclideanSpace ℝ (Fin T)) :
    IsQuadraticallyApproximableAt (randomFourierMode k α φ i j) z
      (randomFourierModeGrad k α φ i j z) (randomFourierModeHessXX k α φ i j z)
      (randomFourierModeHessXY k α φ i j z) :=
  (isQuadraticallyApproximableAt_def _ _ _ _ _).mpr
    ⟨randomFourierModeHessXX_isSymm k α φ i j z, randomFourierModeHessXY_skew k α φ i j z, 1, _,
      one_pos, mul_nonneg (by positivity) (trigQuadErrorConst_nonneg (by positivity)),
      randomFourierMode_quadratic_error_le k α φ i j z⟩

end ModeDefs

private lemma localQuadraticModel_finset_sum {T : ℕ} {ι : Type*} (s : Finset ι)
    (z : EuclideanSpace ℝ (Fin T)) (g : ι → EuclideanSpace ℝ (Fin T))
    (Hxx Hxy : ι → Matrix (Fin T) (Fin T) ℝ) (x y : EuclideanSpace ℝ (Fin T)) :
    localQuadraticModel z (∑ a ∈ s, g a) (∑ a ∈ s, Hxx a) (∑ a ∈ s, Hxy a) x y =
      ∑ a ∈ s, localQuadraticModel z (g a) (Hxx a) (Hxy a) x y := by
  classical
  induction s using Finset.induction with
  | empty => simp [localQuadraticModel_def]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; rw [← ih]
    simp only [localQuadraticModel_def, map_add, LinearMap.add_apply, inner_add_left,
      inner_add_right]; ring

section SumDefs
variable {T : ℕ} (m : ℕ) (P : ℕ → Finset (Fin T × Fin T)) (α φ : ℕ → Fin T → Fin T → ℝ)

/-- Random Fourier performance function (`main.tex:1405-1409`). -/
noncomputable def randomFourierPerformance (x y : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, ∑ p ∈ P k, randomFourierMode k (α k p.1 p.2) (φ k p.1 p.2) p.1 p.2 x y
theorem randomFourierPerformance_def (x y : EuclideanSpace ℝ (Fin T)) :
    randomFourierPerformance m P α φ x y = ∑ k ∈ Finset.Icc 1 m, ∑ p ∈ P k,
      randomFourierMode k (α k p.1 p.2) (φ k p.1 p.2) p.1 p.2 x y := by
  unfold randomFourierPerformance; rfl
theorem randomFourierPerformance_isSkewSymmetric :
    IsSkewSymmetric (randomFourierPerformance m P α φ) := by
  rw [isSkewSymmetric_iff]; intro x y
  simp_rw [randomFourierPerformance_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦
    (isSkewSymmetric_iff.mp (randomFourierMode_isSkewSymmetric k _ _ _ _)) x y
theorem randomFourierPerformance_continuous : Continuous fun p : EuclideanSpace ℝ (Fin T) ×
    EuclideanSpace ℝ (Fin T) ↦ randomFourierPerformance m P α φ p.1 p.2 := by
  simp only [randomFourierPerformance_def, randomFourierMode_def]; fun_prop
theorem randomFourierPerformance_measurable : Measurable fun p : EuclideanSpace ℝ (Fin T) ×
    EuclideanSpace ℝ (Fin T) ↦ randomFourierPerformance m P α φ p.1 p.2 :=
  (randomFourierPerformance_continuous m P α φ).measurable
theorem randomFourierPerformance_abs_le (x y : EuclideanSpace ℝ (Fin T)) :
    |randomFourierPerformance m P α φ x y| ≤ ∑ k ∈ Finset.Icc 1 m, ∑ p ∈ P k,
      2 * |α k p.1 p.2| / ((k : ℝ) ^ 2) := by
  rw [randomFourierPerformance_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦
      randomFourierMode_abs_le k (α k p.1 p.2) (φ k p.1 p.2) p.1 p.2 x y))
theorem randomFourierPerformance_bounded : ∃ B : ℝ, 0 ≤ B ∧
    ∀ x y : EuclideanSpace ℝ (Fin T), |randomFourierPerformance m P α φ x y| ≤ B :=
  ⟨_, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity,
    randomFourierPerformance_abs_le m P α φ⟩

/-- Gradient vector at `z` of `randomFourierPerformance m P α φ`. -/
noncomputable def randomFourierGrad (z : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin T) :=
  ∑ k ∈ Finset.Icc 1 m, ∑ p ∈ P k, randomFourierModeGrad k (α k p.1 p.2) (φ k p.1 p.2) p.1 p.2 z
theorem randomFourierGrad_def (z : EuclideanSpace ℝ (Fin T)) : randomFourierGrad m P α φ z =
    ∑ k ∈ Finset.Icc 1 m, ∑ p ∈ P k,
      randomFourierModeGrad k (α k p.1 p.2) (φ k p.1 p.2) p.1 p.2 z := by
  unfold randomFourierGrad; rfl
/-- Pure second-derivative matrix `H_xx` at `z` of `randomFourierPerformance m P α φ`. -/
noncomputable def randomFourierHessXX (z : EuclideanSpace ℝ (Fin T)) : Matrix (Fin T) (Fin T) ℝ :=
  ∑ k ∈ Finset.Icc 1 m, ∑ p ∈ P k, randomFourierModeHessXX k (α k p.1 p.2) (φ k p.1 p.2) p.1 p.2 z
theorem randomFourierHessXX_def (z : EuclideanSpace ℝ (Fin T)) : randomFourierHessXX m P α φ z =
    ∑ k ∈ Finset.Icc 1 m, ∑ p ∈ P k,
      randomFourierModeHessXX k (α k p.1 p.2) (φ k p.1 p.2) p.1 p.2 z := by
  unfold randomFourierHessXX; rfl
/-- Mixed second-derivative matrix `H_xy` at `z` of `randomFourierPerformance m P α φ`. -/
noncomputable def randomFourierHessXY (z : EuclideanSpace ℝ (Fin T)) : Matrix (Fin T) (Fin T) ℝ :=
  ∑ k ∈ Finset.Icc 1 m, ∑ p ∈ P k, randomFourierModeHessXY k (α k p.1 p.2) (φ k p.1 p.2) p.1 p.2 z
theorem randomFourierHessXY_def (z : EuclideanSpace ℝ (Fin T)) : randomFourierHessXY m P α φ z =
    ∑ k ∈ Finset.Icc 1 m, ∑ p ∈ P k,
      randomFourierModeHessXY k (α k p.1 p.2) (φ k p.1 p.2) p.1 p.2 z := by
  unfold randomFourierHessXY; rfl
theorem randomFourierHessXX_isSymm (z : EuclideanSpace ℝ (Fin T)) :
    (randomFourierHessXX m P α φ z).IsSymm := by
  simp_rw [Matrix.IsSymm, randomFourierHessXX_def, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦
    randomFourierModeHessXX_isSymm k _ _ p.1 p.2 z
theorem randomFourierHessXY_skew (z : EuclideanSpace ℝ (Fin T)) :
    (randomFourierHessXY m P α φ z)ᵀ = -randomFourierHessXY m P α φ z := by
  simp_rw [randomFourierHessXY_def, Matrix.transpose_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦
    randomFourierModeHessXY_skew k _ _ p.1 p.2 z

/-- Explicit cubic remainder bound for `randomFourierPerformance m P α φ` on `Metric.ball z 1`. -/
theorem randomFourierPerformance_quadratic_error_le (z : EuclideanSpace ℝ (Fin T)) :
    ∀ x ∈ Metric.ball z 1, ∀ y ∈ Metric.ball z 1,
      |randomFourierPerformance m P α φ x y - localQuadraticModel z (randomFourierGrad m P α φ z)
        (randomFourierHessXX m P α φ z) (randomFourierHessXY m P α φ z) x y| ≤
        (∑ k ∈ Finset.Icc 1 m, ∑ p ∈ P k,
          2 * (|α k p.1 p.2| / ((k : ℝ) ^ 2)) * trigQuadErrorConst (2 * Real.pi * k)) *
          (‖x - z‖ + ‖y - z‖) ^ 3 := by
  intro x hx y hy; simp only [randomFourierPerformance_def, randomFourierGrad_def,
    randomFourierHessXX_def, randomFourierHessXY_def, localQuadraticModel_finset_sum,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦
      randomFourierMode_quadratic_error_le k _ _ p.1 p.2 z x hx y hy))

/-- Every random Fourier performance function (`main.tex:1405-1409`) is quadratically approximable
at every trait centroid `z : EuclideanSpace ℝ (Fin T)`. -/
theorem randomFourierPerformance_isQuadraticallyApproximableAt (z : EuclideanSpace ℝ (Fin T)) :
    IsQuadraticallyApproximableAt (randomFourierPerformance m P α φ) z
      (randomFourierGrad m P α φ z) (randomFourierHessXX m P α φ z)
      (randomFourierHessXY m P α φ z) :=
  (isQuadraticallyApproximableAt_def _ _ _ _ _).mpr
    ⟨randomFourierHessXX_isSymm m P α φ z, randomFourierHessXY_skew m P α φ z, 1, _, one_pos,
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (by norm_num)
        (div_nonneg (abs_nonneg _) (sq_nonneg _))) (trigQuadErrorConst_nonneg (by positivity)),
      randomFourierPerformance_quadratic_error_le m P α φ z⟩

end SumDefs

theorem randomFourierPerformance_mem_edgeFlowSpace {T : ℕ} {V : Type*} (G : SimpleGraph V)
    (X : V → EuclideanSpace ℝ (Fin T)) (m : ℕ) (P : ℕ → Finset (Fin T × Fin T))
    (α φ : ℕ → Fin T → Fin T → ℝ) :
    competitiveEdgeFlow G X (randomFourierPerformance m P α φ) ∈ G.edgeFlowSpace :=
  competitiveEdgeFlow_mem_edgeFlowSpace G X (randomFourierPerformance_isSkewSymmetric m P α φ)

end RandomFourierPerformance
end Papers.arxiv_2402_06005
