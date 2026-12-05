module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciprian Demeter, Ruixiang Zhang, "On the
   $N$-set occupancy problem", arXiv:2403.10678v1, https://arxiv.org/abs/2403.10678v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permutation-based tube occupancy attempts and Lipschitz lower bounds

This module formalizes the first half of Section 4 of *On the $N$-set occupancy problem*
(Demeter–Zhang), using standard Lean axioms:

* `permPoint`, `lineTube`, `cSlope`, `slopeInterval`, and `maxIntervalOverlap`: the
  point-configuration reformulation of tube occupancy for `π : Fin N → ℝ`, the equivalence
  `lineTube_card_equiv_maxIntervalOverlap`, and `Question9`.
* `dyadicSlopeSet`, `sum_inv_dist_dyadicSlopeSet_le_of_maxIntervalOverlap`,
  `harmonic_double_sum_ge`, `lipschitz_exists_dyadic_sum_ge_log`, and
  `lipschitz_exists_lineTube_ge_log`: the dyadic slope decomposition and the logarithmic lower
  bound for Lipschitz configurations (`Proposition Lippr`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2403_10678

/-! ### Setup: point sets, line tubes, and slope intervals -/

/-- The point `((n + 1) / N, π n / N)` in `ℝ^2` associated to index `n : Fin N`. -/
noncomputable def permPoint (N : ℕ) (π : Fin N → ℝ) (n : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((n : ℝ) + 1) / N, π n / N]

/-- Definitional unfolding lemma for `permPoint`. -/
theorem permPoint_def (N : ℕ) (π : Fin N → ℝ) (n : Fin N) :
    permPoint N π n = WithLp.toLp 2 ![((n : ℝ) + 1) / N, π n / N] := by
  rfl

/-- The first coordinate of `permPoint N π n`. -/
@[simp]
theorem permPoint_apply_zero (N : ℕ) (π : Fin N → ℝ) (n : Fin N) :
    permPoint N π n 0 = ((n : ℝ) + 1) / N := by
  rfl

/-- The second coordinate of `permPoint N π n`. -/
@[simp]
theorem permPoint_apply_one (N : ℕ) (π : Fin N → ℝ) (n : Fin N) :
    permPoint N π n 1 = π n / N := by
  rfl

/-- The `C₀`-tube `T_{α, β}` of indices `n : Fin N` whose point `((n + 1)/N, π n / N)` lies
within vertical distance `C₀ * max |α| 1 / N` of the line `y = α * x - β`. -/
noncomputable def lineTube (N : ℕ) (π : Fin N → ℝ) (C₀ α β : ℝ) : Finset (Fin N) :=
  @Finset.filter _ (fun n : Fin N ↦
    |α * (((n : ℝ) + 1) / N) - π n / N - β| ≤ C₀ * max |α| 1 / N)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding lemma for `lineTube`. -/
theorem lineTube_def (N : ℕ) (π : Fin N → ℝ) (C₀ α β : ℝ) :
    lineTube N π C₀ α β =
      @Finset.filter _ (fun n : Fin N ↦
        |α * (((n : ℝ) + 1) / N) - π n / N - β| ≤ C₀ * max |α| 1 / N)
        (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership characterization for `lineTube`. -/
@[simp]
theorem mem_lineTube {N : ℕ} {π : Fin N → ℝ} {C₀ α β : ℝ} {n : Fin N} :
    n ∈ lineTube N π C₀ α β ↔
      |α * (((n : ℝ) + 1) / N) - π n / N - β| ≤ C₀ * max |α| 1 / N := by
  classical
  simp [lineTube_def]

/-- The regularized slope `c_{n, m} = max 1 (|π n - π m| / |n - m|)`. -/
noncomputable def cSlope {N : ℕ} (π : Fin N → ℝ) (n m : Fin N) : ℝ :=
  max 1 (|π n - π m| / |(n : ℝ) - m|)

/-- Definitional unfolding lemma for `cSlope`. -/
theorem cSlope_def {N : ℕ} (π : Fin N → ℝ) (n m : Fin N) :
    cSlope π n m = max 1 (|π n - π m| / |(n : ℝ) - m|) := by
  rfl

/-- Application lemma for `cSlope`. -/
@[simp]
theorem cSlope_apply {N : ℕ} (π : Fin N → ℝ) (n m : Fin N) :
    cSlope π n m = max 1 (|π n - π m| / |(n : ℝ) - m|) := by
  rfl

/-- `cSlope` is always at least `1`. -/
theorem one_le_cSlope {N : ℕ} (π : Fin N → ℝ) (n m : Fin N) : 1 ≤ cSlope π n m :=
  le_max_left _ _

/-- Symmetry of `cSlope`. -/
theorem cSlope_comm {N : ℕ} (π : Fin N → ℝ) (n m : Fin N) : cSlope π n m = cSlope π m n := by
  simp only [cSlope_apply, abs_sub_comm]

/-- The slope interval `I_{n, m}` around `(π n - π m) / (n - m)` of half-width
`C₁ * cSlope π n m / |n - m|`. -/
noncomputable def slopeInterval {N : ℕ} (π : Fin N → ℝ) (C₁ : ℝ) (n m : Fin N) : Set ℝ :=
  Set.Icc
    ((π n - π m) / ((n : ℝ) - m) - C₁ * cSlope π n m / |(n : ℝ) - m|)
    ((π n - π m) / ((n : ℝ) - m) + C₁ * cSlope π n m / |(n : ℝ) - m|)

/-- Definitional unfolding lemma for `slopeInterval`. -/
theorem slopeInterval_def {N : ℕ} (π : Fin N → ℝ) (C₁ : ℝ) (n m : Fin N) :
    slopeInterval π C₁ n m =
      Set.Icc
        ((π n - π m) / ((n : ℝ) - m) - C₁ * cSlope π n m / |(n : ℝ) - m|)
        ((π n - π m) / ((n : ℝ) - m) + C₁ * cSlope π n m / |(n : ℝ) - m|) := by
  rfl

/-- Membership characterization for `slopeInterval`. -/
@[simp]
theorem mem_slopeInterval {N : ℕ} {π : Fin N → ℝ} {C₁ : ℝ} {n m : Fin N} {α : ℝ} :
    α ∈ slopeInterval π C₁ n m ↔
      |α - (π n - π m) / ((n : ℝ) - m)| ≤ C₁ * cSlope π n m / |(n : ℝ) - m| := by
  rw [slopeInterval_def, Set.mem_Icc, abs_sub_le_iff]
  constructor <;> intro h <;> constructor <;> linarith

/-- Symmetry of `slopeInterval`. -/
theorem slopeInterval_comm {N : ℕ} (π : Fin N → ℝ) (C₁ : ℝ) (n m : Fin N) :
    slopeInterval π C₁ n m = slopeInterval π C₁ m n := by
  ext α
  have hs : (π n - π m) / ((n : ℝ) - m) = (π m - π n) / ((m : ℝ) - n) := by
    rw [← neg_sub (π m) (π n), ← neg_sub (m : ℝ) (n : ℝ), neg_div_neg_eq]
  simp only [mem_slopeInterval, hs, cSlope_comm, abs_sub_comm (n : ℝ) (m : ℝ)]

/-- The maximum essential overlap `max_n ‖∑_{m ≠ n} 1_{I_{n, m}}‖_{L^∞}`. -/
noncomputable def maxIntervalOverlap {N : ℕ} (π : Fin N → ℝ) (C₁ : ℝ) : ℝ≥0∞ :=
  Finset.univ.sup (fun n ↦
    essSup (fun α : ℝ ↦ ∑ m ∈ Finset.univ.erase n,
      (slopeInterval π C₁ n m).indicator (1 : ℝ → ℝ≥0∞) α) volume)

/-- Definitional unfolding lemma for `maxIntervalOverlap`. -/
theorem maxIntervalOverlap_def {N : ℕ} (π : Fin N → ℝ) (C₁ : ℝ) :
    maxIntervalOverlap π C₁ =
      Finset.univ.sup (fun n ↦
        essSup (fun α : ℝ ↦ ∑ m ∈ Finset.univ.erase n,
          (slopeInterval π C₁ n m).indicator (1 : ℝ → ℝ≥0∞) α) volume) := by
  rfl

private lemma one_le_abs_sub_fin {N : ℕ} {n m : Fin N} (hnm : n ≠ m) :
    (1 : ℝ) ≤ |(n : ℝ) - m| := by
  have hne : (n : ℤ) ≠ m := by exact_mod_cast Fin.val_ne_of_ne hnm
  have h1 : (1 : ℤ) ≤ |(n : ℤ) - m| := Int.one_le_abs (sub_ne_zero.mpr hne)
  exact_mod_cast h1

private lemma abs_sub_fin_pos {N : ℕ} {n m : Fin N} (hnm : n ≠ m) :
    0 < |(n : ℝ) - m| :=
  lt_of_lt_of_le zero_lt_one (one_le_abs_sub_fin hnm)

private lemma sub_fin_ne_zero {N : ℕ} {n m : Fin N} (hnm : n ≠ m) :
    (n : ℝ) - m ≠ 0 :=
  abs_pos.mp (abs_sub_fin_pos hnm)

private lemma essSup_le_maxIntervalOverlap {N : ℕ} (π : Fin N → ℝ) (C₁ : ℝ) (n : Fin N) :
    essSup (fun α : ℝ ↦ ∑ m ∈ Finset.univ.erase n,
      (slopeInterval π C₁ n m).indicator (1 : ℝ → ℝ≥0∞) α) volume ≤
        maxIntervalOverlap π C₁ := by
  rw [maxIntervalOverlap_def]
  exact Finset.le_sup (f := fun k : Fin N ↦ essSup (fun α : ℝ ↦
    ∑ m ∈ Finset.univ.erase k, (slopeInterval π C₁ k m).indicator (1 : ℝ → ℝ≥0∞) α) volume)
    (Finset.mem_univ n)

private lemma maxIntervalOverlap_le_natCast {N : ℕ} (π : Fin N → ℝ) (C₁ : ℝ) :
    maxIntervalOverlap π C₁ ≤ N := by
  rw [maxIntervalOverlap_def]
  refine Finset.sup_le fun n _ ↦ ?_
  refine essSup_le_of_ae_le (N : ℝ≥0∞) (Filter.Eventually.of_forall fun α ↦ ?_)
  calc ∑ m ∈ Finset.univ.erase n, (slopeInterval π C₁ n m).indicator (1 : ℝ → ℝ≥0∞) α
      ≤ ∑ _m ∈ Finset.univ.erase n, (1 : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        by_cases hα : α ∈ slopeInterval π C₁ n m <;> simp [hα]
    _ = ((Finset.univ.erase n).card : ℝ≥0∞) := by simp
    _ ≤ (N : ℝ≥0∞) := by
        exact_mod_cast (Finset.card_le_univ (Finset.univ.erase n)).trans (by simp)

private lemma maxIntervalOverlap_ne_top {N : ℕ} (π : Fin N → ℝ) (C₁ : ℝ) :
    maxIntervalOverlap π C₁ ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (maxIntervalOverlap_le_natCast π C₁)

private lemma le_essSup_of_pos_measure {f : ℝ → ℝ≥0∞} {S : Set ℝ} {c : ℝ≥0∞}
    (hS : 0 < volume S) (hf : ∀ α ∈ S, c ≤ f α) : c ≤ essSup f volume := by
  by_contra hlt
  rw [not_le] at hlt
  have hae : ∀ᵐ α ∂volume, f α < c := by
    filter_upwards [ENNReal.ae_le_essSup f] with α hα
    exact lt_of_le_of_lt hα hlt
  have hzero : volume {α | ¬ f α < c} = 0 := ae_iff.mp hae
  have hsub : S ⊆ {α | ¬ f α < c} := fun α hα ↦ not_lt.mpr (hf α hα)
  have hle : volume S ≤ 0 := (measure_mono hsub).trans hzero.le
  exact (not_le_of_gt hS) hle

private lemma one_le_maxIntervalOverlap {N : ℕ} (hN : 2 ≤ N) (π : Fin N → ℝ)
    {C₁ : ℝ} (hC₁ : 0 < C₁) : 1 ≤ maxIntervalOverlap π C₁ := by
  let n : Fin N := ⟨0, by omega⟩
  let m : Fin N := ⟨1, by omega⟩
  have hnm : n ≠ m := by intro h; have := congrArg Fin.val h; simp [n, m] at this
  have hm : m ∈ Finset.univ.erase n := Finset.mem_erase.mpr ⟨hnm.symm, Finset.mem_univ _⟩
  let r : ℝ := C₁ * cSlope π n m / |(n : ℝ) - m|
  have hr : 0 < r := by
    have hcs : 0 < cSlope π n m := lt_of_lt_of_le zero_lt_one (one_le_cSlope π n m)
    exact div_pos (mul_pos hC₁ hcs) (abs_sub_fin_pos hnm)
  have hvol : 0 < volume (slopeInterval π C₁ n m) := by
    rw [slopeInterval_def, Real.volume_Icc]
    have hpos : 0 < ((π n - π m) / ((n : ℝ) - m) + r) -
        ((π n - π m) / ((n : ℝ) - m) - r) := by linarith
    simpa [r, ENNReal.ofReal_pos] using hpos
  have hess : (1 : ℝ≥0∞) ≤
      essSup (fun α : ℝ ↦ ∑ m' ∈ Finset.univ.erase n,
        (slopeInterval π C₁ n m').indicator (1 : ℝ → ℝ≥0∞) α) volume := by
    refine le_essSup_of_pos_measure hvol fun α hα ↦ ?_
    calc (1 : ℝ≥0∞) = (slopeInterval π C₁ n m).indicator (1 : ℝ → ℝ≥0∞) α := by simp [hα]
      _ ≤ ∑ m' ∈ Finset.univ.erase n,
          (slopeInterval π C₁ n m').indicator (1 : ℝ → ℝ≥0∞) α :=
        Finset.single_le_sum
          (f := fun m' : Fin N ↦ (slopeInterval π C₁ n m').indicator (1 : ℝ → ℝ≥0∞) α)
          (fun _ _ ↦ bot_le) hm
  exact hess.trans (essSup_le_maxIntervalOverlap π C₁ n)

private lemma one_le_toReal_maxIntervalOverlap {N : ℕ} (hN : 2 ≤ N) (π : Fin N → ℝ)
    {C₁ : ℝ} (hC₁ : 0 < C₁) : 1 ≤ (maxIntervalOverlap π C₁).toReal := by
  have h1 := one_le_maxIntervalOverlap hN π hC₁
  simpa using ENNReal.toReal_mono (maxIntervalOverlap_ne_top π C₁) h1

/-! ### Section 4 equivalence lemma and Problem 9 -/

private lemma exists_bucket_large_card {α : Type*} (S : Finset α) {M : ℕ} (hM : 0 < M)
    (bucket : α → Fin M) :
    ∃ k : Fin M, S.card ≤ M * (S.filter (fun x ↦ bucket x = k)).card := by
  classical
  have hsum : S.card = ∑ k : Fin M, (S.filter (fun x ↦ bucket x = k)).card := by
    have hdisj : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint
        (fun k ↦ S.filter (fun x ↦ bucket x = k)) := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_filter] at hx₁ hx₂
      exact hne (hx₁.2.symm.trans hx₂.2)
    have hunion : S = (Finset.univ : Finset (Fin M)).biUnion
        (fun k ↦ S.filter (fun x ↦ bucket x = k)) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun hx ↦ ⟨bucket x, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    conv_lhs => rw [hunion, Finset.card_biUnion hdisj]
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin M))
    (fun j ↦ (S.filter (fun x ↦ bucket x = j)).card) hne
  refine ⟨k, ?_⟩
  calc S.card = ∑ j : Fin M, (S.filter (fun x ↦ bucket x = j)).card := hsum
    _ ≤ ∑ _j : Fin M, (S.filter (fun x ↦ bucket x = k)).card :=
        Finset.sum_le_sum fun j hj ↦ hk j hj
    _ = M * (S.filter (fun x ↦ bucket x = k)).card := by simp

private lemma abs_sub_lt_of_floor_eq {u v R δ : ℝ} (hδ : 0 < δ)
    (hfloor : Int.toNat ⌊(u + R) / δ⌋ = Int.toNat ⌊(v + R) / δ⌋)
    (hu : 0 ≤ u + R) (hv : 0 ≤ v + R) : |u - v| < δ := by
  have hfu : 0 ≤ ⌊(u + R) / δ⌋ := Int.floor_nonneg.mpr (div_nonneg hu hδ.le)
  have hfv : 0 ≤ ⌊(v + R) / δ⌋ := Int.floor_nonneg.mpr (div_nonneg hv hδ.le)
  have heq : ⌊(u + R) / δ⌋ = ⌊(v + R) / δ⌋ := by
    have h1 := Int.toNat_of_nonneg hfu
    have h2 := Int.toNat_of_nonneg hfv
    omega
  have hu1 : (⌊(u + R) / δ⌋ : ℝ) ≤ (u + R) / δ := Int.floor_le _
  have hu2 : (u + R) / δ < (⌊(u + R) / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hv1 : (⌊(v + R) / δ⌋ : ℝ) ≤ (v + R) / δ := Int.floor_le _
  have hv2 : (v + R) / δ < (⌊(v + R) / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [heq] at hu1 hu2
  have hdiv : |(u + R) / δ - (v + R) / δ| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hsub : |(u - v) / δ| < 1 := by
    have heq' : (u - v) / δ = (u + R) / δ - (v + R) / δ := by ring
    rwa [heq']
  rw [abs_div, abs_of_pos hδ, div_lt_one hδ] at hsub
  exact hsub

private lemma exists_pigeonhole_close_subset {α : Type*} (S : Finset α) (u : α → ℝ)
    {R δ : ℝ} (hδ : 0 < δ) (hu : ∀ x ∈ S, |u x| ≤ R)
    {M : ℕ} (hMpos : 0 < M) (hRM : 2 * R < (M : ℝ) * δ) :
    ∃ T ⊆ S, S.card ≤ M * T.card ∧ ∀ x ∈ T, ∀ y ∈ T, |u x - u y| < δ := by
  classical
  let bucket : α → Fin M := fun x ↦ ⟨min (M - 1) (Int.toNat ⌊(u x + R) / δ⌋), by omega⟩
  have hbucket_lt : ∀ x ∈ S, Int.toNat ⌊(u x + R) / δ⌋ < M := by
    intro x hx
    have hle : u x + R ≤ 2 * R := by linarith [(abs_le.mp (hu x hx)).2]
    have hnonneg : 0 ≤ u x + R := by linarith [(abs_le.mp (hu x hx)).1]
    have hdiv : (u x + R) / δ < M := (div_lt_iff₀ hδ).mpr (lt_of_le_of_lt hle hRM)
    have hf : ⌊(u x + R) / δ⌋ < M := Int.floor_lt.mpr (by exact_mod_cast hdiv)
    have hf0 : 0 ≤ ⌊(u x + R) / δ⌋ := Int.floor_nonneg.mpr (div_nonneg hnonneg hδ.le)
    omega
  obtain ⟨k, hk⟩ := exists_bucket_large_card S hMpos bucket
  refine ⟨S.filter (fun x ↦ bucket x = k), Finset.filter_subset _ _, hk, fun x hx y hy ↦ ?_⟩
  have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
  have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
  have hbeq : bucket x = bucket y :=
    (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have hf_eq : Int.toNat ⌊(u x + R) / δ⌋ = Int.toNat ⌊(u y + R) / δ⌋ := by
    have hlt1 := hbucket_lt x hxS
    have hlt2 := hbucket_lt y hyS
    have hval := congrArg Fin.val hbeq
    dsimp only [bucket] at hval
    omega
  have hux : 0 ≤ u x + R := by linarith [(abs_le.mp (hu x hxS)).1]
  have huy : 0 ≤ u y + R := by linarith [(abs_le.mp (hu y hyS)).1]
  exact abs_sub_lt_of_floor_eq hδ hf_eq hux huy

private lemma lineTube_card_le_of_maxIntervalOverlap {C₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (N : ℕ), 2 ≤ N → ∀ (π : Fin N → ℝ), ∀ α β : ℝ,
      ((lineTube N π C₀ α β).card : ℝ) ≤ K₁ * (maxIntervalOverlap π C₁).toReal := by
  classical
  let m : ℝ := min C₁ 1
  have hm : 0 < m := lt_min hC₁ zero_lt_one
  have hm1 : m ≤ 1 := min_le_right C₁ 1
  have hmC : m ≤ C₁ := min_le_left C₁ 1
  let M : ℕ := Nat.floor (8 * C₀ / m) + 1
  have hMpos : 0 < M := Nat.succ_pos _
  have hMgt : 8 * C₀ / m < M := by
    dsimp only [M]
    push_cast
    exact Nat.lt_floor_add_one (8 * C₀ / m)
  refine ⟨2 * (M : ℝ), by positivity, fun N hN π α β ↦ ?_⟩
  let A : ℝ := max |α| 1
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R : ℝ := C₀ * A
  let δ : ℝ := (m / 4) * A
  have hδ : 0 < δ := mul_pos (div_pos hm (by norm_num)) hApos
  have h2RMδ : 2 * R < (M : ℝ) * δ := by
    have hcalc : (2 * R) / δ = 8 * C₀ / m := by dsimp only [R, δ]; field_simp; ring
    rw [← div_lt_iff₀ hδ, hcalc]
    exact hMgt
  let T := lineTube N π C₀ α β
  let u : Fin N → ℝ := fun n ↦ π n - α * ((n : ℝ) + 1) + β * N
  have hu_bound : ∀ n ∈ T, |u n| ≤ R := by
    intro n hn
    rw [mem_lineTube] at hn
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hmul := mul_le_mul_of_nonneg_right hn hNpos.le
    have hL : |α * (((n : ℝ) + 1) / N) - π n / N - β| * N = |u n| := by
      rw [← abs_of_pos hNpos, ← abs_mul, abs_of_pos hNpos]
      have hid : (α * (((n : ℝ) + 1) / N) - π n / N - β) * N = -u n := by
        dsimp only [u]; field_simp; ring
      rw [hid, abs_neg]
    have hR' : C₀ * max |α| 1 / N * N = R := by dsimp only [R, A]; field_simp
    rwa [hL, hR'] at hmul
  obtain ⟨T', hT'sub, hk, hT'close⟩ :=
    exists_pigeonhole_close_subset T u hδ hu_bound hMpos h2RMδ
  have hT_le : (T.card : ℝ) ≤ (M : ℝ) * (T'.card : ℝ) := by exact_mod_cast hk
  have hov : 1 ≤ (maxIntervalOverlap π C₁).toReal := one_le_toReal_maxIntervalOverlap hN π hC₁
  by_cases hT'1 : T'.card ≤ 1
  · have hT'R : (T'.card : ℝ) ≤ 1 := by exact_mod_cast hT'1
    calc (T.card : ℝ) ≤ (M : ℝ) * (T'.card : ℝ) := hT_le
      _ ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left hT'R (Nat.cast_nonneg _)
      _ ≤ (2 * (M : ℝ)) * (maxIntervalOverlap π C₁).toReal := by nlinarith
  · have hT'ge2 : 2 ≤ T'.card := Nat.lt_of_not_ge hT'1
    obtain ⟨n, hn⟩ := Finset.card_pos.mp (by omega : 0 < T'.card)
    let S := T'.erase n
    have hSne : S.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hn]; omega)
    have hT'_le_S : (T'.card : ℝ) ≤ 2 * (S.card : ℝ) := by
      have : S.card = T'.card - 1 := Finset.card_erase_of_mem hn
      exact_mod_cast (by omega : T'.card ≤ 2 * S.card)
    have hS_sub : ∀ m' ∈ S,
        |α - (π n - π m') / ((n : ℝ) - m')| ≤ (C₁ / 2) * cSlope π n m' / |(n : ℝ) - m'| := by
      intro m' hm'
      have hm'T' : m' ∈ T' := Finset.mem_of_mem_erase hm'
      have hne : m' ≠ n := Finset.ne_of_mem_erase hm'
      have hud : |u m' - u n| < δ := hT'close m' hm'T' n hn
      have hd_pos : 0 < |(n : ℝ) - m'| := abs_sub_fin_pos hne.symm
      have hd_ge1 : 1 ≤ |(n : ℝ) - m'| := one_le_abs_sub_fin hne.symm
      have hd_ne : (n : ℝ) - m' ≠ 0 := sub_fin_ne_zero hne.symm
      have hslope : |α - (π n - π m') / ((n : ℝ) - m')| = |u m' - u n| / |(n : ℝ) - m'| := by
        have hid : α - (π n - π m') / ((n : ℝ) - m') = (u m' - u n) / ((n : ℝ) - m') := by
          dsimp only [u]; field_simp [hd_ne]; ring
        rw [hid, abs_div]
      have hlt_A : |α - (π n - π m') / ((n : ℝ) - m')| ≤ (m / 4) * A / |(n : ℝ) - m'| := by
        rw [hslope]
        exact div_le_div_of_nonneg_right hud.le hd_pos.le
      have hA_le_c : A ≤ 2 * cSlope π n m' := by
        let s : ℝ := (π n - π m') / ((n : ℝ) - m')
        have hq : |α - s| ≤ (1 / 4) * A := by
          have hle1 : (m / 4) * A / |(n : ℝ) - m'| ≤ (m / 4) * A :=
            div_le_self (mul_nonneg (div_nonneg hm.le (by norm_num)) hApos.le) hd_ge1
          have hle2 : (m / 4) * A ≤ (1 / 4) * A :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm1 (by norm_num)) hApos.le
          exact hlt_A.trans (hle1.trans hle2)
        by_cases hα1 : |α| ≤ 1
        · rw [show A = 1 from max_eq_right hα1]
          linarith [one_le_cSlope π n m']
        · have hAα : A = |α| := max_eq_left (lt_of_not_ge hα1).le
          rw [hAα] at hq ⊢
          have htri : |α| - |s| ≤ |α - s| := abs_sub_abs_le_abs_sub α s
          have hsc : |s| ≤ cSlope π n m' := by
            rw [cSlope_apply, show |π n - π m'| / |(n : ℝ) - m'| = |s| from (abs_div _ _).symm]
            exact le_max_right _ _
          linarith
      calc |α - (π n - π m') / ((n : ℝ) - m')|
          ≤ (m / 4) * A / |(n : ℝ) - m'| := hlt_A
        _ ≤ (C₁ / 4) * (2 * cSlope π n m') / |(n : ℝ) - m'| := by
            refine div_le_div_of_nonneg_right ?_ hd_pos.le
            exact mul_le_mul (div_le_div_of_nonneg_right hmC (by norm_num)) hA_le_c
              hApos.le (by positivity)
        _ = (C₁ / 2) * cSlope π n m' / |(n : ℝ) - m'| := by ring
    let rad : Fin N → ℝ := fun m' ↦ (C₁ / 2) * cSlope π n m' / |(n : ℝ) - m'|
    obtain ⟨m₀, hm₀S, hm₀min⟩ := Finset.exists_min_image S rad hSne
    let r₀ : ℝ := rad m₀
    have hr₀ : 0 < r₀ := by
      have hne : n ≠ m₀ := (Finset.ne_of_mem_erase hm₀S).symm
      have hcs : 0 < cSlope π n m₀ := lt_of_lt_of_le zero_lt_one (one_le_cSlope π n m₀)
      exact div_pos (mul_pos (div_pos hC₁ (by norm_num)) hcs) (abs_sub_fin_pos hne)
    have hI_sub : ∀ t ∈ Set.Icc (α - r₀) (α + r₀), ∀ m' ∈ S, t ∈ slopeInterval π C₁ n m' := by
      intro t ht m' hm'
      rw [mem_slopeInterval]
      have htα : |t - α| ≤ r₀ := by
        rw [Set.mem_Icc] at ht
        rw [abs_sub_le_iff]
        constructor <;> linarith
      have hrle : r₀ ≤ rad m' := hm₀min m' hm'
      have hrad2 : r₀ + rad m' ≤ C₁ * cSlope π n m' / |(n : ℝ) - m'| := by
        have hcalc : rad m' + rad m' = C₁ * cSlope π n m' / |(n : ℝ) - m'| := by
          dsimp only [rad]; ring
        linarith
      exact (abs_sub_le t α _).trans ((add_le_add htα (hS_sub m' hm')).trans hrad2)
    have hvol : 0 < volume (Set.Icc (α - r₀) (α + r₀)) := by
      rw [Real.volume_Icc]
      have hpos : 0 < (α + r₀) - (α - r₀) := by linarith
      simpa [ENNReal.ofReal_pos] using hpos
    have hess : (S.card : ℝ≥0∞) ≤
        essSup (fun t : ℝ ↦ ∑ m' ∈ Finset.univ.erase n,
          (slopeInterval π C₁ n m').indicator (1 : ℝ → ℝ≥0∞) t) volume := by
      refine le_essSup_of_pos_measure hvol fun t ht ↦ ?_
      have hSsub : S ⊆ Finset.univ.erase n := fun m' hm' ↦
        Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hm', Finset.mem_univ _⟩
      calc (S.card : ℝ≥0∞) = ∑ _m' ∈ S, (1 : ℝ≥0∞) := by simp
        _ = ∑ m' ∈ S, (slopeInterval π C₁ n m').indicator (1 : ℝ → ℝ≥0∞) t := by
            refine Finset.sum_congr rfl fun m' hm' ↦ ?_
            simp [hI_sub t ht m' hm']
        _ ≤ ∑ m' ∈ Finset.univ.erase n,
            (slopeInterval π C₁ n m').indicator (1 : ℝ → ℝ≥0∞) t :=
          Finset.sum_le_sum_of_subset hSsub
    have hS_le_ov : (S.card : ℝ) ≤ (maxIntervalOverlap π C₁).toReal := by
      have hle := hess.trans (essSup_le_maxIntervalOverlap π C₁ n)
      simpa using ENNReal.toReal_mono (maxIntervalOverlap_ne_top π C₁) hle
    calc (T.card : ℝ) ≤ (M : ℝ) * (T'.card : ℝ) := hT_le
      _ ≤ (M : ℝ) * (2 * (S.card : ℝ)) := mul_le_mul_of_nonneg_left hT'_le_S (Nat.cast_nonneg _)
      _ = (2 * (M : ℝ)) * (S.card : ℝ) := by ring
      _ ≤ (2 * (M : ℝ)) * (maxIntervalOverlap π C₁).toReal :=
          mul_le_mul_of_nonneg_left hS_le_ov (by positivity)

private lemma exists_val_gt_of_lt_essSup {f : ℝ → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : c < essSup f volume) : ∃ α : ℝ, c < f α := by
  by_contra hnone
  push Not at hnone
  have hemp : {α : ℝ | c < f α} = ∅ := Set.eq_empty_of_forall_notMem fun α hα ↦
    (not_le_of_gt hα) (hnone α)
  have hzero : volume {α : ℝ | c < f α} = 0 := by simp [hemp]
  have hle : essSup f volume ≤ c := by
    rw [essSup_eq_sInf]
    exact sInf_le hzero
  exact (not_le_of_gt hc) hle

private lemma maxIntervalOverlap_le_of_lineTube {C₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ (N : ℕ), 2 ≤ N → ∀ (π : Fin N → ℝ),
      ∃ α β : ℝ, (maxIntervalOverlap π C₁).toReal ≤ K₂ * ((lineTube N π C₀ α β).card : ℝ) := by
  classical
  let M' : ℕ := Nat.floor (4 * C₁ / C₀) + 1
  have hM'pos : 0 < M' := Nat.succ_pos _
  have hM'gt : 4 * C₁ / C₀ < M' := by
    dsimp only [M']
    push_cast
    exact Nat.lt_floor_add_one (4 * C₁ / C₀)
  let K₂ : ℝ := max (16 * C₁) (4 * (M' : ℝ))
  refine ⟨K₂, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun N hN π ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hov_pos : 0 < (maxIntervalOverlap π C₁).toReal :=
    lt_of_lt_of_le zero_lt_one (one_le_toReal_maxIntervalOverlap hN π hC₁)
  have hov_ne_top : maxIntervalOverlap π C₁ ≠ ⊤ := maxIntervalOverlap_ne_top π C₁
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let g : Fin N → ℝ → ℝ≥0∞ := fun n α ↦
    ∑ m ∈ Finset.univ.erase n, (slopeInterval π C₁ n m).indicator (1 : ℝ → ℝ≥0∞) α
  obtain ⟨n, _, hn_sup⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
    (fun n ↦ essSup (g n) volume) hne
  have hsup_eq : maxIntervalOverlap π C₁ = essSup (g n) volume := by
    rw [maxIntervalOverlap_def]
    exact le_antisymm (Finset.sup_le fun k hk ↦ hn_sup k hk)
      (Finset.le_sup (f := fun k ↦ essSup (g k) volume) (Finset.mem_univ n))
  let half : ℝ≥0∞ := ENNReal.ofReal ((maxIntervalOverlap π C₁).toReal / 2)
  have hhalf_lt : half < essSup (g n) volume := by
    rw [← hsup_eq, ← ENNReal.ofReal_toReal hov_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hov_pos).mpr (half_lt_self hov_pos)
  obtain ⟨α, hα⟩ := exists_val_gt_of_lt_essSup hhalf_lt
  let S : Finset (Fin N) := (Finset.univ.erase n).filter (fun m ↦ α ∈ slopeInterval π C₁ n m)
  have hg_eq : g n α = (S.card : ℝ≥0∞) := by
    dsimp only [g]
    have hsplit : ∑ m ∈ Finset.univ.erase n,
        (slopeInterval π C₁ n m).indicator (1 : ℝ → ℝ≥0∞) α =
        ∑ m ∈ S, (1 : ℝ≥0∞) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : α ∈ slopeInterval π C₁ n m <;> simp [hm]
    rw [hsplit]
    simp
  rw [hg_eq] at hα
  have hScard_gt : (maxIntervalOverlap π C₁).toReal / 2 < (S.card : ℝ) := by
    have hle := ENNReal.toReal_strict_mono (ENNReal.natCast_ne_top S.card) hα
    have hhalf_toReal : half.toReal = (maxIntervalOverlap π C₁).toReal / 2 :=
      ENNReal.toReal_ofReal (by positivity)
    rw [hhalf_toReal] at hle
    simpa using hle
  by_cases hSsmall : (S.card : ℝ) ≤ 8 * C₁
  · let β₀ : ℝ := (((n : ℝ) + 1) * α - π n) / N
    refine ⟨α, β₀, ?_⟩
    have hn_mem : n ∈ lineTube N π C₀ α β₀ := by
      rw [mem_lineTube]
      have hzero : α * (((n : ℝ) + 1) / N) - π n / N - β₀ = 0 := by
        dsimp only [β₀]; field_simp; ring
      rw [hzero, abs_zero]
      have : 0 < max |α| 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      positivity
    have hcard1 : (1 : ℝ) ≤ ((lineTube N π C₀ α β₀).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨n, hn_mem⟩
    have h16 : (maxIntervalOverlap π C₁).toReal ≤ 16 * C₁ := by linarith
    calc (maxIntervalOverlap π C₁).toReal ≤ 16 * C₁ := h16
      _ ≤ K₂ := le_max_left _ _
      _ ≤ K₂ * ((lineTube N π C₀ α β₀).card : ℝ) :=
          le_mul_of_one_le_right (le_trans (by positivity) (le_max_left _ _)) hcard1
  · have hSbig : 8 * C₁ < (S.card : ℝ) := lt_of_not_ge hSsmall
    let S_near := S.filter (fun m : Fin N ↦ |(n : ℝ) - m| < 2 * C₁)
    let S' := S.filter (fun m : Fin N ↦ 2 * C₁ ≤ |(n : ℝ) - m|)
    have hS_part : S.card = S_near.card + S'.card := by
      have hdisj : Disjoint S_near S' := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        rw [Finset.mem_filter] at hm1 hm2
        linarith
      have hunion : S = S_near ∪ S' := by
        ext m
        simp only [S_near, S', Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hm
          by_cases h : |(n : ℝ) - m| < 2 * C₁
          · exact Or.inl ⟨hm, h⟩
          · exact Or.inr ⟨hm, le_of_not_gt h⟩
        · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
      conv_lhs => rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hnear_le : (S_near.card : ℝ) ≤ 4 * C₁ := by
      let K : ℕ := Nat.floor (2 * C₁)
      have hK_le : (K : ℝ) ≤ 2 * C₁ := Nat.floor_le (by positivity)
      have hm0 : n ∉ S_near := fun hmem ↦
        (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).1).1 rfl
      by_cases hK0 : K = 0
      · have h0 : S_near = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro m hm
          have hK0' : 2 * C₁ < 1 := by
            have := Nat.lt_floor_add_one (2 * C₁)
            change 2 * C₁ < (K : ℝ) + 1 at this
            rw [hK0] at this
            simpa using this
          have hlt : |(n : ℝ) - m| < 1 := (Finset.mem_filter.mp hm).2.trans hK0'
          have hne : n ≠ m := (Finset.mem_erase.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hm).1).1).1.symm
          linarith [one_le_abs_sub_fin hne]
        rw [h0, Finset.card_empty, Nat.cast_zero]
        positivity
      · have hnat_bound : S_near.card ≤ 2 * K := by
          have hsub : S_near ⊆ (Finset.Icc (n.val - K) (n.val + K) \ {n.val}).image
              (fun k ↦ Fin.mk (min k (N - 1)) (by omega)) := by
            intro m hm
            have hm' := (Finset.mem_filter.mp hm).2
            have h1 : |(n : ℝ) - m| < (K : ℝ) + 1 :=
              lt_of_lt_of_le hm' (Nat.lt_floor_add_one (2 * C₁)).le
            have h1' := abs_lt.mp h1
            have hlt1 : (m : ℝ) < ((n.val + K + 1 : ℕ) : ℝ) := by push_cast; linarith
            have hlt2 : (n : ℝ) < ((m.val + K + 1 : ℕ) : ℝ) := by push_cast; linarith
            have hnat1 : m.val < n.val + K + 1 := by exact_mod_cast hlt1
            have hnat2 : n.val < m.val + K + 1 := by exact_mod_cast hlt2
            have hmval : m.val ≠ n.val := Fin.val_ne_of_ne fun h ↦ hm0 (h ▸ hm)
            refine Finset.mem_image.mpr ⟨m.val, Finset.mem_sdiff.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [hmval]⟩, ?_⟩
            ext
            have hm_le : m.val ≤ N - 1 := Nat.le_pred_of_lt m.isLt
            exact Nat.min_eq_left hm_le
          have hn_in : n.val ∈ Finset.Icc (n.val - K) (n.val + K) :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hcard2 : (Finset.Icc (n.val - K) (n.val + K) \ {n.val}).card ≤ 2 * K := by
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hn_in),
              Finset.card_singleton, Nat.card_Icc]
            omega
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard2)
        have hcast : (S_near.card : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hnat_bound
        linarith
    have hS'_ge : (S.card : ℝ) / 2 ≤ (S'.card : ℝ) := by
      have hsum : (S.card : ℝ) = (S_near.card : ℝ) + (S'.card : ℝ) := by exact_mod_cast hS_part
      linarith
    let A : ℝ := max |α| 1
    have hApos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let u : Fin N → ℝ := fun m ↦ π m - α * ((m : ℝ) + 1) + (((n : ℝ) + 1) * α - π n)
    have hu_bound : ∀ m ∈ S', |u m| ≤ 2 * C₁ * A := by
      intro m hm
      rw [Finset.mem_filter] at hm
      have hmS := hm.1
      have hdist := hm.2
      rw [Finset.mem_filter, Finset.mem_erase] at hmS
      have hmn : m ≠ n := hmS.1.1
      have hαI := hmS.2
      rw [mem_slopeInterval] at hαI
      let s : ℝ := (π n - π m) / ((n : ℝ) - m)
      have hd_pos : 0 < |(n : ℝ) - m| := abs_sub_fin_pos hmn.symm
      have hd_ne : (n : ℝ) - m ≠ 0 := sub_fin_ne_zero hmn.symm
      have hsc_le : cSlope π n m ≤ 2 * A := by
        have hs_tri : |s| ≤ |α| + |α - s| := by
          calc |s| = |α - (α - s)| := by ring_nf
            _ ≤ |α| + |α - s| := abs_sub _ _
        have hs_le : |s| ≤ A + (1 / 2) * cSlope π n m := by
          have h1 : |α| ≤ A := le_max_left _ _
          have h2 : C₁ * cSlope π n m / |(n : ℝ) - m| ≤ (1 / 2) * cSlope π n m := by
            have hcs_nn : 0 ≤ cSlope π n m := le_trans zero_le_one (one_le_cSlope π n m)
            rw [div_le_iff₀ hd_pos]
            calc C₁ * cSlope π n m = (2 * C₁) * (1 / 2 * cSlope π n m) := by ring
              _ ≤ |(n : ℝ) - m| * (1 / 2 * cSlope π n m) :=
                mul_le_mul_of_nonneg_right hdist (by positivity)
              _ = (1 / 2) * cSlope π n m * |(n : ℝ) - m| := by ring
          exact hs_tri.trans (add_le_add h1 (hαI.trans h2))
        by_cases hs1 : |s| ≤ 1
        · have : cSlope π n m = 1 := by
            rw [cSlope_apply, show |π n - π m| / |(n : ℝ) - m| = |s| from (abs_div _ _).symm]
            exact max_eq_left hs1
          linarith [le_max_right |α| 1]
        · have hc_eq : cSlope π n m = |s| := by
            rw [cSlope_apply, show |π n - π m| / |(n : ℝ) - m| = |s| from (abs_div _ _).symm]
            exact max_eq_right (lt_of_not_ge hs1).le
          rw [hc_eq] at hs_le ⊢
          linarith
      have hu_eq : |u m| = |(n : ℝ) - m| * |α - s| := by
        have hid : u m = ((n : ℝ) - m) * (α - s) := by
          dsimp only [u, s]; field_simp [hd_ne]; ring
        rw [hid, abs_mul]
      calc |u m| = |(n : ℝ) - m| * |α - s| := hu_eq
        _ ≤ |(n : ℝ) - m| * (C₁ * cSlope π n m / |(n : ℝ) - m|) :=
            mul_le_mul_of_nonneg_left hαI hd_pos.le
        _ = C₁ * cSlope π n m := by field_simp [hd_ne.symm]
        _ ≤ C₁ * (2 * A) := mul_le_mul_of_nonneg_left hsc_le hC₁.le
        _ = 2 * C₁ * A := by ring
    let R' : ℝ := 2 * C₁ * A
    let δ' : ℝ := C₀ * A
    have hδ' : 0 < δ' := by positivity
    have h2R'M'δ' : 2 * R' < (M' : ℝ) * δ' := by
      have hcalc : (2 * R') / δ' = 4 * C₁ / C₀ := by dsimp only [R', δ']; field_simp; ring
      rw [← div_lt_iff₀ hδ', hcalc]
      exact hM'gt
    obtain ⟨S'', hS''sub_S', hk', hS''close⟩ :=
      exists_pigeonhole_close_subset S' u hδ' hu_bound hM'pos h2R'M'δ'
    have hS''ne : S''.Nonempty := by
      have hS'_pos : 0 < S'.card := by
        have : (0 : ℝ) < (S'.card : ℝ) := by linarith
        exact_mod_cast this
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, mul_zero] at hk'
      omega
    obtain ⟨m₀, hm₀⟩ := hS''ne
    let β' : ℝ := (((n : ℝ) + 1) * α - π n - u m₀) / N
    refine ⟨α, β', ?_⟩
    have hS''_sub : S'' ⊆ lineTube N π C₀ α β' := by
      intro m hm
      have hud : |u m - u m₀| < δ' := hS''close m hm m₀ hm₀
      rw [mem_lineTube]
      have hid : α * (((m : ℝ) + 1) / N) - π m / N - β' = (u m₀ - u m) / N := by
        dsimp only [β', u]; field_simp [hNpos.ne']; ring
      rw [hid, abs_div, abs_of_pos hNpos]
      have hle : |u m₀ - u m| ≤ C₀ * max |α| 1 := by rw [abs_sub_comm]; exact hud.le
      exact div_le_div_of_nonneg_right hle hNpos.le
    have hS''_card : (S''.card : ℝ) ≤ ((lineTube N π C₀ α β').card : ℝ) := by
      exact_mod_cast Finset.card_le_card hS''_sub
    have hS'_le : (S'.card : ℝ) ≤ (M' : ℝ) * (S''.card : ℝ) := by exact_mod_cast hk'
    calc (maxIntervalOverlap π C₁).toReal ≤ 2 * (S.card : ℝ) := by linarith
      _ ≤ 4 * (S'.card : ℝ) := by linarith
      _ ≤ 4 * ((M' : ℝ) * (S''.card : ℝ)) := mul_le_mul_of_nonneg_left hS'_le (by norm_num)
      _ = (4 * (M' : ℝ)) * (S''.card : ℝ) := by ring
      _ ≤ K₂ * (S''.card : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
      _ ≤ K₂ * ((lineTube N π C₀ α β').card : ℝ) :=
          mul_le_mul_of_nonneg_left hS''_card (le_trans (by positivity) (le_max_left _ _))

/-- Equivalence up to constants between the maximum tube occupancy `sup_{α, β} |T_{α, β} ∩ P|`
and the maximum interval overlap `max_n ‖∑_{m ≠ n} 1_{I_{n, m}}‖_{L^∞}`. -/
theorem lineTube_card_equiv_maxIntervalOverlap (C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ (N : ℕ), 2 ≤ N → ∀ (π : Fin N → ℝ),
      (∀ α β : ℝ, ((lineTube N π C₀ α β).card : ℝ) ≤ K₁ * (maxIntervalOverlap π C₁).toReal) ∧
      ∃ α β : ℝ, (maxIntervalOverlap π C₁).toReal ≤ K₂ * ((lineTube N π C₀ α β).card : ℝ) := by
  obtain ⟨K₁, hK₁, h1⟩ := lineTube_card_le_of_maxIntervalOverlap hC₀ hC₁
  obtain ⟨K₂, hK₂, h2⟩ := maxIntervalOverlap_le_of_lineTube hC₀ hC₁
  exact ⟨K₁, K₂, hK₁, hK₂, fun N hN π ↦ ⟨h1 N hN π, h2 N hN π⟩⟩

/-- Bounded interval-overlap problem for permutations (`Question \ref{9}`): asks whether for a
positive interval-width constant `C₁ > 0` there exist permutations `π_N` with uniformly bounded
`maxIntervalOverlap`. -/
def Question9 (C₁ : ℝ) : Prop :=
  0 < C₁ ∧ ∃ B : ℝ, ∀ N : ℕ, 2 ≤ N →
    ∃ π : Equiv.Perm (Fin N), (maxIntervalOverlap (fun i ↦ (π i : ℝ) + 1) C₁).toReal ≤ B

/-- Definitional characterization of `Question9`. -/
theorem question9_def (C₁ : ℝ) :
    Question9 C₁ ↔ 0 < C₁ ∧ ∃ B : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∃ π : Equiv.Perm (Fin N), (maxIntervalOverlap (fun i ↦ (π i : ℝ) + 1) C₁).toReal ≤ B :=
  Iff.rfl

/-! ### Dyadic slope sets and Proposition Lippr -/

/-- The dyadic slope set `A_j(n)` of indices `m ≠ n`: `A_0(n)` collects slopes `≤ 1`, and for
`j ≥ 1`, `A_j(n)` collects slopes in `(2^(j-1), 2^j]`. -/
noncomputable def dyadicSlopeSet {N : ℕ} (π : Fin N → ℝ) (j : ℕ) (n : Fin N) : Finset (Fin N) :=
  @Finset.filter _ (fun m : Fin N ↦
    if j = 0 then |π n - π m| / |(n : ℝ) - m| ≤ 1
    else (2 : ℝ) ^ (j - 1) < |π n - π m| / |(n : ℝ) - m| ∧
      |π n - π m| / |(n : ℝ) - m| ≤ (2 : ℝ) ^ j)
    (Classical.decPred _) (Finset.univ.erase n)

/-- Definitional unfolding lemma for `dyadicSlopeSet`. -/
theorem dyadicSlopeSet_def {N : ℕ} (π : Fin N → ℝ) (j : ℕ) (n : Fin N) :
    dyadicSlopeSet π j n =
      @Finset.filter _ (fun m : Fin N ↦
        if j = 0 then |π n - π m| / |(n : ℝ) - m| ≤ 1
        else (2 : ℝ) ^ (j - 1) < |π n - π m| / |(n : ℝ) - m| ∧
          |π n - π m| / |(n : ℝ) - m| ≤ (2 : ℝ) ^ j)
        (Classical.decPred _) (Finset.univ.erase n) := by
  rfl

/-- Membership characterization for `dyadicSlopeSet` at `j = 0`. -/
@[simp]
theorem mem_dyadicSlopeSet_zero {N : ℕ} {π : Fin N → ℝ} {n m : Fin N} :
    m ∈ dyadicSlopeSet π 0 n ↔ m ≠ n ∧ |π n - π m| / |(n : ℝ) - m| ≤ 1 := by
  classical
  simp [dyadicSlopeSet_def]

/-- Membership characterization for `dyadicSlopeSet` at `j + 1`. -/
@[simp]
theorem mem_dyadicSlopeSet_succ {N : ℕ} {π : Fin N → ℝ} {j : ℕ} {n m : Fin N} :
    m ∈ dyadicSlopeSet π (j + 1) n ↔
      m ≠ n ∧ (2 : ℝ) ^ j < |π n - π m| / |(n : ℝ) - m| ∧
        |π n - π m| / |(n : ℝ) - m| ≤ (2 : ℝ) ^ (j + 1) := by
  classical
  simp [dyadicSlopeSet_def]

/-- Membership characterization for `dyadicSlopeSet` for positive `j`. -/
theorem mem_dyadicSlopeSet_of_pos {N : ℕ} {π : Fin N → ℝ} {j : ℕ} (hj : 0 < j) {n m : Fin N} :
    m ∈ dyadicSlopeSet π j n ↔
      m ≠ n ∧ (2 : ℝ) ^ (j - 1) < |π n - π m| / |(n : ℝ) - m| ∧
        |π n - π m| / |(n : ℝ) - m| ≤ (2 : ℝ) ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact mem_dyadicSlopeSet_succ

/-- Each dyadic slope set satisfies the harmonic distance bound
`∑_{m ∈ A_j(n)} 1 / |n - m| ≤ (2 * (1 + C₁) / C₁) * maxIntervalOverlap π C₁`. -/
theorem sum_inv_dist_dyadicSlopeSet_le_of_maxIntervalOverlap {N : ℕ} (π : Fin N → ℝ)
    {C₁ : ℝ} (hC₁ : 0 < C₁) (j : ℕ) (n : Fin N) :
    ∑ m ∈ dyadicSlopeSet π j n, 1 / |(n : ℝ) - m| ≤
      (2 * (1 + C₁) / C₁) * (maxIntervalOverlap π C₁).toReal := by
  have hov_ne_top : maxIntervalOverlap π C₁ ≠ ⊤ := maxIntervalOverlap_ne_top π C₁
  let A := dyadicSlopeSet π j n
  let S : Set ℝ := Set.Icc (-((1 + C₁) * (2 : ℝ) ^ j)) ((1 + C₁) * (2 : ℝ) ^ j)
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hsub : ∀ m ∈ A, slopeInterval π C₁ n m ⊆ S := by
    intro m hm α hα
    rw [mem_slopeInterval] at hα
    rw [Set.mem_Icc]
    rcases j with _ | k
    · rw [mem_dyadicSlopeSet_zero] at hm
      have hd1 : 1 ≤ |(n : ℝ) - m| := one_le_abs_sub_fin hm.1.symm
      have hc : cSlope π n m = 1 := max_eq_left hm.2
      have hs : |(π n - π m) / ((n : ℝ) - m)| ≤ 1 := by simpa [abs_div] using hm.2
      have hr : C₁ * cSlope π n m / |(n : ℝ) - m| ≤ C₁ := by
        rw [hc, mul_one]
        exact div_le_self hC₁.le hd1
      have hα_abs : |α| ≤ (1 + C₁) * (2 : ℝ) ^ 0 := by
        calc |α| ≤ |α - (π n - π m) / ((n : ℝ) - m)| + |(π n - π m) / ((n : ℝ) - m)| := by
              simpa [sub_add_cancel] using abs_add_le (α - (π n - π m) / ((n : ℝ) - m))
                ((π n - π m) / ((n : ℝ) - m))
          _ ≤ C₁ + 1 := add_le_add (hα.trans hr) hs
          _ = (1 + C₁) * (2 : ℝ) ^ 0 := by ring
      exact abs_le.mp hα_abs
    · rw [mem_dyadicSlopeSet_succ] at hm
      have hd1 : 1 ≤ |(n : ℝ) - m| := one_le_abs_sub_fin hm.1.symm
      have h1le : 1 ≤ |π n - π m| / |(n : ℝ) - m| :=
        le_of_lt (lt_of_le_of_lt (one_le_pow₀ (by norm_num)) hm.2.1)
      have hc : cSlope π n m = |π n - π m| / |(n : ℝ) - m| := max_eq_right h1le
      have hc_le : cSlope π n m ≤ (2 : ℝ) ^ (k + 1) := hc ▸ hm.2.2
      have hcs_nn : 0 ≤ cSlope π n m := le_trans zero_le_one (one_le_cSlope π n m)
      have hs : |(π n - π m) / ((n : ℝ) - m)| ≤ (2 : ℝ) ^ (k + 1) := by
        simpa [abs_div] using hm.2.2
      have hr : C₁ * cSlope π n m / |(n : ℝ) - m| ≤ C₁ * (2 : ℝ) ^ (k + 1) :=
        (div_le_self (mul_nonneg hC₁.le hcs_nn) hd1).trans
          (mul_le_mul_of_nonneg_left hc_le hC₁.le)
      have hα_abs : |α| ≤ (1 + C₁) * (2 : ℝ) ^ (k + 1) := by
        calc |α| ≤ |α - (π n - π m) / ((n : ℝ) - m)| + |(π n - π m) / ((n : ℝ) - m)| := by
              simpa [sub_add_cancel] using abs_add_le (α - (π n - π m) / ((n : ℝ) - m))
                ((π n - π m) / ((n : ℝ) - m))
          _ ≤ C₁ * (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 1) := add_le_add (hα.trans hr) hs
          _ = (1 + C₁) * (2 : ℝ) ^ (k + 1) := by ring
      exact abs_le.mp hα_abs
  have hmeas_I : ∀ m ∈ A, Measurable (fun α : ℝ ↦
      (slopeInterval π C₁ n m).indicator (1 : ℝ → ℝ≥0∞) α) := fun _ _ ↦
    measurable_const.indicator measurableSet_Icc
  let g : ℝ → ℝ≥0∞ := fun α ↦
    ∑ m ∈ Finset.univ.erase n, (slopeInterval π C₁ n m).indicator (1 : ℝ → ℝ≥0∞) α
  have hA_sub : A ⊆ Finset.univ.erase n := fun m hm ↦ by
    rcases j with _ | k
    · exact Finset.mem_erase.mpr ⟨(mem_dyadicSlopeSet_zero.mp hm).1, Finset.mem_univ _⟩
    · exact Finset.mem_erase.mpr ⟨(mem_dyadicSlopeSet_succ.mp hm).1, Finset.mem_univ _⟩
  have hae_le : ∀ᵐ α ∂volume,
      (∑ m ∈ A, (slopeInterval π C₁ n m).indicator (1 : ℝ → ℝ≥0∞) α) ≤
        S.indicator (fun _ ↦ maxIntervalOverlap π C₁) α := by
    filter_upwards [ENNReal.ae_le_essSup g] with α hα
    by_cases hαS : α ∈ S
    · rw [Set.indicator_of_mem hαS]
      exact (Finset.sum_le_sum_of_subset hA_sub).trans
        (hα.trans (essSup_le_maxIntervalOverlap π C₁ n))
    · rw [Set.indicator_of_notMem hαS]
      have hzero : ∑ m ∈ A, (slopeInterval π C₁ n m).indicator (1 : ℝ → ℝ≥0∞) α = 0 :=
        Finset.sum_eq_zero fun m hm ↦
          Set.indicator_of_notMem (fun hmem ↦ hαS (hsub m hm hmem)) _
      rw [hzero]
  have hint_le :
      ∑ m ∈ A, volume (slopeInterval π C₁ n m) ≤ maxIntervalOverlap π C₁ * volume S := by
    have hlhs : ∑ m ∈ A, volume (slopeInterval π C₁ n m) =
        ∫⁻ α, ∑ m ∈ A, (slopeInterval π C₁ n m).indicator (1 : ℝ → ℝ≥0∞) α ∂volume := by
      rw [lintegral_finsetSum A hmeas_I]
      exact Finset.sum_congr rfl fun m _ ↦ (lintegral_indicator_one measurableSet_Icc).symm
    have hrhs : maxIntervalOverlap π C₁ * volume S =
        ∫⁻ α, S.indicator (fun _ ↦ maxIntervalOverlap π C₁) α ∂volume :=
      (lintegral_indicator_const hS_meas _).symm
    rw [hlhs, hrhs]
    exact lintegral_mono_ae hae_le
  have hlen_ge : ∀ m ∈ A,
      ENNReal.ofReal (C₁ * (2 : ℝ) ^ j / |(n : ℝ) - m|) ≤ volume (slopeInterval π C₁ n m) := by
    intro m hm
    rw [slopeInterval_def, Real.volume_Icc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcalc : ((π n - π m) / ((n : ℝ) - m) + C₁ * cSlope π n m / |(n : ℝ) - m|) -
        ((π n - π m) / ((n : ℝ) - m) - C₁ * cSlope π n m / |(n : ℝ) - m|) =
        2 * C₁ * cSlope π n m / |(n : ℝ) - m| := by ring
    rw [hcalc]
    rcases j with _ | k
    · rw [mem_dyadicSlopeSet_zero] at hm
      have hd_pos : 0 < |(n : ℝ) - m| := abs_sub_fin_pos hm.1.symm
      have h2 : C₁ * (2 : ℝ) ^ 0 ≤ 2 * C₁ * cSlope π n m := by
        have := one_le_cSlope π n m
        nlinarith
      exact div_le_div_of_nonneg_right h2 hd_pos.le
    · rw [mem_dyadicSlopeSet_succ] at hm
      have hd_pos : 0 < |(n : ℝ) - m| := abs_sub_fin_pos hm.1.symm
      have hcs_ge : (2 : ℝ) ^ k ≤ cSlope π n m :=
        hm.2.1.le.trans (le_max_right _ _)
      have h2 : C₁ * (2 : ℝ) ^ (k + 1) ≤ 2 * C₁ * cSlope π n m := by
        calc C₁ * (2 : ℝ) ^ (k + 1) = 2 * C₁ * (2 : ℝ) ^ k := by rw [pow_succ]; ring
          _ ≤ 2 * C₁ * cSlope π n m := mul_le_mul_of_nonneg_left hcs_ge (by positivity)
      exact div_le_div_of_nonneg_right h2 hd_pos.le
  have hsum_ofReal :
      ∑ m ∈ A, ENNReal.ofReal (C₁ * (2 : ℝ) ^ j / |(n : ℝ) - m|) ≤
        maxIntervalOverlap π C₁ * volume S :=
    (Finset.sum_le_sum hlen_ge).trans hint_le
  have hvolS : volume S = ENNReal.ofReal (2 * (1 + C₁) * (2 : ℝ) ^ j) := by
    dsimp only [S]
    rw [Real.volume_Icc]
    have hcalc : (1 + C₁) * (2 : ℝ) ^ j - -((1 + C₁) * (2 : ℝ) ^ j) =
        2 * (1 + C₁) * (2 : ℝ) ^ j := by ring
    rw [hcalc]
  rw [hvolS] at hsum_ofReal
  have hne_top_rhs :
      maxIntervalOverlap π C₁ * ENNReal.ofReal (2 * (1 + C₁) * (2 : ℝ) ^ j) ≠ ⊤ :=
    ENNReal.mul_ne_top hov_ne_top ENNReal.ofReal_ne_top
  have htoReal := ENNReal.toReal_mono hne_top_rhs hsum_ofReal
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at htoReal
  have htoReal_lhs :
      ∑ m ∈ A, (ENNReal.ofReal (C₁ * (2 : ℝ) ^ j / |(n : ℝ) - m|)).toReal =
        C₁ * (2 : ℝ) ^ j * ∑ m ∈ A, 1 / |(n : ℝ) - m| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [htoReal_lhs] at htoReal
  have hcoef : 0 < C₁ * (2 : ℝ) ^ j := by positivity
  rw [← le_div_iff₀' hcoef] at htoReal
  refine htoReal.trans_eq ?_
  have h2pow_ne : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp [hC₁.ne', h2pow_ne]

private lemma harmonic_sum_ge_log (N : ℕ) (hN : 1 ≤ N) :
    Real.log N ≤ ∑ d ∈ Finset.Ico 1 N, (1 : ℝ) / d := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hstep : Real.log (k + 1 : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
      have hdiv : ((k : ℝ) + 1) / k > 0 := by positivity
      rw [← Real.log_div (by positivity) hk_pos.ne']
      calc Real.log (((k : ℝ) + 1) / k) ≤ ((k : ℝ) + 1) / k - 1 :=
            Real.log_le_sub_one_of_pos hdiv
        _ = 1 / (k : ℝ) := by field_simp [hk_pos.ne']; ring
    have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
      ext d; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    push_cast
    linarith

/-- Exact evaluation of the double harmonic distance sum over `Fin N`. -/
theorem double_sum_inv_dist_eq (N : ℕ) (hN : 1 ≤ N) :
    ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, 1 / |(n : ℝ) - m| =
      2 * (N : ℝ) * (∑ d ∈ Finset.Ico 1 N, (1 : ℝ) / d) - 2 * ((N : ℝ) - 1) := by
  have hsplit : ∀ n : Fin N,
      ∑ m ∈ Finset.univ.erase n, (1 / |(n : ℝ) - m|) =
        (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < n), 1 / ((n : ℝ) - m)) +
        (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ n < m), 1 / ((m : ℝ) - n)) := by
    intro n
    have hdisj : Disjoint (Finset.univ.filter (fun m : Fin N ↦ m < n))
        (Finset.univ.filter (fun m : Fin N ↦ n < m)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_filter] at hm1 hm2
      exact lt_asymm hm1.2 hm2.2
    have hunion : Finset.univ.erase n =
        Finset.univ.filter (fun m : Fin N ↦ m < n) ∪
          Finset.univ.filter (fun m : Fin N ↦ n < m) := by
      ext m
      simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        true_and, and_true]
      exact ne_iff_lt_or_gt
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hlt : (m : ℝ) < n := by exact_mod_cast (Finset.mem_filter.mp hm).2
      rw [abs_of_pos (sub_pos.mpr hlt)]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hlt : (n : ℝ) < m := by exact_mod_cast (Finset.mem_filter.mp hm).2
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsymm :
      (∑ n : Fin N, ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < n), 1 / ((n : ℝ) - m)) =
        ∑ n : Fin N, ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ n < m), 1 / ((m : ℝ) - n) := by
    have h1 : ∀ n : Fin N,
        ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < n), (1 / ((n : ℝ) - m)) =
          ∑ m : Fin N, if m < n then 1 / ((n : ℝ) - m) else 0 := fun n ↦
      Finset.sum_filter (fun m : Fin N ↦ m < n) (fun m ↦ 1 / ((n : ℝ) - m))
    have h2 : ∀ m : Fin N,
        ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ m < n), (1 / ((n : ℝ) - m)) =
          ∑ n : Fin N, if m < n then 1 / ((n : ℝ) - m) else 0 := fun m ↦
      Finset.sum_filter (fun n : Fin N ↦ m < n) (fun n ↦ 1 / ((n : ℝ) - m))
    simp_rw [h1, h2]
    exact Finset.sum_comm
  rw [hsymm, ← two_mul]
  have hswap :
      (∑ n : Fin N, ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ n < m), 1 / ((m : ℝ) - n)) =
        ∑ d ∈ Finset.Ico 1 N, ((N : ℝ) - d) * (1 / (d : ℝ)) := by
    have hsum_Ico : ∀ n : Fin N,
        ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ n < m), (1 / ((m : ℝ) - n)) =
          ∑ d ∈ Finset.Ico 1 (N - n.val), 1 / (d : ℝ) := by
      intro n
      refine Finset.sum_bij (fun m _ ↦ m.val - n.val) ?_ ?_ ?_ ?_
      · intro m hm
        have hlt := (Finset.mem_filter.mp hm).2
        exact Finset.mem_Ico.mpr
          ⟨Nat.sub_pos_of_lt hlt, Nat.sub_lt_sub_right (le_of_lt hlt) m.isLt⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        have h1 : n.val < m₁.val := (Finset.mem_filter.mp hm₁).2
        have h2 : n.val < m₂.val := (Finset.mem_filter.mp hm₂).2
        exact Fin.ext (by omega)
      · intro d hd
        rw [Finset.mem_Ico] at hd
        refine ⟨⟨n.val + d, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.lt_def.mpr (by dsimp only; omega)⟩, by dsimp only; omega⟩
      · intro m hm
        rw [Nat.cast_sub (le_of_lt (Finset.mem_filter.mp hm).2)]
    simp_rw [hsum_Ico]
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ ∑ d ∈ Finset.Ico 1 (N - n), (1 : ℝ) / d) N]
    have hcomm :
        (∑ n ∈ Finset.range N, ∑ d ∈ Finset.Ico 1 (N - n), (1 : ℝ) / d) =
          ∑ d ∈ Finset.Ico 1 N, ∑ _n ∈ Finset.range (N - d), (1 : ℝ) / d := by
      have h1 : ∀ n ∈ Finset.range N,
          ∑ d ∈ Finset.Ico 1 (N - n), (1 : ℝ) / d =
            ∑ d ∈ Finset.Ico 1 N, if d < N - n then (1 : ℝ) / d else 0 := by
        intro n hn
        rw [Finset.mem_range] at hn
        rw [← Finset.sum_filter]
        congr 1; ext d; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_Ico] at hd
      rw [← Finset.sum_filter]
      congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hcomm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Ico] at hd
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hd.2.le]
  rw [hswap]
  have hdist :
      (∑ d ∈ Finset.Ico 1 N, ((N : ℝ) - d) * (1 / (d : ℝ))) =
        (N : ℝ) * (∑ d ∈ Finset.Ico 1 N, (1 : ℝ) / d) - ((N : ℝ) - 1) := by
    have hterm : ∀ d ∈ Finset.Ico 1 N,
        ((N : ℝ) - d) * (1 / (d : ℝ)) = (N : ℝ) * (1 / (d : ℝ)) - 1 := by
      intro d hd
      have hd0 : (d : ℝ) ≠ 0 := by have := (Finset.mem_Ico.mp hd).1; positivity
      field_simp [hd0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hN, Nat.cast_one]
  rw [hdist]
  ring

private lemma real_log_le_of_pow_le_exp {N : ℕ} (hN : 1 ≤ N) {p q : ℕ} (hq : 0 < q)
    (hpow : (N : ℝ) ^ q ≤ (2.718 : ℝ) ^ p) : Real.log N ≤ (p : ℝ) / q := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Real.log_le_iff_le_exp hNpos]
  have hexp : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp : (N : ℝ) ^ q ≤ (Real.exp ((p : ℝ) / q)) ^ q := by
    calc (N : ℝ) ^ q ≤ (2.718 : ℝ) ^ p := hpow
      _ ≤ (Real.exp 1) ^ p := pow_le_pow_left₀ (by norm_num) hexp p
      _ = Real.exp (p : ℝ) := by rw [← Real.exp_nsmul, nsmul_eq_mul, mul_one]
      _ = Real.exp ((q : ℝ) * ((p : ℝ) / q)) := by field_simp [hqpos.ne']
      _ = (Real.exp ((p : ℝ) / q)) ^ q := by rw [← Real.exp_nsmul, nsmul_eq_mul]
  exact le_of_pow_le_pow_left₀ hq.ne' (Real.exp_pos _).le hp

/-- Double harmonic sum lower bound: `N * log N ≤ ∑_{n ≠ m} 1 / |n - m|` for all `N ≥ 2`. -/
theorem harmonic_double_sum_ge {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) * Real.log N ≤ ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, 1 / |(n : ℝ) - m| := by
  rw [double_sum_inv_dist_eq N (by omega)]
  have hH : Real.log N ≤ ∑ d ∈ Finset.Ico 1 N, (1 : ℝ) / d :=
    harmonic_sum_ge_log N (by omega)
  rcases eq_or_lt_of_le hN with rfl | hN3
  · have hlog2 : Real.log 2 ≤ 1 := by
      simpa using real_log_le_of_pow_le_exp (N := 2) (p := 1) (q := 1) (by omega) (by omega)
        (by norm_num)
    simp only [Nat.cast_ofNat, Finset.sum_Ico_succ_top (by omega : 1 ≤ 1), Finset.Ico_self,
      Finset.sum_empty, zero_add]
    norm_num at hlog2 ⊢
    linarith
  · by_cases hN8 : N ≤ 7
    · have hIco_step : ∀ k : ℕ, 1 ≤ k →
          ∑ d ∈ Finset.Ico (1 : ℕ) (k + 1), (1 : ℝ) / d =
            (∑ d ∈ Finset.Ico (1 : ℕ) k, (1 : ℝ) / d) + 1 / (k : ℝ) := by
        intro k hk
        rw [Finset.sum_Ico_succ_top hk]
      interval_cases N
      · have hlog3 := real_log_le_of_pow_le_exp (N := 3) (p := 5) (q := 3) (by omega) (by omega)
          (by norm_num)
        have hsum3 : ∑ d ∈ Finset.Ico (1 : ℕ) 3, (1 : ℝ) / d = 3 / 2 := by
          rw [hIco_step 2 (by omega), hIco_step 1 (by omega), Finset.Ico_self, Finset.sum_empty]
          norm_num
        rw [hsum3]; norm_num at hlog3 ⊢; linarith
      · have hlog4 := real_log_le_of_pow_le_exp (N := 4) (p := 13) (q := 6) (by omega) (by omega)
          (by norm_num)
        have hsum4 : ∑ d ∈ Finset.Ico (1 : ℕ) 4, (1 : ℝ) / d = 11 / 6 := by
          rw [hIco_step 3 (by omega), hIco_step 2 (by omega), hIco_step 1 (by omega),
            Finset.Ico_self, Finset.sum_empty]
          norm_num
        rw [hsum4]; norm_num at hlog4 ⊢; linarith
      · have hlog5 := real_log_le_of_pow_le_exp (N := 5) (p := 2) (q := 1) (by omega) (by omega)
          (by norm_num)
        have hsum5 : ∑ d ∈ Finset.Ico (1 : ℕ) 5, (1 : ℝ) / d = 25 / 12 := by
          rw [hIco_step 4 (by omega), hIco_step 3 (by omega), hIco_step 2 (by omega),
            hIco_step 1 (by omega), Finset.Ico_self, Finset.sum_empty]
          norm_num
        rw [hsum5]; norm_num at hlog5 ⊢; linarith
      · have hlog6 := real_log_le_of_pow_le_exp (N := 6) (p := 2) (q := 1) (by omega) (by omega)
          (by norm_num)
        have hsum6 : ∑ d ∈ Finset.Ico (1 : ℕ) 6, (1 : ℝ) / d = 137 / 60 := by
          rw [hIco_step 5 (by omega), hIco_step 4 (by omega), hIco_step 3 (by omega),
            hIco_step 2 (by omega), hIco_step 1 (by omega), Finset.Ico_self, Finset.sum_empty]
          norm_num
        rw [hsum6]; norm_num at hlog6 ⊢; linarith
      · have hlog7 := real_log_le_of_pow_le_exp (N := 7) (p := 2) (q := 1) (by omega) (by omega)
          (by norm_num)
        have hsum7 : ∑ d ∈ Finset.Ico (1 : ℕ) 7, (1 : ℝ) / d = 49 / 20 := by
          rw [hIco_step 6 (by omega), hIco_step 5 (by omega), hIco_step 4 (by omega),
            hIco_step 3 (by omega), hIco_step 2 (by omega), hIco_step 1 (by omega),
            Finset.Ico_self, Finset.sum_empty]
          norm_num
        rw [hsum7]; norm_num at hlog7 ⊢; linarith
    · have hNge8 : 8 ≤ N := by omega
      have hlog8 : 2 ≤ Real.log 8 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have hexp : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
        calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nsmul, nsmul_eq_mul]; norm_num
          _ ≤ (2.72 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hexp 2
          _ ≤ 8 := by norm_num
      have hlogN : 2 ≤ Real.log N :=
        hlog8.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hNge8))
      have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      nlinarith

/-- Dyadic harmonic sum lower bound for Lipschitz configurations: if `π : Fin N → ℝ` is
`L`-Lipschitz (`0 < L`), then some `n` and `j` achieve
`∑_{m ∈ A_j(n)} 1 / |n - m| ≥ c(L) * log N`. -/
theorem lipschitz_exists_dyadic_sum_ge_log {L : ℝ} (hL : 0 < L) :
    ∃ c > (0 : ℝ), ∀ (N : ℕ), 2 ≤ N → ∀ (π : Fin N → ℝ),
      (∀ n m : Fin N, n ≠ m → |π n - π m| / |(n : ℝ) - m| ≤ L) →
        ∃ (n : Fin N) (j : ℕ),
          c * Real.log N ≤ ∑ m ∈ dyadicSlopeSet π j n, 1 / |(n : ℝ) - m| := by
  let J : ℕ := Nat.ceil L
  have hLJ : L ≤ (2 : ℝ) ^ J := by
    have h1 : L ≤ (J : ℝ) := Nat.le_ceil L
    have h2 : (J : ℝ) ≤ (2 : ℝ) ^ J := by exact_mod_cast (Nat.lt_two_pow_self (n := J)).le
    exact h1.trans h2
  refine ⟨1 / ((J : ℝ) + 1), by positivity, fun N hN π hLip ↦ ?_⟩
  have hpart : ∀ n : Fin N,
      Finset.univ.erase n = (Finset.range (J + 1)).biUnion (fun j ↦ dyadicSlopeSet π j n) := by
    intro n
    ext m
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro hmn
      let s : ℝ := |π n - π m| / |(n : ℝ) - m|
      have hs_le : s ≤ (2 : ℝ) ^ J := (hLip n m hmn.symm).trans hLJ
      by_cases hs1 : s ≤ 1
      · exact ⟨0, Nat.zero_lt_succ J, mem_dyadicSlopeSet_zero.mpr ⟨hmn, hs1⟩⟩
      · have hs_gt1 : 1 < s := lt_of_not_ge hs1
        have hex : ∃ k : ℕ, s ≤ (2 : ℝ) ^ (k + 1) := ⟨J, hs_le.trans
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ J))⟩
        classical
        let k := Nat.find hex
        have hk_spec : s ≤ (2 : ℝ) ^ (k + 1) := Nat.find_spec hex
        have hk_gt : (2 : ℝ) ^ k < s := by
          rcases hk : k with _ | k'
          · rw [pow_zero]; exact hs_gt1
          · have hlt : k' < Nat.find hex := by omega
            exact lt_of_not_ge (Nat.find_min hex hlt)
        have hk_lt : k + 1 ≤ J := by
          by_contra hgt
          have hleJ : J ≤ k := by omega
          have hpow : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hleJ
          linarith
        exact ⟨k + 1, by omega, mem_dyadicSlopeSet_succ.mpr ⟨hmn, hk_gt, hk_spec⟩⟩
    · rintro ⟨j, _, hm⟩
      rcases j with _ | k
      · exact (mem_dyadicSlopeSet_zero.mp hm).1
      · exact (mem_dyadicSlopeSet_succ.mp hm).1
  have hdisj : ∀ n : Fin N,
      ((Finset.range (J + 1)) : Set ℕ).PairwiseDisjoint (fun j ↦ dyadicSlopeSet π j n) := by
    intro n j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rcases j₁ with _ | k₁
      · have h1 := (mem_dyadicSlopeSet_zero.mp hm₁).2
        have h2 := (mem_dyadicSlopeSet_of_pos (by omega : 0 < j₂)).mp hm₂
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (j₂ - 1) := one_le_pow₀ (by norm_num)
        linarith
      · have h1 := (mem_dyadicSlopeSet_succ.mp hm₁).2.2
        have h2 := (mem_dyadicSlopeSet_of_pos (by omega : 0 < j₂)).mp hm₂
        have : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ (j₂ - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
    · rcases j₂ with _ | k₂
      · have h2 := (mem_dyadicSlopeSet_zero.mp hm₂).2
        have h1 := (mem_dyadicSlopeSet_of_pos (by omega : 0 < j₁)).mp hm₁
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (j₁ - 1) := one_le_pow₀ (by norm_num)
        linarith
      · have h2 := (mem_dyadicSlopeSet_succ.mp hm₂).2.2
        have h1 := (mem_dyadicSlopeSet_of_pos (by omega : 0 < j₁)).mp hm₁
        have : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ (j₁ - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
  have hharm := harmonic_double_sum_ge hN
  have hsum_eq :
      (∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, 1 / |(n : ℝ) - m|) =
        ∑ p ∈ (Finset.univ : Finset (Fin N)) ×ˢ Finset.range (J + 1),
          ∑ m ∈ dyadicSlopeSet π p.2 p.1, 1 / |(p.1 : ℝ) - m| := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    conv_lhs => rw [hpart n, Finset.sum_biUnion (fun i hi j hj hij ↦ hdisj n hi hj hij)]
  rw [hsum_eq] at hharm
  let P := (Finset.univ : Finset (Fin N)) ×ˢ Finset.range (J + 1)
  have hPne : P.Nonempty := ⟨(⟨0, by omega⟩, 0), Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.zero_lt_succ J)⟩⟩
  obtain ⟨⟨n, j⟩, _, hmax⟩ := Finset.exists_max_image P
    (fun p ↦ ∑ m ∈ dyadicSlopeSet π p.2 p.1, 1 / |(p.1 : ℝ) - m|) hPne
  refine ⟨n, j, ?_⟩
  have hbound :
      (N : ℝ) * Real.log N ≤
        (P.card : ℝ) * ∑ m ∈ dyadicSlopeSet π j n, 1 / |(n : ℝ) - m| := by
    calc (N : ℝ) * Real.log N
        ≤ ∑ p ∈ P, ∑ m ∈ dyadicSlopeSet π p.2 p.1, 1 / |(p.1 : ℝ) - m| := hharm
      _ ≤ ∑ _p ∈ P, ∑ m ∈ dyadicSlopeSet π j n, 1 / |(n : ℝ) - m| :=
          Finset.sum_le_sum fun p hp ↦ hmax p hp
      _ = (P.card : ℝ) * ∑ m ∈ dyadicSlopeSet π j n, 1 / |(n : ℝ) - m| := by simp
  have hPcard : (P.card : ℝ) = (N : ℝ) * ((J : ℝ) + 1) := by
    simp [P, Finset.card_product]
  rw [hPcard] at hbound
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hJpos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have hdiv : Real.log N / ((J : ℝ) + 1) ≤ ∑ m ∈ dyadicSlopeSet π j n, 1 / |(n : ℝ) - m| := by
    rw [div_le_iff₀ hJpos]
    calc Real.log N = (N * Real.log N) / N := by field_simp [hNpos.ne']
      _ ≤ (N * ((J : ℝ) + 1) * ∑ m ∈ dyadicSlopeSet π j n, 1 / |(n : ℝ) - m|) / N :=
          div_le_div_of_nonneg_right hbound hNpos.le
      _ = (∑ m ∈ dyadicSlopeSet π j n, 1 / |(n : ℝ) - m|) * ((J : ℝ) + 1) := by
          field_simp [hNpos.ne']
  simpa [one_div, div_eq_mul_inv, mul_comm] using hdiv

/-- Tube occupancy lower bound for Lipschitz configurations: if `π : Fin N → ℝ` is `L`-Lipschitz
(`0 < L`), then some line tube contains at least `c'(L, C₀) * log N` points. -/
theorem lipschitz_exists_lineTube_ge_log {L C₀ : ℝ} (hL : 0 < L) (hC₀ : 0 < C₀) :
    ∃ c > (0 : ℝ), ∀ (N : ℕ), 2 ≤ N → ∀ (π : Fin N → ℝ),
      (∀ n m : Fin N, n ≠ m → |π n - π m| / |(n : ℝ) - m| ≤ L) →
        ∃ α β : ℝ, c * Real.log N ≤ ((lineTube N π C₀ α β).card : ℝ) := by
  obtain ⟨c₁, hc₁, hdyad⟩ := lipschitz_exists_dyadic_sum_ge_log hL
  obtain ⟨_, K₂, _, hK₂, hequiv⟩ := lineTube_card_equiv_maxIntervalOverlap C₀ 1 hC₀ one_pos
  refine ⟨c₁ / (4 * K₂), by positivity, fun N hN π hLip ↦ ?_⟩
  obtain ⟨n, j, hsum⟩ := hdyad N hN π hLip
  have hle_ov := sum_inv_dist_dyadicSlopeSet_le_of_maxIntervalOverlap π one_pos j n
  have hov_calc : 2 * (1 + (1 : ℝ)) / 1 = 4 := by norm_num
  rw [hov_calc] at hle_ov
  obtain ⟨_, ⟨α, β, htube⟩⟩ := hequiv N hN π
  refine ⟨α, β, ?_⟩
  have hc₁_le : c₁ * Real.log N ≤ 4 * K₂ * ((lineTube N π C₀ α β).card : ℝ) := by linarith
  have hpos : 0 < 4 * K₂ := by positivity
  calc c₁ / (4 * K₂) * Real.log N = (c₁ * Real.log N) / (4 * K₂) := by ring
    _ ≤ (4 * K₂ * ((lineTube N π C₀ α β).card : ℝ)) / (4 * K₂) :=
        div_le_div_of_nonneg_right hc₁_le hpos.le
    _ = ((lineTube N π C₀ α β).card : ℝ) := by field_simp [hpos.ne']

end Papers.arxiv_2403_10678
