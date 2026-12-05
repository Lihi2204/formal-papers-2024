module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Artigue, Luis Ferrari, and Jorge
   Groisman, "Nonstandard analysis of asymptotic points of expansive systems", arXiv:2412.10201,
   https://arxiv.org/abs/2412.10201. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10201.SelfSimilarMetric

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Existence of Compatible Self-Similar Bi-Lipschitz Metrics (Fathi–Artigue)

This module formalizes the Fathi (1989) / Artigue (2017, Theorem 2.3) existence theorem for a
compatible self-similar bi-Lipschitz hyperbolic metric on any compact metric space admitting a
two-sided expansive homeomorphism (`arXiv:2412.10201`, §1 and §2), proved in Lean with standard
axioms via Frink's (1937) metrization lemma and Fathi's adapted supremum metric, together with
non-vacuity and separation witnesses.

## Main declarations

- `Papers.«arxiv-2412.10201».exists_compatible_selfSimilar_biLipschitz_metric`:
  existence of a compatible self-similar bi-Lipschitz metric for any two-sided expansive
  homeomorphism on a compact metric space.
- `Papers.«arxiv-2412.10201».exists_nontrivial_isSelfSimilarMetric_and_isBiLipschitzMetric`,
  `Papers.«arxiv-2412.10201».not_isExpansiveHyperbolicMetric_refl_real`,
  `Papers.«arxiv-2412.10201».not_isSelfSimilarMetric_refl_real`,
  `Papers.«arxiv-2412.10201».isBiLipschitzMetric_one_refl_real`:
  non-vacuity and separation witnesses on `twoSidedShift Bool` and `Homeomorph.refl ℝ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10201v1`):
- §1 (line 175) and §2 (lines 344–353): `exists_compatible_selfSimilar_biLipschitz_metric`
  (Fathi 1989 and Artigue 2017, Theorem 2.3).
-/

@[expose] public section

namespace Papers.arxiv_2412_10201

open Dynamics

/-! ### Frink metrization lemma (1937) -/

section FrinkMetrization

variable {X : Type*}

private noncomputable def frinkRho (U : ℕ → X → X → Prop) (x y : X) : ℝ := by
  classical exact if h : ∀ n, U n x y then 0 else (2 : ℝ)⁻¹ ^ (Nat.find (not_forall.mp h) - 1)

private lemma frinkRho_nonneg (U : ℕ → X → X → Prop) (x y : X) : 0 ≤ frinkRho U x y := by
  classical dsimp only [frinkRho]; split_ifs <;> positivity

private lemma frinkRho_self {U : ℕ → X → X → Prop} (hrefl : ∀ n x, U n x x) (x : X) :
    frinkRho U x x = 0 := by classical exact dite_eq_left fun n ↦ hrefl n x

private lemma frinkRho_comm {U : ℕ → X → X → Prop} (hsym : ∀ n x y, U n x y → U n y x)
    (x y : X) : frinkRho U x y = frinkRho U y x := by
  classical
  have heq : (∀ n, U n x y) ↔ (∀ n, U n y x) :=
    ⟨fun h n ↦ hsym n _ _ (h n), fun h n ↦ hsym n _ _ (h n)⟩
  dsimp only [frinkRho]; by_cases h : ∀ n, U n x y
  · rw [dite_eq_left h, dite_eq_left (heq.mp h)]
  · rw [dite_eq_right h, dite_eq_right fun hy ↦ h (heq.mpr hy)]
    congr 2; exact Nat.find_congr' (not_congr ⟨hsym _ x y, hsym _ y x⟩)

private lemma frinkRho_le_pow_iff {U : ℕ → X → X → Prop} (h0 : ∀ x y, U 0 x y)
    (hanti : ∀ ⦃m n⦄, m ≤ n → ∀ x y, U n x y → U m x y) {x y : X} {n : ℕ} :
    frinkRho U x y ≤ (2 : ℝ)⁻¹ ^ n ↔ U n x y := by
  classical
  dsimp only [frinkRho]; by_cases h : ∀ m, U m x y
  · rw [dite_eq_left h]; exact ⟨fun _ ↦ h n, fun _ ↦ by positivity⟩
  · rw [dite_eq_right h,
      pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)]
    have hk_not : ¬ U (Nat.find (not_forall.mp h)) x y := Nat.find_spec (not_forall.mp h)
    have hk_pos : 0 < Nat.find (not_forall.mp h) :=
      Nat.pos_of_ne_zero fun hk0 ↦ hk_not (hk0 ▸ h0 x y)
    exact ⟨fun _ ↦ not_not.mp (Nat.find_min (not_forall.mp h) (by omega)), fun hu ↦ by
      by_contra!; exact hk_not (hanti (by omega) x y hu)⟩

private lemma frinkRho_lt_pow_imp {U : ℕ → X → X → Prop} (h0 : ∀ x y, U 0 x y)
    (hanti : ∀ ⦃m n⦄, m ≤ n → ∀ x y, U n x y → U m x y) {x y : X} {n : ℕ}
    (hlt : frinkRho U x y < (2 : ℝ)⁻¹ ^ n) : U (n + 1) x y := by
  classical
  refine (frinkRho_le_pow_iff h0 hanti).mp ?_
  dsimp only [frinkRho] at hlt ⊢; split_ifs with h
  · positivity
  · rw [dite_eq_right h] at hlt
    have hlt' :=
      (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)).mp hlt
    exact (pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)).mpr
      (by omega)

private lemma frinkRho_eq_zero_iff (U : ℕ → X → X → Prop) (x y : X) :
    frinkRho U x y = 0 ↔ ∀ n, U n x y := by
  classical
  dsimp only [frinkRho]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 (by positivity), fun hall ↦ absurd hall h⟩

private lemma frinkRho_three_step {U : ℕ → X → X → Prop} (h0 : ∀ x y, U 0 x y)
    (hanti : ∀ ⦃m n⦄, m ≤ n → ∀ x y, U n x y → U m x y)
    (hcomp : ∀ n x a b y, U (n + 1) x a → U (n + 1) a b → U (n + 1) b y → U n x y)
    {x a b y : X} {r : ℝ} (h1 : frinkRho U x a ≤ r) (h2 : frinkRho U a b ≤ r)
    (h3 : frinkRho U b y ≤ r) : frinkRho U x y ≤ 2 * r := by
  classical
  by_cases h : ∀ n, U n x y
  · rw [(frinkRho_eq_zero_iff U x y).mpr h]; linarith [frinkRho_nonneg U x a]
  · set k := Nat.find (not_forall.mp h)
    have hk_not : ¬ U k x y := Nat.find_spec (not_forall.mp h)
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hk_not (hk0 ▸ h0 x y)
    have hr : (2 : ℝ)⁻¹ ^ k ≤ r := by
      by_contra! hlt
      exact hk_not (hcomp k x a b y (frinkRho_lt_pow_imp h0 hanti (h1.trans_lt hlt))
        (frinkRho_lt_pow_imp h0 hanti (h2.trans_lt hlt))
        (frinkRho_lt_pow_imp h0 hanti (h3.trans_lt hlt)))
    have hpow : (2 : ℝ)⁻¹ ^ (k - 1) = 2 * (2 : ℝ)⁻¹ ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      ring
    rw [show frinkRho U x y = (2 : ℝ)⁻¹ ^ (k - 1) from dite_eq_right h, hpow]; linarith

private lemma frinkRho_chain_le {U : ℕ → X → X → Prop} (h0 : ∀ x y, U 0 x y)
    (hrefl : ∀ n x, U n x x) (hanti : ∀ ⦃m n⦄, m ≤ n → ∀ x y, U n x y → U m x y)
    (hcomp : ∀ n x a b y, U (n + 1) x a → U (n + 1) a b → U (n + 1) b y → U n x y)
    (m : ℕ) (c : ℕ → X) :
    frinkRho U (c 0) (c m) ≤ 2 * ∑ i ∈ Finset.range m, frinkRho U (c i) (c (i + 1)) := by
  induction m using Nat.strong_induction_on generalizing c with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp [frinkRho_self hrefl]
    · set P : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.range j, frinkRho U (c i) (c (i + 1))
      classical
      let A := (Finset.range m).filter fun j ↦ P j ≤ P m / 2
      have hS_nn : 0 ≤ P m := Finset.sum_nonneg fun i _ ↦ frinkRho_nonneg U _ _
      have h0A : 0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_pos,
        by simp only [P, Finset.range_zero, Finset.sum_empty]; linarith⟩
      set k := A.max' ⟨0, h0A⟩
      have hk_lt : k < m := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem A _)).1
      have hPk_le : P k ≤ P m / 2 := (Finset.mem_filter.mp (Finset.max'_mem A ⟨0, h0A⟩)).2
      have h1 : frinkRho U (c 0) (c k) ≤ P m := by linarith [ih k hk_lt c]
      have h2 : frinkRho U (c k) (c (k + 1)) ≤ P m := Finset.single_le_sum
        (f := fun i ↦ frinkRho U (c i) (c (i + 1))) (fun i _ ↦ frinkRho_nonneg U _ _)
        (Finset.mem_range.mpr hk_lt)
      have h3 : frinkRho U (c (k + 1)) (c m) ≤ P m := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_lt) with hk1_eq | hk1_lt
        · rw [show k + 1 = m from hk1_eq, frinkRho_self hrefl]; exact hS_nn
        · have hPk1_gt : P m / 2 < P (k + 1) := by
            by_contra! hle
            exact not_lt_of_ge (Finset.le_max' A (k + 1) (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hk1_lt, hle⟩)) (Nat.lt_succ_self k)
          have hih := ih (m - (k + 1)) (by omega) (fun j ↦ c (k + 1 + j))
          have hsp : P m = P (k + 1) + ∑ j ∈ Finset.range (m - (k + 1)),
              frinkRho U (c (k + 1 + j)) (c (k + 1 + (j + 1))) := by
            simpa only [Nat.add_sub_cancel' hk1_lt.le, Nat.add_assoc] using
              Finset.sum_range_add (fun i ↦ frinkRho U (c i) (c (i + 1))) (k + 1) (m - (k + 1))
          rw [Nat.add_zero, Nat.add_sub_cancel' hk1_lt.le] at hih; linarith
      exact frinkRho_three_step h0 hanti hcomp h1 h2 h3

private noncomputable def frinkDist (U : ℕ → X → X → Prop) (x y : X) : ℝ :=
  sInf {s : ℝ | ∃ (m : ℕ) (c : ℕ → X),
    c 0 = x ∧ c m = y ∧ s = ∑ i ∈ Finset.range m, frinkRho U (c i) (c (i + 1))}

private lemma frinkDist_spec {U : ℕ → X → X → Prop} (h0 : ∀ x y, U 0 x y)
    (hrefl : ∀ n x, U n x x) (hsym : ∀ n x y, U n x y → U n y x)
    (hanti : ∀ ⦃m n⦄, m ≤ n → ∀ x y, U n x y → U m x y)
    (hcomp : ∀ n x a b y, U (n + 1) x a → U (n + 1) a b → U (n + 1) b y → U n x y) :
    (∀ x y, (1 / 2 : ℝ) * frinkRho U x y ≤ frinkDist U x y ∧ frinkDist U x y ≤ frinkRho U x y) ∧
    (∀ x y, frinkDist U x y = frinkDist U y x) ∧
    (∀ x y z, frinkDist U x z ≤ frinkDist U x y + frinkDist U y z) := by
  let S (u v : X) : Set ℝ := {s | ∃ (m : ℕ) (c : ℕ → X),
    c 0 = u ∧ c m = v ∧ s = ∑ i ∈ Finset.range m, frinkRho U (c i) (c (i + 1))}
  have hmem : ∀ u v : X, frinkRho U u v ∈ S u v := fun u v ↦
    ⟨1, fun i ↦ if i = 0 then u else v, rfl, rfl, by simp⟩
  have hbdd : ∀ u v : X, BddBelow (S u v) := fun u v ↦ ⟨(1 / 2 : ℝ) * frinkRho U u v,
    by rintro s ⟨m, c, rfl, rfl, rfl⟩; linarith [frinkRho_chain_le h0 hrefl hanti hcomp m c]⟩
  refine ⟨fun x y ↦ ⟨le_csInf ⟨_, hmem x y⟩ fun s ⟨m, c, hcx, hcy, hs⟩ ↦ by
      subst hcx; subst hcy; subst hs; linarith [frinkRho_chain_le h0 hrefl hanti hcomp m c],
    csInf_le (hbdd x y) (hmem x y)⟩, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · have hsub : ∀ u v : X, S u v ⊆ S v u := by
      rintro u v s ⟨m, c, h0c, hm, rfl⟩
      refine ⟨m, fun j ↦ c (m - j), by simpa using hm, by simpa using h0c, ?_⟩
      rw [← Finset.sum_range_reflect (fun i ↦ frinkRho U (c i) (c (i + 1))) m]
      exact Finset.sum_congr rfl fun i hi ↦ by
        have hi' := Finset.mem_range.mp hi
        rw [frinkRho_comm hsym, show m - 1 - i + 1 = m - i by omega,
          show m - 1 - i = m - (i + 1) by omega]
    exact congrArg sInf (Set.Subset.antisymm (hsub x y) (hsub y x))
  · have hadd : ∀ s₁ ∈ S x y, ∀ s₂ ∈ S y z, frinkDist U x z ≤ s₁ + s₂ := by
      rintro s₁ ⟨m₁, c₁, hc₁0, hc₁m, rfl⟩ s₂ ⟨m₂, c₂, hc₂0, hc₂m, rfl⟩
      refine csInf_le (hbdd x z) ⟨m₁ + m₂, fun j ↦ if j ≤ m₁ then c₁ j else c₂ (j - m₁),
        by simp [hc₁0], by dsimp only; split_ifs with h
                           · obtain rfl : m₂ = 0 := (by omega); simpa [hc₁m, ← hc₂0] using hc₂m
                           · simpa [Nat.add_sub_cancel_left] using hc₂m, ?_⟩
      rw [Finset.sum_range_add]; congr 1
      · exact Finset.sum_congr rfl fun i hi ↦ by
          have hi' := Finset.mem_range.mp hi
          dsimp only; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only
        rw [ite_eq_right (by omega : ¬ (m₁ + j + 1 ≤ m₁)), show m₁ + j + 1 - m₁ = j + 1 by omega]
        split_ifs with h1
        · obtain rfl : j = 0 := (by omega); simp [hc₁m, hc₂0]
        · rw [Nat.add_sub_cancel_left]
    have h1 : ∀ s₁ ∈ S x y, frinkDist U x z - s₁ ≤ frinkDist U y z := fun s₁ hs₁ ↦
      le_csInf ⟨_, hmem y z⟩ fun s₂ hs₂ ↦ by linarith [hadd s₁ hs₁ s₂ hs₂]
    have h2 : frinkDist U x z - frinkDist U y z ≤ frinkDist U x y :=
      le_csInf ⟨_, hmem x y⟩ fun s₁ hs₁ ↦ by linarith [h1 s₁ hs₁]
    linarith

end FrinkMetrization

/-! ### Fathi–Artigue self-similar bi-Lipschitz metric construction -/

section FathiArtigueConstruction

private lemma exists_dist_lt_of_forall_abs_le {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {c : ℝ} {f : X ≃ₜ X} (hf : IsTwoSidedExpansiveWith c f) {ε η : ℝ} (hε : ε ≤ c) (hη : 0 < η) :
    ∃ N : ℕ, ∀ x y : X,
      (∀ k : ℤ, |k| ≤ (N : ℤ) → dist ((f ^ k) x) ((f ^ k) y) ≤ ε) → dist x y < η := by
  by_contra! hcontra
  choose xSeq ySeq hwin hge using hcontra
  obtain ⟨⟨x₀, y₀⟩, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := fun N : ℕ ↦ (xSeq N, ySeq N)) (fun _ ↦ Set.mem_univ _)
  have hdist_zero : dist x₀ y₀ ≥ η :=
    ge_of_tendsto ((continuous_fst.dist continuous_snd).continuousAt.tendsto.comp hφ_tend)
      (Filter.Eventually.of_forall fun n ↦ hge (φ n))
  have hall : ∀ k : ℤ, dist ((f ^ k) x₀) ((f ^ k) y₀) ≤ c := fun k ↦ by
    have hcont : Continuous fun p : X × X ↦ dist ((f ^ k) p.1) ((f ^ k) p.2) :=
      ((f ^ k).continuous.comp continuous_fst).dist ((f ^ k).continuous.comp continuous_snd)
    refine (le_of_tendsto (hcont.continuousAt.tendsto.comp hφ_tend) ?_).trans hε
    filter_upwards [Filter.eventually_ge_atTop k.natAbs] with n hn
    have h1 : |k| = (k.natAbs : ℤ) := Int.abs_eq_natAbs k
    have h2 : k.natAbs ≤ φ n := hn.trans (hφ_mono.id_le n)
    exact hwin (φ n) k (by omega)
  rw [(isTwoSidedExpansiveWith_iff.mp hf).2 hall, dist_self] at hdist_zero; linarith

private lemma exists_dist_lt_zpow_Icc {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X ≃ₜ X) (R : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, ∀ u v : X, dist u v < δ →
      ∀ k : ℤ, |k| ≤ (R : ℤ) → dist ((f ^ k) u) ((f ^ k) v) ≤ α := by
  have hV : {q : X × X | dist q.1 q.2 ≤ α} ∈ uniformity X :=
    Metric.mem_uniformity_dist.mpr ⟨α, hα, fun {_ _} h ↦ h.le⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_uniformity_dist.mp ((Filter.biInter_finset_mem
    (Finset.Icc (-(R : ℤ)) (R : ℤ))).mpr fun k _ ↦
      (CompactSpace.uniformContinuous_of_continuous (f ^ k).continuous) hV)
  exact ⟨δ, hδ_pos, fun u v huv k hk ↦ by
    have hmem := hδ_sub huv
    simp only [Set.mem_iInter, Finset.mem_Icc, Set.mem_preimage, Set.mem_ofPred_eq] at hmem
    exact hmem k (abs_le.mp hk)⟩

private def fathiEntourage {X : Type*} [MetricSpace X] (f : X ≃ₜ X) (N : ℕ) (ε₀ : ℝ) :
    ℕ → X → X → Prop
  | 0, _, _ => True
  | n + 1, x, y => ∀ k : ℤ, |k| ≤ (((n + 1) * N : ℕ) : ℤ) → dist ((f ^ k) x) ((f ^ k) y) ≤ ε₀

private lemma fathiEntourage_axioms {X : Type*} [MetricSpace X] {f : X ≃ₜ X} {N : ℕ} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hN_sep : ∀ x y : X,
      (∀ k : ℤ, |k| ≤ (N : ℤ) → dist ((f ^ k) x) ((f ^ k) y) ≤ ε₀) → dist x y < ε₀ / 3) :
    (∀ x y, fathiEntourage f N ε₀ 0 x y) ∧ (∀ n x, fathiEntourage f N ε₀ n x x) ∧
    (∀ n x y, fathiEntourage f N ε₀ n x y → fathiEntourage f N ε₀ n y x) ∧
    (∀ ⦃m n⦄, m ≤ n → ∀ x y, fathiEntourage f N ε₀ n x y → fathiEntourage f N ε₀ m x y) ∧
    (∀ n x a b y, fathiEntourage f N ε₀ (n + 1) x a → fathiEntourage f N ε₀ (n + 1) a b →
      fathiEntourage f N ε₀ (n + 1) b y → fathiEntourage f N ε₀ n x y) := by
  refine ⟨fun _ _ ↦ trivial,
    fun n x ↦ by cases n with | zero => trivial | succ _ => exact fun _ _ ↦ by simpa using hε₀.le,
    fun n x y h ↦ by cases n with
      | zero => trivial | succ _ => exact fun k hk ↦ dist_comm ((f ^ k) x) ((f ^ k) y) ▸ h k hk,
    fun m n hmn x y h ↦ by
      cases m with | zero => trivial | succ m => cases n with | zero => omega | succ n =>
        exact fun k hk ↦ h k (hk.trans (by exact_mod_cast Nat.mul_le_mul_right N hmn)), ?_⟩
  rintro (_ | m) x a b y h1 h2 h3; · trivial
  intro k hk
  have hseg : ∀ u v : X, fathiEntourage f N ε₀ (m + 2) u v →
      dist ((f ^ k) u) ((f ^ k) v) < ε₀ / 3 := fun u v huv ↦ hN_sep _ _ fun j hj ↦ by
    rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply]
    have hN_eq : (((m + 2) * N : ℕ) : ℤ) = (N : ℤ) + (((m + 1) * N : ℕ) : ℤ) := by
      push_cast; ring
    exact huv (j + k) (by linarith [abs_add_le j k])
  linarith [dist_triangle4 ((f ^ k) x) ((f ^ k) a) ((f ^ k) b) ((f ^ k) y),
    hseg x a h1, hseg a b h2, hseg b y h3]

private lemma fathiRho_expand3 {X : Type*} [MetricSpace X] {f : X ≃ₜ X} {c ε₀ : ℝ} {N : ℕ}
    (hfc : IsTwoSidedExpansiveWith c f) (hε₀_le : ε₀ ≤ c) (hN_pos : 1 ≤ N)
    (hU0 : ∀ x y, fathiEntourage f N ε₀ 0 x y) (hUrefl : ∀ n x, fathiEntourage f N ε₀ n x x)
    (hUanti : ∀ ⦃m n⦄, m ≤ n → ∀ x y, fathiEntourage f N ε₀ n x y → fathiEntourage f N ε₀ m x y)
    {x y : X} (hU3 : fathiEntourage f N ε₀ 3 x y) :
    8 * frinkRho (fathiEntourage f N ε₀) x y ≤
      max (frinkRho (fathiEntourage f N ε₀) ((f ^ ((3 * N : ℕ) : ℤ)) x)
            ((f ^ ((3 * N : ℕ) : ℤ)) y))
          (frinkRho (fathiEntourage f N ε₀) ((f ^ (-((3 * N : ℕ) : ℤ))) x)
            ((f ^ (-((3 * N : ℕ) : ℤ))) y)) := by
  let U := fathiEntourage f N ε₀
  by_cases heq : x = y
  · subst heq; rw [frinkRho_self hUrefl, mul_zero]; exact le_max_of_le_left (frinkRho_nonneg U _ _)
  classical
  have hnotall : ¬ ∀ n, U n x y := fun hall ↦ heq <|
    (isTwoSidedExpansiveWith_iff.mp hfc).2 fun k ↦ (hall (k.natAbs + 1) k <| by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast le_trans (Nat.le_succ k.natAbs)
        (Nat.le_mul_of_pos_right _ hN_pos)).trans hε₀_le
  set k := Nat.find (not_forall.mp hnotall)
  have hk_not : ¬ U k x y := Nat.find_spec (not_forall.mp hnotall)
  have hk_ge4 : 4 ≤ k := by by_contra!; exact hk_not (hUanti (by omega : k ≤ 3) x y hU3)
  set m := k - 1
  have h8_eq : 8 * frinkRho U x y = (2 : ℝ)⁻¹ ^ (m - 3) := by
    rw [show frinkRho U x y = (2 : ℝ)⁻¹ ^ m from dite_eq_right hnotall]
    conv_lhs => rw [show m = (m - 3) + 3 by omega, pow_add]
    ring
  rw [h8_eq]; by_contra! hlt_max
  have hUp := frinkRho_lt_pow_imp hU0 hUanti ((le_max_left _ _).trans_lt hlt_max)
  have hUn := frinkRho_lt_pow_imp hU0 hUanti ((le_max_right _ _).trans_lt hlt_max)
  refine hk_not ?_; rw [show k = m + 1 by omega]; intro j hj
  by_cases hj3 : |j| ≤ ((3 * N : ℕ) : ℤ)
  · exact hU3 j hj3
  push Not at hj3
  have hm_eq : ((((m - 3) + 1) * N : ℕ) : ℤ) = ((m + 1) * N : ℕ) - (3 * N : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 3 ≤ m)]; push_cast; ring
  rcases le_or_gt 0 j with hj_nn | hj_neg
  · have hj_gt : ((3 * N : ℕ) : ℤ) < j := by rwa [abs_of_nonneg hj_nn] at hj3
    simpa only [← homeomorph_zpow_add_apply, sub_add_cancel] using hUp (j - ((3 * N : ℕ) : ℤ))
      (by rw [abs_of_nonneg (by omega)]; linarith [(abs_le.mp hj).2])
  · have hj_lt : j < -((3 * N : ℕ) : ℤ) := by have hab := abs_of_neg hj_neg; omega
    simpa only [← homeomorph_zpow_add_apply, add_neg_cancel_right] using
      hUn (j + ((3 * N : ℕ) : ℤ)) (by rw [abs_of_neg (by omega)]; linarith [(abs_le.mp hj).1])

private lemma fathiSup_self_similar_and_biLipschitz {X : Type*} [TopologicalSpace X]
    {f : X ≃ₜ X} {D₀ : X → X → ℝ} {μ : ℝ} {K : ℕ} (hK_pos : 0 < K)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hμK : μ ^ K = (2 : ℝ)⁻¹)
    (hD₀_nn : ∀ x y, 0 ≤ D₀ x y) (hD₀_le1 : ∀ x y, D₀ x y ≤ 1)
    (hD₀_self : ∀ x, D₀ x x = 0) (hD₀_eq0 : ∀ x y, D₀ x y = 0 → x = y)
    (hD₀_exp : ∀ x y, D₀ x y ≤ 1 / 16 →
      4 * D₀ x y ≤ max (D₀ ((f ^ (K : ℤ)) x) ((f ^ (K : ℤ)) y))
        (D₀ ((f ^ (-(K : ℤ))) x) ((f ^ (-(K : ℤ))) y))) :
    let D : X → X → ℝ := fun x y ↦ ⨆ n : ℤ, μ ^ n.natAbs * D₀ ((f ^ n) x) ((f ^ n) y)
    (∀ x y, BddAbove (Set.range fun n : ℤ ↦ μ ^ n.natAbs * D₀ ((f ^ n) x) ((f ^ n) y))) ∧
    (∀ x, D x x = 0) ∧
    (∀ x y, max (D (f x) (f y)) (D (f.symm x) (f.symm y)) ≤ μ⁻¹ * D x y) ∧
    (∀ x y, D x y ≤ 1 / 16 →
      max (D (f x) (f y)) (D (f.symm x) (f.symm y)) = μ⁻¹ * D x y) := by
  intro D
  have hD_bdd : ∀ x y : X, BddAbove (Set.range fun n : ℤ ↦
      μ ^ n.natAbs * D₀ ((f ^ n) x) ((f ^ n) y)) := fun x y ↦ ⟨1, by
    rintro _ ⟨n, rfl⟩
    exact (mul_le_mul (pow_le_one₀ hμ.1.le hμ.2.le) (hD₀_le1 _ _)
      (hD₀_nn _ _) zero_le_one).trans_eq (one_mul 1)⟩
  have hD_self : ∀ x, D x x = 0 := fun x ↦ by
    dsimp only [D]; rw [show (fun n : ℤ ↦ μ ^ n.natAbs * D₀ ((f ^ n) x) ((f ^ n) x)) = fun _ ↦ 0
      from funext fun _ ↦ by rw [hD₀_self, mul_zero], ciSup_const]
  have hD_biLip : ∀ x y : X,
      max (D (f x) (f y)) (D (f.symm x) (f.symm y)) ≤ μ⁻¹ * D x y := fun x y ↦ by
    have hstep : ∀ (s : ℤ) (g : X ≃ₜ X), (∀ z, g z = (f ^ s) z) → s.natAbs ≤ 1 →
        D (g x) (g y) ≤ μ⁻¹ * D x y := fun s g hg hs ↦ ciSup_le fun m ↦ by
      have hm_le : (m + s).natAbs ≤ m.natAbs + 1 :=
        (Int.natAbs_add_le m s).trans (Nat.add_le_add_left hs m.natAbs)
      have hpow : μ ^ (m.natAbs + 1) ≤ μ ^ (m + s).natAbs :=
        (pow_le_pow_iff_right_of_lt_one₀ hμ.1 hμ.2).mpr hm_le
      have hterm : μ ^ (m + s).natAbs * D₀ ((f ^ (m + s)) x) ((f ^ (m + s)) y) ≤ D x y :=
        le_ciSup (hD_bdd x y) (m + s)
      have hgx : (f ^ m) (g x) = (f ^ (m + s)) x := by rw [hg, ← homeomorph_zpow_add_apply]
      have hgy : (f ^ m) (g y) = (f ^ (m + s)) y := by rw [hg, ← homeomorph_zpow_add_apply]
      rw [hgx, hgy]
      calc μ ^ m.natAbs * D₀ ((f ^ (m + s)) x) ((f ^ (m + s)) y)
          = μ⁻¹ * (μ ^ (m.natAbs + 1) * D₀ ((f ^ (m + s)) x) ((f ^ (m + s)) y)) := by
              rw [pow_succ', ← mul_assoc, inv_mul_cancel_left₀ hμ.1.ne']
        _ ≤ μ⁻¹ * (μ ^ (m + s).natAbs * D₀ ((f ^ (m + s)) x) ((f ^ (m + s)) y)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow (hD₀_nn _ _)) (inv_nonneg.mpr hμ.1.le)
        _ ≤ μ⁻¹ * D x y := mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hμ.1.le)
    exact max_le (hstep 1 f (fun _ ↦ by rw [zpow_one]) (by decide))
      (hstep (-1) f.symm (fun _ ↦ by rw [zpow_neg_one]; rfl) (by decide))
  refine ⟨hD_bdd, hD_self, hD_biLip, fun x y hxy ↦ le_antisymm (hD_biLip x y) ?_⟩
  by_cases heq : x = y; · subst heq; simp [hD_self]
  obtain ⟨M_cut, hM_cut⟩ := exists_pow_lt_of_lt_one
    (lt_of_le_of_ne (hD₀_nn x y) fun h ↦ heq (hD₀_eq0 x y h.symm)) hμ.2
  let I := Finset.Icc (-(M_cut : ℤ)) (M_cut : ℤ)
  have h0I : (0 : ℤ) ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨n₀, _, hn₀_max⟩ :=
    I.exists_max_image (fun n : ℤ ↦ μ ^ n.natAbs * D₀ ((f ^ n) x) ((f ^ n) y)) ⟨0, h0I⟩
  have hn₀ : D x y = μ ^ n₀.natAbs * D₀ ((f ^ n₀) x) ((f ^ n₀) y) :=
    le_antisymm (ciSup_le fun n ↦ by
      by_cases hnI : n ∈ I; · exact hn₀_max n hnI
      have hgt : M_cut < n.natAbs := by simp only [I, Finset.mem_Icc] at hnI; omega
      have h1 : μ ^ n.natAbs * D₀ ((f ^ n) x) ((f ^ n) y) ≤ μ ^ M_cut * 1 :=
        mul_le_mul ((pow_le_pow_iff_right_of_lt_one₀ hμ.1 hμ.2).mpr hgt.le) (hD₀_le1 _ _)
          (hD₀_nn _ _) (pow_nonneg hμ.1.le M_cut)
      have h0 := hn₀_max 0 h0I; simp only [Int.natAbs_zero, pow_zero, one_mul, zpow_zero,
        Homeomorph.one_apply] at h0
      linarith) (le_ciSup (hD_bdd x y) n₀)
  have hshift : ∀ (s : ℤ) (g : X ≃ₜ X), (∀ z, g z = (f ^ s) z) → ∀ m : ℤ,
      m.natAbs + 1 = (m + s).natAbs →
      μ⁻¹ * (μ ^ (m + s).natAbs * D₀ ((f ^ (m + s)) x) ((f ^ (m + s)) y)) ≤ D (g x) (g y) :=
    fun s g hg m habs ↦ by
      rw [← habs, pow_succ', ← mul_assoc, inv_mul_cancel_left₀ hμ.1.ne',
        ← show (f ^ m) (g x) = (f ^ (m + s)) x from by rw [hg, ← homeomorph_zpow_add_apply],
        ← show (f ^ m) (g y) = (f ^ (m + s)) y from by rw [hg, ← homeomorph_zpow_add_apply]]
      exact le_ciSup (hD_bdd (g x) (g y)) m
  rcases lt_trichotomy n₀ 0 with hneg | rfl | hpos
  · rw [hn₀, show n₀ = (n₀ + 1) + (-1 : ℤ) by omega]
    exact le_max_of_le_right (hshift (-1) f.symm (fun _ ↦ by rw [zpow_neg_one]; rfl) (n₀ + 1)
      (by omega))
  · simp only [Int.natAbs_zero, pow_zero, one_mul, zpow_zero, Homeomorph.one_apply] at hn₀
    have hK_pow : μ ^ (K - 1) * 4 = 2 * μ⁻¹ := by
      have h1 : μ * μ ^ (K - 1) = (2 : ℝ)⁻¹ := by
        rw [← pow_succ', Nat.sub_add_cancel hK_pos, hμK]
      rw [show μ ^ (K - 1) = μ⁻¹ * (2 : ℝ)⁻¹ by rw [← h1, inv_mul_cancel_left₀ hμ.1.ne']]
      ring
    have hbranch : ∀ (s : ℤ) (g : X ≃ₜ X) (m : ℤ), (∀ z, g z = (f ^ s) z) → m.natAbs = K - 1 →
        4 * D₀ x y ≤ D₀ ((f ^ (m + s)) x) ((f ^ (m + s)) y) → μ⁻¹ * D x y ≤ D (g x) (g y) :=
      fun s g m hg hm h4 ↦ by
        have hst : ∀ z, (f ^ m) (g z) = (f ^ (m + s)) z := fun z ↦ by
          rw [hg, ← homeomorph_zpow_add_apply]
        have hle := le_ciSup (hD_bdd (g x) (g y)) m; rw [hm, hst x, hst y] at hle
        have hmul := (mul_le_mul_of_nonneg_left h4 (pow_nonneg hμ.1.le (K - 1))).trans hle
        rw [← mul_assoc, hK_pow] at hmul; rw [hn₀]
        linarith [mul_nonneg (inv_nonneg.mpr hμ.1.le) (hD₀_nn x y)]
    rcases le_max_iff.mp (hD₀_exp x y (hn₀ ▸ hxy)) with hp | hn
    · exact le_max_of_le_left (hbranch 1 f ((K - 1 : ℕ) : ℤ) (fun _ ↦ by rw [zpow_one]) (by simp)
        (by rwa [show ((K - 1 : ℕ) : ℤ) + 1 = (K : ℤ) by omega]))
    · exact le_max_of_le_right (hbranch (-1) f.symm (-((K - 1 : ℕ) : ℤ))
        (fun _ ↦ by rw [zpow_neg_one]; rfl) (by simp)
        (by rwa [show -((K - 1 : ℕ) : ℤ) + (-1 : ℤ) = -(K : ℤ) by omega]))
  · rw [hn₀, show n₀ = (n₀ - 1) + (1 : ℤ) by omega]
    exact le_max_of_le_left (hshift 1 f (fun _ ↦ by rw [zpow_one]) (n₀ - 1) (by omega))

private lemma open_iff_of_compact_continuous_dist {X : Type*} [m₀ : MetricSpace X]
    [hcomp : CompactSpace X] (D : X → X → ℝ) (hself : ∀ x, D x x = 0)
    (hcomm : ∀ x y, D x y = D y x) (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (heq0 : ∀ x y, D x y = 0 → x = y)
    (hcont : ∀ x, ∀ η > 0, ∃ δ > 0, ∀ y, dist x y < δ → D y x < η) :
    ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, D x y < ε → y ∈ s := by
  let mRaw : MetricSpace X :=
    { dist := D, dist_self := hself, dist_comm := hcomm,
      dist_triangle := htri, eq_of_dist_eq_zero := fun {x y} ↦ heq0 x y }
  let t₀ := m₀.toUniformSpace.toTopologicalSpace; let tR := mRaw.toUniformSpace.toTopologicalSpace
  have hcont_id : @Continuous X X t₀ tR id :=
    (@Metric.continuous_iff X X m₀.toPseudoMetricSpace mRaw.toPseudoMetricSpace).mpr fun x η hη ↦
      let ⟨δ, hδ, h⟩ := hcont x η hη
      ⟨δ, hδ, fun y hy ↦ h y (@dist_comm X m₀.toPseudoMetricSpace y x ▸ hy)⟩
  have hT2 : @T2Space X tR := inferInstance
  have hci : @Continuous X X tR t₀ id := @Homeomorph.continuous_invFun X X t₀ tR
    (@Continuous.homeoOfEquivCompactToT2 X X t₀ tR hcomp hT2 (Equiv.refl X) hcont_id)
  intro s
  rw [show @IsOpen X t₀ s ↔ @IsOpen X tR s from
    ⟨@Continuous.isOpen_preimage X X tR t₀ id hci s,
      @Continuous.isOpen_preimage X X t₀ tR id hcont_id s⟩,
    @Metric.isOpen_iff X mRaw.toPseudoMetricSpace]
  exact forall₂_congr fun x _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦
    ⟨fun h y hy ↦ h (by change D y x < ε; rwa [hcomm]),
      fun h y hy ↦ h y (by change D y x < ε at hy; rwa [hcomm] at hy)⟩

/-- **Existence of a compatible self-similar bi-Lipschitz metric**: every two-sided expansive
homeomorphism `f` on a compact metric space admits a topology-compatible metric `m` that is
simultaneously self-similar with constants `c > 0`, `lam > 1` and globally bi-Lipschitz with
constant `lam`. Proved under standard Lean axioms via Frink's metrization lemma and Fathi's
adapted supremum metric. -/
theorem exists_compatible_selfSimilar_biLipschitz_metric
    {X : Type*} [m₀ : MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansive f) :
    ∃ m : MetricSpace X,
      ∃ hm : m.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace,
        ∃ c > 0, ∃ lam > 1,
          @IsSelfSimilarMetric X
            (@MetricSpace.replaceTopology X m₀.toUniformSpace.toTopologicalSpace m hm.symm)
            c lam f ∧
          @IsBiLipschitzMetric X
            (@MetricSpace.replaceTopology X m₀.toUniformSpace.toTopologicalSpace m
              hm.symm).toPseudoMetricSpace lam f := by
  obtain ⟨c₀, hfc⟩ := isTwoSidedExpansive_iff.mp hf
  have hc₀_pos : 0 < c₀ := (isTwoSidedExpansiveWith_iff.mp hfc).1
  set ε₀ : ℝ := c₀ / 2
  have hε₀_pos : 0 < ε₀ := half_pos hc₀_pos
  have hε₀_le : ε₀ ≤ c₀ := half_le_self hc₀_pos.le
  obtain ⟨N₀, hN₀⟩ := exists_dist_lt_of_forall_abs_le hfc hε₀_le (by positivity : 0 < ε₀ / 3)
  set N : ℕ := max N₀ 1
  have hN_pos : 1 ≤ N := le_max_right N₀ 1
  let U := fathiEntourage f N ε₀
  let D₀ := frinkDist U
  obtain ⟨hU0, hUrefl, hUsym, hUanti, hUcomp⟩ := fathiEntourage_axioms (N := N) hε₀_pos
    fun x y h ↦ hN₀ x y fun k hk ↦ h k (hk.trans (by exact_mod_cast le_max_left N₀ 1))
  obtain ⟨hD₀_bd, hD₀_comm, hD₀_tri⟩ := frinkDist_spec hU0 hUrefl hUsym hUanti hUcomp
  have hD₀_nn : ∀ x y, 0 ≤ D₀ x y := fun x y ↦ by linarith [(hD₀_bd x y).1, frinkRho_nonneg U x y]
  have hD₀_le1 : ∀ x y, D₀ x y ≤ 1 := fun x y ↦ (hD₀_bd x y).2.trans
    (by simpa only [pow_zero] using (frinkRho_le_pow_iff hU0 hUanti (n := 0)).mpr (hU0 x y))
  have hD₀_self : ∀ x, D₀ x x = 0 := fun x ↦
    le_antisymm ((hD₀_bd x x).2.trans_eq (frinkRho_self hUrefl x)) (hD₀_nn x x)
  have hD₀_eq0 : ∀ x y, D₀ x y = 0 → x = y := fun x y h0 ↦
    (isTwoSidedExpansiveWith_iff.mp hfc).2 fun k ↦
      ((frinkRho_eq_zero_iff U x y).mp (le_antisymm (by linarith [(hD₀_bd x y).1])
        (frinkRho_nonneg U x y)) (k.natAbs + 1) k <| by
          rw [Int.abs_eq_natAbs]
          exact_mod_cast le_trans (Nat.le_succ k.natAbs) (Nat.le_mul_of_pos_right _ hN_pos)).trans
        hε₀_le
  set K : ℕ := 3 * N
  set μ : ℝ := (2 : ℝ)⁻¹ ^ ((1 : ℝ) / (K : ℝ))
  have hD₀_exp : ∀ x y, D₀ x y ≤ 1 / 16 →
      4 * D₀ x y ≤ max (D₀ ((f ^ (K : ℤ)) x) ((f ^ (K : ℤ)) y))
        (D₀ ((f ^ (-(K : ℤ))) x) ((f ^ (-(K : ℤ))) y)) := fun x y hxy ↦ by
    have h8ρ := fathiRho_expand3 hfc hε₀_le hN_pos hU0 hUrefl hUanti
      ((frinkRho_le_pow_iff hU0 hUanti).mp (by norm_num; linarith [(hD₀_bd x y).1] :
        frinkRho U x y ≤ (2 : ℝ)⁻¹ ^ 3))
    have hmax := mul_max_of_nonneg (frinkRho U ((f ^ (K : ℤ)) x) ((f ^ (K : ℤ)) y))
      (frinkRho U ((f ^ (-(K : ℤ))) x) ((f ^ (-(K : ℤ))) y)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hle := max_le_max (hD₀_bd ((f ^ (K : ℤ)) x) ((f ^ (K : ℤ)) y)).1
      (hD₀_bd ((f ^ (-(K : ℤ))) x) ((f ^ (-(K : ℤ))) y)).1
    linarith [(hD₀_bd x y).2]
  have hμ : μ ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)⟩
  have hμK : μ ^ K = (2 : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  let D : X → X → ℝ := fun x y ↦ ⨆ n : ℤ, μ ^ n.natAbs * D₀ ((f ^ n) x) ((f ^ n) y)
  obtain ⟨hD_bdd, hD_self, hD_biLip, hD_eq⟩ := fathiSup_self_similar_and_biLipschitz
    (by omega : 0 < K) hμ hμK hD₀_nn hD₀_le1 hD₀_self hD₀_eq0 hD₀_exp
  have hD_comm : ∀ x y, D x y = D y x := fun x y ↦
    congrArg sSup (congrArg Set.range (funext fun _ ↦ congrArg _ (hD₀_comm _ _)))
  have hD_tri : ∀ x y z, D x z ≤ D x y + D y z := fun x y z ↦ ciSup_le fun n ↦
    ((mul_le_mul_of_nonneg_left (hD₀_tri ((f ^ n) x) ((f ^ n) y) ((f ^ n) z))
      (pow_nonneg hμ.1.le n.natAbs)).trans_eq (mul_add _ _ _)).trans
      (add_le_add (le_ciSup (hD_bdd x y) n) (le_ciSup (hD_bdd y z) n))
  have hD_eq0 : ∀ x y, D x y = 0 → x = y := fun x y h0 ↦ hD₀_eq0 x y (le_antisymm ((by
    simpa only [Int.natAbs_zero, pow_zero, one_mul, zpow_zero, Homeomorph.one_apply] using
      le_ciSup (hD_bdd x y) (0 : ℤ) : D₀ x y ≤ D x y).trans_eq h0) (hD₀_nn x y))
  have hD_cont : ∀ x, ∀ η > 0, ∃ δ > 0, ∀ y, dist x y < δ → D y x < η := fun x η hη ↦ by
    obtain ⟨M_cut, hM_cut⟩ := exists_pow_lt_of_lt_one hη hμ.2
    obtain ⟨k, hk_lt⟩ := exists_pow_lt_of_lt_one hη (by norm_num : (2 : ℝ)⁻¹ < 1)
    obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := exists_dist_lt_zpow_Icc f (M_cut + k * N) hε₀_pos
    refine ⟨δ_c, hδ_c_pos, fun y hy ↦ ?_⟩
    rw [hD_comm y x]; refine (ciSup_le fun n ↦ ?_).trans_lt (max_lt hM_cut hk_lt)
    by_cases hn : M_cut ≤ n.natAbs
    · exact le_max_of_le_left ((mul_le_mul ((pow_le_pow_iff_right_of_lt_one₀ hμ.1 hμ.2).mpr hn)
        (hD₀_le1 _ _) (hD₀_nn _ _) (pow_nonneg hμ.1.le M_cut)).trans_eq (mul_one _))
    · refine le_max_of_le_right ((mul_le_mul (pow_le_one₀ hμ.1.le hμ.2.le) ((hD₀_bd _ _).2.trans
        ((frinkRho_le_pow_iff hU0 hUanti).mpr ?_)) (hD₀_nn _ _) zero_le_one).trans_eq (one_mul _))
      cases k with | zero => trivial | succ k' =>
        intro r hr; rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply]
        have hnat : |n| = (n.natAbs : ℤ) := Int.abs_eq_natAbs n
        exact hδ_c x y hy (r + n) (by push_cast at hr ⊢; linarith [abs_add_le r n])
  have hOpen := open_iff_of_compact_continuous_dist D hD_self hD_comm hD_tri hD_eq0 hD_cont
  let mD : MetricSpace X := MetricSpace.ofDistTopology D hD_self hD_comm hD_tri hOpen hD_eq0
  have hmD : mD.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace := rfl
  refine ⟨mD, hmD, 1 / 16, by norm_num, μ⁻¹, (one_lt_inv₀ hμ.1).mpr hμ.2, ?_, hD_biLip⟩
  exact @isSelfSimilarMetric_of_forall_dist_le_eq X (mD.replaceTopology hmD.symm)
    (1 / 16) μ⁻¹ f ((one_lt_inv₀ hμ.1).mpr hμ.2) (by norm_num) hD_eq

end FathiArtigueConstruction

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Non-vacuity witness: the two-sided full shift over `Bool` admits a compatible self-similar
bi-Lipschitz metric on a compact nontrivial metric space. -/
theorem exists_nontrivial_isSelfSimilarMetric_and_isBiLipschitzMetric :
    ∃ (X : Type) (m : MetricSpace X), CompactSpace X ∧ Nontrivial X ∧
      ∃ (f : X ≃ₜ X) (c lam : ℝ), 0 < c ∧ 1 < lam ∧
        @IsSelfSimilarMetric X m c lam f ∧
          @IsBiLipschitzMetric X m.toPseudoMetricSpace lam f := by
  let m₀ : MetricSpace (ℤ → Bool) := twoSidedShiftMetricSpace Bool
  obtain ⟨m, hm, c, hc, lam, hlam, hss, hbl⟩ :=
    (@exists_compatible_selfSimilar_biLipschitz_metric (ℤ → Bool) m₀
      inferInstance (twoSidedShift Bool) (isTwoSidedExpansive_twoSidedShift Bool))
  exact ⟨ℤ → Bool, m.replaceTopology hm.symm, inferInstance,
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0)⟩,
    twoSidedShift Bool, c, lam, hc, hlam, hss, hbl⟩

/-- The identity homeomorphism on `ℝ` admits no expansive hyperbolic metric. -/
theorem not_isExpansiveHyperbolicMetric_refl_real (c lam : ℝ) :
    ¬ IsExpansiveHyperbolicMetric c lam (Homeomorph.refl ℝ) := fun h ↦
  not_isTwoSidedExpansive_refl_real ⟨c, (isExpansiveHyperbolicMetric_iff.mp h).2.1⟩

/-- The identity homeomorphism on `ℝ` admits no self-similar metric. -/
theorem not_isSelfSimilarMetric_refl_real (c lam : ℝ) :
    ¬ IsSelfSimilarMetric c lam (Homeomorph.refl ℝ) := fun h ↦
  not_isExpansiveHyperbolicMetric_refl_real c lam h.isExpansiveHyperbolicMetric

/-- The Euclidean metric on `ℝ` is bi-Lipschitz with constant `1` for `Homeomorph.refl ℝ`,
separating `IsBiLipschitzMetric` from expansivity and hyperbolicity. -/
theorem isBiLipschitzMetric_one_refl_real :
    IsBiLipschitzMetric 1 (Homeomorph.refl ℝ) := fun x y ↦ by
  simp [one_mul]

end Witnesses

end Papers.arxiv_2412_10201
