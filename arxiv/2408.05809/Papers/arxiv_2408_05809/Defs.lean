/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nisha Bohra, Gopal Datt, Ritesh Pal,
   "Lappan's five-point theorem for {\phi}-Normal Harmonic Mappings", arXiv:2408.05809,
   https://arxiv.org/abs/2408.05809. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.NormalFamily
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Standing Definitions for Bohra–Datt–Pal (`arXiv:2408.05809`)

This module sets up the standing definitions for planar harmonic mappings in the unit disc, normal
harmonic mappings, smoothly increasing weight functions, $\varphi$-normal harmonic mappings, and
higher-order zero multiplicities for planar harmonic mappings, strictly following Bohra, Datt, and
Pal (*Lappan's five-point theorem for $\varphi$-Normal Harmonic Mappings*, `arXiv:2408.05809`).

## Main declarations

* `Papers.arxiv_2408_05809.unitDisc`: the open unit disc $\mathbb{D} = \{z \in \mathbb{C} :
  |z| < 1\}$.
* `Papers.arxiv_2408_05809.IsNormalHarmonicMapping`: normal harmonic mappings
  (`\label{D: normal harmonic}`, `main.tex:122-131`), boundedness of `(1 - ‖z‖^2) * f^♯(z)` on
  `unitDisc`.
* `Papers.arxiv_2408_05809.IsSmoothlyIncreasing`,
  `Papers.arxiv_2408_05809.IsSmoothlyIncreasingOnIcc`: smoothly increasing functions
  `φ : [0, 1) → (0, ∞)` (`main.tex:158-167`) and the literal `[0, 1]` variant appearing in
  the four-point criterion (`\label{T: four point}`, `main.tex:244`).
* `Papers.arxiv_2408_05809.IsPhiNormalHarmonicMapping`: $\varphi$-normal harmonic mappings
  (`main.tex:181-187`), boundedness of `f^♯(z) / φ(|z|)` on `unitDisc`.
* `Papers.arxiv_2408_05809.IsHarmonicZeroOrderAtLeast`,
  `Papers.arxiv_2408_05809.IsMultipleHarmonicZero`: coordinate-free order `≥ m` (and multiple
  zero, `m = 2`) for a zero of `f - a` via Wirtinger derivatives `∂_z f` and `conj (∂_{\bar z} f)`.

## Source correspondence

* `main.tex:106-110`: canonical decomposition & sense-preserving harmonic mappings
  (`Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball`, `Complex.IsSensePreservingOn`).
* `main.tex:122-131` (`\label{D: normal harmonic}`, `\eqref{eq: hnm1}`,
  `\eqref{eq: spherical derivative}`): `unitDisc`, `IsNormalHarmonicMapping`,
  `Complex.harmonicSphericalDeriv`.
* `main.tex:158-167` (`\eqref{eq: phi cnvrgnc}`): `IsSmoothlyIncreasing`.
* `main.tex:181-187` (`\eqref{eq: varphi h normal}`): `IsPhiNormalHarmonicMapping`.
* `main.tex:244`: `IsSmoothlyIncreasingOnIcc`.
* `main.tex:299, 307-308, 325, 509-510, 563-564`: `IsHarmonicZeroOrderAtLeast`,
  `IsMultipleHarmonicZero`.

## Formalization Notes

* `main.tex:244` writes `\varphi : [0, 1] \to (0, \infty)` instead of `[0, 1)` in the four-point
  criterion; `IsSmoothlyIncreasingOnIcc` isolates this `[0, 1]` variant.
-/

public section

open Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2408_05809

/-! ### Unit disc carrier -/

/-- The open unit disc $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$. -/
noncomputable def unitDisc : Set ℂ := Metric.ball (0 : ℂ) 1

/-- Definitional unfolding of `unitDisc`. -/
lemma unitDisc_def : unitDisc = Metric.ball (0 : ℂ) 1 := by
  rfl

/-- Membership characterization of `unitDisc`. -/
@[simp, grind =]
lemma mem_unitDisc_iff {z : ℂ} : z ∈ unitDisc ↔ ‖z‖ < 1 := by
  simp [unitDisc_def]

/-- The unit disc `unitDisc` is open in `ℂ`. -/
lemma isOpen_unitDisc : IsOpen unitDisc := by
  rw [unitDisc_def]
  exact Metric.isOpen_ball

/-- The unit disc `unitDisc` is convex over `ℝ`. -/
lemma convex_unitDisc : Convex ℝ unitDisc := by
  rw [unitDisc_def]
  exact convex_ball (0 : ℂ) 1

/-- The unit disc `unitDisc` is preconnected in `ℂ`. -/
lemma isPreconnected_unitDisc : IsPreconnected unitDisc :=
  convex_unitDisc.isPreconnected

/-- `0` belongs to `unitDisc`. -/
lemma zero_mem_unitDisc : (0 : ℂ) ∈ unitDisc := by
  simp

/-! ### Normal harmonic mappings -/

/-- A planar mapping `f : ℂ → ℂ` is a **normal harmonic mapping** on `unitDisc` if it is
harmonic on `unitDisc` and $\sup_{z \in \mathbb{D}} (1 - |z|^2) f^{\#}(z) < \infty$. -/
def IsNormalHarmonicMapping (f : ℂ → ℂ) : Prop :=
  HarmonicOnNhd f unitDisc ∧
    ∃ M : ℝ, ∀ z ∈ unitDisc, (1 - ‖z‖ ^ 2) * Complex.harmonicSphericalDeriv f z ≤ M

/-- Definitional unfolding of `IsNormalHarmonicMapping`. -/
lemma isNormalHarmonicMapping_def (f : ℂ → ℂ) :
    IsNormalHarmonicMapping f =
      (HarmonicOnNhd f unitDisc ∧
        ∃ M : ℝ, ∀ z ∈ unitDisc, (1 - ‖z‖ ^ 2) * Complex.harmonicSphericalDeriv f z ≤ M) := by
  rfl

/-- Logical characterization of `IsNormalHarmonicMapping`. -/
@[simp, grind =]
lemma isNormalHarmonicMapping_iff {f : ℂ → ℂ} :
    IsNormalHarmonicMapping f ↔
      HarmonicOnNhd f unitDisc ∧
        ∃ M : ℝ, ∀ z ∈ unitDisc, (1 - ‖z‖ ^ 2) * Complex.harmonicSphericalDeriv f z ≤ M := by
  rfl

/-- Supremum (`BddAbove`) formulation of `IsNormalHarmonicMapping`. -/
lemma isNormalHarmonicMapping_iff_bddAbove {f : ℂ → ℂ} :
    IsNormalHarmonicMapping f ↔
      HarmonicOnNhd f unitDisc ∧
        BddAbove ((fun z ↦ (1 - ‖z‖ ^ 2) * Complex.harmonicSphericalDeriv f z) '' unitDisc) := by
  simp [isNormalHarmonicMapping_iff, bddAbove_def]

/-! ### Smoothly increasing weights and φ-normal harmonic mappings -/

/-- An increasing positive weight `φ : [0, 1) → (0, ∞)` is **smoothly increasing** if
`φ(r) * (1 - r) → ∞` as `r → 1⁻` and `φ(|a + z / φ(|a|)|) / φ(|a|) → 1` as `|a| → 1⁻`
uniformly on compact subsets of `ℂ`. -/
def IsSmoothlyIncreasing (φ : ℝ → ℝ) : Prop :=
  (∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < φ r) ∧
    MonotoneOn φ (Set.Ico (0 : ℝ) 1) ∧
    Filter.Tendsto (fun r : ℝ ↦ φ r * (1 - r)) (𝓝[<] 1) Filter.atTop ∧
    ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun a z ↦ φ ‖a + z / (φ ‖a‖ : ℂ)‖ / φ ‖a‖) (fun _ ↦ 1)
        (Filter.comap (fun a : ℂ ↦ ‖a‖) (𝓝[<] 1)) K

/-- Definitional unfolding of `IsSmoothlyIncreasing`. -/
lemma isSmoothlyIncreasing_def (φ : ℝ → ℝ) :
    IsSmoothlyIncreasing φ =
      ((∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < φ r) ∧
        MonotoneOn φ (Set.Ico (0 : ℝ) 1) ∧
        Filter.Tendsto (fun r : ℝ ↦ φ r * (1 - r)) (𝓝[<] 1) Filter.atTop ∧
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn (fun a z ↦ φ ‖a + z / (φ ‖a‖ : ℂ)‖ / φ ‖a‖) (fun _ ↦ 1)
            (Filter.comap (fun a : ℂ ↦ ‖a‖) (𝓝[<] 1)) K) := by
  rfl

/-- Logical characterization of `IsSmoothlyIncreasing`. -/
@[simp, grind =]
lemma isSmoothlyIncreasing_iff {φ : ℝ → ℝ} :
    IsSmoothlyIncreasing φ ↔
      (∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < φ r) ∧
        MonotoneOn φ (Set.Ico (0 : ℝ) 1) ∧
        Filter.Tendsto (fun r : ℝ ↦ φ r * (1 - r)) (𝓝[<] 1) Filter.atTop ∧
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn (fun a z ↦ φ ‖a + z / (φ ‖a‖ : ℂ)‖ / φ ‖a‖) (fun _ ↦ 1)
            (Filter.comap (fun a : ℂ ↦ ‖a‖) (𝓝[<] 1)) K := by
  rfl

/-- Closed-interval `[0, 1]`-domain variant of `IsSmoothlyIncreasing`. -/
def IsSmoothlyIncreasingOnIcc (φ : ℝ → ℝ) : Prop :=
  (∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < φ r) ∧
    MonotoneOn φ (Set.Icc (0 : ℝ) 1) ∧
    Filter.Tendsto (fun r : ℝ ↦ φ r * (1 - r)) (𝓝[<] 1) Filter.atTop ∧
    ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun a z ↦ φ ‖a + z / (φ ‖a‖ : ℂ)‖ / φ ‖a‖) (fun _ ↦ 1)
        (Filter.comap (fun a : ℂ ↦ ‖a‖) (𝓝[<] 1)) K

/-- Definitional unfolding of `IsSmoothlyIncreasingOnIcc`. -/
lemma isSmoothlyIncreasingOnIcc_def (φ : ℝ → ℝ) :
    IsSmoothlyIncreasingOnIcc φ =
      ((∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < φ r) ∧
        MonotoneOn φ (Set.Icc (0 : ℝ) 1) ∧
        Filter.Tendsto (fun r : ℝ ↦ φ r * (1 - r)) (𝓝[<] 1) Filter.atTop ∧
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn (fun a z ↦ φ ‖a + z / (φ ‖a‖ : ℂ)‖ / φ ‖a‖) (fun _ ↦ 1)
            (Filter.comap (fun a : ℂ ↦ ‖a‖) (𝓝[<] 1)) K) := by
  rfl

/-- Logical characterization of `IsSmoothlyIncreasingOnIcc`. -/
@[simp, grind =]
lemma isSmoothlyIncreasingOnIcc_iff {φ : ℝ → ℝ} :
    IsSmoothlyIncreasingOnIcc φ ↔
      (∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < φ r) ∧
        MonotoneOn φ (Set.Icc (0 : ℝ) 1) ∧
        Filter.Tendsto (fun r : ℝ ↦ φ r * (1 - r)) (𝓝[<] 1) Filter.atTop ∧
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn (fun a z ↦ φ ‖a + z / (φ ‖a‖ : ℂ)‖ / φ ‖a‖) (fun _ ↦ 1)
            (Filter.comap (fun a : ℂ ↦ ‖a‖) (𝓝[<] 1)) K := by
  rfl

/-- A planar mapping `f : ℂ → ℂ` is **$\varphi$-normal** on `unitDisc` if it is harmonic on
`unitDisc` and $\sup_{z \in \mathbb{D}} f^{\#}(z) / \varphi(|z|) < \infty$. -/
def IsPhiNormalHarmonicMapping (φ : ℝ → ℝ) (f : ℂ → ℂ) : Prop :=
  HarmonicOnNhd f unitDisc ∧
    ∃ M : ℝ, ∀ z ∈ unitDisc, Complex.harmonicSphericalDeriv f z / φ ‖z‖ ≤ M

/-- Definitional unfolding of `IsPhiNormalHarmonicMapping`. -/
lemma isPhiNormalHarmonicMapping_def (φ : ℝ → ℝ) (f : ℂ → ℂ) :
    IsPhiNormalHarmonicMapping φ f =
      (HarmonicOnNhd f unitDisc ∧
        ∃ M : ℝ, ∀ z ∈ unitDisc, Complex.harmonicSphericalDeriv f z / φ ‖z‖ ≤ M) := by
  rfl

/-- Logical characterization of `IsPhiNormalHarmonicMapping`. -/
@[simp, grind =]
lemma isPhiNormalHarmonicMapping_iff {φ : ℝ → ℝ} {f : ℂ → ℂ} :
    IsPhiNormalHarmonicMapping φ f ↔
      HarmonicOnNhd f unitDisc ∧
        ∃ M : ℝ, ∀ z ∈ unitDisc, Complex.harmonicSphericalDeriv f z / φ ‖z‖ ≤ M := by
  rfl

/-- Supremum (`BddAbove`) formulation of `IsPhiNormalHarmonicMapping`. -/
lemma isPhiNormalHarmonicMapping_iff_bddAbove {φ : ℝ → ℝ} {f : ℂ → ℂ} :
    IsPhiNormalHarmonicMapping φ f ↔
      HarmonicOnNhd f unitDisc ∧
        BddAbove ((fun z ↦ Complex.harmonicSphericalDeriv f z / φ ‖z‖) '' unitDisc) := by
  simp [isPhiNormalHarmonicMapping_iff, bddAbove_def]

/-- Multiplicative-bound formulation of `IsPhiNormalHarmonicMapping` when `φ > 0` on `[0, 1)`. -/
lemma isPhiNormalHarmonicMapping_iff_mul {φ : ℝ → ℝ} {f : ℂ → ℂ}
    (hφ_pos : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < φ r) :
    IsPhiNormalHarmonicMapping φ f ↔
      HarmonicOnNhd f unitDisc ∧
        ∃ M : ℝ, ∀ z ∈ unitDisc, Complex.harmonicSphericalDeriv f z ≤ M * φ ‖z‖ := by
  refine and_congr_right fun _ ↦ ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun z hz ↦ ?_⟩,
      fun ⟨M, hM⟩ ↦ ⟨M, fun z hz ↦ ?_⟩⟩
  · have hpos : 0 < φ ‖z‖ := hφ_pos ‖z‖ ⟨norm_nonneg z, mem_unitDisc_iff.mp hz⟩
    exact (div_le_iff₀ hpos).mp (hM z hz)
  · have hpos : 0 < φ ‖z‖ := hφ_pos ‖z‖ ⟨norm_nonneg z, mem_unitDisc_iff.mp hz⟩
    exact (div_le_iff₀ hpos).mpr (hM z hz)

/-! ### Higher-order zeros for planar harmonic mappings -/

/-- For a planar mapping `f : ℂ → ℂ`, value `a : ℂ`, point `z : ℂ`, and order `m : ℕ`,
`IsHarmonicZeroOrderAtLeast f a z m` asserts that `z` is a zero of `f - a` of multiplicity at
least `m`, i.e. if `0 < m` then `f z = a`, and for all `1 ≤ k < m`, the `(k - 1)`-st holomorphic
derivatives of both `∂_z f` and `conj (∂_{\bar z} f)` vanish at `z` (matching `h^(k)(z) = 0` and
`g^(k)(z) = 0` in canonical decomposition `f = h + conj g`). -/
def IsHarmonicZeroOrderAtLeast (f : ℂ → ℂ) (a z : ℂ) (m : ℕ) : Prop :=
  (0 < m → f z = a) ∧
    ∀ k : ℕ, 1 ≤ k → k < m →
      iteratedDeriv (k - 1) (Complex.planarWirtingerDeriv f) z = 0 ∧
        iteratedDeriv (k - 1) (fun w ↦ conj (Complex.planarWirtingerDerivBar f w)) z = 0

/-- Definitional unfolding of `IsHarmonicZeroOrderAtLeast`. -/
lemma isHarmonicZeroOrderAtLeast_def (f : ℂ → ℂ) (a z : ℂ) (m : ℕ) :
    IsHarmonicZeroOrderAtLeast f a z m =
      ((0 < m → f z = a) ∧
        ∀ k : ℕ, 1 ≤ k → k < m →
          iteratedDeriv (k - 1) (Complex.planarWirtingerDeriv f) z = 0 ∧
            iteratedDeriv (k - 1) (fun w ↦ conj (Complex.planarWirtingerDerivBar f w)) z = 0) := by
  rfl

/-- Logical characterization of `IsHarmonicZeroOrderAtLeast`. -/
@[simp, grind =]
lemma isHarmonicZeroOrderAtLeast_iff {f : ℂ → ℂ} {a z : ℂ} {m : ℕ} :
    IsHarmonicZeroOrderAtLeast f a z m ↔
      (0 < m → f z = a) ∧
        ∀ k : ℕ, 1 ≤ k → k < m →
          iteratedDeriv (k - 1) (Complex.planarWirtingerDeriv f) z = 0 ∧
            iteratedDeriv (k - 1) (fun w ↦ conj (Complex.planarWirtingerDerivBar f w)) z = 0 := by
  rfl

/-- `z` is a **multiple zero** of `f - a` (order `≥ 2`) if `f z = a` and both `∂_z f(z) = 0` and
`∂_{\bar z} f(z) = 0`. -/
def IsMultipleHarmonicZero (f : ℂ → ℂ) (a z : ℂ) : Prop :=
  IsHarmonicZeroOrderAtLeast f a z 2

/-- Definitional unfolding of `IsMultipleHarmonicZero`. -/
lemma isMultipleHarmonicZero_def (f : ℂ → ℂ) (a z : ℂ) :
    IsMultipleHarmonicZero f a z = IsHarmonicZeroOrderAtLeast f a z 2 := by
  rfl

/-- Direct characterization of `IsMultipleHarmonicZero` in terms of `f z`, `∂_z f z`, and
`∂_{\bar z} f z`. -/
@[simp, grind =]
lemma isMultipleHarmonicZero_iff {f : ℂ → ℂ} {a z : ℂ} :
    IsMultipleHarmonicZero f a z ↔
      f z = a ∧ Complex.planarWirtingerDeriv f z = 0 ∧ Complex.planarWirtingerDerivBar f z = 0 := by
  rw [isMultipleHarmonicZero_def, isHarmonicZeroOrderAtLeast_iff]
  constructor
  · rintro ⟨hf0, hk⟩
    obtain ⟨h1, h2⟩ := hk 1 (le_refl 1) (by omega)
    simp only [Nat.sub_self, iteratedDeriv_zero, map_eq_zero] at h1 h2
    exact ⟨hf0 (by omega), h1, h2⟩
  · rintro ⟨hf0, h1, h2⟩
    refine ⟨fun _ ↦ hf0, fun k hk1 hk2 ↦ ?_⟩
    have hk : k = 1 := by omega
    subst hk
    simp [h1, h2]

/-- Direct order-`≥ 3` characterization of `IsHarmonicZeroOrderAtLeast f a z 3`. -/
lemma isHarmonicZeroOrderAtLeast_three_iff {f : ℂ → ℂ} {a z : ℂ} :
    IsHarmonicZeroOrderAtLeast f a z 3 ↔
      f z = a ∧
        Complex.planarWirtingerDeriv f z = 0 ∧
        Complex.planarWirtingerDerivBar f z = 0 ∧
        deriv (Complex.planarWirtingerDeriv f) z = 0 ∧
        deriv (fun w ↦ conj (Complex.planarWirtingerDerivBar f w)) z = 0 := by
  rw [isHarmonicZeroOrderAtLeast_iff]
  constructor
  · rintro ⟨hf0, hk⟩
    obtain ⟨h1a, h1b⟩ := hk 1 (by omega) (by omega)
    obtain ⟨h2a, h2b⟩ := hk 2 (by omega) (by omega)
    simp only [Nat.sub_self, iteratedDeriv_zero, map_eq_zero] at h1a h1b
    simp only [Nat.reduceSub, iteratedDeriv_one] at h2a h2b
    exact ⟨hf0 (by omega), h1a, h1b, h2a, h2b⟩
  · rintro ⟨hf0, h1a, h1b, h2a, h2b⟩
    refine ⟨fun _ ↦ hf0, fun k hk1 hk2 ↦ ?_⟩
    interval_cases k
    · simp [h1a, h1b]
    · simp [h2a, h2b]

/-- In a canonical decomposition `f = h + conj g` on an open set `U`, `IsHarmonicZeroOrderAtLeast`
for `m ≥ 1` reduces directly to derivatives of `h` and `g`. -/
lemma isHarmonicZeroOrderAtLeast_add_conj_iff {f h g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hh : AnalyticOnNhd ℂ h U) (hg : AnalyticOnNhd ℂ g U)
    (heq : ∀ w ∈ U, f w = h w + conj (g w)) {a z : ℂ} (hz : z ∈ U) {m : ℕ} (hm : 0 < m) :
    IsHarmonicZeroOrderAtLeast f a z m ↔
      f z = a ∧ ∀ k : ℕ, 1 ≤ k → k < m → iteratedDeriv k h z = 0 ∧ iteratedDeriv k g z = 0 := by
  have hev_eq : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) heq
  have hev_dz : Complex.planarWirtingerDeriv f =ᶠ[𝓝 z] deriv h := by
    filter_upwards [hev_eq.eventuallyEq_nhds, hU.mem_nhds hz] with w hw_eq hwU
    have h1 : Complex.planarWirtingerDeriv f w =
        Complex.planarWirtingerDeriv (fun t ↦ h t + conj (g t)) w := by
      rw [Complex.planarWirtingerDeriv_eq_fderiv, hw_eq.fderiv_eq,
        ← Complex.planarWirtingerDeriv_eq_fderiv]
    rw [h1, Complex.planarWirtingerDeriv_add_conj (hh w hwU).differentiableAt
      (hg w hwU).differentiableAt]
  have hev_dbar : (fun w ↦ conj (Complex.planarWirtingerDerivBar f w)) =ᶠ[𝓝 z] deriv g := by
    filter_upwards [hev_eq.eventuallyEq_nhds, hU.mem_nhds hz] with w hw_eq hwU
    have h1 : Complex.planarWirtingerDerivBar f w =
        Complex.planarWirtingerDerivBar (fun t ↦ h t + conj (g t)) w := by
      rw [Complex.planarWirtingerDerivBar_eq_fderiv, hw_eq.fderiv_eq,
        ← Complex.planarWirtingerDerivBar_eq_fderiv]
    rw [h1, Complex.planarWirtingerDerivBar_add_conj (hh w hwU).differentiableAt
      (hg w hwU).differentiableAt, Complex.conj_conj]
  rw [isHarmonicZeroOrderAtLeast_iff]
  refine and_congr (⟨fun h0 ↦ h0 hm, fun h0 _ ↦ h0⟩) ?_
  refine forall₃_congr fun k hk1 _ ↦ ?_
  have hd1 := hev_dz.iteratedDeriv_eq (k - 1)
  have hd2 := hev_dbar.iteratedDeriv_eq (k - 1)
  have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  rw [hd1, hd2, ← iteratedDeriv_succ', ← iteratedDeriv_succ', hsub]

/-- For a function `f : ℂ → ℂ` holomorphic on an open set `U`, `IsHarmonicZeroOrderAtLeast f a z m`
(`m ≥ 2`) implies that `deriv f z = 0` whenever `f z = a`. -/
lemma deriv_eq_zero_of_isHarmonicZeroOrderAtLeast_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {a z : ℂ} (hz : z ∈ U) {m : ℕ} (hm : 2 ≤ m)
    (hord : IsHarmonicZeroOrderAtLeast f a z m) : deriv f z = 0 := by
  have h1 := (isHarmonicZeroOrderAtLeast_iff.mp hord).2 1 (le_refl 1) (by omega)
  have hdf : DifferentiableAt ℂ f z := (hf z hz).differentiableAt (hU.mem_nhds hz)
  have hdz : Complex.planarWirtingerDeriv f z = deriv f z :=
    Complex.planarWirtingerDeriv_of_differentiableAt hdf
  simpa [hdz] using h1.1

end Papers.arxiv_2408_05809
