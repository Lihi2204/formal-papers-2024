/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Fabio Pasqualetti, Danielle S.
   Bassett, Marcel van Gerven, "Vibrational Control of Complex Networks", arXiv:2408.08263v2,
   https://arxiv.org/abs/2408.08263v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BogoliubovAveraging
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions for Vibrational Control of Complex Networks

Graph-theoretic and dynamical definitions for *Vibrational Control of Complex Networks*
(`arXiv:2408.08263v2`): weighted and unweighted network digraphs `G(A)`, sign-graph inclusion
using Mathlib's `Real.sign`, 2-cycles, 3-edge directed trails, vibrational controls and support
constraints, uniquely normalized averaged systems (`RealizesAveragedMatrix`, with canonical
`ODE.IsClassK` and `ODE.HasUniformZeroMean`), functioning networks, individual edge modifiability
sets (`E_inc`, `E_dec`, `E_ctr`, `E_cre`, `G_uni`, `G_bid`, `E_rmv`), realizable perturbations,
removable edge sets, and vertex-disjoint driver sets.

## Main declarations

* `networkDigraph`, `SignGraphSubset`, `HasTwoCycle`, `IsTrailThree`, `LongestTrailLeOne`.
* `IsVibrationalControl`, `IsAdmissibleVibration`, `IsExponentiallyStabilized`,
  `IsAsymptoticallyStabilized`, `IsVibrationallyStabilizable`, `RealizesAveragedMatrix`,
  `RealizesAveragedMatrix.unique`, `realizesAveragedMatrix_of_hasBoundedPrimitive`.
* `IsVibrationallyIncreasable`, `IsVibrationallyDecreasable`, `IsVibrationallyControllable`,
  `IsVibrationallyRemovableEdge`, `IsVibrationallyCreatable`.
* `directlyIncreasableEdges`, `directlyDecreasableEdges`, `unidirectionalEdges`,
  `unidirectionalMatrix`, `jointlyControllableEdges`, `creatableEdges`, `bidirectionalEdges`,
  `bidirectionalMatrix`, `directlyRemovableEdges`, `pathRemovableEdges`, `twoCycleRemovableEdges`.
* `IsVibrationallyRealizable`, `IsRemovableEdgeSet`, `edgeVertices`, `IsVertexDisjointDriverSets`.

## Source correspondence

- Source preprint: `arXiv:2408.08263v2` (`main.tex`).
- Section II, Definitions 1–7, and Section VI.A–VI.B definitions.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix intervalIntegral

namespace Papers.arxiv_2408_08263

/-! ### 1. Network Digraphs, Signs, Trails, and 2-Cycles -/

section NetworkGraphs

variable {n : ℕ}

/-- The loopless interconnection digraph `G(A)` associated with `A : Matrix (Fin n) (Fin n) ℝ`,
where `(j, i)` is an arc from `j` to `i` iff `j ≠ i` and `A i j ≠ 0`. -/
def networkDigraph (A : Matrix (Fin n) (Fin n) ℝ) : Digraph (Fin n) where
  Adj j i := j ≠ i ∧ A i j ≠ 0

theorem networkDigraph_def (A : Matrix (Fin n) (Fin n) ℝ) :
    networkDigraph A = ⟨fun j i ↦ j ≠ i ∧ A i j ≠ 0⟩ := rfl

@[simp, grind =]
theorem networkDigraph_adj (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) :
    (networkDigraph A).Adj j i ↔ j ≠ i ∧ A i j ≠ 0 := Iff.rfl

/-- `networkDigraph A` is loopless. -/
theorem networkDigraph_isLoopless (A : Matrix (Fin n) (Fin n) ℝ) :
    (networkDigraph A).IsLoopless :=
  Digraph.isLoopless_iff.mpr fun _ h ↦ h.1 rfl

/-- Two nonzero real numbers have the same `Real.sign` iff their product is strictly positive. -/
theorem sign_eq_iff_mul_pos {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.sign x = Real.sign y ↔ 0 < x * y := by
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0 <;>
    rcases lt_trichotomy y 0 with hy0 | rfl | hy0
  · simp [Real.sign_of_neg hx0, Real.sign_of_neg hy0, mul_pos_of_neg_of_neg hx0 hy0]
  · exact (hy rfl).elim
  · simp only [Real.sign_of_neg hx0, Real.sign_of_pos hy0]
    exact ⟨fun h ↦ by linarith, fun h ↦ absurd h (mul_neg_of_neg_of_pos hx0 hy0).not_gt⟩
  · exact (hx rfl).elim
  · exact (hx rfl).elim
  · exact (hx rfl).elim
  · simp only [Real.sign_of_pos hx0, Real.sign_of_neg hy0]
    exact ⟨fun h ↦ by linarith, fun h ↦ absurd h (mul_neg_of_pos_of_neg hx0 hy0).not_gt⟩
  · exact (hy rfl).elim
  · simp [Real.sign_of_pos hx0, Real.sign_of_pos hy0, mul_pos hx0 hy0]

/-- Sign-graph inclusion `G_sgn(M₁) ⊆ G_sgn(M₂)`: every nonzero entry of `M₁` is a nonzero entry of
`M₂` with matching `Real.sign`. -/
def SignGraphSubset (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, M₁ i j ≠ 0 → M₂ i j ≠ 0 ∧ Real.sign (M₁ i j) = Real.sign (M₂ i j)

theorem signGraphSubset_def (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) :
    SignGraphSubset M₁ M₂ =
      ∀ i j, M₁ i j ≠ 0 → M₂ i j ≠ 0 ∧ Real.sign (M₁ i j) = Real.sign (M₂ i j) := rfl

/-- Off-diagonal projection of `SignGraphSubset` to `networkDigraph`. -/
theorem SignGraphSubset.adj {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} (h : SignGraphSubset M₁ M₂)
    {j i : Fin n} (hadj : (networkDigraph M₁).Adj j i) :
    (networkDigraph M₂).Adj j i ∧ Real.sign (M₁ i j) = Real.sign (M₂ i j) :=
  let ⟨hM2, hsgn⟩ := h i j hadj.2
  ⟨⟨hadj.1, hM2⟩, hsgn⟩

/-- An edge `(j, i)` belongs to a 2-cycle in `G(A)` iff both `(j, i)` and `(i, j)` are arcs. -/
def HasTwoCycle (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) : Prop :=
  (networkDigraph A).Adj j i ∧ (networkDigraph A).Adj i j

theorem hasTwoCycle_def (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) :
    HasTwoCycle A j i = ((networkDigraph A).Adj j i ∧ (networkDigraph A).Adj i j) := rfl

@[simp, grind =]
theorem hasTwoCycle_iff {A : Matrix (Fin n) (Fin n) ℝ} {j i : Fin n} :
    HasTwoCycle A j i ↔ j ≠ i ∧ A i j ≠ 0 ∧ A j i ≠ 0 := by
  simp only [HasTwoCycle, networkDigraph_adj]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, ⟨h1.symm, h3⟩⟩⟩

theorem hasTwoCycle_symm {A : Matrix (Fin n) (Fin n) ℝ} {j i : Fin n} :
    HasTwoCycle A j i ↔ HasTwoCycle A i j := by
  simp only [hasTwoCycle_iff, ne_comm, and_comm]

/-- A 3-edge directed trail `{(j, p), (p, q), (q, i)}` in `G(A)` with distinct edges and no
self-loops. -/
def IsTrailThree (A : Matrix (Fin n) (Fin n) ℝ) (j p q i : Fin n) : Prop :=
  (networkDigraph A).Adj j p ∧ (networkDigraph A).Adj p q ∧ (networkDigraph A).Adj q i ∧
    (j, p) ≠ (p, q) ∧ (p, q) ≠ (q, i) ∧ (j, p) ≠ (q, i)

theorem isTrailThree_def (A : Matrix (Fin n) (Fin n) ℝ) (j p q i : Fin n) :
    IsTrailThree A j p q i =
      ((networkDigraph A).Adj j p ∧ (networkDigraph A).Adj p q ∧ (networkDigraph A).Adj q i ∧
        (j, p) ≠ (p, q) ∧ (p, q) ≠ (q, i) ∧ (j, p) ≠ (q, i)) := rfl

/-- When `(j, i)` is an arc in `G(A)`, a 3-edge trail `{(j, p), (p, q), (q, i)}` falls into one
of three mutually exclusive cases: `(S1)` `j, p, q, i` distinct; `(S2)` `p = i` and `q ≠ j`;
`(S3)` `q = j` and `p ≠ i`. -/
theorem isTrailThree_cases {A : Matrix (Fin n) (Fin n) ℝ} {j p q i : Fin n} (hji : j ≠ i)
    (ht : IsTrailThree A j p q i) :
    (p ≠ i ∧ q ≠ j ∧ p ≠ q ∧ j ≠ p ∧ q ≠ i) ∨ (p = i ∧ q ≠ j) ∨ (q = j ∧ p ≠ i) := by
  rcases ht with ⟨hjp, hpq, hqi, _, _, hne⟩
  by_cases hpi : p = i
  · subst hpi
    by_cases hqj : q = j
    · subst hqj; exact absurd rfl hne
    · exact Or.inr (Or.inl ⟨rfl, hqj⟩)
  · by_cases hqj : q = j
    · subst hqj; exact Or.inr (Or.inr ⟨rfl, hpi⟩)
    · exact Or.inl ⟨hpi, hqj, hpq.1, hjp.1, hqi.1⟩

/-- A directed path `{(j, p), (p, q), (q, i)}` in `G(A)` (all four nodes distinct). -/
def IsPathThree (A : Matrix (Fin n) (Fin n) ℝ) (j p q i : Fin n) : Prop :=
  IsTrailThree A j p q i ∧ j ≠ i ∧ p ≠ i ∧ q ≠ j

theorem isPathThree_def (A : Matrix (Fin n) (Fin n) ℝ) (j p q i : Fin n) :
    IsPathThree A j p q i = (IsTrailThree A j p q i ∧ j ≠ i ∧ p ≠ i ∧ q ≠ j) := rfl

/-- For a non-edge `(j, i) ∉ E(A)` with `j ≠ i`, any 3-edge trail `{(j, p), (p, q), (q, i)}` in
`G(A)` is automatically a 3-edge directed path. -/
theorem isPathThree_of_isTrailThree_of_not_adj {A : Matrix (Fin n) (Fin n) ℝ} {j p q i : Fin n}
    (hji : j ≠ i) (hnot : ¬ (networkDigraph A).Adj j i) (ht : IsTrailThree A j p q i) :
    IsPathThree A j p q i :=
  ⟨ht, hji, fun hpi ↦ hnot (hpi ▸ ht.1), fun hqj ↦ hnot (hqj ▸ ht.2.2.1)⟩

/-- An edge set `E ⊆ Fin n × Fin n` has longest directed trail of length at most `1` iff it
contains no two-step directed path `(a, b), (b, c) ∈ E` (no vertex has both an in-edge and an
out-edge in `E`). -/
def LongestTrailLeOne (E : Set (Fin n × Fin n)) : Prop :=
  ¬ ∃ a b c : Fin n, (a, b) ∈ E ∧ (b, c) ∈ E

theorem longestTrailLeOne_def (E : Set (Fin n × Fin n)) :
    LongestTrailLeOne E = ¬ ∃ a b c : Fin n, (a, b) ∈ E ∧ (b, c) ∈ E := rfl

theorem longestTrailLeOne_iff_source_or_sink {E : Set (Fin n × Fin n)} :
    LongestTrailLeOne E ↔ ∀ b : Fin n, (∀ a, (a, b) ∉ E) ∨ (∀ c, (b, c) ∉ E) := by
  simp only [LongestTrailLeOne, not_exists, not_and]
  constructor
  · intro h b
    by_cases hin : ∃ a, (a, b) ∈ E
    · obtain ⟨a, ha⟩ := hin
      exact Or.inr fun c hc ↦ h a b c ha hc
    · push Not at hin
      exact Or.inl hin
  · intro h a b c hab hbc
    rcases h b with h1 | h2
    · exact h1 a hab
    · exact h2 c hbc

end NetworkGraphs

/-! ### 2. Vibrational Controls, Averaged Systems, and Stabilizability -/

section VibrationalControl

variable {n : ℕ}

/-- A matrix control path `W : ℝ → Matrix (Fin n) (Fin n) ℝ` is a **vibrational control** for `A`
if every entry `W t i j` has a zero-mean harmonic series representation with `β > 0` and
absolutely summable amplitudes, and vanishes for `t ≥ 0` whenever `A i j = 0`. -/
def IsVibrationalControl (A : Matrix (Fin n) (Fin n) ℝ)
    (W : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, ∃ (β : ℝ) (α φ : ℕ → ℝ), 0 < β ∧ Summable (fun ℓ ↦ |α ℓ|) ∧
    ∀ t : ℝ, W t i j = ∑' ℓ : ℕ, α ℓ * Real.sin (((ℓ + 1 : ℕ) : ℝ) * β * t + φ ℓ)) ∧
  (∀ i j, A i j = 0 → ∀ t ≥ (0 : ℝ), W t i j = 0)

theorem isVibrationalControl_def (A : Matrix (Fin n) (Fin n) ℝ)
    (W : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsVibrationalControl A W =
      ((∀ i j, ∃ (β : ℝ) (α φ : ℕ → ℝ), 0 < β ∧ Summable (fun ℓ ↦ |α ℓ|) ∧
        ∀ t : ℝ, W t i j = ∑' ℓ : ℕ, α ℓ * Real.sin (((ℓ + 1 : ℕ) : ℝ) * β * t + φ ℓ)) ∧
      (∀ i j, A i j = 0 → ∀ t ≥ (0 : ℝ), W t i j = 0)) := rfl

/-- An admissible fast-timescale vibration matrix `V : ℝ → Matrix (Fin n) (Fin n) ℝ` satisfies
the same zero-mean harmonic series representation with `β > 0` and vanishes on `ℝ` whenever
`A i j = 0`. -/
def IsAdmissibleVibration (A : Matrix (Fin n) (Fin n) ℝ)
    (V : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, ∃ (β : ℝ) (α φ : ℕ → ℝ), 0 < β ∧ Summable (fun ℓ ↦ |α ℓ|) ∧
    ∀ s : ℝ, V s i j = ∑' ℓ : ℕ, α ℓ * Real.sin (((ℓ + 1 : ℕ) : ℝ) * β * s + φ ℓ)) ∧
  (∀ i j, A i j = 0 → ∀ s : ℝ, V s i j = 0)

theorem isAdmissibleVibration_def (A : Matrix (Fin n) (Fin n) ℝ)
    (V : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsAdmissibleVibration A V =
      ((∀ i j, ∃ (β : ℝ) (α φ : ℕ → ℝ), 0 < β ∧ Summable (fun ℓ ↦ |α ℓ|) ∧
        ∀ s : ℝ, V s i j = ∑' ℓ : ℕ, α ℓ * Real.sin (((ℓ + 1 : ℕ) : ℝ) * β * s + φ ℓ)) ∧
      (∀ i j, A i j = 0 → ∀ s : ℝ, V s i j = 0)) := rfl

/-- Construct a single-frequency sinusoidal matrix `V(s)_{ij} = amp_{ij} sin(freq_{ij} s)`. -/
noncomputable def mkSinMatrix (amp freq : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ amp i j * Real.sin (freq i j * s)

theorem mkSinMatrix_def (amp freq : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    mkSinMatrix amp freq s = Matrix.of fun i j ↦ amp i j * Real.sin (freq i j * s) := rfl

@[simp, grind =]
theorem mkSinMatrix_apply (amp freq : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (i j : Fin n) :
    mkSinMatrix amp freq s i j = amp i j * Real.sin (freq i j * s) := rfl

/-- Any sinusoidal control matrix `mkSinMatrix amp freq` with positive frequencies and `amp`
supported on nonzero entries of `A` is an admissible vibration. -/
theorem isAdmissibleVibration_mkSinMatrix {A amp freq : Matrix (Fin n) (Fin n) ℝ}
    (hfreq : ∀ i j, 0 < freq i j) (hsupp : ∀ i j, A i j = 0 → amp i j = 0) :
    IsAdmissibleVibration A (mkSinMatrix amp freq) := by
  refine ⟨fun i j ↦ ⟨freq i j, fun ℓ ↦ if ℓ = 0 then amp i j else 0, fun _ ↦ 0,
    hfreq i j, ?_, fun s ↦ ?_⟩, fun i j hij s ↦ ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun ℓ hℓ ↦ ?_
    simp only [Finset.mem_singleton] at hℓ
    simp [hℓ]
  · rw [tsum_eq_single 0]
    · simp [mkSinMatrix]
    · intro ℓ hℓ; simp [hℓ]
  · simp [mkSinMatrix, hsupp i j hij]

/-- Rescaling an admissible vibration `V` as `W(t) = ε⁻¹ • V(t / ε)` (`ε > 0`) yields a valid
vibrational control for `A`. -/
theorem isVibrationalControl_rescaled {A : Matrix (Fin n) (Fin n) ℝ}
    {V : ℝ → Matrix (Fin n) (Fin n) ℝ} (hV : IsAdmissibleVibration A V)
    {ε : ℝ} (hε : 0 < ε) :
    IsVibrationalControl A (fun t ↦ ε⁻¹ • V (t / ε)) := by
  refine ⟨fun i j ↦ ?_, fun i j hij t _ ↦ ?_⟩
  · obtain ⟨β, α, φ, hβ, hsum, hrep⟩ := hV.1 i j
    refine ⟨β / ε, fun ℓ ↦ ε⁻¹ * α ℓ, φ, div_pos hβ hε, ?_, fun t ↦ ?_⟩
    · simpa [abs_mul] using hsum.mul_left |ε⁻¹|
    · simp only [Matrix.smul_apply, smul_eq_mul, hrep (t / ε), ← tsum_mul_left]
      congr 1; ext ℓ
      have harg : ((ℓ + 1 : ℕ) : ℝ) * (β / ε) * t + φ ℓ =
          ((ℓ + 1 : ℕ) : ℝ) * β * (t / ε) + φ ℓ := by ring
      rw [harg]; ring
  · simp [hV.2 i j hij (t / ε)]

/-- Uniform exponential stability of `x'(t) = (A + W(t)) x(t)` on `[0, ∞)`. -/
def IsExponentiallyStabilized (A : Matrix (Fin n) (Fin n) ℝ)
    (W : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ), ∀ t₀ ≥ (0 : ℝ), ∀ x : ℝ → Fin n → ℝ,
    ContinuousOn x (Ici t₀) →
    (∀ t ∈ Ici t₀, HasDerivWithinAt x ((A + W t) *ᵥ x t) (Ici t₀) t) →
    ∀ t ≥ t₀, ‖x t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖x t₀‖

theorem isExponentiallyStabilized_def (A : Matrix (Fin n) (Fin n) ℝ)
    (W : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsExponentiallyStabilized A W =
      (∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ), ∀ t₀ ≥ (0 : ℝ), ∀ x : ℝ → Fin n → ℝ,
        ContinuousOn x (Ici t₀) →
        (∀ t ∈ Ici t₀, HasDerivWithinAt x ((A + W t) *ᵥ x t) (Ici t₀) t) →
        ∀ t ≥ t₀, ‖x t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖x t₀‖) := rfl

/-- Uniform asymptotic stability of `x'(t) = (A + W(t)) x(t)` on `[0, ∞)`. -/
def IsAsymptoticallyStabilized (A : Matrix (Fin n) (Fin n) ℝ)
    (W : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t₀ ≥ (0 : ℝ), ∀ x : ℝ → Fin n → ℝ,
    ContinuousOn x (Ici t₀) →
    (∀ t ∈ Ici t₀, HasDerivWithinAt x ((A + W t) *ᵥ x t) (Ici t₀) t) →
    ‖x t₀‖ < δ → ∀ t ≥ t₀, ‖x t‖ < r) ∧
  (∃ δ₀ > (0 : ℝ), ∀ t₀ ≥ (0 : ℝ), ∀ x : ℝ → Fin n → ℝ,
    ContinuousOn x (Ici t₀) →
    (∀ t ∈ Ici t₀, HasDerivWithinAt x ((A + W t) *ᵥ x t) (Ici t₀) t) →
    ‖x t₀‖ < δ₀ → Tendsto x atTop (𝓝 0))

theorem isAsymptoticallyStabilized_def (A : Matrix (Fin n) (Fin n) ℝ)
    (W : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsAsymptoticallyStabilized A W =
      ((∀ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t₀ ≥ (0 : ℝ), ∀ x : ℝ → Fin n → ℝ,
        ContinuousOn x (Ici t₀) →
        (∀ t ∈ Ici t₀, HasDerivWithinAt x ((A + W t) *ᵥ x t) (Ici t₀) t) →
        ‖x t₀‖ < δ → ∀ t ≥ t₀, ‖x t‖ < r) ∧
      (∃ δ₀ > (0 : ℝ), ∀ t₀ ≥ (0 : ℝ), ∀ x : ℝ → Fin n → ℝ,
        ContinuousOn x (Ici t₀) →
        (∀ t ∈ Ici t₀, HasDerivWithinAt x ((A + W t) *ᵥ x t) (Ici t₀) t) →
        ‖x t₀‖ < δ₀ → Tendsto x atTop (𝓝 0))) := rfl

/-- Exponential stabilization implies uniform asymptotic stabilization. -/
theorem IsExponentiallyStabilized.isAsymptoticallyStabilized {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Matrix (Fin n) (Fin n) ℝ} (h : IsExponentiallyStabilized A W) :
    IsAsymptoticallyStabilized A W := by
  obtain ⟨K, hK, α, hα, hdec⟩ := h
  have hKpos : 0 < K := lt_of_lt_of_le one_pos hK
  refine ⟨fun r hr ↦ ⟨r / K, div_pos hr hKpos, fun t₀ ht₀ x hxc hxd hx0 t ht ↦ ?_⟩,
    1, one_pos, fun t₀ ht₀ x hxc hxd hx0 ↦ ?_⟩
  · have hexp : Real.exp (-α * (t - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht])
    calc ‖x t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖x t₀‖ := hdec t₀ ht₀ x hxc hxd t ht
      _ ≤ K * 1 * ‖x t₀‖ := by gcongr
      _ < r := by rw [mul_one]; exact (lt_div_iff₀' hKpos).mp hx0
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun t ↦ K * Real.exp (-α * (t - t₀)) * ‖x t₀‖)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop t₀ |>.mono fun t ht ↦ hdec t₀ ht₀ x hxc hxd t ht) ?_
    have hsub_atTop : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + t₀, fun _ ht ↦ by linarith⟩
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * (t - t₀))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hsub_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
    simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖x t₀‖

/-- Network matrix `A` is **vibrationally stabilizable** if there exists a vibrational control
stabilizing `A`. -/
def IsVibrationallyStabilizable (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ W : ℝ → Matrix (Fin n) (Fin n) ℝ,
    IsVibrationalControl A W ∧ IsAsymptoticallyStabilized A W

theorem isVibrationallyStabilizable_def (A : Matrix (Fin n) (Fin n) ℝ) :
    IsVibrationallyStabilizable A =
      (∃ W : ℝ → Matrix (Fin n) (Fin n) ℝ,
        IsVibrationalControl A W ∧ IsAsymptoticallyStabilized A W) := rfl

private lemma tendsto_sum_real {ι : Type*} {α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hcont_all : ∀ t : Finset ι, (∀ i ∈ t, Continuous (f i)) →
      Continuous fun x ↦ ∑ i ∈ t, f i x := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simpa using continuous_const
    | @insert u t hu iht =>
      intro ht
      simp only [Finset.sum_insert hu]
      exact (ht u (Finset.mem_insert_self u t)).add
        (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert u s hu ih =>
    simp only [Finset.sum_insert hu]
    have hcont_s := hcont_all s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add
      ((hf u (Finset.mem_insert_self u s)).intervalIntegrable a b)
      (hcont_s.intervalIntegrable a b), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Entrywise derivative of a continuous matrix inverse path `Ψinv` satisfying
`Ψ'(s) = V(s) Ψ(s)`, `Ψ(s) Ψinv(s) = 1`, and `Ψinv(s) Ψ(s) = 1`. -/
theorem hasDerivAt_inv_of_mul_eq_one {V Ψ Ψinv : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hΨinvc : Continuous Ψinv)
    (hΨd : ∀ s : ℝ, ∀ i j, HasDerivAt (fun r ↦ Ψ r i j) ((V s * Ψ s) i j) s)
    (h1 : ∀ s : ℝ, Ψ s * Ψinv s = 1) (h2 : ∀ s : ℝ, Ψinv s * Ψ s = 1)
    (s : ℝ) (i j : Fin n) :
    HasDerivAt (fun r ↦ Ψinv r i j) (-(Ψinv s * V s) i j) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hid : ∀ t : ℝ, slope (fun r ↦ Ψinv r i j) s t =
      -(∑ k : Fin n, ∑ l : Fin n,
        Ψinv t i k * (slope (fun r ↦ Ψ r k l) s t * Ψinv s l j)) := by
    intro t
    have hmat : Ψinv t - Ψinv s = -(Ψinv t * ((Ψ t - Ψ s) * Ψinv s)) := by
      have ha : Ψinv t * (Ψ s * Ψinv s) = Ψinv t := by rw [h1 s, Matrix.mul_one]
      have hb : (Ψinv t * Ψ t) * Ψinv s = Ψinv s := by rw [h2 t, Matrix.one_mul]
      calc Ψinv t - Ψinv s = Ψinv t * (Ψ s * Ψinv s) - (Ψinv t * Ψ t) * Ψinv s := by rw [ha, hb]
        _ = -(Ψinv t * ((Ψ t - Ψ s) * Ψinv s)) := by
            simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have hent := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hmat
    simp only [slope_def_field, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
      Finset.mul_sum] at hent ⊢
    rw [hent]
    simp only [neg_div, Finset.sum_div, mul_div_assoc, div_mul_eq_mul_div]
  have hlim_Ψ : ∀ a b, Tendsto (slope (fun r ↦ Ψ r a b) s) (𝓝[≠] s) (𝓝 ((V s * Ψ s) a b)) :=
    fun a b ↦ hasDerivAt_iff_tendsto_slope.mp (hΨd s a b)
  have hlim_inv : ∀ a b, Tendsto (fun t ↦ Ψinv t a b) (𝓝[≠] s) (𝓝 (Ψinv s a b)) :=
    fun a b ↦ ((continuous_apply_apply a b).comp hΨinvc).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim_sum : Tendsto (fun t ↦ -(∑ k : Fin n, ∑ l : Fin n,
      Ψinv t i k * (slope (fun r ↦ Ψ r k l) s t * Ψinv s l j)))
      (𝓝[≠] s) (𝓝 (-(∑ k : Fin n, ∑ l : Fin n,
        Ψinv s i k * ((V s * Ψ s) k l * Ψinv s l j)))) :=
    (tendsto_sum_real Finset.univ fun k _ ↦ tendsto_sum_real Finset.univ fun l _ ↦
      (hlim_inv i k).mul ((hlim_Ψ k l).mul tendsto_const_nhds)).neg
  have htarget : -(∑ k : Fin n, ∑ l : Fin n, Ψinv s i k * ((V s * Ψ s) k l * Ψinv s l j)) =
      -(Ψinv s * V s) i j := by
    have hmat : -(Ψinv s * ((V s * Ψ s) * Ψinv s)) = -(Ψinv s * V s) := by
      rw [Matrix.mul_assoc (V s), h1 s, Matrix.mul_one]
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hmat
    change -(∑ k : Fin n, Ψinv s i k * ∑ l : Fin n, (V s * Ψ s) k l * Ψinv s l j) =
      -(Ψinv s * V s) i j at hij
    rw [← hij]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  rw [htarget] at hlim_sum
  exact hlim_sum.congr fun t ↦ (hid t).symm

/-- A fast-timescale vibration `V` realizes the averaged matrix `Abar` for `A` via a uniformly
bounded invertible fundamental matrix `Ψ(s)` of `Ψ'(s) = V(s) Ψ(s)` normalized to unit Cesàro mean
`lim_{T→∞} T⁻¹ ∫_0^T Ψ(s) ds = 1` (Bellman–Bentsman–Meerkov normalization) whose fluctuation
`Ψ⁻¹(s) A Ψ(s) - Abar` has uniform zero Cesàro mean on `[0, ∞)` (`ODE.HasUniformZeroMean`). -/
def RealizesAveragedMatrix (A : Matrix (Fin n) (Fin n) ℝ)
    (V : ℝ → Matrix (Fin n) (Fin n) ℝ) (Abar : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (Ψ Ψinv : ℝ → Matrix (Fin n) (Fin n) ℝ) (MΨ MΨinv : ℝ),
    Continuous Ψ ∧ Continuous Ψinv ∧
    (∀ s : ℝ, ∀ i j, HasDerivAt (fun r ↦ Ψ r i j) ((V s * Ψ s) i j) s) ∧
    (∀ s : ℝ, Ψ s * Ψinv s = 1) ∧
    (∀ s : ℝ, Ψinv s * Ψ s = 1) ∧
    (∀ s : ℝ, ∀ i j, |Ψ s i j| ≤ MΨ) ∧
    (∀ s : ℝ, ∀ i j, |Ψinv s i j| ≤ MΨinv) ∧
    (∀ i j, Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, Ψ s i j)
      atTop (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) i j))) ∧
    (∀ i j, ODE.HasUniformZeroMean (fun s ↦ (Ψinv s * A * Ψ s - Abar) i j))

theorem realizesAveragedMatrix_def (A : Matrix (Fin n) (Fin n) ℝ)
    (V : ℝ → Matrix (Fin n) (Fin n) ℝ) (Abar : Matrix (Fin n) (Fin n) ℝ) :
    RealizesAveragedMatrix A V Abar =
      (∃ (Ψ Ψinv : ℝ → Matrix (Fin n) (Fin n) ℝ) (MΨ MΨinv : ℝ),
        Continuous Ψ ∧ Continuous Ψinv ∧
        (∀ s : ℝ, ∀ i j, HasDerivAt (fun r ↦ Ψ r i j) ((V s * Ψ s) i j) s) ∧
        (∀ s : ℝ, Ψ s * Ψinv s = 1) ∧
        (∀ s : ℝ, Ψinv s * Ψ s = 1) ∧
        (∀ s : ℝ, ∀ i j, |Ψ s i j| ≤ MΨ) ∧
        (∀ s : ℝ, ∀ i j, |Ψinv s i j| ≤ MΨinv) ∧
        (∀ i j, Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, Ψ s i j)
          atTop (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) i j))) ∧
        (∀ i j, ODE.HasUniformZeroMean (fun s ↦ (Ψinv s * A * Ψ s - Abar) i j))) := rfl

/-- Bridge helper: bounded-primitive fluctuations on `Ψ - 1` and `Ψinv * A * Ψ - Abar` yield
`RealizesAveragedMatrix A V Abar`. -/
theorem realizesAveragedMatrix_of_hasBoundedPrimitive {A : Matrix (Fin n) (Fin n) ℝ}
    {V Ψ Ψinv : ℝ → Matrix (Fin n) (Fin n) ℝ} {Abar : Matrix (Fin n) (Fin n) ℝ}
    {MΨ MΨinv : ℝ} (hΨc : Continuous Ψ) (hΨinvc : Continuous Ψinv)
    (hΨd : ∀ s : ℝ, ∀ i j, HasDerivAt (fun r ↦ Ψ r i j) ((V s * Ψ s) i j) s)
    (h1 : ∀ s : ℝ, Ψ s * Ψinv s = 1) (h2 : ∀ s : ℝ, Ψinv s * Ψ s = 1)
    (hΨb : ∀ s : ℝ, ∀ i j, |Ψ s i j| ≤ MΨ) (hΨinvb : ∀ s : ℝ, ∀ i j, |Ψinv s i j| ≤ MΨinv)
    (hΨ_mean : ∀ i j, ODE.HasBoundedPrimitive (fun s ↦ (Ψ s - 1) i j))
    (hprim : ∀ i j, ODE.HasBoundedPrimitive (fun s ↦ (Ψinv s * A * Ψ s - Abar) i j)) :
    RealizesAveragedMatrix A V Abar := by
  refine ⟨Ψ, Ψinv, MΨ, MΨinv, hΨc, hΨinvc, hΨd, h1, h2, hΨb, hΨinvb, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · exact (hΨ_mean i j).tendsto_cesaroAverage ((continuous_apply_apply i j).comp hΨc)
  · have hcont : Continuous fun s ↦ (Ψinv s * A * Ψ s - Abar) i j :=
      (continuous_apply_apply i j).comp
        (((hΨinvc.mul continuous_const).mul hΨc).sub continuous_const)
    exact (hprim i j).hasUniformZeroMean hcont.continuousOn

/-- **Uniqueness of the averaged matrix**: the unit Cesàro mean normalization on `Ψ` pins down
both the fundamental matrix `Ψ` and the averaged matrix `Abar` uniquely from `(A, V)`. -/
theorem RealizesAveragedMatrix.unique {A : Matrix (Fin n) (Fin n) ℝ}
    {V : ℝ → Matrix (Fin n) (Fin n) ℝ} {Abar₁ Abar₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : RealizesAveragedMatrix A V Abar₁) (h₂ : RealizesAveragedMatrix A V Abar₂) :
    Abar₁ = Abar₂ := by
  obtain ⟨Ψ₁, Ψ₁inv, _, _, hΨ₁c, hΨ₁invc, hΨ₁d, h1₁, h2₁, _, _, hmean₁, havg₁⟩ := h₁
  obtain ⟨Ψ₂, Ψ₂inv, _, _, hΨ₂c, hΨ₂invc, hΨ₂d, h1₂, h2₂, _, _, hmean₂, havg₂⟩ := h₂
  have hΨ₁inv_d := hasDerivAt_inv_of_mul_eq_one hΨ₁invc hΨ₁d h1₁ h2₁
  have hprod_d : ∀ s i j, HasDerivAt (fun r ↦ (Ψ₁inv r * Ψ₂ r) i j) 0 s := fun s i j ↦ by
    simp only [Matrix.mul_apply]
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (hΨ₁inv_d s i k).fun_mul (hΨ₂d s k j)
    refine hsum.congr_deriv ?_
    simp only [Finset.sum_add_distrib, Matrix.mul_apply]
    calc (∑ k : Fin n, -(∑ l : Fin n, Ψ₁inv s i l * V s l k) * Ψ₂ s k j) +
          ∑ k : Fin n, Ψ₁inv s i k * ∑ l : Fin n, V s k l * Ψ₂ s l j
        = -(∑ k : Fin n, ∑ l : Fin n, Ψ₁inv s i l * V s l k * Ψ₂ s k j) +
          ∑ k : Fin n, ∑ l : Fin n, Ψ₁inv s i k * (V s k l * Ψ₂ s l j) := by
          simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
      _ = 0 := by
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun k l ↦ Ψ₁inv s i l * V s l k * Ψ₂ s k j)]
          simp only [mul_assoc, neg_add_cancel]
  let C : Matrix (Fin n) (Fin n) ℝ := Ψ₁inv 0 * Ψ₂ 0
  have hconst : ∀ s, Ψ₁inv s * Ψ₂ s = C := fun s ↦ by
    ext i j
    exact is_const_of_deriv_eq_zero (fun r ↦ (hprod_d r i j).differentiableAt)
      (fun r ↦ (hprod_d r i j).deriv) s 0
  have hΨ₂_eq : ∀ s, Ψ₂ s = Ψ₁ s * C := fun s ↦ by
    rw [← hconst s, ← Matrix.mul_assoc, h1₁ s, Matrix.one_mul]
  have hC_one : C = 1 := by
    ext i j
    have hlim_rhs : Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, (Ψ₁ s * C) i j)
        atTop (𝓝 (C i j)) := by
      have hterm : ∀ k : Fin n,
          Tendsto (fun T : ℝ ↦ (T⁻¹ * ∫ s in (0 : ℝ)..T, Ψ₁ s i k) * C k j)
            atTop (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) i k * C k j)) := fun k ↦
        (hmean₁ i k).mul_const (C k j)
      have hsum := tendsto_sum_real Finset.univ fun k _ ↦ hterm k
      have hsum_val : ∑ k : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i k * C k j = C i j := by
        simpa only [Matrix.mul_apply] using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j)
          (Matrix.one_mul C)
      rw [hsum_val] at hsum
      refine hsum.congr fun T ↦ ?_
      simp only [Matrix.mul_apply]
      rw [integral_sum_real Finset.univ (f := fun k s ↦ Ψ₁ s i k * C k j) (fun k _ ↦
        ((continuous_apply_apply i k).comp hΨ₁c).mul continuous_const), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_mul_const, mul_assoc]
    have hlim_lhs : Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, (Ψ₁ s * C) i j)
        atTop (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) := by
      simpa only [← hΨ₂_eq] using hmean₂ i j
    exact tendsto_nhds_unique hlim_rhs hlim_lhs
  have hΨ_eq : Ψ₂ = Ψ₁ := funext fun s ↦ by rw [hΨ₂_eq s, hC_one, Matrix.mul_one]
  have hΨinv_eq : Ψ₂inv = Ψ₁inv := funext fun s ↦ by
    calc Ψ₂inv s = Ψ₂inv s * (Ψ₁ s * Ψ₁inv s) := by rw [h1₁ s, Matrix.mul_one]
      _ = (Ψ₂inv s * Ψ₂ s) * Ψ₁inv s := by rw [hΨ_eq, Matrix.mul_assoc]
      _ = Ψ₁inv s := by rw [h2₂ s, Matrix.one_mul]
  ext i j
  have hcont : ContinuousOn (fun s ↦ (Ψ₁inv s * A * Ψ₁ s) i j) (Ici 0) :=
    ((continuous_apply_apply i j).comp ((hΨ₁invc.mul continuous_const).mul hΨ₁c)).continuousOn
  have hl1 := (havg₁ i j).tendsto_cesaroAverage hcont
  have hl2 : Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, (Ψ₁inv s * A * Ψ₁ s) i j)
      atTop (𝓝 (Abar₂ i j)) := by
    rw [← hΨ_eq, ← hΨinv_eq] at hcont ⊢
    exact (havg₂ i j).tendsto_cesaroAverage hcont
  exact tendsto_nhds_unique hl1 hl2

theorem RealizesAveragedMatrix.tendsto_cesaroAverage {A : Matrix (Fin n) (Fin n) ℝ}
    {V : ℝ → Matrix (Fin n) (Fin n) ℝ} {Abar : Matrix (Fin n) (Fin n) ℝ}
    (h : RealizesAveragedMatrix A V Abar) :
    ∃ (Ψ Ψinv : ℝ → Matrix (Fin n) (Fin n) ℝ),
      (∀ s : ℝ, ∀ i j, HasDerivAt (fun r ↦ Ψ r i j) ((V s * Ψ s) i j) s) ∧
      (∀ s : ℝ, Ψ s * Ψinv s = 1) ∧
      (∀ s : ℝ, Ψinv s * Ψ s = 1) ∧
      (∀ i j, Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, Ψ s i j)
        atTop (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) i j))) ∧
      ∀ i j, Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, (Ψinv s * A * Ψ s) i j)
        atTop (𝓝 (Abar i j)) := by
  obtain ⟨Ψ, Ψinv, _, _, hΨc, hΨinvc, hΨd, h1, h2, _, _, hmean, havg⟩ := h
  refine ⟨Ψ, Ψinv, hΨd, h1, h2, hmean, fun i j ↦ ?_⟩
  have hcont : ContinuousOn (fun s ↦ (Ψinv s * A * Ψ s) i j) (Ici 0) :=
    ((continuous_apply_apply i j).comp ((hΨinvc.mul continuous_const).mul hΨc)).continuousOn
  exact (havg i j).tendsto_cesaroAverage hcont

/-- If an admissible vibration `V` realizes a Hurwitz-stable averaged matrix `Abar`, then `A` is
vibrationally stabilizable (exponentially, for all sufficiently small `ε > 0`). -/
theorem RealizesAveragedMatrix.isExponentiallyStabilized_of_isHurwitzStable
    {A : Matrix (Fin n) (Fin n) ℝ} {V : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Abar : Matrix (Fin n) (Fin n) ℝ} (hreal : RealizesAveragedMatrix A V Abar)
    (hHur : Abar.IsHurwitzStable) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      IsExponentiallyStabilized A (fun t ↦ ε⁻¹ • V (t / ε)) := by
  obtain ⟨Ψ, Ψinv, MΨ, MΨinv, _, hΨinvc, hΨd, h1, h2, hΨb, hΨinvb, _, havg⟩ := hreal
  obtain ⟨ε₀, hε₀, K, hK, α, hα, hdec⟩ :=
    Matrix.exists_eps_expDecay_rescaled_of_hasUniformZeroMean hΨinvc.continuousOn
      (fun s _ i j ↦ (hΨd s i j).hasDerivWithinAt) (fun s _ ↦ h1 s) (fun s _ ↦ h2 s)
      (fun s _ i j ↦ hΨb s i j) (fun s _ i j ↦ hΨinvb s i j) havg hHur
  exact ⟨ε₀, hε₀, fun ε hε ↦ ⟨K, hK, α, hα, hdec ε hε⟩⟩

theorem RealizesAveragedMatrix.isVibrationallyStabilizable_of_isHurwitzStable
    {A : Matrix (Fin n) (Fin n) ℝ} {V : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Abar : Matrix (Fin n) (Fin n) ℝ} (hV : IsAdmissibleVibration A V)
    (hreal : RealizesAveragedMatrix A V Abar) (hHur : Abar.IsHurwitzStable) :
    IsVibrationallyStabilizable A := by
  obtain ⟨ε₀, hε₀, hexp⟩ := hreal.isExponentiallyStabilized_of_isHurwitzStable hHur
  exact ⟨fun t ↦ (ε₀ / 2)⁻¹ • V (t / (ε₀ / 2)),
    isVibrationalControl_rescaled hV (half_pos hε₀),
    (hexp (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩).isAsymptoticallyStabilized⟩

/-- Zero vibration realizes `A` (and by uniqueness, only `A`). -/
theorem realizesAveragedMatrix_zero (A : Matrix (Fin n) (Fin n) ℝ) :
    RealizesAveragedMatrix A 0 A := by
  refine realizesAveragedMatrix_of_hasBoundedPrimitive (Ψ := fun _ ↦ 1) (Ψinv := fun _ ↦ 1)
    (MΨ := 1) (MΨinv := 1) continuous_const continuous_const
    (fun s i j ↦ by
      simpa only [Pi.zero_apply, zero_mul, Matrix.zero_apply] using
        hasDerivAt_const s ((1 : Matrix (Fin n) (Fin n) ℝ) i j))
    (fun _ ↦ Matrix.one_mul 1) (fun _ ↦ Matrix.one_mul 1)
    (fun _ i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
    (fun _ i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
    (fun i j ↦ by simp [ODE.hasBoundedPrimitive_zero])
    (fun i j ↦ by simp [ODE.hasBoundedPrimitive_zero])

theorem realizesAveragedMatrix_zero_iff {A Abar : Matrix (Fin n) (Fin n) ℝ} :
    RealizesAveragedMatrix A 0 Abar ↔ Abar = A :=
  ⟨fun h ↦ h.unique (realizesAveragedMatrix_zero A), fun h ↦ h ▸ realizesAveragedMatrix_zero A⟩

/-- A Hurwitz-stable matrix `A` is exponentially (and asymptotically) stabilized without
vibrational control (`W = 0`). -/
theorem isExponentiallyStabilized_zero_of_isHurwitzStable {A : Matrix (Fin n) (Fin n) ℝ}
    (hHur : A.IsHurwitzStable) :
    IsExponentiallyStabilized A 0 ∧ IsAsymptoticallyStabilized A 0 := by
  obtain ⟨ε₀, hε₀, hexp⟩ :=
    (realizesAveragedMatrix_zero A).isExponentiallyStabilized_of_isHurwitzStable hHur
  have h0 : IsExponentiallyStabilized A 0 := by
    have h0' := hexp (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩
    have heq :
        (fun t : ℝ ↦ (ε₀ / 2)⁻¹ • (0 : ℝ → Matrix (Fin n) (Fin n) ℝ) (t / (ε₀ / 2))) = 0 := by
      ext t i j; simp
    rwa [heq] at h0'
  exact ⟨h0, h0.isAsymptoticallyStabilized⟩

end VibrationalControl

/-! ### 3. Edge Modifiability, Realizable Perturbations, and Driver Sets -/

section EdgeModifiability

variable {n : ℕ}

/-- An edge `(j, i) ∈ E(A)` is **vibrationally increasable** if for every `δ > 0`
there is an admissible vibration realizing `Abar` with `Abar i j = A i j + δ`. -/
def IsVibrationallyIncreasable (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) : Prop :=
  (networkDigraph A).Adj j i ∧ ∀ δ > (0 : ℝ), ∃ V Abar,
    IsAdmissibleVibration A V ∧ RealizesAveragedMatrix A V Abar ∧ Abar i j = A i j + δ

theorem isVibrationallyIncreasable_def (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) :
    IsVibrationallyIncreasable A j i =
      ((networkDigraph A).Adj j i ∧ ∀ δ > (0 : ℝ), ∃ V Abar,
        IsAdmissibleVibration A V ∧ RealizesAveragedMatrix A V Abar ∧ Abar i j = A i j + δ) := rfl

/-- An edge `(j, i) ∈ E(A)` is **vibrationally decreasable** if for every `δ > 0`
there is an admissible vibration realizing `Abar` with `Abar i j = A i j - δ`. -/
def IsVibrationallyDecreasable (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) : Prop :=
  (networkDigraph A).Adj j i ∧ ∀ δ > (0 : ℝ), ∃ V Abar,
    IsAdmissibleVibration A V ∧ RealizesAveragedMatrix A V Abar ∧ Abar i j = A i j - δ

theorem isVibrationallyDecreasable_def (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) :
    IsVibrationallyDecreasable A j i =
      ((networkDigraph A).Adj j i ∧ ∀ δ > (0 : ℝ), ∃ V Abar,
        IsAdmissibleVibration A V ∧ RealizesAveragedMatrix A V Abar ∧ Abar i j = A i j - δ) := rfl

/-- An edge `(j, i) ∈ E(A)` is **vibrationally controllable** if it is both increasable and
decreasable. -/
def IsVibrationallyControllable (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) : Prop :=
  IsVibrationallyIncreasable A j i ∧ IsVibrationallyDecreasable A j i

theorem isVibrationallyControllable_def (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) :
    IsVibrationallyControllable A j i =
      (IsVibrationallyIncreasable A j i ∧ IsVibrationallyDecreasable A j i) := rfl

/-- An edge `(j, i) ∈ E(A)` is **vibrationally removable** if there is an admissible
vibration realizing `Abar` with `Abar i j = 0`. -/
def IsVibrationallyRemovableEdge (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) : Prop :=
  (networkDigraph A).Adj j i ∧ ∃ V Abar,
    IsAdmissibleVibration A V ∧ RealizesAveragedMatrix A V Abar ∧ Abar i j = 0

theorem isVibrationallyRemovableEdge_def (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) :
    IsVibrationallyRemovableEdge A j i =
      ((networkDigraph A).Adj j i ∧ ∃ V Abar,
        IsAdmissibleVibration A V ∧ RealizesAveragedMatrix A V Abar ∧ Abar i j = 0) := rfl

/-- Every vibrationally controllable edge is vibrationally removable. -/
theorem IsVibrationallyControllable.isVibrationallyRemovableEdge {A : Matrix (Fin n) (Fin n) ℝ}
    {j i : Fin n} (hc : IsVibrationallyControllable A j i) :
    IsVibrationallyRemovableEdge A j i := by
  refine ⟨hc.1.1, ?_⟩
  rcases lt_trichotomy (A i j) 0 with hneg | hzero | hpos
  · obtain ⟨V, Abar, hV, hreal, heq⟩ := hc.1.2 (-A i j) (neg_pos.mpr hneg)
    exact ⟨V, Abar, hV, hreal, by linarith⟩
  · exact (hc.1.1.2 hzero).elim
  · obtain ⟨V, Abar, hV, hreal, heq⟩ := hc.2.2 (A i j) hpos
    exact ⟨V, Abar, hV, hreal, by linarith⟩

/-- A non-edge `(j, i) ∉ E(A)` (`j ≠ i`) is **vibrationally creatable** if for every
`δ ≠ 0` there is an admissible vibration realizing `Abar` with `Abar i j = δ`. -/
def IsVibrationallyCreatable (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) : Prop :=
  j ≠ i ∧ A i j = 0 ∧ ∀ δ ≠ (0 : ℝ), ∃ V Abar,
    IsAdmissibleVibration A V ∧ RealizesAveragedMatrix A V Abar ∧ Abar i j = δ

theorem isVibrationallyCreatable_def (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) :
    IsVibrationallyCreatable A j i =
      (j ≠ i ∧ A i j = 0 ∧ ∀ δ ≠ (0 : ℝ), ∃ V Abar,
        IsAdmissibleVibration A V ∧ RealizesAveragedMatrix A V Abar ∧ Abar i j = δ) := rfl

/-- Directly increasable edge set `E_inc ⊆ E(A)`. -/
def directlyIncreasableEdges (A : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n × Fin n) :=
  {e | (networkDigraph A).Adj e.1 e.2 ∧ A e.1 e.2 < 0}

/-- Directly decreasable edge set `E_dec ⊆ E(A)`. -/
def directlyDecreasableEdges (A : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n × Fin n) :=
  {e | (networkDigraph A).Adj e.1 e.2 ∧ 0 < A e.1 e.2}

/-- Unidirectionally modifiable edge set `E_uni = E_inc ∪ E_dec`. -/
def unidirectionalEdges (A : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n × Fin n) :=
  directlyIncreasableEdges A ∪ directlyDecreasableEdges A

/-- Sign-graph adjacency matrix `C^uni` of `G_uni`. -/
noncomputable def unidirectionalMatrix (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    @ite ℝ ((j, i) ∈ directlyIncreasableEdges A) (Classical.propDecidable _) 1
      (@ite ℝ ((j, i) ∈ directlyDecreasableEdges A) (Classical.propDecidable _) (-1) 0)

@[simp, grind =]
theorem unidirectionalMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    unidirectionalMatrix A i j =
      @ite ℝ ((j, i) ∈ directlyIncreasableEdges A) (Classical.propDecidable _) 1
        (@ite ℝ ((j, i) ∈ directlyDecreasableEdges A) (Classical.propDecidable _) (-1) 0) :=
  rfl

/-- Diagonal entries of `unidirectionalMatrix A` vanish because `networkDigraph A` is loopless. -/
theorem unidirectionalMatrix_diag (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    unidirectionalMatrix A i i = 0 := by
  have h1 : (i, i) ∉ directlyIncreasableEdges A := fun h ↦ h.1.1 rfl
  have h2 : (i, i) ∉ directlyDecreasableEdges A := fun h ↦ h.1.1 rfl
  simp [unidirectionalMatrix_apply, h1, h2]

/-- Any matrix whose sign graph is contained in `unidirectionalMatrix A` has zero diagonal. -/
theorem SignGraphSubset.diag_eq_zero_of_unidirectional {A Δ : Matrix (Fin n) (Fin n) ℝ}
    (h : SignGraphSubset Δ (unidirectionalMatrix A)) (i : Fin n) : Δ i i = 0 := by
  by_contra hne
  exact (h i i hne).1 (unidirectionalMatrix_diag A i)

/-- Jointly controllable edge set `E_ctr ⊆ E(A)`. -/
def jointlyControllableEdges (A : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n × Fin n) :=
  {e | (networkDigraph A).Adj e.1 e.2 ∧ ∃ p q : Fin n, IsTrailThree A e.1 p q e.2}

@[simp, grind =]
theorem mem_jointlyControllableEdges {A : Matrix (Fin n) (Fin n) ℝ} {e : Fin n × Fin n} :
    e ∈ jointlyControllableEdges A ↔
      (networkDigraph A).Adj e.1 e.2 ∧ ∃ p q : Fin n, IsTrailThree A e.1 p q e.2 := Iff.rfl

/-- Jointly creatable edge set `E_cre` (`⊆ V × V \ E(A)`). -/
def creatableEdges (A : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n × Fin n) :=
  {e | e.1 ≠ e.2 ∧ A e.2 e.1 = 0 ∧ ∃ p q : Fin n, IsPathThree A e.1 p q e.2}

@[simp, grind =]
theorem mem_creatableEdges {A : Matrix (Fin n) (Fin n) ℝ} {e : Fin n × Fin n} :
    e ∈ creatableEdges A ↔
      e.1 ≠ e.2 ∧ A e.2 e.1 = 0 ∧ ∃ p q : Fin n, IsPathThree A e.1 p q e.2 := Iff.rfl

/-- Bidirectionally modifiable edge set `E_bid = E_ctr ∪ E_cre`. -/
def bidirectionalEdges (A : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n × Fin n) :=
  jointlyControllableEdges A ∪ creatableEdges A

@[simp, grind =]
theorem mem_bidirectionalEdges {A : Matrix (Fin n) (Fin n) ℝ} {e : Fin n × Fin n} :
    e ∈ bidirectionalEdges A ↔ e ∈ jointlyControllableEdges A ∨ e ∈ creatableEdges A :=
  Iff.rfl

/-- Unweighted adjacency matrix `C^bid` of `G_bid`. -/
noncomputable def bidirectionalMatrix (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ @ite ℝ ((j, i) ∈ bidirectionalEdges A) (Classical.propDecidable _) 1 0

@[simp, grind =]
theorem bidirectionalMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    bidirectionalMatrix A i j =
      @ite ℝ ((j, i) ∈ bidirectionalEdges A) (Classical.propDecidable _) 1 0 := rfl

/-- Directly removable edge set `E_rmv^dir`: opposite edge exists with the same nonzero sign. -/
def directlyRemovableEdges (A : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n × Fin n) :=
  {e | HasTwoCycle A e.1 e.2 ∧ Real.sign (A e.2 e.1) = Real.sign (A e.1 e.2)}

/-- Path-enabled removable edge set `E_rmv^pat` (Situation (S1)). -/
def pathRemovableEdges (A : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n × Fin n) :=
  {e | (networkDigraph A).Adj e.1 e.2 ∧ ∃ p q : Fin n, IsPathThree A e.1 p q e.2}

/-- 2-cycle-enabled removable edge set `E_rmv^cyc` (Situations (S2) and (S3)). -/
def twoCycleRemovableEdges (A : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n × Fin n) :=
  {e | (networkDigraph A).Adj e.1 e.2 ∧
    ∃ p q : Fin n, IsTrailThree A e.1 p q e.2 ∧ (p = e.2 ∨ q = e.1)}

@[simp, grind =]
theorem mem_directlyIncreasableEdges {A : Matrix (Fin n) (Fin n) ℝ} {e : Fin n × Fin n} :
    e ∈ directlyIncreasableEdges A ↔ (networkDigraph A).Adj e.1 e.2 ∧ A e.1 e.2 < 0 := Iff.rfl

@[simp, grind =]
theorem mem_directlyDecreasableEdges {A : Matrix (Fin n) (Fin n) ℝ} {e : Fin n × Fin n} :
    e ∈ directlyDecreasableEdges A ↔ (networkDigraph A).Adj e.1 e.2 ∧ 0 < A e.1 e.2 := Iff.rfl

@[simp, grind =]
theorem mem_unidirectionalEdges {A : Matrix (Fin n) (Fin n) ℝ} {e : Fin n × Fin n} :
    e ∈ unidirectionalEdges A ↔ (networkDigraph A).Adj e.1 e.2 ∧ A e.1 e.2 ≠ 0 := by
  simp only [unidirectionalEdges, mem_union, mem_directlyIncreasableEdges,
    mem_directlyDecreasableEdges]
  constructor
  · rintro (⟨h, hneg⟩ | ⟨h, hpos⟩)
    · exact ⟨h, hneg.ne⟩
    · exact ⟨h, hpos.ne'⟩
  · rintro ⟨h, hne⟩
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact Or.inl ⟨h, hneg⟩
    · exact Or.inr ⟨h, hpos⟩

theorem unidirectionalMatrix_apply_eq_sign {A : Matrix (Fin n) (Fin n) ℝ} {j i : Fin n}
    (hji : (j, i) ∈ unidirectionalEdges A) :
    unidirectionalMatrix A i j = -Real.sign (A j i) := by
  rw [unidirectionalMatrix_apply]
  rcases hji with ⟨h1, hneg⟩ | ⟨h1, hpos⟩
  · have hmem : (j, i) ∈ directlyIncreasableEdges A := ⟨h1, hneg⟩
    simp only [hmem, ↓reduceIte, Real.sign_of_neg hneg]; norm_num
  · have hnot : (j, i) ∉ directlyIncreasableEdges A := fun h ↦ hpos.not_gt h.2
    have hmem : (j, i) ∈ directlyDecreasableEdges A := ⟨h1, hpos⟩
    simp only [hnot, hmem, ↓reduceIte, Real.sign_of_pos hpos]

@[simp, grind =]
theorem mem_directlyRemovableEdges {A : Matrix (Fin n) (Fin n) ℝ} {e : Fin n × Fin n} :
    e ∈ directlyRemovableEdges A ↔
      HasTwoCycle A e.1 e.2 ∧ Real.sign (A e.2 e.1) = Real.sign (A e.1 e.2) := Iff.rfl

@[simp, grind =]
theorem mem_pathRemovableEdges {A : Matrix (Fin n) (Fin n) ℝ} {e : Fin n × Fin n} :
    e ∈ pathRemovableEdges A ↔
      (networkDigraph A).Adj e.1 e.2 ∧ ∃ p q : Fin n, IsPathThree A e.1 p q e.2 := Iff.rfl

@[simp, grind =]
theorem mem_twoCycleRemovableEdges {A : Matrix (Fin n) (Fin n) ℝ} {e : Fin n × Fin n} :
    e ∈ twoCycleRemovableEdges A ↔ (networkDigraph A).Adj e.1 e.2 ∧
      ∃ p q : Fin n, IsTrailThree A e.1 p q e.2 ∧ (p = e.2 ∨ q = e.1) := Iff.rfl

/-- Perturbation `Δ` is **vibrationally realizable** if there is an admissible vibration `V`
realizing `Abar = A + Δ`. -/
def IsVibrationallyRealizable (A Δ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ V : ℝ → Matrix (Fin n) (Fin n) ℝ,
    IsAdmissibleVibration A V ∧ RealizesAveragedMatrix A V (A + Δ)

theorem isVibrationallyRealizable_def (A Δ : Matrix (Fin n) (Fin n) ℝ) :
    IsVibrationallyRealizable A Δ =
      (∃ V : ℝ → Matrix (Fin n) (Fin n) ℝ,
        IsAdmissibleVibration A V ∧ RealizesAveragedMatrix A V (A + Δ)) := rfl

/-- Edge set `E₁ ⊆ E(A)` is **vibrationally removable** if an admissible vibration yields a
functioning network whose unweighted digraph is `G(A)` with `E₁` deleted. -/
def IsRemovableEdgeSet (A : Matrix (Fin n) (Fin n) ℝ) (E₁ : Set (Fin n × Fin n)) : Prop :=
  E₁ ⊆ (networkDigraph A).arcSet ∧
    ∃ V Abar, IsAdmissibleVibration A V ∧ RealizesAveragedMatrix A V Abar ∧
      ∀ j i, (networkDigraph Abar).Adj j i ↔ (networkDigraph A).Adj j i ∧ (j, i) ∉ E₁

theorem isRemovableEdgeSet_def (A : Matrix (Fin n) (Fin n) ℝ) (E₁ : Set (Fin n × Fin n)) :
    IsRemovableEdgeSet A E₁ =
      (E₁ ⊆ (networkDigraph A).arcSet ∧
        ∃ V Abar, IsAdmissibleVibration A V ∧ RealizesAveragedMatrix A V Abar ∧
          ∀ j i, (networkDigraph Abar).Adj j i ↔ (networkDigraph A).Adj j i ∧ (j, i) ∉ E₁) :=
  rfl

/-- Vertices incident to an edge set `E ⊆ Fin n × Fin n`. -/
def edgeVertices (E : Set (Fin n × Fin n)) : Set (Fin n) :=
  {v | ∃ u, (u, v) ∈ E ∨ (v, u) ∈ E}

@[simp, grind =]
theorem mem_edgeVertices {E : Set (Fin n × Fin n)} {v : Fin n} :
    v ∈ edgeVertices E ↔ ∃ u, (u, v) ∈ E ∨ (v, u) ∈ E := Iff.rfl

/-- A family of driver edge sets `drv : Fin r → Set (Fin n × Fin n)` is **vertex-disjoint** if
distinct clusters touch disjoint vertex sets. -/
def IsVertexDisjointDriverSets {r : ℕ} (drv : Fin r → Set (Fin n × Fin n)) : Prop :=
  Pairwise fun p q ↦ Disjoint (edgeVertices (drv p)) (edgeVertices (drv q))

theorem isVertexDisjointDriverSets_def {r : ℕ} (drv : Fin r → Set (Fin n × Fin n)) :
    IsVertexDisjointDriverSets drv =
      Pairwise fun p q ↦ Disjoint (edgeVertices (drv p)) (edgeVertices (drv q)) := rfl

end EdgeModifiability

end Papers.arxiv_2408_08263
