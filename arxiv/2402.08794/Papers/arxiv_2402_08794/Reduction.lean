module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John C. Duchi, Saminul Haque, "An
   information-theoretic lower bound in time-uniform estimation", arXiv:2402.08794 (v1),
   https://arxiv.org/abs/2402.08794. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08794.Defs

import Mathlib.Topology.MetricSpace.Basic

/-!
# Reduction from Time-Uniform Estimation to Sequential Testing

This module formalizes the reduction from an `(α, t)` time-uniform estimator sequence to a
deterministic (and randomized) `(α, {n_k})` sequential test sequence (`Proposition 1` /
`\label{prop:reduction}` of the paper).

## Main declarations

- `Papers.arxiv_2402_08794.reductionSampleSize`: `n_k = inf {n ≥ 1 | t n < δ k / 2}`.
- `Papers.arxiv_2402_08794.monotone_reductionSampleSize`: monotonicity of `{n_k}` when `{δ_k}`
  is antitone.
- `Papers.arxiv_2402_08794.reduction_to_det_test`,
  `Papers.arxiv_2402_08794.reduction_to_test`: any `(α, t)`-estimator induces an `(α, {n_k})`
  sequential test sequence.

## Source correspondence

- `arXiv:2402.08794v1`:
  - `sections/reduction.tex`: `reductionSampleSize`,
    `reduction_to_det_test`, `reduction_to_test`.

## Formalization Notes

- The proof in `sections/reduction.tex` takes an exact minimizer `argmin_{v ∈ 𝒱} |ϑ - θ(P_v)|`
  and implicitly requires `{n | t(n) < δ_k / 2}` to be nonempty; we assume nonemptiness explicitly
  (`∀ k, ∃ n ≥ 1, t n < δ k / 2`) and realize `vHat` via a Borel-measurable approximate minimizer
  from a countable dense subset of `{θ(P_v) | v ∈ 𝒱} ⊆ ℝ` (requiring no compactness/closedness).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2402_08794

/-- Sample-size schedule `n_k = inf {n ≥ 1 | t n < δ k / 2}` from
Proposition `\ref{prop:reduction}`. -/
noncomputable def reductionSampleSize (t δ : ℕ → ℝ) (k : ℕ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ t n < δ k / 2}

lemma reductionSampleSize_def (t δ : ℕ → ℝ) (k : ℕ) :
    reductionSampleSize t δ k = sInf {n : ℕ | 1 ≤ n ∧ t n < δ k / 2} := by rfl

theorem one_le_reductionSampleSize {t δ : ℕ → ℝ} {k : ℕ}
    (h : ∃ n : ℕ, 1 ≤ n ∧ t n < δ k / 2) :
    1 ≤ reductionSampleSize t δ k := by
  classical
  exact (Nat.sInf_mem (s := {n : ℕ | 1 ≤ n ∧ t n < δ k / 2}) h).1

theorem apply_reductionSampleSize_lt {t δ : ℕ → ℝ} {k : ℕ}
    (h : ∃ n : ℕ, 1 ≤ n ∧ t n < δ k / 2) :
    t (reductionSampleSize t δ k) < δ k / 2 := by
  classical
  exact (Nat.sInf_mem (s := {n : ℕ | 1 ≤ n ∧ t n < δ k / 2}) h).2

theorem le_apply_of_lt_reductionSampleSize {t δ : ℕ → ℝ} {k m : ℕ}
    (hm1 : 1 ≤ m) (hmk : m < reductionSampleSize t δ k) :
    δ k / 2 ≤ t m := by
  by_contra hlt
  push Not at hlt
  have hle : reductionSampleSize t δ k ≤ m := Nat.sInf_le ⟨hm1, hlt⟩
  omega

/-- When `δ` is antitone (and threshold sets are nonempty), `reductionSampleSize t δ` is
monotone nondecreasing. -/
theorem monotone_reductionSampleSize {t δ : ℕ → ℝ} (hδ : Antitone δ)
    (hex : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ t n < δ k / 2) :
    Monotone (reductionSampleSize t δ) := by
  intro j k hjk
  classical
  have hmem := Nat.sInf_mem (s := {n : ℕ | 1 ≤ n ∧ t n < δ k / 2}) (hex k)
  refine Nat.sInf_le ⟨hmem.1, hmem.2.trans_le ?_⟩
  have := hδ hjk
  linarith

section ApproxProj

private lemma exists_approxSeqIndex (f : (ℕ → Bool) → ℝ) (u : ℕ → (ℕ → Bool))
    (hu : ∀ v : ℕ → Bool, ∀ δ > 0, ∃ m : ℕ, |f (u m) - f v| < δ)
    {ε : ℝ} (hε : 0 < ε) (ϑ : ℝ) :
    ∃ m : ℕ, |ϑ - f (u m)| < (⨅ v : ℕ → Bool, |ϑ - f v|) + ε := by
  have hne : Nonempty (ℕ → Bool) := ⟨fun _ ↦ false⟩
  obtain ⟨v, hv⟩ := exists_lt_of_ciInf_lt (f := fun v : ℕ → Bool ↦ |ϑ - f v|)
    (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨m, hm⟩ := hu v (ε / 2) (half_pos hε)
  refine ⟨m, ?_⟩
  calc |ϑ - f (u m)|
      = |(ϑ - f v) + (f v - f (u m))| := by ring_nf
    _ ≤ |ϑ - f v| + |f v - f (u m)| := abs_add_le _ _
    _ = |ϑ - f v| + |f (u m) - f v| := by rw [abs_sub_comm (f v) (f (u m))]
    _ < ((⨅ w : ℕ → Bool, |ϑ - f w|) + ε / 2) + ε / 2 := add_lt_add hv hm
    _ = (⨅ w : ℕ → Bool, |ϑ - f w|) + ε := by ring

private noncomputable def approxSeqIndex (f : (ℕ → Bool) → ℝ) (u : ℕ → (ℕ → Bool))
    (hu : ∀ v : ℕ → Bool, ∀ δ > 0, ∃ m : ℕ, |f (u m) - f v| < δ)
    (ε : ℝ) (hε : 0 < ε) (ϑ : ℝ) : ℕ := by
  classical
  exact Nat.find (exists_approxSeqIndex f u hu hε ϑ)

private lemma approxSeqIndex_spec (f : (ℕ → Bool) → ℝ) (u : ℕ → (ℕ → Bool))
    (hu : ∀ v : ℕ → Bool, ∀ δ > 0, ∃ m : ℕ, |f (u m) - f v| < δ)
    (ε : ℝ) (hε : 0 < ε) (ϑ : ℝ) :
    |ϑ - f (u (approxSeqIndex f u hu ε hε ϑ))| < (⨅ v : ℕ → Bool, |ϑ - f v|) + ε := by
  classical
  exact Nat.find_spec (exists_approxSeqIndex f u hu hε ϑ)

private lemma approxSeqIndex_min (f : (ℕ → Bool) → ℝ) (u : ℕ → (ℕ → Bool))
    (hu : ∀ v : ℕ → Bool, ∀ δ > 0, ∃ m : ℕ, |f (u m) - f v| < δ)
    (ε : ℝ) (hε : 0 < ε) (ϑ : ℝ) {j : ℕ} (hj : j < approxSeqIndex f u hu ε hε ϑ) :
    ¬ |ϑ - f (u j)| < (⨅ v : ℕ → Bool, |ϑ - f v|) + ε := by
  classical
  exact Nat.find_min (exists_approxSeqIndex f u hu hε ϑ) hj

private lemma approxSeqIndex_le (f : (ℕ → Bool) → ℝ) (u : ℕ → (ℕ → Bool))
    (hu : ∀ v : ℕ → Bool, ∀ δ > 0, ∃ m : ℕ, |f (u m) - f v| < δ)
    (ε : ℝ) (hε : 0 < ε) (ϑ : ℝ) {m : ℕ}
    (hm : |ϑ - f (u m)| < (⨅ v : ℕ → Bool, |ϑ - f v|) + ε) :
    approxSeqIndex f u hu ε hε ϑ ≤ m := by
  classical
  exact Nat.find_le hm

private lemma continuous_iInf_abs_sub (f : (ℕ → Bool) → ℝ) :
    Continuous (fun ϑ : ℝ ↦ ⨅ v : ℕ → Bool, |ϑ - f v|) := by
  refine continuous_iff_continuousAt.mpr fun ϑ₀ ↦ Metric.continuousAt_iff.mpr fun δ hδ ↦ ?_
  refine ⟨δ, hδ, fun {ϑ} hϑ ↦ ?_⟩
  rw [Real.dist_eq] at hϑ ⊢
  have hbdd : ∀ x : ℝ, BddBelow (Set.range fun v : ℕ → Bool ↦ |x - f v|) :=
    fun x ↦ ⟨0, by rintro _ ⟨v, rfl⟩; positivity⟩
  have h1 : (⨅ v, |ϑ - f v|) - (⨅ v, |ϑ₀ - f v|) ≤ |ϑ - ϑ₀| := by
    have hle : (⨅ v, |ϑ - f v|) - |ϑ - ϑ₀| ≤ ⨅ v, |ϑ₀ - f v| := by
      refine le_ciInf fun v ↦ ?_
      have hv := ciInf_le (hbdd ϑ) v
      have htri : |ϑ - f v| ≤ |ϑ - ϑ₀| + |ϑ₀ - f v| := by
        calc |ϑ - f v| = |(ϑ - ϑ₀) + (ϑ₀ - f v)| := by ring_nf
          _ ≤ |ϑ - ϑ₀| + |ϑ₀ - f v| := abs_add_le _ _
      linarith
    linarith
  have h2 : (⨅ v, |ϑ₀ - f v|) - (⨅ v, |ϑ - f v|) ≤ |ϑ - ϑ₀| := by
    have hle : (⨅ v, |ϑ₀ - f v|) - |ϑ - ϑ₀| ≤ ⨅ v, |ϑ - f v| := by
      refine le_ciInf fun v ↦ ?_
      have hv := ciInf_le (hbdd ϑ₀) v
      have htri : |ϑ₀ - f v| ≤ |ϑ - ϑ₀| + |ϑ - f v| := by
        calc |ϑ₀ - f v| = |(ϑ₀ - ϑ) + (ϑ - f v)| := by ring_nf
          _ ≤ |ϑ₀ - ϑ| + |ϑ - f v| := abs_add_le _ _
          _ = |ϑ - ϑ₀| + |ϑ - f v| := by rw [abs_sub_comm]
      linarith
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma measurable_approxBit (f : (ℕ → Bool) → ℝ) (u : ℕ → (ℕ → Bool))
    (hu : ∀ v : ℕ → Bool, ∀ δ > 0, ∃ m : ℕ, |f (u m) - f v| < δ)
    (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    Measurable (fun ϑ : ℝ ↦ u (approxSeqIndex f u hu ε hε ϑ) k) := by
  let B : ℕ → Set ℝ := fun m ↦ {ϑ : ℝ | |ϑ - f (u m)| < (⨅ v : ℕ → Bool, |ϑ - f v|) + ε}
  have hB_open : ∀ m : ℕ, IsOpen (B m) := fun m ↦ by
    refine isOpen_lt ?_ ((continuous_iInf_abs_sub f).add continuous_const)
    exact (continuous_id.sub continuous_const).abs
  have hB_meas : ∀ m : ℕ, MeasurableSet (B m) := fun m ↦ (hB_open m).measurableSet
  have hpre : ∀ b : Bool,
      (fun ϑ : ℝ ↦ u (approxSeqIndex f u hu ε hε ϑ) k) ⁻¹' {b} =
        ⋃ m : {m : ℕ // u m k = b}, B m.1 ∩ ⋂ j < m.1, (B j)ᶜ := by
    intro b
    ext ϑ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · intro h
      refine ⟨⟨approxSeqIndex f u hu ε hε ϑ, h⟩, ?_, ?_⟩
      · exact approxSeqIndex_spec f u hu ε hε ϑ
      · intro j hj
        exact approxSeqIndex_min f u hu ε hε ϑ hj
    · rintro ⟨⟨m, hm⟩, hBm, hmin⟩
      have hle : approxSeqIndex f u hu ε hε ϑ ≤ m := approxSeqIndex_le f u hu ε hε ϑ hBm
      have hge : m ≤ approxSeqIndex f u hu ε hε ϑ := by
        by_contra hlt
        push Not at hlt
        exact hmin (approxSeqIndex f u hu ε hε ϑ) hlt (approxSeqIndex_spec f u hu ε hε ϑ)
      have heq : approxSeqIndex f u hu ε hε ϑ = m := le_antisymm hle hge
      simpa [heq] using hm
  intro s _
  rw [show (fun ϑ ↦ u (approxSeqIndex f u hu ε hε ϑ) k) ⁻¹' s =
      ⋃ b ∈ s, (fun ϑ ↦ u (approxSeqIndex f u hu ε hε ϑ) k) ⁻¹' {b} by
    ext ϑ; simp]
  refine MeasurableSet.biUnion (Set.toFinite s).countable fun b _ ↦ ?_
  rw [hpre b]
  refine MeasurableSet.iUnion fun m ↦ (hB_meas m.1).inter ?_
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hB_meas j).compl

end ApproxProj

/-- **Proposition 1**: Every `(α, t)` time-uniform estimator over a model
containing a binary-indexed subfamily `P` with parameter separation `δ` (and nonempty threshold
sets `∃ n ≥ 1, t n < δ k / 2`) yields a deterministic `(α, {n_k})` sequential test sequence with
`n_k = reductionSampleSize t δ k`. -/
theorem reduction_to_det_test {𝒳 : Type*} [MeasurableSpace 𝒳] {model : Set (Measure 𝒳)}
    {θ : Measure 𝒳 → ℝ} {α : ℝ} {t δ : ℕ → ℝ} {P : (ℕ → Bool) → Measure 𝒳}
    {θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ}
    (hP : ∀ v : ℕ → Bool, P v ∈ model)
    (hprob : ∀ v : ℕ → Bool, IsProbabilityMeasure (P v))
    (hsep : HasParameterSeparation P θ δ)
    (hest : IsTimeUniformEstimator model θ α t θHat)
    (hδ_ex : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ t n < δ k / 2) :
    ∃ V : (k : ℕ) → (Fin (reductionSampleSize t δ k) → 𝒳) → Bool,
      IsDetTimeUniformTest P α (reductionSampleSize t δ) V := by
  classical
  have ⟨hθ_meas, hθ_cov⟩ := isTimeUniformEstimator_iff.mp hest
  let f : (ℕ → Bool) → ℝ := fun v ↦ θ (P v)
  have hsep_range : TopologicalSpace.SeparableSpace (Set.range f) := inferInstance
  obtain ⟨D, hD_cnt, hD_dense⟩ := hsep_range.exists_countable_dense
  have hD_ne : D.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcl := hD_dense.closure_eq
    rw [hemp, closure_empty] at hcl
    have hx : (⟨f (fun _ ↦ false), ⟨_, rfl⟩⟩ : Set.range f) ∈ (Set.univ : Set (Set.range f)) :=
      Set.mem_univ _
    rw [← hcl] at hx
    exact hx
  obtain ⟨u0, hu0⟩ := hD_cnt.exists_eq_range hD_ne
  let u : ℕ → (ℕ → Bool) := fun m ↦ Classical.choose (u0 m).2
  have hu_eq : ∀ m : ℕ, f (u m) = (u0 m : ℝ) := fun m ↦ Classical.choose_spec (u0 m).2
  have hu : ∀ v : ℕ → Bool, ∀ ε > 0, ∃ m : ℕ, |f (u m) - f v| < ε := by
    intro v ε hε
    let y : Set.range f := ⟨f v, ⟨v, rfl⟩⟩
    obtain ⟨d, hdD, hd⟩ := Metric.mem_closure_iff.mp (hD_dense.closure_eq ▸ Set.mem_univ y) ε hε
    have hd_rng : d ∈ Set.range u0 := hu0 ▸ hdD
    obtain ⟨m, rfl⟩ := hd_rng
    refine ⟨m, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at hd
    simpa [y, hu_eq m, abs_sub_comm] using hd
  let ε : ℕ → ℝ := fun k ↦ (δ k - 2 * t (reductionSampleSize t δ k)) / 2
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by
    have hlt := apply_reductionSampleSize_lt (hδ_ex k)
    dsimp [ε]; linarith
  let vHat : (k : ℕ) → ℝ → (ℕ → Bool) := fun k ϑ ↦
    u (approxSeqIndex f u hu (ε k) (hε_pos k) ϑ)
  let V : (k : ℕ) → (Fin (reductionSampleSize t δ k) → 𝒳) → Bool := fun k x ↦
    vHat k (θHat (reductionSampleSize t δ k) x) k
  refine ⟨V, ?_⟩
  rw [isDetTimeUniformTest_iff]
  refine ⟨?_, ?_⟩
  · intro k
    exact (measurable_approxBit f u hu (ε k) (hε_pos k) k).comp
      (hθ_meas (reductionSampleSize t δ k))
  · intro v
    have : IsProbabilityMeasure (P v) := hprob v
    let n : ℕ → ℕ := reductionSampleSize t δ
    let E : Set (ℕ → 𝒳) :=
      {ω : ℕ → 𝒳 | ∀ m : ℕ, 1 ≤ m → |θHat m (fun i : Fin m ↦ ω i) - θ (P v)| ≤ t m}
    have hE_sub : E ⊆ {ω : ℕ → 𝒳 | ∀ k : ℕ, V k (fun i : Fin (n k) ↦ ω i) = v k} := by
      intro ω hω k
      have hn1 : 1 ≤ n k := one_le_reductionSampleSize (hδ_ex k)
      have htn : t (n k) < δ k / 2 := apply_reductionSampleSize_lt (hδ_ex k)
      have hωk : |θHat (n k) (fun i : Fin (n k) ↦ ω i) - θ (P v)| ≤ t (n k) := hω (n k) hn1
      let ϑ : ℝ := θHat (n k) (fun i : Fin (n k) ↦ ω i)
      let w : ℕ → Bool := vHat k ϑ
      have hbdd : BddBelow (Set.range fun z : ℕ → Bool ↦ |ϑ - f z|) :=
        ⟨0, by rintro _ ⟨z, rfl⟩; positivity⟩
      have hinf_le : (⨅ z : ℕ → Bool, |ϑ - f z|) ≤ t (n k) :=
        (ciInf_le hbdd v).trans hωk
      have hw_lt : |ϑ - f w| < (⨅ z : ℕ → Bool, |ϑ - f z|) + ε k :=
        approxSeqIndex_spec f u hu (ε k) (hε_pos k) ϑ
      have hdist_lt : |f w - f v| < δ k := by
        calc |f w - f v|
            = |(f w - ϑ) + (ϑ - f v)| := by
              rw [show f w - f v = (f w - ϑ) + (ϑ - f v) by ring]
          _ ≤ |f w - ϑ| + |ϑ - f v| := abs_add_le _ _
          _ = |ϑ - f w| + |ϑ - f v| := by rw [abs_sub_comm ϑ (f w)]
          _ < ((⨅ z : ℕ → Bool, |ϑ - f z|) + ε k) + t (n k) := add_lt_add_of_lt_of_le hw_lt hωk
          _ ≤ (t (n k) + ε k) + t (n k) := by linarith
          _ = (δ k / 2) + t (n k) := by dsimp [ε, n]; ring
          _ < δ k := by linarith
      have hpre_eq : ∀ i : Fin (k + 1), w i = v i := by
        by_contra hne
        push Not at hne
        have hsep_k : δ k ≤ |f w - f v| :=
          (hasParameterSeparation_iff.mp hsep) k w v hne
        linarith
      exact hpre_eq (Fin.last k)
    refine (hθ_cov (P v) (hP v)).trans (measureReal_mono hE_sub (measure_ne_top _ _))

/-- Randomized form of Proposition 1. -/
theorem reduction_to_test {𝒳 : Type*} [MeasurableSpace 𝒳] {model : Set (Measure 𝒳)}
    {θ : Measure 𝒳 → ℝ} {α : ℝ} {t δ : ℕ → ℝ} {P : (ℕ → Bool) → Measure 𝒳}
    {θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ}
    (hP : ∀ v : ℕ → Bool, P v ∈ model)
    (hprob : ∀ v : ℕ → Bool, IsProbabilityMeasure (P v))
    (hsep : HasParameterSeparation P θ δ)
    (hest : IsTimeUniformEstimator model θ α t θHat)
    (hδ_ex : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ t n < δ k / 2) :
    ∃ V : (k : ℕ) → (Fin (reductionSampleSize t δ k) → 𝒳) → (ℕ → ℝ) → Bool,
      IsTimeUniformTest P α (reductionSampleSize t δ) V := by
  obtain ⟨Vdet, hV⟩ := reduction_to_det_test hP hprob hsep hest hδ_ex
  have ⟨hV_meas, hV_cov⟩ := isDetTimeUniformTest_iff.mp hV
  refine ⟨fun k x _ ↦ Vdet k x, ?_⟩
  rw [isTimeUniformTest_iff]
  refine ⟨fun k ↦ (hV_meas k).comp measurable_fst, fun v ↦ ?_⟩
  have : IsProbabilityMeasure (P v) := hprob v
  let S : Set (ℕ → 𝒳) :=
    {ω : ℕ → 𝒳 | ∀ k : ℕ, Vdet k (fun i : Fin (reductionSampleSize t δ k) ↦ ω i) = v k}
  have hprod : {p : (ℕ → 𝒳) × (ℕ → ℝ) |
      ∀ k : ℕ, Vdet k (fun i : Fin (reductionSampleSize t δ k) ↦ p.1 i) = v k} =
      S ×ˢ Set.univ := by
    ext ⟨ω, u⟩; simp [S]
  rw [hprod]
  simpa [Measure.real, Measure.prod_prod, S] using hV_cov v

end Papers.arxiv_2402_08794
