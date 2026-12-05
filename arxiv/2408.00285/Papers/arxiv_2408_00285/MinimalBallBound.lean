module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Liang, Xiankun Ren, Wenxiang Sun,
   Edson Vargas, "On the phenomenon of topological chaos and statistical triviality",
   arXiv:2408.00285, https://arxiv.org/abs/2408.00285, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129229. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Torus.KroneckerClosure
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Ball Measure Lower Bounds, Aperiodicity, and Minimal Smooth Torus Translations

This module establishes three foundational dynamical pillars for `arXiv:2408.00285` inside
`Papers.«arxiv-2408.00285»`:

1. **Uniform positive lower bounds on ball measures for minimal homeomorphisms**: on any compact
   nonempty metric space `M` with its Borel $\sigma$-algebra and any minimal homeomorphism
   `f : M ≃ₜ M`, for every radius $\varepsilon > 0$ there exists a strictly positive natural number
   $L \in \mathbb{N}$ ($0 < L$) such that for every `f`-invariant Borel probability measure $\mu$
   and every $x \in M$, both $(1 : \mathbb{R}) / L \le \mu.\mathrm{real}(B(x, \varepsilon))$ and
   $(1 : \mathbb{R}_{\ge 0}^\infty) / L \le \mu(B(x, \varepsilon))$ hold uniformly in $\mu$ and $x$.
2. **Aperiodicity and non-atomicity of invariant finite measures**: on any infinite Hausdorff
   topological space `M`, a minimal homeomorphism `f : M ≃ₜ M` has no nonzero integer periodic
   points (`∀ x n, n ≠ 0 → (f ^ n) x ≠ x`), empty `Function.periodicPts`, and forces every
   `f`-invariant finite measure on `[MeasurableSingletonClass M]` to be non-atomic
   (`MeasureTheory.NullSingletonClass μ`).
3. **Minimal smooth and analytic translations on `UnitAddTorus (Fin d)`**: using transcendence of
   Liouville's constant `liouvilleNumber 2` over $\mathbb{Z}$, the frequency vector
   `liouvilleFreq d` with coordinates $(\mathrm{liouvilleNumber}\,2)^{i+1}$ satisfies
   `UnitAddTorus.IsNonResonantModZ` in every dimension $d \in \mathbb{N}$. The induced $C^n$
   ($n \in \mathbb{N}_\infty^\omega$, defaulting to $\infty$) translation diffeomorphism
   `liouvilleTranslationDiffeomorph d n` on `UnitAddTorus (Fin d)` is minimal for both
   $\mathbb{N}$-orbits and $\mathbb{Z}$-orbits, and preserves and acts ergodically with respect to
   Haar probability `volume`, providing an explicit compact connected smooth 4-manifold witness on
   `UnitAddTorus (Fin 4)`.

## Main declarations

All declarations reside in `Papers.«arxiv-2408.00285»`:

- `homeomorph_pow_apply`, `dense_range_zpow_of_pow`, `dense_range_zpow_of_iterate`,
  `dense_zpow_orbit_of_pow`, `dense_zpow_orbit_of_iterate`,
  `exists_finset_preimage_iUnion_eq_univ_of_minimal`
- `exists_pos_nat_ball_measure_ge_of_minimal`, `exists_pos_nat_ball_measure_ge_of_minimal_pow`,
  `minimalBallDenominator`, `minimalBallDenominator_def`, `minimalBallDenominator_pos`,
  `one_div_minimalBallDenominator_le_measureReal_ball`,
  `one_div_minimalBallDenominator_le_toReal_ball`, `one_div_minimalBallDenominator_le_measure_ball`,
  `exists_pos_nat_ball_toReal_ge_of_minimal_ergodic`,
  `exists_pos_nat_ball_measureReal_ge_of_minimal_ergodic`
- `zpow_apply_ne_self_of_minimal`, `pow_apply_ne_self_of_minimal`, `iterate_ne_self_of_minimal`,
  `periodicPts_eq_empty_of_minimal`, `fixedPoints_eq_empty_of_minimal`
- `nullSingletonClass_of_minimal_homeomorph`, `measure_singleton_eq_zero_of_minimal_homeomorph`,
  `nullSingletonClass_of_minimal_ergodic`
- `isNonResonantModZ_pow_succ_of_transcendental`, `liouvilleFreq`, `liouvilleFreq_def`,
  `liouvilleFreq_apply`, `isNonResonantModZ_liouvilleFreq`
- `translationDiffeomorph`, `translationDiffeomorph_def`, `translationDiffeomorph_apply`,
  `translationDiffeomorph_symm_apply`, `translationDiffeomorph_pow_apply`,
  `translationDiffeomorph_zpow_apply`
- `liouvilleTranslationDiffeomorph`, `liouvilleTranslationDiffeomorph_def`,
  `liouvilleTranslationDiffeomorph_apply`, `liouvilleTranslationDiffeomorph_symm_apply`,
  `liouvilleTranslationDiffeomorph_pow_apply`, `liouvilleTranslationDiffeomorph_zpow_apply`,
  `dense_range_pow_liouvilleTranslationDiffeomorph`,
  `dense_range_zpow_liouvilleTranslationDiffeomorph`,
  `dense_range_pow_toHomeomorph_liouvilleTranslationDiffeomorph`,
  `dense_range_zpow_toHomeomorph_liouvilleTranslationDiffeomorph`,
  `measurePreserving_liouvilleTranslationDiffeomorph_volume`,
  `ergodic_liouvilleTranslationDiffeomorph_volume`
- `unitAddTorus_infinite_of_pos`, `unitAddTorus_connectedSpace_fin`,
  `unitAddTorus_compactSpace_fin_four`, `unitAddTorus_connectedSpace_fin_four`,
  `unitAddTorus_infinite_fin_four`, `unitAddTorus_t2Space_fin_four`,
  `unitAddTorus_secondCountableTopology_fin_four`,
  `exists_pos_nat_ball_measure_ge_liouvilleTranslationDiffeomorph_fin_four`,
  `nullSingletonClass_of_invariant_liouvilleTranslationDiffeomorph_fin_four`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.00285`):

- `\label{lenth}` (`main.tex` lines 475–482 and uniform-in-measure application on lines 533–537):
  `exists_pos_nat_ball_measure_ge_of_minimal`, `minimalBallDenominator`,
  `one_div_minimalBallDenominator_le_measureReal_ball`,
  `one_div_minimalBallDenominator_le_measure_ball`,
  `exists_pos_nat_ball_toReal_ge_of_minimal_ergodic`.
- Section 3 Step 1 (`main.tex` lines 442–460, minimal smooth 4-manifold diffeomorphism and
  aperiodicity / non-atomicity of invariant probability measures):
  `zpow_apply_ne_self_of_minimal`, `nullSingletonClass_of_minimal_homeomorph`, `liouvilleFreq`,
  `isNonResonantModZ_liouvilleFreq`, `liouvilleTranslationDiffeomorph`,
  `dense_range_zpow_liouvilleTranslationDiffeomorph`,
  `ergodic_liouvilleTranslationDiffeomorph_volume`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_00285

open MeasureTheory Set Filter UnitAddTorus
open scoped ENNReal Manifold ContDiff Topology

section OrbitBridges

variable {M : Type*} [TopologicalSpace M]

/-- Evaluating the `n`-th group power of a self-homeomorphism agrees with iterating `⇑f`. -/
theorem homeomorph_pow_apply (f : M ≃ₜ M) (n : ℕ) (x : M) : (f ^ n) x = (⇑f)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Homeomorph.mul_apply, ih, Function.iterate_succ_apply']

/-- If the forward `ℕ`-orbit of `x` under a self-homeomorphism `f` is dense, then its two-sided
`ℤ`-orbit is also dense. -/
theorem dense_range_zpow_of_pow (f : M ≃ₜ M) {x : M}
    (hx : Dense (Set.range fun n : ℕ ↦ (f ^ n) x)) :
    Dense (Set.range fun n : ℤ ↦ (f ^ n) x) :=
  Dense.mono (Set.range_subset_iff.mpr fun n : ℕ ↦ ⟨(n : ℤ), by simp⟩) hx

/-- If the forward iterate orbit `n ↦ (⇑f)^[n] x` of `x` under `f : M ≃ₜ M` is dense, then its
two-sided `ℤ`-orbit is also dense. -/
theorem dense_range_zpow_of_iterate (f : M ≃ₜ M) {x : M}
    (hx : Dense (Set.range fun n : ℕ ↦ (⇑f)^[n] x)) :
    Dense (Set.range fun n : ℤ ↦ (f ^ n) x) := by
  refine dense_range_zpow_of_pow f ?_
  simpa only [homeomorph_pow_apply] using hx

/-- Forward-orbit minimality (`ℕ`-powers) of a self-homeomorphism implies two-sided `ℤ`-orbit
minimality. -/
theorem dense_zpow_orbit_of_pow {f : M ≃ₜ M}
    (hf : ∀ x : M, Dense (Set.range fun n : ℕ ↦ (f ^ n) x)) (x : M) :
    Dense (Set.range fun n : ℤ ↦ (f ^ n) x) :=
  dense_range_zpow_of_pow f (hf x)

/-- Forward-orbit minimality (`Function.iterate`) of a self-homeomorphism implies two-sided
`ℤ`-orbit minimality. -/
theorem dense_zpow_orbit_of_iterate {f : M ≃ₜ M}
    (hf : ∀ x : M, Dense (Set.range fun n : ℕ ↦ (⇑f)^[n] x)) (x : M) :
    Dense (Set.range fun n : ℤ ↦ (f ^ n) x) :=
  dense_range_zpow_of_iterate f (hf x)

end OrbitBridges

section CompactMinimalCover

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]

/-- On a compact space `M`, if `f : M ≃ₜ M` has dense `ℤ`-orbits, then every nonempty open set `U`
admits a nonempty finite set `F : Finset ℤ` of iterates whose preimages cover `M`. -/
theorem exists_finset_preimage_iUnion_eq_univ_of_minimal (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℤ ↦ (f ^ n) x)) {U : Set M} (hUo : IsOpen U)
    (hUne : U.Nonempty) :
    ∃ F : Finset ℤ, F.Nonempty ∧ (⋃ n ∈ F, ⇑(f ^ n) ⁻¹' U) = Set.univ := by
  have hcov : Set.univ ⊆ ⋃ n : ℤ, ⇑(f ^ n) ⁻¹' U := fun y _ ↦ by
    obtain ⟨_, ⟨hU, n, rfl⟩⟩ := dense_iff_inter_open.mp (hf y) U hUo hUne
    exact Set.mem_iUnion.mpr ⟨n, hU⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun n : ℤ ↦ ⇑(f ^ n) ⁻¹' U)
    (fun n ↦ hUo.preimage (f ^ n).continuous) hcov
  have hEq : (⋃ n ∈ F, ⇑(f ^ n) ⁻¹' U) = Set.univ := Set.Subset.antisymm (Set.subset_univ _) hF
  rcases hUne with ⟨z₀, hz₀⟩
  have hz₀_mem : z₀ ∈ ⋃ n ∈ F, ⇑(f ^ n) ⁻¹' U := hEq.symm ▸ Set.mem_univ z₀
  obtain ⟨n₀, hn₀, -⟩ := Set.mem_iUnion₂.mp hz₀_mem
  exact ⟨F, ⟨n₀, hn₀⟩, hEq⟩

end CompactMinimalCover

section MinimalBallBound

private lemma measurePreserving_homeomorph_symm {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] {f : M ≃ₜ M} {μ : Measure M}
    (hμ : MeasurePreserving f μ μ) :
    MeasurePreserving f.symm μ μ := by
  refine ⟨f.symm.continuous.measurable, ?_⟩
  conv_lhs => rw [← hμ.map_eq]
  rw [Measure.map_map f.symm.continuous.measurable f.continuous.measurable,
    f.symm_comp_self, Measure.map_id]

private lemma measurePreserving_homeomorph_pow {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] {f : M ≃ₜ M} {μ : Measure M}
    (hμ : MeasurePreserving f μ μ) (n : ℕ) :
    MeasurePreserving (f ^ n) μ μ := by
  induction n with
  | zero => exact MeasurePreserving.id μ
  | succ n ih => rw [pow_succ']; exact hμ.comp ih

private lemma measurePreserving_homeomorph_zpow {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] {f : M ≃ₜ M} {μ : Measure M}
    (hμ : MeasurePreserving f μ μ) :
    ∀ n : ℤ, MeasurePreserving (f ^ n) μ μ
  | (k : ℕ) => by simpa only [zpow_natCast] using measurePreserving_homeomorph_pow hμ k
  | .negSucc k => by
    have hinv : f ^ Int.negSucc k = (f⁻¹) ^ (k + 1) := by rw [zpow_negSucc, inv_pow]
    rw [hinv]
    exact measurePreserving_homeomorph_pow (measurePreserving_homeomorph_symm hμ) (k + 1)

private lemma one_le_card_mul_measure_of_preimage_cover {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] {f : M ≃ₜ M} {U : Set M} (hUo : IsOpen U)
    {F : Finset ℤ} (hF_cov : (⋃ n ∈ F, ⇑(f ^ n) ⁻¹' U) = Set.univ)
    {μ : Measure M} [IsProbabilityMeasure μ] (hμ : MeasurePreserving f μ μ) :
    (1 : ℝ≥0∞) ≤ (F.card : ℝ≥0∞) * μ U := by
  calc
    (1 : ℝ≥0∞) = μ Set.univ := (measure_univ (μ := μ)).symm
    _ = μ (⋃ n ∈ F, ⇑(f ^ n) ⁻¹' U) := by rw [hF_cov]
    _ ≤ ∑ n ∈ F, μ (⇑(f ^ n) ⁻¹' U) := measure_biUnion_finset_le F _
    _ = ∑ _n ∈ F, μ U := Finset.sum_congr rfl fun n _ ↦
        (measurePreserving_homeomorph_zpow hμ n).measure_preimage
          hUo.measurableSet.nullMeasurableSet
    _ = (F.card : ℝ≥0∞) * μ U := by simp

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M]

/-- On a compact nonempty metric space `M`, for any minimal homeomorphism `f : M ≃ₜ M` and any
radius `ε > 0`, there exists a positive integer `L > 0` depending only on `(M, f, ε)` such that
for every `f`-invariant Borel probability measure `μ` and every `x : M`, both
`(1 : ℝ) / L ≤ μ.real (Metric.ball x ε)` and `(1 : ℝ≥0∞) / L ≤ μ (Metric.ball x ε)` hold. -/
theorem exists_pos_nat_ball_measure_ge_of_minimal (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℤ ↦ (f ^ n) x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ (μ : Measure M) [IsProbabilityMeasure μ],
      MeasurePreserving f μ μ → ∀ x : M,
        (1 : ℝ) / (L : ℝ) ≤ μ.real (Metric.ball x ε) ∧
          (1 : ℝ≥0∞) / (L : ℝ≥0∞) ≤ μ (Metric.ball x ε) := by
  classical
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun z : M ↦ Metric.ball z (ε / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hε2⟩)
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨z₀, hz₀_s, -⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ x₀))
  have hs_ne : s.Nonempty := ⟨z₀, hz₀_s⟩
  have hF_ex : ∀ z : M, ∃ F : Finset ℤ, F.Nonempty ∧
      (⋃ n ∈ F, ⇑(f ^ n) ⁻¹' Metric.ball z (ε / 2)) = Set.univ := fun z ↦
    exists_finset_preimage_iUnion_eq_univ_of_minimal f hf Metric.isOpen_ball
      (Metric.nonempty_ball.mpr hε2)
  choose F hF_ne hF_cov using hF_ex
  let L : ℕ := s.sup' hs_ne fun z ↦ (F z).card
  have hL_pos : 0 < L :=
    (Finset.card_pos.mpr (hF_ne z₀)).trans_le (Finset.le_sup' (fun z ↦ (F z).card) hz₀_s)
  refine ⟨L, hL_pos, fun μ _ hμ x ↦ ?_⟩
  obtain ⟨z, hz_s, hxz⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ x))
  have hsub : Metric.ball z (ε / 2) ⊆ Metric.ball x ε := fun y hy ↦ by
    rw [Metric.mem_ball] at hy hxz ⊢
    calc
      dist y x ≤ dist y z + dist z x := dist_triangle y z x
      _ = dist y z + dist x z := by rw [dist_comm z x]
      _ < ε / 2 + ε / 2 := add_lt_add hy hxz
      _ = ε := add_halves ε
  have hcard_le : (F z).card ≤ L := Finset.le_sup' (fun w ↦ (F w).card) hz_s
  have h1_le : (1 : ℝ≥0∞) ≤ (L : ℝ≥0∞) * μ (Metric.ball x ε) :=
    (one_le_card_mul_measure_of_preimage_cover Metric.isOpen_ball (hF_cov z) hμ).trans
      (mul_le_mul' (Nat.cast_le.mpr hcard_le) (measure_mono hsub))
  have hL_ne0 : (L : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  have hL_top : (L : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top L
  have henn : (1 : ℝ≥0∞) / (L : ℝ≥0∞) ≤ μ (Metric.ball x ε) := by
    rw [ENNReal.div_le_iff_le_mul (.inl hL_ne0) (.inl hL_top), mul_comm]
    exact h1_le
  have hreal : (1 : ℝ) / (L : ℝ) ≤ μ.real (Metric.ball x ε) := by
    rw [measureReal_def]
    have hto := ENNReal.toReal_mono (measure_ne_top μ (Metric.ball x ε)) henn
    rwa [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast] at hto
  exact ⟨hreal, henn⟩

/-- Uniform-in-measure positive lower bound on ball measures under forward `ℕ`-orbit minimality. -/
theorem exists_pos_nat_ball_measure_ge_of_minimal_pow (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℕ ↦ (f ^ n) x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ (μ : Measure M) [IsProbabilityMeasure μ],
      MeasurePreserving f μ μ → ∀ x : M,
        (1 : ℝ) / (L : ℝ) ≤ μ.real (Metric.ball x ε) ∧
          (1 : ℝ≥0∞) / (L : ℝ≥0∞) ≤ μ (Metric.ball x ε) :=
  exists_pos_nat_ball_measure_ge_of_minimal f (dense_zpow_orbit_of_pow hf) hε

/-- Canonical positive denominator `L(ε) : ℕ` for a minimal homeomorphism `f : M ≃ₜ M` and radius
`ε > 0`, chosen uniformly over all `f`-invariant Borel probability measures on `M`. -/
def minimalBallDenominator (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℤ ↦ (f ^ n) x)) {ε : ℝ} (hε : 0 < ε) : ℕ :=
  (exists_pos_nat_ball_measure_ge_of_minimal f hf hε).choose

/-- Definitional formula for `minimalBallDenominator`. -/
theorem minimalBallDenominator_def (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℤ ↦ (f ^ n) x)) {ε : ℝ} (hε : 0 < ε) :
    minimalBallDenominator f hf hε =
      (exists_pos_nat_ball_measure_ge_of_minimal f hf hε).choose := by rfl

/-- `minimalBallDenominator` is strictly positive (`0 < L`), guarding `1 / L` away from division
by zero. -/
theorem minimalBallDenominator_pos (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℤ ↦ (f ^ n) x)) {ε : ℝ} (hε : 0 < ε) :
    0 < minimalBallDenominator f hf hε :=
  (exists_pos_nat_ball_measure_ge_of_minimal f hf hε).choose_spec.1

/-- For every `f`-invariant Borel probability measure `μ` and every `x : M`,
`1 / minimalBallDenominator f hf hε ≤ μ.real (Metric.ball x ε)`. -/
theorem one_div_minimalBallDenominator_le_measureReal_ball (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℤ ↦ (f ^ n) x)) {ε : ℝ} (hε : 0 < ε)
    {μ : Measure M} [IsProbabilityMeasure μ] (hμ : MeasurePreserving f μ μ) (x : M) :
    (1 : ℝ) / (minimalBallDenominator f hf hε : ℝ) ≤ μ.real (Metric.ball x ε) :=
  ((exists_pos_nat_ball_measure_ge_of_minimal f hf hε).choose_spec.2 μ hμ x).1

/-- For every `f`-invariant Borel probability measure `μ` and every `x : M`,
`1 / minimalBallDenominator f hf hε ≤ (μ (Metric.ball x ε)).toReal`. -/
theorem one_div_minimalBallDenominator_le_toReal_ball (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℤ ↦ (f ^ n) x)) {ε : ℝ} (hε : 0 < ε)
    {μ : Measure M} [IsProbabilityMeasure μ] (hμ : MeasurePreserving f μ μ) (x : M) :
    (1 : ℝ) / (minimalBallDenominator f hf hε : ℝ) ≤ (μ (Metric.ball x ε)).toReal := by
  rw [← measureReal_def]
  exact one_div_minimalBallDenominator_le_measureReal_ball f hf hε hμ x

/-- For every `f`-invariant Borel probability measure `μ` and every `x : M`,
`1 / minimalBallDenominator f hf hε ≤ μ (Metric.ball x ε)` in `ℝ≥0∞`. -/
theorem one_div_minimalBallDenominator_le_measure_ball (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℤ ↦ (f ^ n) x)) {ε : ℝ} (hε : 0 < ε)
    {μ : Measure M} [IsProbabilityMeasure μ] (hμ : MeasurePreserving f μ μ) (x : M) :
    (1 : ℝ≥0∞) / (minimalBallDenominator f hf hε : ℝ≥0∞) ≤ μ (Metric.ball x ε) :=
  ((exists_pos_nat_ball_measure_ge_of_minimal f hf hε).choose_spec.2 μ hμ x).2

end MinimalBallBound

section ErgodicBallBound

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Positive lower bound on open-ball measures (in `.toReal` form) for an ergodic Borel probability
measure `μ` of a minimal homeomorphism `f : M ≃ₜ M` on a compact metric space `M`. -/
theorem exists_pos_nat_ball_toReal_ge_of_minimal_ergodic (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℤ ↦ (f ^ n) x)) {μ : Measure M}
    [IsProbabilityMeasure μ] (hμ : Ergodic f μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ x : M, (1 : ℝ) / (L : ℝ) ≤ (μ (Metric.ball x ε)).toReal := by
  have : Nonempty M := nonempty_of_isProbabilityMeasure μ
  obtain ⟨L, hL, hbound⟩ := exists_pos_nat_ball_measure_ge_of_minimal f hf hε
  refine ⟨L, hL, fun x ↦ ?_⟩
  rw [← measureReal_def]
  exact (hbound μ hμ.toMeasurePreserving x).1

/-- Positive lower bound on open-ball measures (in `μ.real` form) for an ergodic Borel probability
measure `μ` of a minimal homeomorphism `f : M ≃ₜ M` on a compact metric space `M`. -/
theorem exists_pos_nat_ball_measureReal_ge_of_minimal_ergodic (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℤ ↦ (f ^ n) x)) {μ : Measure M}
    [IsProbabilityMeasure μ] (hμ : Ergodic f μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ x : M, (1 : ℝ) / (L : ℝ) ≤ μ.real (Metric.ball x ε) := by
  obtain ⟨L, hL, hbound⟩ := exists_pos_nat_ball_toReal_ge_of_minimal_ergodic f hf hμ hε
  exact ⟨L, hL, fun x ↦ by rw [measureReal_def]; exact hbound x⟩

end ErgodicBallBound

section Aperiodicity

private lemma zpow_apply_eq_self_of_apply_eq_self {M : Type*} [TopologicalSpace M]
    (g : M ≃ₜ M) {x : M} (hx : g x = x) : ∀ q : ℤ, (g ^ q) x = x := by
  have hpow : ∀ k : ℕ, (g ^ k) x = x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Homeomorph.mul_apply, ih, hx]
  have hinv : g⁻¹ x = x := by
    calc
      g⁻¹ x = g⁻¹ (g x) := by rw [hx]
      _ = (g⁻¹ * g) x := rfl
      _ = x := by simp
  have hpow_inv : ∀ k : ℕ, ((g⁻¹) ^ k) x = x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Homeomorph.mul_apply, ih, hinv]
  intro q
  cases q with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow]
    exact hpow_inv (k + 1)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [Infinite M]

/-- On an infinite Hausdorff space `M`, a minimal homeomorphism `f : M ≃ₜ M` has no nonzero
integer periodic points: for every `x : M` and `n : ℤ` with `n ≠ 0`, `(f ^ n) x ≠ x`. -/
theorem zpow_apply_ne_self_of_minimal (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℤ ↦ (f ^ n) x)) (x : M) {n : ℤ} (hn : n ≠ 0) :
    (f ^ n) x ≠ x := by
  intro hfix
  let m : ℕ := n.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hn
  have hm_zpos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm_pos
  have hm_fix : (f ^ (m : ℤ)) x = x := by
    rcases Int.natAbs_eq n with h_eq | h_neg
    · rwa [← h_eq]
    · have hneg : n = -(m : ℤ) := h_neg
      rw [hneg, zpow_neg] at hfix
      calc
        (f ^ (m : ℤ)) x = (f ^ (m : ℤ)) ((f ^ (m : ℤ))⁻¹ x) := by rw [hfix]
        _ = ((f ^ (m : ℤ)) * (f ^ (m : ℤ))⁻¹) x := rfl
        _ = x := by simp
  have hsub : Set.range (fun k : ℤ ↦ (f ^ k) x) ⊆
      Set.range (fun j : Fin m ↦ (f ^ (j : ℤ)) x) := by
    rintro _ ⟨k, rfl⟩
    have hmod_nonneg : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k hm_zpos.ne'
    have hmod_lt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k hm_zpos
    let j : Fin m := ⟨(k % (m : ℤ)).toNat, by
      rw [← Int.ofNat_lt, Int.toNat_of_nonneg hmod_nonneg]
      exact hmod_lt⟩
    refine ⟨j, ?_⟩
    have hj_eq : (j : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    have hdiv : k = k % (m : ℤ) + (m : ℤ) * (k / (m : ℤ)) :=
      (Int.emod_add_mul_ediv k m).symm
    calc
      (f ^ (j : ℤ)) x = (f ^ (k % (m : ℤ))) x := by rw [hj_eq]
      _ = (f ^ (k % (m : ℤ))) (((f ^ (m : ℤ)) ^ (k / (m : ℤ))) x) := by
          rw [zpow_apply_eq_self_of_apply_eq_self (f ^ (m : ℤ)) hm_fix (k / (m : ℤ))]
      _ = (f ^ (k % (m : ℤ))) ((f ^ ((m : ℤ) * (k / (m : ℤ)))) x) := by rw [zpow_mul]
      _ = (f ^ (k % (m : ℤ) + (m : ℤ) * (k / (m : ℤ)))) x := by
          rw [zpow_add, Homeomorph.mul_apply]
      _ = (f ^ k) x := by rw [← hdiv]
  have hfin : (Set.range fun k : ℤ ↦ (f ^ k) x).Finite :=
    (Set.finite_range fun j : Fin m ↦ (f ^ (j : ℤ)) x).subset hsub
  have huniv_eq : (Set.univ : Set M) = Set.range fun k : ℤ ↦ (f ^ k) x := by
    rw [← (hf x).closure_eq, hfin.isClosed.closure_eq]
  exact Set.infinite_univ (huniv_eq ▸ hfin)

/-- On an infinite Hausdorff space `M`, a minimal homeomorphism `f : M ≃ₜ M` has no positive
natural-power periodic points. -/
theorem pow_apply_ne_self_of_minimal (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℤ ↦ (f ^ n) x)) (x : M) {n : ℕ} (hn : 0 < n) :
    (f ^ n) x ≠ x := by
  have hz : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa only [zpow_natCast] using zpow_apply_ne_self_of_minimal f hf x hz

/-- On an infinite Hausdorff space `M`, no point is fixed by any positive iterate `(⇑f)^[n]` of a
minimal homeomorphism `f : M ≃ₜ M`. -/
theorem iterate_ne_self_of_minimal (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℤ ↦ (f ^ n) x)) (x : M) {n : ℕ} (hn : 0 < n) :
    (⇑f)^[n] x ≠ x := by
  rw [← homeomorph_pow_apply]
  exact pow_apply_ne_self_of_minimal f hf x hn

/-- On an infinite Hausdorff space `M`, the set of periodic points of a minimal homeomorphism
`f : M ≃ₜ M` is empty. -/
theorem periodicPts_eq_empty_of_minimal (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℤ ↦ (f ^ n) x)) :
    Function.periodicPts ⇑f = ∅ := by
  ext x
  simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt,
    Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun n hn ↦ iterate_ne_self_of_minimal f hf x hn

/-- On an infinite Hausdorff space `M`, a minimal homeomorphism `f : M ≃ₜ M` has no fixed points. -/
theorem fixedPoints_eq_empty_of_minimal (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℤ ↦ (f ^ n) x)) :
    Function.fixedPoints ⇑f = ∅ := by
  ext x
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, Set.mem_empty_iff_false, iff_false]
  simpa only [pow_one] using pow_apply_ne_self_of_minimal f hf x Nat.one_pos

end Aperiodicity

section NonAtomicity

variable {M : Type*} [TopologicalSpace M] [T2Space M] [Infinite M]
  [MeasurableSpace M] [MeasurableSingletonClass M]

/-- Every finite measure `μ` preserved by a minimal homeomorphism `f : M ≃ₜ M` on an infinite
Hausdorff space `M` with measurable singletons is non-atomic (`NullSingletonClass μ`). In
particular, every `f`-invariant probability measure is non-atomic. -/
theorem nullSingletonClass_of_minimal_homeomorph (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℤ ↦ (f ^ n) x)) {μ : Measure M}
    [IsFiniteMeasure μ] (hμ : MeasurePreserving f μ μ) :
    NullSingletonClass μ where
  measure_singleton x := by
    by_contra hx0
    let y : ℕ → M := fun k ↦ (f ^ (-(k : ℤ))) x
    have hy_inj : Function.Injective y := by
      intro i j hij
      by_contra hne
      have hdiff : (i : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
      have hfix : (f ^ ((i : ℤ) - (j : ℤ))) x = x := by
        calc
          (f ^ ((i : ℤ) - (j : ℤ))) x
              = (f ^ ((i : ℤ) + -(j : ℤ))) x := by rw [sub_eq_add_neg]
          _ = (f ^ (i : ℤ)) (y j) := by rw [zpow_add, Homeomorph.mul_apply]
          _ = (f ^ (i : ℤ)) (y i) := by rw [hij]
          _ = (f ^ ((i : ℤ) + -(i : ℤ))) x := by rw [← Homeomorph.mul_apply, ← zpow_add]
          _ = x := by simp
      exact zpow_apply_ne_self_of_minimal f hf x hdiff hfix
    have hy_pre : ∀ k : ℕ, (⇑f)^[k] ⁻¹' ({x} : Set M) = {y k} := fun k ↦ by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ← homeomorph_pow_apply,
        ← zpow_natCast, y]
      constructor
      · intro hz
        calc
          z = (f ^ (-(k : ℤ)) * f ^ (k : ℤ)) z := by
              rw [← zpow_add, neg_add_cancel, zpow_zero]; rfl
          _ = (f ^ (-(k : ℤ))) ((f ^ (k : ℤ)) z) := rfl
          _ = (f ^ (-(k : ℤ))) x := by rw [hz]
      · rintro rfl
        calc
          (f ^ (k : ℤ)) ((f ^ (-(k : ℤ))) x)
              = (f ^ ((k : ℤ) + -(k : ℤ))) x := by rw [← Homeomorph.mul_apply, ← zpow_add]
          _ = x := by simp
    have hy_meas : ∀ k : ℕ, μ {y k} = μ {x} := fun k ↦ by
      rw [← hy_pre k]
      exact (hμ.iterate k).measure_preimage (measurableSet_singleton x).nullMeasurableSet
    have hc_pos : 0 < μ.real {x} := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos hx0 (measure_ne_top μ {x})
    obtain ⟨N, hN⟩ := exists_nat_gt (μ.real Set.univ / μ.real {x})
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
        (fun k : ℕ ↦ ({y k} : Set M)) := by
      intro i _ j _ hij
      exact Set.disjoint_singleton.mpr (hy_inj.ne hij)
    have hsum_le : (N : ℝ≥0∞) * μ {x} ≤ μ Set.univ := by
      calc
        (N : ℝ≥0∞) * μ {x} = ∑ _k ∈ Finset.range N, μ {x} := by simp
        _ = ∑ k ∈ Finset.range N, μ {y k} := Finset.sum_congr rfl fun k _ ↦ (hy_meas k).symm
        _ = μ (⋃ k ∈ Finset.range N, ({y k} : Set M)) :=
            (measure_biUnion_finset hdisj fun k _ ↦ measurableSet_singleton (y k)).symm
        _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
    have hreal_le : (N : ℝ) * μ.real {x} ≤ μ.real Set.univ := by
      rw [measureReal_def, measureReal_def]
      have hto := ENNReal.toReal_mono (measure_ne_top μ Set.univ) hsum_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hto
    have hlt : μ.real Set.univ < (N : ℝ) * μ.real {x} := (div_lt_iff₀ hc_pos).mp hN
    exact hlt.not_ge hreal_le

/-- Every singleton has measure zero under any `f`-invariant finite measure of a minimal
homeomorphism `f : M ≃ₜ M` on an infinite Hausdorff space `M` with measurable singletons. -/
theorem measure_singleton_eq_zero_of_minimal_homeomorph (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℤ ↦ (f ^ n) x)) {μ : Measure M}
    [IsFiniteMeasure μ] (hμ : MeasurePreserving f μ μ) (x : M) :
    μ {x} = 0 :=
  have : NullSingletonClass μ := nullSingletonClass_of_minimal_homeomorph f hf hμ
  measure_singleton x

/-- Every ergodic finite measure (in particular every ergodic probability measure) of a minimal
homeomorphism `f : M ≃ₜ M` on an infinite Hausdorff space `M` with measurable singletons is
non-atomic (`NullSingletonClass μ`). -/
theorem nullSingletonClass_of_minimal_ergodic (f : M ≃ₜ M)
    (hf : ∀ x : M, Dense (Set.range fun n : ℤ ↦ (f ^ n) x)) {μ : Measure M}
    [IsFiniteMeasure μ] (hμ : Ergodic f μ) :
    NullSingletonClass μ :=
  nullSingletonClass_of_minimal_homeomorph f hf hμ.toMeasurePreserving

end NonAtomicity

section LiouvilleFrequency

/-- If `θ : ℝ` is transcendental over `ℤ`, then the positive-power frequency vector
`i ↦ θ ^ ((i : ℕ) + 1)` on `Fin d` is non-resonant modulo `ℤ^d`. -/
theorem isNonResonantModZ_pow_succ_of_transcendental {d : ℕ} {θ : ℝ}
    (hθ : Transcendental ℤ θ) :
    IsNonResonantModZ (fun i : Fin d ↦ θ ^ ((i : ℕ) + 1)) := by
  rw [isNonResonantModZ_iff]
  intro γ hγ z hsum
  obtain ⟨i₀, hγi₀⟩ := Function.ne_iff.mp hγ
  rw [Pi.zero_apply] at hγi₀
  let P : Polynomial ℤ :=
    Polynomial.C (-z) + ∑ i : Fin d, Polynomial.monomial ((i : ℕ) + 1) (γ i)
  have hP_eval : Polynomial.aeval θ P = 0 := by
    simp only [P, map_add, eq_intCast, map_neg, map_intCast, map_sum,
      Polynomial.aeval_monomial, hsum, neg_add_cancel]
  have hP_coeff : P.coeff ((i₀ : ℕ) + 1) = γ i₀ := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hne
      split_ifs with h
      · exact (hne (Fin.ext (by omega))).elim
      · rfl
    · intro hi₀
      exact (hi₀ (Finset.mem_univ i₀)).elim
  have hP_ne : P ≠ 0 := fun h0 ↦ hγi₀ (by rw [← hP_coeff, h0, Polynomial.coeff_zero])
  exact hθ ⟨P, hP_ne, hP_eval⟩

/-- The `d`-dimensional Liouville frequency vector `i ↦ (liouvilleNumber 2) ^ ((i : ℕ) + 1)` in
`Fin d → ℝ`. -/
def liouvilleFreq (d : ℕ) : Fin d → ℝ :=
  fun i ↦ liouvilleNumber 2 ^ ((i : ℕ) + 1)

/-- Definitional formula for `liouvilleFreq`. -/
theorem liouvilleFreq_def (d : ℕ) :
    liouvilleFreq d = fun i : Fin d ↦ liouvilleNumber 2 ^ ((i : ℕ) + 1) := by rfl

/-- Coordinate evaluation of `liouvilleFreq d`. -/
@[simp, grind =]
theorem liouvilleFreq_apply (d : ℕ) (i : Fin d) :
    liouvilleFreq d i = liouvilleNumber 2 ^ ((i : ℕ) + 1) := by rfl

/-- For every dimension `d : ℕ`, `liouvilleFreq d` is non-resonant modulo `ℤ^d`. -/
theorem isNonResonantModZ_liouvilleFreq (d : ℕ) : IsNonResonantModZ (liouvilleFreq d) :=
  isNonResonantModZ_pow_succ_of_transcendental (transcendental_liouvilleNumber (m := 2) le_rfl)

end LiouvilleFrequency

section SmoothTranslation

variable {ι : Type*} [Fintype ι]

/-- Smooth (`C^n`, defaulting to `C^∞`) right-translation diffeomorphism `x ↦ x + a` on
`UnitAddTorus ι` modelled on `ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)`, with inverse `x ↦ x - a`. -/
def translationDiffeomorph (a : UnitAddTorus ι) (n : ℕ∞ω := ∞) :
    Diffeomorph (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (UnitAddTorus ι) (UnitAddTorus ι) n where
  toEquiv :=
    { toFun := fun x ↦ x + a
      invFun := fun x ↦ x - a
      left_inv := fun x ↦ add_sub_cancel_right x a
      right_inv := fun x ↦ sub_add_cancel x a }
  contMDiff_toFun := contMDiff_pi_iff.mpr fun i ↦ (contMDiff_apply (i := i)).add contMDiff_const
  contMDiff_invFun := contMDiff_pi_iff.mpr fun i ↦ (contMDiff_apply (i := i)).sub contMDiff_const

/-- Definitional characterization of `translationDiffeomorph`. -/
theorem translationDiffeomorph_def (a : UnitAddTorus ι) (n : ℕ∞ω) (x : UnitAddTorus ι) :
    translationDiffeomorph a n x = x + a := by rfl

/-- Evaluation of `translationDiffeomorph a n`. -/
@[simp, grind =]
theorem translationDiffeomorph_apply (a : UnitAddTorus ι) (n : ℕ∞ω) (x : UnitAddTorus ι) :
    translationDiffeomorph a n x = x + a := by rfl

/-- Evaluation of the inverse `(translationDiffeomorph a n).symm`. -/
@[simp, grind =]
theorem translationDiffeomorph_symm_apply (a : UnitAddTorus ι) (n : ℕ∞ω) (x : UnitAddTorus ι) :
    (translationDiffeomorph a n).symm x = x - a := by rfl

/-- Natural-number powers of `translationDiffeomorph a n` act as `x ↦ x + k • a`. -/
@[simp]
theorem translationDiffeomorph_pow_apply (a : UnitAddTorus ι) (n : ℕ∞ω) (k : ℕ)
    (x : UnitAddTorus ι) :
    (translationDiffeomorph a n ^ k) x = x + k • a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Diffeomorph.mul_apply, ih, translationDiffeomorph_apply,
      add_assoc, ← succ_nsmul]

/-- Integer powers of `translationDiffeomorph a n` act as `x ↦ x + k • a`. -/
@[simp]
theorem translationDiffeomorph_zpow_apply (a : UnitAddTorus ι) (n : ℕ∞ω) (k : ℤ)
    (x : UnitAddTorus ι) :
    (translationDiffeomorph a n ^ k) x = x + k • a := by
  cases k with
  | ofNat m =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul] using
      translationDiffeomorph_pow_apply a n m x
  | negSucc m =>
    have hinv_eq : (translationDiffeomorph a n)⁻¹ = translationDiffeomorph (-a) n := by
      ext y i
      simp [sub_eq_add_neg]
    rw [zpow_negSucc, ← inv_pow, hinv_eq, translationDiffeomorph_pow_apply, smul_neg,
      negSucc_zsmul]

end SmoothTranslation

section LiouvilleTranslation

/-- Smooth (`C^n`, defaulting to `C^∞`; analytic for `n = ω`) minimal translation diffeomorphism on
`UnitAddTorus (Fin d)` with frequency vector `liouvilleFreq d`. -/
def liouvilleTranslationDiffeomorph (d : ℕ) (n : ℕ∞ω := ∞) :
    Diffeomorph (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d)) n :=
  translationDiffeomorph (torusMk (liouvilleFreq d)) n

/-- Definitional formula for `liouvilleTranslationDiffeomorph`. -/
theorem liouvilleTranslationDiffeomorph_def (d : ℕ) (n : ℕ∞ω) :
    liouvilleTranslationDiffeomorph d n =
      translationDiffeomorph (torusMk (liouvilleFreq d)) n := by rfl

/-- Evaluation of `liouvilleTranslationDiffeomorph d n`: shifts by
`torusMk (liouvilleFreq d)`. -/
@[simp, grind =]
theorem liouvilleTranslationDiffeomorph_apply (d : ℕ) (n : ℕ∞ω) (x : UnitAddTorus (Fin d)) :
    liouvilleTranslationDiffeomorph d n x = x + torusMk (liouvilleFreq d) := by rfl

/-- Evaluation of `(liouvilleTranslationDiffeomorph d n).symm`: subtracts
`torusMk (liouvilleFreq d)`. -/
@[simp, grind =]
theorem liouvilleTranslationDiffeomorph_symm_apply (d : ℕ) (n : ℕ∞ω) (x : UnitAddTorus (Fin d)) :
    (liouvilleTranslationDiffeomorph d n).symm x = x - torusMk (liouvilleFreq d) := by rfl

/-- Natural-number powers of `liouvilleTranslationDiffeomorph d n`. -/
@[simp]
theorem liouvilleTranslationDiffeomorph_pow_apply (d : ℕ) (n : ℕ∞ω) (k : ℕ)
    (x : UnitAddTorus (Fin d)) :
    (liouvilleTranslationDiffeomorph d n ^ k) x = x + k • torusMk (liouvilleFreq d) :=
  translationDiffeomorph_pow_apply (torusMk (liouvilleFreq d)) n k x

/-- Integer powers of `liouvilleTranslationDiffeomorph d n`. -/
@[simp]
theorem liouvilleTranslationDiffeomorph_zpow_apply (d : ℕ) (n : ℕ∞ω) (k : ℤ)
    (x : UnitAddTorus (Fin d)) :
    (liouvilleTranslationDiffeomorph d n ^ k) x = x + k • torusMk (liouvilleFreq d) :=
  translationDiffeomorph_zpow_apply (torusMk (liouvilleFreq d)) n k x

/-- Every point `x : UnitAddTorus (Fin d)` has dense forward `ℕ`-orbit under
`liouvilleTranslationDiffeomorph d n`. -/
theorem dense_range_pow_liouvilleTranslationDiffeomorph (d : ℕ) (n : ℕ∞ω := ∞)
    (x : UnitAddTorus (Fin d)) :
    Dense (Set.range fun k : ℕ ↦ (liouvilleTranslationDiffeomorph d n ^ k) x) := by
  have hfn : (fun k : ℕ ↦ (liouvilleTranslationDiffeomorph d n ^ k) x) =
      fun k : ℕ ↦ x + k • torusMk (liouvilleFreq d) :=
    funext fun k ↦ liouvilleTranslationDiffeomorph_pow_apply d n k x
  rw [hfn]
  exact denseRange_add_nsmul_torusMk_of_isNonResonantModZ (isNonResonantModZ_liouvilleFreq d) x

/-- Every point `x : UnitAddTorus (Fin d)` has dense two-sided `ℤ`-orbit under
`liouvilleTranslationDiffeomorph d n`. -/
theorem dense_range_zpow_liouvilleTranslationDiffeomorph (d : ℕ) (n : ℕ∞ω := ∞)
    (x : UnitAddTorus (Fin d)) :
    Dense (Set.range fun k : ℤ ↦ (liouvilleTranslationDiffeomorph d n ^ k) x) :=
  Dense.mono (Set.range_subset_iff.mpr fun k : ℕ ↦ ⟨(k : ℤ), by simp⟩)
    (dense_range_pow_liouvilleTranslationDiffeomorph d n x)

/-- Forward-orbit minimality of the underlying homeomorphism
`(liouvilleTranslationDiffeomorph d n).toHomeomorph`. -/
theorem dense_range_pow_toHomeomorph_liouvilleTranslationDiffeomorph (d : ℕ) (n : ℕ∞ω := ∞)
    (x : UnitAddTorus (Fin d)) :
    Dense (Set.range fun k : ℕ ↦
      ((liouvilleTranslationDiffeomorph d n).toHomeomorph ^ k) x) := by
  have hpow : ∀ k : ℕ, ((liouvilleTranslationDiffeomorph d n).toHomeomorph ^ k) x =
      (liouvilleTranslationDiffeomorph d n ^ k) x := fun k ↦ by
    simp only [Diffeomorph.coe_pow, homeomorph_pow_apply, Diffeomorph.coe_toHomeomorph]
  simpa only [hpow] using dense_range_pow_liouvilleTranslationDiffeomorph d n x

/-- Two-sided `ℤ`-orbit minimality of the underlying homeomorphism
`(liouvilleTranslationDiffeomorph d n).toHomeomorph`. -/
theorem dense_range_zpow_toHomeomorph_liouvilleTranslationDiffeomorph (d : ℕ) (n : ℕ∞ω := ∞)
    (x : UnitAddTorus (Fin d)) :
    Dense (Set.range fun k : ℤ ↦
      ((liouvilleTranslationDiffeomorph d n).toHomeomorph ^ k) x) :=
  dense_zpow_orbit_of_pow
    (dense_range_pow_toHomeomorph_liouvilleTranslationDiffeomorph d n) x

/-- `liouvilleTranslationDiffeomorph d n` preserves Haar probability `volume` on
`UnitAddTorus (Fin d)`. -/
theorem measurePreserving_liouvilleTranslationDiffeomorph_volume (d : ℕ) (n : ℕ∞ω := ∞) :
    MeasurePreserving ⇑(liouvilleTranslationDiffeomorph d n)
      (volume : Measure (UnitAddTorus (Fin d))) volume := by
  have hfn : ⇑(liouvilleTranslationDiffeomorph d n) =
      fun x : UnitAddTorus (Fin d) ↦ x + torusMk (liouvilleFreq d) := rfl
  rw [hfn]
  exact measurePreserving_add_right volume (torusMk (liouvilleFreq d))

/-- `liouvilleTranslationDiffeomorph d n` is ergodic with respect to Haar probability `volume` on
`UnitAddTorus (Fin d)`. -/
theorem ergodic_liouvilleTranslationDiffeomorph_volume (d : ℕ) (n : ℕ∞ω := ∞) :
    Ergodic ⇑(liouvilleTranslationDiffeomorph d n)
      (volume : Measure (UnitAddTorus (Fin d))) := by
  have hfn : ⇑(liouvilleTranslationDiffeomorph d n) =
      fun x : UnitAddTorus (Fin d) ↦ torusMk (liouvilleFreq d) + x := by
    ext x i
    exact add_comm (x i) (torusMk (liouvilleFreq d) i)
  rw [hfn]
  exact ergodic_add_left_of_denseRange_nsmul
    (denseRange_nsmul_torusMk_of_isNonResonantModZ (isNonResonantModZ_liouvilleFreq d)) volume

end LiouvilleTranslation

section FourTorus

private lemma infinite_unitAddCircle : Infinite UnitAddCircle := by
  let r : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ)⁻¹
  refine Infinite.of_injective (fun k : ℕ ↦ (r k : UnitAddCircle)) ?_
  intro a b hab
  have hsub : ((r a : UnitAddCircle) - (r b : UnitAddCircle)) = 0 := sub_eq_zero.mpr hab
  rw [← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at hsub
  obtain ⟨m, hm⟩ := hsub
  rw [zsmul_eq_mul, mul_one] at hm
  have ha_pos : (0 : ℝ) < (a + 1 : ℕ) := by positivity
  have hb_pos : (0 : ℝ) < (b + 1 : ℕ) := by positivity
  have ha_le : r a ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 a)
  have hb_le : r b ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 b)
  have ha_inv_pos : 0 < r a := inv_pos.mpr ha_pos
  have hb_inv_pos : 0 < r b := inv_pos.mpr hb_pos
  have hm_lt1 : (m : ℝ) < 1 := by linarith
  have hm_gt_neg1 : (-1 : ℝ) < (m : ℝ) := by linarith
  have hm0 : m = 0 := by
    have h1 : m < 1 := by exact_mod_cast hm_lt1
    have h2 : -1 < m := by exact_mod_cast hm_gt_neg1
    omega
  subst hm0
  simp only [Int.cast_zero] at hm
  have h_inv_eq : r a = r b := sub_eq_zero.mp hm.symm
  have h_real_eq : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := inv_injective h_inv_eq
  exact Nat.add_right_cancel (Nat.cast_injective h_real_eq)

private lemma connectedSpace_unitAddCircle : ConnectedSpace UnitAddCircle :=
  QuotientAddGroup.isOpenQuotientMap_mk.surjective.connectedSpace
    QuotientAddGroup.isOpenQuotientMap_mk.continuous

/-- For any positive dimension `d > 0`, `UnitAddTorus (Fin d)` is infinite. -/
theorem unitAddTorus_infinite_of_pos {d : ℕ} (hd : 0 < d) : Infinite (UnitAddTorus (Fin d)) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have : Infinite UnitAddCircle := infinite_unitAddCircle
  infer_instance

/-- For every `d : ℕ`, `UnitAddTorus (Fin d)` is connected. -/
theorem unitAddTorus_connectedSpace_fin (d : ℕ) : ConnectedSpace (UnitAddTorus (Fin d)) := by
  have : ConnectedSpace UnitAddCircle := connectedSpace_unitAddCircle
  infer_instance

/-- The smooth 4-torus `UnitAddTorus (Fin 4)` is compact. -/
theorem unitAddTorus_compactSpace_fin_four : CompactSpace (UnitAddTorus (Fin 4)) := inferInstance

/-- The smooth 4-torus `UnitAddTorus (Fin 4)` is connected. -/
theorem unitAddTorus_connectedSpace_fin_four : ConnectedSpace (UnitAddTorus (Fin 4)) :=
  unitAddTorus_connectedSpace_fin 4

/-- The smooth 4-torus `UnitAddTorus (Fin 4)` is infinite. -/
theorem unitAddTorus_infinite_fin_four : Infinite (UnitAddTorus (Fin 4)) :=
  unitAddTorus_infinite_of_pos (by decide)

/-- The smooth 4-torus `UnitAddTorus (Fin 4)` is a Hausdorff (`T2Space`) space. -/
theorem unitAddTorus_t2Space_fin_four : T2Space (UnitAddTorus (Fin 4)) := inferInstance

/-- The smooth 4-torus `UnitAddTorus (Fin 4)` has second-countable topology. -/
theorem unitAddTorus_secondCountableTopology_fin_four :
    SecondCountableTopology (UnitAddTorus (Fin 4)) :=
  inferInstance

/-- Joint intended-domain non-vacuity and concrete instantiation of the uniform minimal ball lower
bound on the compact connected smooth 4-torus `UnitAddTorus (Fin 4)` for
`liouvilleTranslationDiffeomorph 4`. -/
theorem exists_pos_nat_ball_measure_ge_liouvilleTranslationDiffeomorph_fin_four
    (n : ℕ∞ω := ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ (μ : Measure (UnitAddTorus (Fin 4))) [IsProbabilityMeasure μ],
      MeasurePreserving ⇑(liouvilleTranslationDiffeomorph 4 n) μ μ → ∀ x : UnitAddTorus (Fin 4),
        (1 : ℝ) / (L : ℝ) ≤ μ.real (Metric.ball x ε) ∧
          (1 : ℝ≥0∞) / (L : ℝ≥0∞) ≤ μ (Metric.ball x ε) :=
  exists_pos_nat_ball_measure_ge_of_minimal
    (liouvilleTranslationDiffeomorph 4 n).toHomeomorph
    (dense_range_zpow_toHomeomorph_liouvilleTranslationDiffeomorph 4 n) hε

/-- Every finite Borel measure on `UnitAddTorus (Fin 4)` preserved by
`liouvilleTranslationDiffeomorph 4` is non-atomic (`NullSingletonClass μ`). -/
theorem nullSingletonClass_of_invariant_liouvilleTranslationDiffeomorph_fin_four
    (n : ℕ∞ω := ∞) {μ : Measure (UnitAddTorus (Fin 4))} [IsFiniteMeasure μ]
    (hμ : MeasurePreserving ⇑(liouvilleTranslationDiffeomorph 4 n) μ μ) :
    NullSingletonClass μ := by
  have : Infinite (UnitAddTorus (Fin 4)) := unitAddTorus_infinite_fin_four
  exact nullSingletonClass_of_minimal_homeomorph
    (liouvilleTranslationDiffeomorph 4 n).toHomeomorph
    (dense_range_zpow_toHomeomorph_liouvilleTranslationDiffeomorph 4 n) hμ

end FourTorus

end Papers.arxiv_2408_00285
