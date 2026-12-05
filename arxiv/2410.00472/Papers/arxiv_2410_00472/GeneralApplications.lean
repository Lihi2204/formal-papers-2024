module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, John Stachurski, "A
   Unified Stability Theory for Classical and Monotone Markov Chains", arXiv:2410.00472,
   https://arxiv.org/abs/2410.00472. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2410_00472.UniformErgodicity

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UnitInterval
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# General Applications: Minorization, Monotone Splitting, and Hopenhayn–Prescott Stability

This module formalizes Section 5.7 (`tov4.tex` lines 1499–1633) of Kamihigashi and Stachurski
(`arXiv:2410.00472`), recovering three classical and monotone Markov-chain stability theorems as
special cases of the uniform ergodicity theorem for total ordered variation, under standard Lean
axioms:

1. **Meyn–Tweedie uniform ergodicity under minorization (`tov4.tex` lines 1507–1543)**:
   `IsUniformlyErgodic`, lower bound `φ(S) ≤ σ(P^m)` under the identity order via
   `equalityOrderKernel`, unique stationary distribution, uniform geometric `tvDist` convergence
   (`uniformErgodicity_of_minorization`), and the canonical bridge
   `uniformErgodicity_of_isDoeblinMinorized` from `ProbabilityTheory.IsDoeblinMinorized`.
2. **Bhattacharya–Lee (1988) monotone random maps and splitting on `Fin n → ℝ` (`tov4.tex` lines
   1545–1593)**: `randomMapKernel`, `iteratedRandomMap`, `m`-step transition representation via
   product measures `Measure.pi`, Borel measurability of the uncountable splitting events on
   `Fin n → ℝ` via countable rational intersections (requiring only measurability and monotonicity
   of the random maps), positivity `s₁ * s₂ ≤ σ(P^m)`, and exponential uniform convergence in both
   `totalOrderedVariation` and `bhattacharyaDist` (`bhattacharya_lee_splitting`).
3. **Hopenhayn–Prescott (1992, Theorem 2) stability on compact ordered metric spaces (`tov4.tex`
   lines 1595–1633)**: independent-coupling lower bound on `orderedAffinity ((P ^ m) ⊤)
   ((P ^ m) ⊥)`, positivity `0 < σ(P^m)` under the monotone mixing condition `\eqref{eq:mmc}`, and
   unique stationary Borel probability measure with global convergence in both
   `totalOrderedVariation` and the weak topology (`hopenhayn_prescott_stability`).

## Main declarations

All declarations below live in `Papers.arxiv_2410_00472`:

* `mul_measureReal_Iic_Ici_le_orderedAffinity`
* `IsUniformlyErgodic`,
  `measureReal_univ_le_orderedErgodicityCoeff_equalityOrderKernel_pow`,
  `uniformErgodicity_of_minorization`,
  `uniformErgodicity_of_isDoeblinMinorized`
* `randomMapKernel`, `isStochasticallyMonotoneKernel_randomMapKernel`,
  `iteratedRandomMap`, `randomMapKernel_pow_apply`,
  `upperSplitEvent_eq_iInter_rat`, `measurableSet_upperSplitEvent`,
  `lowerSplitEvent_eq_iInter_rat`, `measurableSet_lowerSplitEvent`,
  `mul_splitProb_le_orderedErgodicityCoeff_randomMapKernel_pow`,
  `bhattacharya_lee_splitting`
* `mul_measureReal_Icc_le_orderedAffinity_top_bot`,
  `orderedErgodicityCoeff_pow_pos_of_monotone_mixing`,
  `powCompProbabilityMeasure`, `hopenhayn_prescott_stability`

## Source correspondence

`tov4.tex` (`arXiv:2410.00472`):
* Section 5.7, classical uniform ergodicity under minorization (lines 1507–1543):
  `IsUniformlyErgodic`, `measureReal_univ_le_orderedErgodicityCoeff_equalityOrderKernel_pow`,
  `uniformErgodicity_of_minorization`, `uniformErgodicity_of_isDoeblinMinorized`.
* Section 5.7, Bhattacharya–Lee splitting on `ℝ^n` (lines 1545–1593): `randomMapKernel`,
  `isStochasticallyMonotoneKernel_randomMapKernel`, `iteratedRandomMap`,
  `randomMapKernel_pow_apply`, `upperSplitEvent_eq_iInter_rat`, `measurableSet_upperSplitEvent`,
  `lowerSplitEvent_eq_iInter_rat`, `measurableSet_lowerSplitEvent`,
  `mul_splitProb_le_orderedErgodicityCoeff_randomMapKernel_pow`, `bhattacharya_lee_splitting`.
* Section 5.7, `\eqref{eq:mmc}`, Hopenhayn–Prescott stability (lines 1595–1633):
  `mul_measureReal_Icc_le_orderedAffinity_top_bot`,
  `orderedErgodicityCoeff_pow_pos_of_monotone_mixing`, `powCompProbabilityMeasure`,
  `hopenhayn_prescott_stability`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00472

open Filter Function MeasureTheory Set TauCeti Topology
open ProbabilityTheory hiding orderedAffinity totalOrderedVariation
open scoped ENNReal NNReal unitInterval

/-! ### Shared Helpers and Independent-Coupling Pivot Bound -/

section Helpers

private lemma comp_dirac_apply {S₀ S₁ : Type*} [MeasurableSpace S₀] [MeasurableSpace S₁]
    (P : Kernel S₀ S₁) (x : S₀) : P ∘ₘ Measure.dirac x = P x := by
  ext B hB
  rw [Measure.bind_apply hB P.aemeasurable, lintegral_dirac' x (P.measurable_coe hB)]

private lemma isProbabilityMeasure_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → Y} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf .univ, preimage_univ, measure_univ]⟩

/-- Independent-coupling pivot inequality: for probability measures `μ` and `ν` on a preordered
measurable space `S` and any pivot `x_bar : S`,
`μ.real (Set.Iic x_bar) * ν.real (Set.Ici x_bar) ≤ orderedAffinity μ ν`. -/
theorem mul_measureReal_Iic_Ici_le_orderedAffinity
    {S : Type*} [MeasurableSpace S] [Preorder S]
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x_bar : S) :
    μ.real (Set.Iic x_bar) * ν.real (Set.Ici x_bar) ≤ orderedAffinity μ ν := by
  have hcpl : TauCeti.IsCoupling (μ.prod ν) μ ν := ⟨Measure.fst_prod, Measure.snd_prod⟩
  have hsub : Set.Iic x_bar ×ˢ Set.Ici x_bar ⊆ orderGraph S :=
    fun _ hp ↦ mem_orderGraph_iff.2 (le_trans hp.1 hp.2)
  have hprod : (μ.prod ν).real (Set.Iic x_bar ×ˢ Set.Ici x_bar) =
      μ.real (Set.Iic x_bar) * ν.real (Set.Ici x_bar) := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  calc μ.real (Set.Iic x_bar) * ν.real (Set.Ici x_bar)
      = (μ.prod ν).real (Set.Iic x_bar ×ˢ Set.Ici x_bar) := hprod.symm
    _ ≤ (μ.prod ν).real (orderGraph S) := measureReal_mono hsub
    _ ≤ orderedAffinity μ ν := measureReal_orderGraph_le_orderedAffinity hcpl

end Helpers

/-! ### Meyn–Tweedie Uniform Ergodicity under Minorization -/

section Minorization

/-- A Markov kernel `P : Kernel S S` is **uniformly ergodic** if it admits a stationary
probability measure `π` such that `sup_{x : S} tvDist ((P ^ t) x) π → 0` as `t → ∞`. -/
def IsUniformlyErgodic {S : Type*} [MeasurableSpace S] (P : Kernel S S) : Prop :=
  ∃ π : Measure S, IsProbabilityMeasure π ∧ P.Invariant π ∧
    Tendsto
      (fun t : ℕ ↦ sSup (Set.range fun x : S ↦ MeasureTheory.tvDist ((P ^ t : Kernel S S) x) π))
      atTop (𝓝 0)

theorem isUniformlyErgodic_def {S : Type*} [MeasurableSpace S] (P : Kernel S S) :
    IsUniformlyErgodic P =
      (∃ π : Measure S, IsProbabilityMeasure π ∧ P.Invariant π ∧
        Tendsto (fun t : ℕ ↦
          sSup (Set.range fun x : S ↦ MeasureTheory.tvDist ((P ^ t : Kernel S S) x) π))
          atTop (𝓝 0)) := by rfl

@[simp, grind =]
theorem isUniformlyErgodic_iff {S : Type*} [MeasurableSpace S] {P : Kernel S S} :
    IsUniformlyErgodic P ↔
      ∃ π : Measure S, IsProbabilityMeasure π ∧ P.Invariant π ∧
        Tendsto (fun t : ℕ ↦
          sSup (Set.range fun x : S ↦ MeasureTheory.tvDist ((P ^ t : Kernel S S) x) π))
          atTop (𝓝 0) := by rfl

/-- Minorization lower bound on the `m`-step ordered ergodicity coefficient under `EqualityOrder`:
if `φ ≤ (P ^ m) x` for all `x : S` on a nonempty measurable space `S`, then
`φ.real Set.univ ≤ orderedErgodicityCoeff (equalityOrderKernel P ^ m)`. -/
theorem measureReal_univ_le_orderedErgodicityCoeff_equalityOrderKernel_pow
    {S : Type*} [MeasurableSpace S] [Nonempty S]
    (P : Kernel S S) [IsMarkovKernel P] {m : ℕ} {φ : Measure S}
    (hφ_le : ∀ x : S, φ ≤ (P ^ m : Kernel S S) x) :
    φ.real Set.univ ≤ orderedErgodicityCoeff (equalityOrderKernel P ^ m) := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  let _ : IsMarkovKernel (P ^ m) := isMarkovKernel_pow P m
  rw [equalityOrderKernel_pow, orderedErgodicityCoeff_equalityOrderKernel]
  refine le_csInf ⟨_, ⟨(x₀, x₀), rfl⟩⟩ ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  dsimp only
  let _ : IsFiniteMeasure (((P ^ m : Kernel S S) x) ⊓ ((P ^ m : Kernel S S) y)) :=
    isFiniteMeasure_of_le ((P ^ m : Kernel S S) x) inf_le_left
  rw [affinity_def]
  exact ENNReal.toReal_mono (measure_ne_top _ Set.univ)
    (Measure.measure_mono_left (le_inf (hφ_le x) (hφ_le y)) Set.univ)

/-- Classical uniform ergodicity under minorization, recovered from total-ordered-variation
uniform ergodicity on `EqualityOrder S`: if a Markov kernel `P` on a nonempty Polish Borel space
`S` satisfies `φ ≤ (P ^ m) x` for all `x : S` for some `m > 0` and measure `φ` with
`0 < φ.real Set.univ`, then `P` is uniformly ergodic with a unique stationary probability measure
`π` and uniform geometric `tvDist` rate `(1 - σ(P_eq ^ m)) ^ (t / m) ≤ (1 - φ(S)) ^ (t / m)`. -/
theorem uniformErgodicity_of_minorization
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [Nonempty S] (P : Kernel S S) [IsMarkovKernel P] {m : ℕ} (hm : 0 < m)
    {φ : Measure S} (hφ_pos : 0 < φ.real Set.univ)
    (hφ_le : ∀ x : S, φ ≤ (P ^ m : Kernel S S) x) :
    IsUniformlyErgodic P ∧
      ∃ π : Measure S, IsProbabilityMeasure π ∧ P.Invariant π ∧
        (∀ π' : Measure S, IsProbabilityMeasure π' → P.Invariant π' → π' = π) ∧
        (∀ t : ℕ,
          sSup (Set.range fun x : S ↦ MeasureTheory.tvDist ((P ^ t : Kernel S S) x) π) ≤
            2 * (1 - orderedErgodicityCoeff (equalityOrderKernel (P ^ m))) ^ (t / m)) ∧
        (∀ t : ℕ,
          sSup (Set.range fun x : S ↦ MeasureTheory.tvDist ((P ^ t : Kernel S S) x) π) ≤
            2 * (1 - φ.real Set.univ) ^ (t / m)) := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  let e := EqualityOrder.measurableEquiv S
  let P_eq := equalityOrderKernel P
  have hP_mono : IsStochasticallyMonotoneKernel P_eq :=
    isStochasticallyMonotoneKernel_equalityOrderKernel P
  have hφ_σ : φ.real Set.univ ≤ orderedErgodicityCoeff (P_eq ^ m) :=
    measureReal_univ_le_orderedErgodicityCoeff_equalityOrderKernel_pow P hφ_le
  have hσ_pos : 0 < orderedErgodicityCoeff (P_eq ^ m) := hφ_pos.trans_le hφ_σ
  obtain ⟨π_eq, hπ_eq_prob, hπ_eq_inv, hπ_eq_uniq, hrate, _⟩ :=
    exists_unique_stationary_and_geometric_totalOrderedVariation hP_mono hm hσ_pos
  let π : Measure S := π_eq.map e
  let _ : IsProbabilityMeasure π := isProbabilityMeasure_map π_eq e.measurable
  have hπ_map_symm : π.map e.symm = π_eq := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  have hπ_inv : P.Invariant π := by
    change P ∘ₘ π = π
    have h1 : (P ∘ₘ π).map e.symm = π_eq := by
      rw [← equalityOrderKernel_comp_map, hπ_map_symm]
      exact hπ_eq_inv
    calc P ∘ₘ π = ((P ∘ₘ π).map e.symm).map e := by
          rw [Measure.map_map e.measurable e.symm.measurable]; simp
      _ = π_eq.map e := by rw [h1]
      _ = π := rfl
  have hπ_uniq : ∀ π' : Measure S, IsProbabilityMeasure π' → P.Invariant π' → π' = π :=
    fun π' hπ'_prob hπ'_inv ↦ by
      let _ : IsProbabilityMeasure π' := hπ'_prob
      have h_prob_symm : IsProbabilityMeasure (π'.map e.symm) :=
        isProbabilityMeasure_map π' e.symm.measurable
      have h_inv_symm : P_eq.Invariant (π'.map e.symm) := by
        change P_eq ∘ₘ (π'.map e.symm) = π'.map e.symm
        rw [equalityOrderKernel_comp_map]
        exact congrArg (fun ρ : Measure S ↦ ρ.map e.symm) hπ'_inv
      have heq_eq : π'.map e.symm = π_eq := hπ_eq_uniq (π'.map e.symm) h_prob_symm h_inv_symm
      calc π' = (π'.map e.symm).map e := by
            rw [Measure.map_map e.measurable e.symm.measurable]; simp
        _ = π_eq.map e := by rw [heq_eq]
        _ = π := rfl
  let _ : IsMarkovKernel (P_eq ^ m) := isMarkovKernel_pow P_eq m
  have h1_σ_nn : 0 ≤ 1 - orderedErgodicityCoeff (P_eq ^ m) :=
    sub_nonneg.2 (orderedErgodicityCoeff_le_one (P_eq ^ m))
  have hpoint : ∀ (t : ℕ) (x : S),
      MeasureTheory.tvDist ((P ^ t : Kernel S S) x) π ≤
        2 * (1 - orderedErgodicityCoeff (equalityOrderKernel (P ^ m))) ^ (t / m) := by
    intro t x
    let _ : IsMarkovKernel (P ^ t) := isMarkovKernel_pow P t
    let μx_eq : Measure (EqualityOrder S) := (Measure.dirac x).map e.symm
    have hμx_prob : IsProbabilityMeasure μx_eq :=
      isProbabilityMeasure_map (Measure.dirac x) e.symm.measurable
    have hpush : (P_eq ^ t : Kernel _ _) ∘ₘ μx_eq = (((P ^ t : Kernel S S) x).map e.symm) := by
      rw [equalityOrderKernel_pow_comp_map, comp_dirac_apply]
    have htov_eq : totalOrderedVariation ((P_eq ^ t : Kernel _ _) ∘ₘ μx_eq) π_eq =
        MeasureTheory.tvDist ((P ^ t : Kernel S S) x) π := by
      rw [hpush, ← hπ_map_symm, totalOrderedVariation_map_equalityOrder]
    have hr := hrate μx_eq hμx_prob t
    have hle2 : totalOrderedVariation μx_eq π_eq ≤ 2 := totalOrderedVariation_le_two μx_eq π_eq
    have hpow_nn : 0 ≤ (1 - orderedErgodicityCoeff (P_eq ^ m)) ^ (t / m) :=
      pow_nonneg h1_σ_nn (t / m)
    rw [htov_eq, equalityOrderKernel_pow] at hr
    calc MeasureTheory.tvDist ((P ^ t : Kernel S S) x) π
        ≤ (1 - orderedErgodicityCoeff (equalityOrderKernel (P ^ m))) ^ (t / m) *
            totalOrderedVariation μx_eq π_eq := hr
      _ ≤ (1 - orderedErgodicityCoeff (equalityOrderKernel (P ^ m))) ^ (t / m) * 2 :=
          mul_le_mul_of_nonneg_left hle2 (equalityOrderKernel_pow P m ▸ hpow_nn)
      _ = 2 * (1 - orderedErgodicityCoeff (equalityOrderKernel (P ^ m))) ^ (t / m) := mul_comm _ 2
  have hsup_σ : ∀ t : ℕ,
      sSup (Set.range fun x : S ↦ MeasureTheory.tvDist ((P ^ t : Kernel S S) x) π) ≤
        2 * (1 - orderedErgodicityCoeff (equalityOrderKernel (P ^ m))) ^ (t / m) := fun t ↦ by
    refine csSup_le ⟨_, ⟨x₀, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact hpoint t x
  have hsup_φ : ∀ t : ℕ,
      sSup (Set.range fun x : S ↦ MeasureTheory.tvDist ((P ^ t : Kernel S S) x) π) ≤
        2 * (1 - φ.real Set.univ) ^ (t / m) := fun t ↦ by
    refine (hsup_σ t).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [← equalityOrderKernel_pow]
    exact pow_le_pow_left₀ h1_σ_nn (by linarith) (t / m)
  have htend : Tendsto
      (fun t : ℕ ↦ sSup (Set.range fun x : S ↦ MeasureTheory.tvDist ((P ^ t : Kernel S S) x) π))
      atTop (𝓝 0) := by
    have hlt1 : 1 - orderedErgodicityCoeff (equalityOrderKernel (P ^ m)) < 1 := by
      rw [← equalityOrderKernel_pow]; linarith
    have hnn1 : 0 ≤ 1 - orderedErgodicityCoeff (equalityOrderKernel (P ^ m)) := by
      rw [← equalityOrderKernel_pow]; exact h1_σ_nn
    have hgeom : Tendsto
        (fun t : ℕ ↦ 2 * (1 - orderedErgodicityCoeff (equalityOrderKernel (P ^ m))) ^ (t / m))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hnn1 hlt1).comp
          (Nat.tendsto_div_const_atTop hm.ne')).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom (fun t ↦ ?_) hsup_σ
    have hbdd : BddAbove
        (Set.range fun x : S ↦ MeasureTheory.tvDist ((P ^ t : Kernel S S) x) π) :=
      ⟨_, by rintro _ ⟨x, rfl⟩; exact hpoint t x⟩
    exact MeasureTheory.tvDist_nonneg.trans (le_csSup hbdd ⟨x₀, rfl⟩)
  exact ⟨isUniformlyErgodic_iff.2 ⟨π, inferInstance, hπ_inv, htend⟩,
    π, inferInstance, hπ_inv, hπ_uniq, hsup_σ, hsup_φ⟩

/-- Canonical bridge from `ProbabilityTheory.IsDoeblinMinorized` to `IsUniformlyErgodic P` and
geometric total-variation convergence via `EqualityOrder S`. -/
theorem uniformErgodicity_of_isDoeblinMinorized
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [Nonempty S] (P : Kernel S S) [IsMarkovKernel P] {m : ℕ} (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) {ν : Measure S}
    (hminor : ProbabilityTheory.IsDoeblinMinorized (P ^ m : Kernel S S) ε ν) :
    IsUniformlyErgodic P ∧
      ∃ π : Measure S, IsProbabilityMeasure π ∧ P.Invariant π ∧
        (∀ π' : Measure S, IsProbabilityMeasure π' → P.Invariant π' → π' = π) ∧
        (∀ t : ℕ,
          sSup (Set.range fun x : S ↦ MeasureTheory.tvDist ((P ^ t : Kernel S S) x) π) ≤
            2 * (1 - ε) ^ (t / m)) := by
  let _ : IsProbabilityMeasure ν := hminor.isProbabilityMeasure
  let φ : Measure S := ENNReal.ofReal ε • ν
  have hφ_univ : φ.real Set.univ = ε := by
    rw [measureReal_def, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ENNReal.toReal_ofReal hε.le]
  have hφ_pos : 0 < φ.real Set.univ := hφ_univ ▸ hε
  obtain ⟨hue, π, hπ_prob, hπ_inv, hπ_uniq, -, hsup_φ⟩ :=
    uniformErgodicity_of_minorization P hm hφ_pos hminor.smul_le
  refine ⟨hue, π, hπ_prob, hπ_inv, hπ_uniq, fun t ↦ ?_⟩
  simpa only [hφ_univ] using hsup_φ t

end Minorization

/-! ### Bhattacharya–Lee (1988) Monotone Random Maps and Splitting on `Fin n → ℝ` -/

section BhattacharyaLee

/-- One-step Markov kernel on `S` generated by a random map `g : Θ → S → S` driven by noise
measure `ν : Measure Θ`, mapping each state `x : S` to `ν.map (fun θ ↦ g θ x)`. -/
def randomMapKernel {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
    (ν : Measure Θ) [SFinite ν] (g : Θ → S → S) (hg_meas : Measurable (Function.uncurry g)) :
    Kernel S S where
  toFun x := ν.map (fun θ ↦ g θ x)
  measurable' := Measure.measurable_of_measurable_coe _ fun B hB ↦ by
    have hg_x : ∀ x : S, Measurable (fun θ ↦ g θ x) :=
      fun _ ↦ hg_meas.comp (measurable_id.prodMk measurable_const)
    have hpre : ∀ x : S, (fun θ ↦ g θ x) ⁻¹' B =
        (fun θ ↦ (θ, x)) ⁻¹' (Function.uncurry g ⁻¹' B) := fun _ ↦ rfl
    simp_rw [Measure.map_apply (hg_x _) hB, hpre]
    exact measurable_measure_prodMk_right (hg_meas hB)

theorem randomMapKernel_def {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
    (ν : Measure Θ) [SFinite ν] (g : Θ → S → S) (hg_meas : Measurable (Function.uncurry g)) :
    (randomMapKernel ν g hg_meas : S → Measure S) = fun x ↦ ν.map (fun θ ↦ g θ x) := by rfl

@[simp, grind =]
theorem randomMapKernel_apply {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
    (ν : Measure Θ) [SFinite ν] (g : Θ → S → S) (hg_meas : Measurable (Function.uncurry g))
    (x : S) : randomMapKernel ν g hg_meas x = ν.map (fun θ ↦ g θ x) := by rfl

instance instIsMarkovKernelRandomMapKernel {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
    (ν : Measure Θ) [IsProbabilityMeasure ν] (g : Θ → S → S)
    (hg_meas : Measurable (Function.uncurry g)) :
    IsMarkovKernel (randomMapKernel ν g hg_meas) :=
  ⟨fun _ ↦ isProbabilityMeasure_map ν (hg_meas.comp (measurable_id.prodMk measurable_const))⟩

/-- If `g θ : S → S` is order-preserving for every `θ : Θ`, then `randomMapKernel ν g hg_meas` is
a stochastically monotone kernel. -/
theorem isStochasticallyMonotoneKernel_randomMapKernel
    {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S] [Preorder S]
    (ν : Measure Θ) [IsFiniteMeasure ν] {g : Θ → S → S}
    (hg_meas : Measurable (Function.uncurry g)) (hg_mono : ∀ θ : Θ, Monotone (g θ)) :
    IsStochasticallyMonotoneKernel (randomMapKernel ν g hg_meas) := by
  have hg_x : ∀ x : S, Measurable (fun θ ↦ g θ x) :=
    fun _ ↦ hg_meas.comp (measurable_id.prodMk measurable_const)
  refine isStochasticallyMonotoneKernel_iff.2 fun x₁ x₂ hx ↦ ?_
  rw [randomMapKernel_apply, randomMapKernel_apply]
  have hfin₁ : IsFiniteMeasure (ν.map (fun θ ↦ g θ x₁)) :=
    ⟨by rw [Measure.map_apply (hg_x x₁) .univ, preimage_univ]; exact measure_lt_top ν .univ⟩
  refine isStochasticallyDominated_iff.2 ⟨?_, fun I hI hUp ↦ ?_⟩
  · rw [Measure.map_apply (hg_x x₁) .univ, Measure.map_apply (hg_x x₂) .univ,
      preimage_univ, preimage_univ]
  · rw [Measure.map_apply (hg_x x₁) hI, Measure.map_apply (hg_x x₂) hI]
    exact ν.mono fun θ hθ ↦ hUp (hg_mono θ hx) hθ

/-- Iterated composition `g (ω (m - 1)) ∘ ⋯ ∘ g (ω 0)` of a random map `g : Θ → α → α` along an
`m`-step shock realization `ω : Fin m → Θ`. -/
def iteratedRandomMap {Θ α : Type*} (g : Θ → α → α) : ∀ {m : ℕ}, (Fin m → Θ) → α → α
  | 0, _, x => x
  | _ + 1, ω, x => iteratedRandomMap g (Fin.tail ω) (g (ω 0) x)

@[simp, grind =]
theorem iteratedRandomMap_zero {Θ α : Type*} (g : Θ → α → α) (ω : Fin 0 → Θ) (x : α) :
    iteratedRandomMap g ω x = x := by rfl

@[simp, grind =]
theorem iteratedRandomMap_succ {Θ α : Type*} (g : Θ → α → α) {m : ℕ}
    (ω : Fin (m + 1) → Θ) (x : α) :
    iteratedRandomMap g ω x = iteratedRandomMap g (Fin.tail ω) (g (ω 0) x) := by rfl

/-- If every `g θ` is monotone, then `iteratedRandomMap g ω` is monotone for every `m` and `ω`. -/
theorem monotone_iteratedRandomMap {Θ α : Type*} [Preorder α] {g : Θ → α → α}
    (hg_mono : ∀ θ : Θ, Monotone (g θ)) {m : ℕ} (ω : Fin m → Θ) :
    Monotone (iteratedRandomMap g ω) := by
  induction m with
  | zero => exact monotone_id
  | succ m ih => exact (ih (Fin.tail ω)).comp (hg_mono (ω 0))

/-- Joint measurability of `(ω, x) ↦ iteratedRandomMap g ω x` when `g` is jointly measurable. -/
theorem measurable_iteratedRandomMap_uncurry {Θ α : Type*}
    [MeasurableSpace Θ] [MeasurableSpace α] {g : Θ → α → α}
    (hg_meas : Measurable (Function.uncurry g)) (m : ℕ) :
    Measurable (fun p : (Fin m → Θ) × α ↦ iteratedRandomMap g p.1 p.2) := by
  induction m with
  | zero => exact measurable_snd
  | succ m ih =>
    have htail : Measurable (fun p : (Fin (m + 1) → Θ) × α ↦ Fin.tail p.1) :=
      measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i.succ).comp measurable_fst
    have hstep : Measurable (fun p : (Fin (m + 1) → Θ) × α ↦ g (p.1 0) p.2) := by
      change Measurable (Function.uncurry g ∘ fun p : (Fin (m + 1) → Θ) × α ↦ (p.1 0, p.2))
      exact hg_meas.comp (((measurable_pi_apply (0 : Fin (m + 1))).comp measurable_fst).prodMk
        measurable_snd)
    exact ih.comp (htail.prodMk hstep)

/-- Measurability of `ω ↦ iteratedRandomMap g ω x` for any fixed initial state `x`. -/
theorem measurable_iteratedRandomMap {Θ α : Type*}
    [MeasurableSpace Θ] [MeasurableSpace α] {g : Θ → α → α}
    (hg_meas : Measurable (Function.uncurry g)) (m : ℕ) (x : α) :
    Measurable (fun ω : Fin m → Θ ↦ iteratedRandomMap g ω x) :=
  (measurable_iteratedRandomMap_uncurry hg_meas m).comp (measurable_id.prodMk measurable_const)

/-- The `m`-step transition measure `(randomMapKernel ν g hg_meas ^ m) x` equals the pushforward
of the product law `Measure.pi (fun _ : Fin m ↦ ν)` along `ω ↦ iteratedRandomMap g ω x`. -/
theorem randomMapKernel_pow_apply {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
    (ν : Measure Θ) [IsProbabilityMeasure ν] (g : Θ → S → S)
    (hg_meas : Measurable (Function.uncurry g)) (m : ℕ) (x : S) :
    (randomMapKernel ν g hg_meas ^ m : Kernel S S) x =
      (Measure.pi fun _ : Fin m ↦ ν).map (fun ω ↦ iteratedRandomMap g ω x) := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero]
    change Kernel.id x = _
    rw [Kernel.id_apply]
    ext B hB
    rw [Measure.map_apply (measurable_iteratedRandomMap hg_meas 0 x) hB]
    by_cases hx : x ∈ B
    · have hpre : (fun ω : Fin 0 → Θ ↦ iteratedRandomMap g ω x) ⁻¹' B = Set.univ :=
        eq_univ_of_forall fun _ ↦ hx
      rw [hpre, measure_univ, Measure.dirac_apply' x hB, indicator_of_mem hx, Pi.one_apply]
    · have hpre : (fun ω : Fin 0 → Θ ↦ iteratedRandomMap g ω x) ⁻¹' B = ∅ :=
        eq_empty_of_forall_notMem fun _ hmem ↦ hx hmem
      rw [hpre, measure_empty, Measure.dirac_apply' x hB, indicator_of_notMem hx]
  | succ m ih =>
    let P := randomMapKernel ν g hg_meas
    let ν_m := Measure.pi fun _ : Fin m ↦ ν
    have hg_x : Measurable (fun θ : Θ ↦ g θ x) :=
      hg_meas.comp (measurable_id.prodMk measurable_const)
    have hsplit := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Θ) 0
    have hcomp_fn : (fun ω : Fin (m + 1) → Θ ↦ iteratedRandomMap g ω x) =
        (fun p : Θ × (Fin m → Θ) ↦ iteratedRandomMap g p.2 (g p.1 x)) ∘ e := by
      ext ω; rfl
    have hp_meas : Measurable (fun p : Θ × (Fin m → Θ) ↦ iteratedRandomMap g p.2 (g p.1 x)) :=
      (measurable_iteratedRandomMap_uncurry hg_meas m).comp
        (measurable_snd.prodMk (hg_meas.comp (measurable_fst.prodMk measurable_const)))
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply, randomMapKernel_apply]
    ext B hB
    rw [Measure.bind_apply hB (P ^ m).aemeasurable,
      lintegral_map ((P ^ m).measurable_coe hB) hg_x,
      hcomp_fn, ← Measure.map_map hp_meas e.measurable, hsplit.map_eq,
      Measure.map_apply hp_meas hB, Measure.prod_apply (hp_meas hB)]
    refine lintegral_congr fun θ ↦ ?_
    rw [ih (g θ x), Measure.map_apply (measurable_iteratedRandomMap hg_meas m (g θ x)) hB]
    rfl

/-- Countable rational intersection representation of the upper splitting event on `Fin n → ℝ` for
monotone random maps. -/
theorem upperSplitEvent_eq_iInter_rat {Θ : Type*} {n m : ℕ} {g : Θ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hg_mono : ∀ θ : Θ, Monotone (g θ)) (x_bar : Fin n → ℝ) :
    {ω : Fin m → Θ | ∀ y : Fin n → ℝ, iteratedRandomMap g ω y ≤ x_bar} =
      ⋂ q : Fin n → ℚ, {ω : Fin m → Θ | iteratedRandomMap g ω (fun i ↦ (q i : ℝ)) ≤ x_bar} := by
  ext ω
  simp only [mem_ofPred_eq, mem_iInter]
  refine ⟨fun h q ↦ h (fun i ↦ (q i : ℝ)), fun h y ↦ ?_⟩
  choose q hq using fun i : Fin n ↦ exists_rat_gt (y i)
  have hyq : y ≤ fun i : Fin n ↦ (q i : ℝ) := fun i ↦ (hq i).le
  exact (monotone_iteratedRandomMap hg_mono ω hyq).trans (h q)

/-- Borel measurability of `{ω : Fin m → Θ | ∀ y : Fin n → ℝ, iteratedRandomMap g ω y ≤ x_bar}`
under joint measurability and monotonicity of `g`. -/
theorem measurableSet_upperSplitEvent {Θ : Type*} [MeasurableSpace Θ] {n m : ℕ}
    {g : Θ → (Fin n → ℝ) → (Fin n → ℝ)} (hg_meas : Measurable (Function.uncurry g))
    (hg_mono : ∀ θ : Θ, Monotone (g θ)) (x_bar : Fin n → ℝ) :
    MeasurableSet {ω : Fin m → Θ | ∀ y : Fin n → ℝ, iteratedRandomMap g ω y ≤ x_bar} := by
  rw [upperSplitEvent_eq_iInter_rat hg_mono x_bar]
  refine MeasurableSet.iInter fun q ↦ ?_
  change MeasurableSet ((fun ω : Fin m → Θ ↦ iteratedRandomMap g ω (fun i ↦ (q i : ℝ))) ⁻¹'
    Set.Iic x_bar)
  exact isClosed_Iic.measurableSet.preimage (measurable_iteratedRandomMap hg_meas m _)

/-- Countable rational intersection representation of the lower splitting event on `Fin n → ℝ` for
monotone random maps. -/
theorem lowerSplitEvent_eq_iInter_rat {Θ : Type*} {n m : ℕ} {g : Θ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hg_mono : ∀ θ : Θ, Monotone (g θ)) (x_bar : Fin n → ℝ) :
    {ω : Fin m → Θ | ∀ y : Fin n → ℝ, x_bar ≤ iteratedRandomMap g ω y} =
      ⋂ q : Fin n → ℚ, {ω : Fin m → Θ | x_bar ≤ iteratedRandomMap g ω (fun i ↦ (q i : ℝ))} := by
  ext ω
  simp only [mem_ofPred_eq, mem_iInter]
  refine ⟨fun h q ↦ h (fun i ↦ (q i : ℝ)), fun h y ↦ ?_⟩
  choose q hq using fun i : Fin n ↦ exists_rat_lt (y i)
  have hqy : (fun i : Fin n ↦ (q i : ℝ)) ≤ y := fun i ↦ (hq i).le
  exact (h q).trans (monotone_iteratedRandomMap hg_mono ω hqy)

/-- Borel measurability of `{ω : Fin m → Θ | ∀ y : Fin n → ℝ, x_bar ≤ iteratedRandomMap g ω y}`
under joint measurability and monotonicity of `g`. -/
theorem measurableSet_lowerSplitEvent {Θ : Type*} [MeasurableSpace Θ] {n m : ℕ}
    {g : Θ → (Fin n → ℝ) → (Fin n → ℝ)} (hg_meas : Measurable (Function.uncurry g))
    (hg_mono : ∀ θ : Θ, Monotone (g θ)) (x_bar : Fin n → ℝ) :
    MeasurableSet {ω : Fin m → Θ | ∀ y : Fin n → ℝ, x_bar ≤ iteratedRandomMap g ω y} := by
  rw [lowerSplitEvent_eq_iInter_rat hg_mono x_bar]
  refine MeasurableSet.iInter fun q ↦ ?_
  change MeasurableSet ((fun ω : Fin m → Θ ↦ iteratedRandomMap g ω (fun i ↦ (q i : ℝ))) ⁻¹'
    Set.Ici x_bar)
  exact isClosed_Ici.measurableSet.preimage (measurable_iteratedRandomMap hg_meas m _)

/-- Product lower bound `s₁ * s₂ ≤ orderedErgodicityCoeff (randomMapKernel ν g hg_meas ^ m)` under
the Bhattacharya–Lee splitting events around `x_bar : Fin n → ℝ`. -/
theorem mul_splitProb_le_orderedErgodicityCoeff_randomMapKernel_pow
    {Θ : Type*} [MeasurableSpace Θ] {n m : ℕ} (ν : Measure Θ) [IsProbabilityMeasure ν]
    {g : Θ → (Fin n → ℝ) → (Fin n → ℝ)} (hg_meas : Measurable (Function.uncurry g))
    (x_bar : Fin n → ℝ) :
    (Measure.pi fun _ : Fin m ↦ ν).real
        {ω : Fin m → Θ | ∀ y : Fin n → ℝ, iteratedRandomMap g ω y ≤ x_bar} *
      (Measure.pi fun _ : Fin m ↦ ν).real
        {ω : Fin m → Θ | ∀ y : Fin n → ℝ, x_bar ≤ iteratedRandomMap g ω y} ≤
      orderedErgodicityCoeff (randomMapKernel ν g hg_meas ^ m) := by
  let P := randomMapKernel ν g hg_meas
  let _ : IsMarkovKernel (P ^ m) := isMarkovKernel_pow P m
  let ν_m := Measure.pi fun _ : Fin m ↦ ν
  rw [orderedErgodicityCoeff_def]
  refine le_csInf ⟨_, ⟨(0, 0), rfl⟩⟩ ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  have hs₁ : ν_m.real {ω : Fin m → Θ | ∀ z : Fin n → ℝ, iteratedRandomMap g ω z ≤ x_bar} ≤
      ((P ^ m : Kernel _ _) x).real (Set.Iic x_bar) := by
    rw [randomMapKernel_pow_apply, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_iteratedRandomMap hg_meas m x) isClosed_Iic.measurableSet]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (ν_m.mono fun ω hω ↦ hω x)
  have hs₂ : ν_m.real {ω : Fin m → Θ | ∀ z : Fin n → ℝ, x_bar ≤ iteratedRandomMap g ω z} ≤
      ((P ^ m : Kernel _ _) y).real (Set.Ici x_bar) := by
    rw [randomMapKernel_pow_apply, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_iteratedRandomMap hg_meas m y) isClosed_Ici.measurableSet]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (ν_m.mono fun ω hω ↦ hω y)
  exact (mul_le_mul hs₁ hs₂ measureReal_nonneg measureReal_nonneg).trans
    (mul_measureReal_Iic_Ici_le_orderedAffinity ((P ^ m : Kernel _ _) x)
      ((P ^ m : Kernel _ _) y) x_bar)

/-- Bhattacharya–Lee (1988) exponential stability theorem on `Fin n → ℝ`, recovered from uniform
ergodicity in total ordered variation: if an i.i.d. sequence of order-preserving measurable random
maps `g` on `Fin n → ℝ` satisfies the `m`-step splitting condition (`s₁ > 0` and `s₂ > 0`) around
some `x_bar : Fin n → ℝ` for `m > 0`, then `P := randomMapKernel ν g hg_meas` has a unique
stationary probability measure `π` and both `sup_x totalOrderedVariation ((P ^ t) x) π` and
`sup_x bhattacharyaDist ((P ^ t) x) π` decay geometrically at rate `(1 - s₁ * s₂) ^ (t / m)`. -/
theorem bhattacharya_lee_splitting
    {Θ : Type*} [MeasurableSpace Θ] {n m : ℕ} (hm : 0 < m)
    (ν : Measure Θ) [IsProbabilityMeasure ν]
    {g : Θ → (Fin n → ℝ) → (Fin n → ℝ)} (hg_meas : Measurable (Function.uncurry g))
    (hg_mono : ∀ θ : Θ, Monotone (g θ)) {x_bar : Fin n → ℝ}
    (hs₁ : 0 < (Measure.pi fun _ : Fin m ↦ ν).real
      {ω : Fin m → Θ | ∀ y : Fin n → ℝ, iteratedRandomMap g ω y ≤ x_bar})
    (hs₂ : 0 < (Measure.pi fun _ : Fin m ↦ ν).real
      {ω : Fin m → Θ | ∀ y : Fin n → ℝ, x_bar ≤ iteratedRandomMap g ω y}) :
    let P := randomMapKernel ν g hg_meas
    let s₁ := (Measure.pi fun _ : Fin m ↦ ν).real
      {ω : Fin m → Θ | ∀ y : Fin n → ℝ, iteratedRandomMap g ω y ≤ x_bar}
    let s₂ := (Measure.pi fun _ : Fin m ↦ ν).real
      {ω : Fin m → Θ | ∀ y : Fin n → ℝ, x_bar ≤ iteratedRandomMap g ω y}
    ∃ π : Measure (Fin n → ℝ), IsProbabilityMeasure π ∧ P.Invariant π ∧
      (∀ π' : Measure (Fin n → ℝ), IsProbabilityMeasure π' → P.Invariant π' → π' = π) ∧
      (∀ t : ℕ,
        sSup (Set.range fun x : Fin n → ℝ ↦ totalOrderedVariation ((P ^ t : Kernel _ _) x) π) ≤
          2 * (1 - s₁ * s₂) ^ (t / m)) ∧
      (∀ t : ℕ,
        sSup (Set.range fun x : Fin n → ℝ ↦ bhattacharyaDist ((P ^ t : Kernel _ _) x) π) ≤
          4 * (1 - s₁ * s₂) ^ (t / m)) ∧
      Tendsto (fun t : ℕ ↦
        sSup (Set.range fun x : Fin n → ℝ ↦ totalOrderedVariation ((P ^ t : Kernel _ _) x) π))
        atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ ↦
        sSup (Set.range fun x : Fin n → ℝ ↦ bhattacharyaDist ((P ^ t : Kernel _ _) x) π))
        atTop (𝓝 0) := by
  dsimp only
  set P := randomMapKernel ν g hg_meas
  set s₁ := (Measure.pi fun _ : Fin m ↦ ν).real
    {ω : Fin m → Θ | ∀ y : Fin n → ℝ, iteratedRandomMap g ω y ≤ x_bar}
  set s₂ := (Measure.pi fun _ : Fin m ↦ ν).real
    {ω : Fin m → Θ | ∀ y : Fin n → ℝ, x_bar ≤ iteratedRandomMap g ω y}
  have hP_mono : IsStochasticallyMonotoneKernel P :=
    isStochasticallyMonotoneKernel_randomMapKernel ν hg_meas hg_mono
  have hs_le_σ : s₁ * s₂ ≤ orderedErgodicityCoeff (P ^ m) :=
    mul_splitProb_le_orderedErgodicityCoeff_randomMapKernel_pow ν hg_meas x_bar
  have hs_pos : 0 < s₁ * s₂ := mul_pos hs₁ hs₂
  have hσ_pos : 0 < orderedErgodicityCoeff (P ^ m) := hs_pos.trans_le hs_le_σ
  obtain ⟨π, hπ_prob, hπ_inv, hπ_uniq, hrate, _⟩ :=
    exists_unique_stationary_and_geometric_totalOrderedVariation hP_mono hm hσ_pos
  let _ : IsProbabilityMeasure π := hπ_prob
  let _ : IsMarkovKernel (P ^ m) := isMarkovKernel_pow P m
  have h1_σ_nn : 0 ≤ 1 - orderedErgodicityCoeff (P ^ m) :=
    sub_nonneg.2 (orderedErgodicityCoeff_le_one (P ^ m))
  have h1_s_nn : 0 ≤ 1 - s₁ * s₂ := by linarith
  have h1_s_lt : 1 - s₁ * s₂ < 1 := by linarith
  have hpoint_γ : ∀ (t : ℕ) (x : Fin n → ℝ),
      totalOrderedVariation ((P ^ t : Kernel _ _) x) π ≤ 2 * (1 - s₁ * s₂) ^ (t / m) := by
    intro t x
    let _ : IsMarkovKernel (P ^ t) := isMarkovKernel_pow P t
    have hr := hrate (Measure.dirac x) inferInstance t
    rw [comp_dirac_apply] at hr
    have hle2 : totalOrderedVariation (Measure.dirac x) π ≤ 2 :=
      totalOrderedVariation_le_two (Measure.dirac x) π
    have hpow_le : (1 - orderedErgodicityCoeff (P ^ m)) ^ (t / m) ≤ (1 - s₁ * s₂) ^ (t / m) :=
      pow_le_pow_left₀ h1_σ_nn (by linarith) (t / m)
    calc totalOrderedVariation ((P ^ t : Kernel _ _) x) π
        ≤ (1 - orderedErgodicityCoeff (P ^ m)) ^ (t / m) *
            totalOrderedVariation (Measure.dirac x) π := hr
      _ ≤ (1 - orderedErgodicityCoeff (P ^ m)) ^ (t / m) * 2 :=
          mul_le_mul_of_nonneg_left hle2 (pow_nonneg h1_σ_nn (t / m))
      _ ≤ (1 - s₁ * s₂) ^ (t / m) * 2 := mul_le_mul_of_nonneg_right hpow_le zero_le_two
      _ = 2 * (1 - s₁ * s₂) ^ (t / m) := mul_comm _ 2
  have hpoint_β : ∀ (t : ℕ) (x : Fin n → ℝ),
      bhattacharyaDist ((P ^ t : Kernel _ _) x) π ≤ 4 * (1 - s₁ * s₂) ^ (t / m) := by
    intro t x
    let _ : IsMarkovKernel (P ^ t) := isMarkovKernel_pow P t
    have h2 := bhattacharyaDist_le_two_mul_totalOrderedVariation ((P ^ t : Kernel _ _) x) π
    linarith [hpoint_γ t x]
  have hsup_γ : ∀ t : ℕ,
      sSup (Set.range fun x : Fin n → ℝ ↦ totalOrderedVariation ((P ^ t : Kernel _ _) x) π) ≤
        2 * (1 - s₁ * s₂) ^ (t / m) := fun t ↦ by
    refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact hpoint_γ t x
  have hsup_β : ∀ t : ℕ,
      sSup (Set.range fun x : Fin n → ℝ ↦ bhattacharyaDist ((P ^ t : Kernel _ _) x) π) ≤
        4 * (1 - s₁ * s₂) ^ (t / m) := fun t ↦ by
    refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact hpoint_β t x
  have hgeom₁ : Tendsto (fun t : ℕ ↦ (1 - s₁ * s₂) ^ (t / m)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h1_s_nn h1_s_lt).comp
      (Nat.tendsto_div_const_atTop hm.ne')
  have htend_γ : Tendsto (fun t : ℕ ↦
      sSup (Set.range fun x : Fin n → ℝ ↦ totalOrderedVariation ((P ^ t : Kernel _ _) x) π))
      atTop (𝓝 0) := by
    have hg2 : Tendsto (fun t : ℕ ↦ 2 * (1 - s₁ * s₂) ^ (t / m)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hgeom₁.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg2 (fun t ↦ ?_) hsup_γ
    let _ : IsMarkovKernel (P ^ t) := isMarkovKernel_pow P t
    have hbdd : BddAbove
        (Set.range fun x : Fin n → ℝ ↦ totalOrderedVariation ((P ^ t : Kernel _ _) x) π) :=
      ⟨_, by rintro _ ⟨x, rfl⟩; exact hpoint_γ t x⟩
    exact (totalOrderedVariation_nonneg ((P ^ t : Kernel _ _) 0) π).trans (le_csSup hbdd ⟨0, rfl⟩)
  have htend_β : Tendsto (fun t : ℕ ↦
      sSup (Set.range fun x : Fin n → ℝ ↦ bhattacharyaDist ((P ^ t : Kernel _ _) x) π))
      atTop (𝓝 0) := by
    have hg4 : Tendsto (fun t : ℕ ↦ 4 * (1 - s₁ * s₂) ^ (t / m)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hgeom₁.const_mul 4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg4 (fun t ↦ ?_) hsup_β
    let _ : IsMarkovKernel (P ^ t) := isMarkovKernel_pow P t
    have hbdd : BddAbove
        (Set.range fun x : Fin n → ℝ ↦ bhattacharyaDist ((P ^ t : Kernel _ _) x) π) :=
      ⟨_, by rintro _ ⟨x, rfl⟩; exact hpoint_β t x⟩
    exact (bhattacharyaDist_nonneg ((P ^ t : Kernel _ _) 0) π).trans (le_csSup hbdd ⟨0, rfl⟩)
  exact ⟨π, hπ_prob, hπ_inv, hπ_uniq, hsup_γ, hsup_β, htend_γ, htend_β⟩

end BhattacharyaLee

/-! ### Hopenhayn–Prescott (1992, Theorem 2) on Compact Ordered Metric Spaces -/

section HopenhaynPrescott

private lemma polishSpace_of_metricSpace_compactSpace (S : Type*) [MetricSpace S]
    [CompactSpace S] : PolishSpace S := by
  obtain ⟨t, -, ht_cnt, ht_cl⟩ := (isCompact_univ (X := S)).exists_countable_dense_subset
  let _ : TopologicalSpace.SeparableSpace S := ⟨⟨t, ht_cnt, fun x ↦ ht_cl (mem_univ x)⟩⟩
  infer_instance

private lemma isTightMeasureSet_of_compactSpace {S : Type*}
    [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S] (A : Set (Measure S)) :
    IsTightMeasureSet A := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε _
  refine ⟨Set.univ, isCompact_univ, fun μ _ ↦ ?_⟩
  simp

/-- Endpoint coupling lower bound on a preordered measurable space with least and greatest
elements: `((P ^ m) ⊤).real (Set.Icc ⊥ x_bar) * ((P ^ m) ⊥).real (Set.Icc x_bar ⊤) ≤
orderedAffinity ((P ^ m) ⊤) ((P ^ m) ⊥)`. -/
theorem mul_measureReal_Icc_le_orderedAffinity_top_bot
    {S : Type*} [MeasurableSpace S] [Preorder S] [BoundedOrder S]
    (P : Kernel S S) [IsMarkovKernel P] (m : ℕ) (x_bar : S) :
    ((P ^ m : Kernel S S) ⊤).real (Set.Icc ⊥ x_bar) *
        ((P ^ m : Kernel S S) ⊥).real (Set.Icc x_bar ⊤) ≤
      orderedAffinity ((P ^ m : Kernel S S) ⊤) ((P ^ m : Kernel S S) ⊥) := by
  let _ : IsMarkovKernel (P ^ m) := isMarkovKernel_pow P m
  rw [Icc_bot, Icc_top]
  exact mul_measureReal_Iic_Ici_le_orderedAffinity ((P ^ m : Kernel S S) ⊤)
    ((P ^ m : Kernel S S) ⊥) x_bar

/-- Positivity of `orderedErgodicityCoeff (P ^ m)` under Hopenhayn and Prescott's monotone mixing
condition `(P ^ m) ⊥ (Set.Icc x_bar ⊤) > 0` and `(P ^ m) ⊤ (Set.Icc ⊥ x_bar) > 0`. -/
theorem orderedErgodicityCoeff_pow_pos_of_monotone_mixing
    {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    [PartialOrder S] [OrderClosedTopology S] [BoundedOrder S]
    {P : Kernel S S} [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P)
    {x_bar : S} {m : ℕ}
    (h_bot : 0 < (P ^ m : Kernel S S) ⊥ (Set.Icc x_bar ⊤))
    (h_top : 0 < (P ^ m : Kernel S S) ⊤ (Set.Icc ⊥ x_bar)) :
    0 < orderedErgodicityCoeff (P ^ m) := by
  let _ : PolishSpace S := polishSpace_of_metricSpace_compactSpace S
  let _ : IsMarkovKernel (P ^ m) := isMarkovKernel_pow P m
  have hPm_mono : IsStochasticallyMonotoneKernel (P ^ m) :=
    isStochasticallyMonotoneKernel_pow hP m
  have htop_real : 0 < ((P ^ m : Kernel S S) ⊤).real (Set.Icc ⊥ x_bar) :=
    ENNReal.toReal_pos h_top.ne' (measure_ne_top _ _)
  have hbot_real : 0 < ((P ^ m : Kernel S S) ⊥).real (Set.Icc x_bar ⊤) :=
    ENNReal.toReal_pos h_bot.ne' (measure_ne_top _ _)
  have haff_pos : 0 < orderedAffinity ((P ^ m : Kernel S S) ⊤) ((P ^ m : Kernel S S) ⊥) :=
    (mul_pos htop_real hbot_real).trans_le
      (mul_measureReal_Icc_le_orderedAffinity_top_bot P m x_bar)
  refine haff_pos.trans_le ?_
  rw [orderedErgodicityCoeff_def]
  refine le_csInf ⟨_, ⟨(⊥, ⊥), rfl⟩⟩ ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  have hdom_x : IsStochasticallyDominated (Measure.dirac x) (Measure.dirac (⊤ : S)) :=
    isStochasticallyDominated_dirac_of_le le_top
  have hdom_y : IsStochasticallyDominated (Measure.dirac (⊥ : S)) (Measure.dirac y) :=
    isStochasticallyDominated_dirac_of_le bot_le
  simpa only [comp_dirac_apply] using
    orderedAffinity_comp_le_of_isStochasticallyDominated hPm_mono hdom_x hdom_y

/-- Pushforward of a Borel probability measure `μ : ProbabilityMeasure S` along the `t`-step
kernel `P ^ t`, packaged as a `ProbabilityMeasure S`. -/
def powCompProbabilityMeasure {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] (t : ℕ) (μ : ProbabilityMeasure S) :
    ProbabilityMeasure S :=
  let _ : IsMarkovKernel (P ^ t) := isMarkovKernel_pow P t
  ((P ^ t : Kernel S S) ∘ₘ (μ : Measure S)).toProbabilityMeasure

theorem powCompProbabilityMeasure_def {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] (t : ℕ) (μ : ProbabilityMeasure S) :
    powCompProbabilityMeasure P t μ =
      (let _ : IsMarkovKernel (P ^ t) := isMarkovKernel_pow P t
       ((P ^ t : Kernel S S) ∘ₘ (μ : Measure S)).toProbabilityMeasure) := by rfl

@[simp]
theorem coe_powCompProbabilityMeasure {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] (t : ℕ) (μ : ProbabilityMeasure S) :
    (powCompProbabilityMeasure P t μ : Measure S) = (P ^ t : Kernel S S) ∘ₘ (μ : Measure S) := by
  rw [powCompProbabilityMeasure_def]
  let _ : IsMarkovKernel (P ^ t) := isMarkovKernel_pow P t
  exact Measure.coe_toProbabilityMeasure _

/-- Hopenhayn–Prescott (1992) stability theorem on a compact metric space `S` with a closed
partial order and least and greatest elements `⊥, ⊤`, recovered via total-ordered-variation
uniform ergodicity and tightness on compact spaces: under the monotone mixing condition at step
`m > 0`, `P` admits a unique stationary Borel probability measure `π`, and for every initial Borel
probability measure `μ`, `(P ^ t) ∘ₘ μ` converges to `π` both in `totalOrderedVariation` and
weakly in `ProbabilityMeasure S`. -/
theorem hopenhayn_prescott_stability
    {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    [PartialOrder S] [OrderClosedTopology S] [BoundedOrder S]
    {P : Kernel S S} [IsMarkovKernel P] (hP : IsStochasticallyMonotoneKernel P)
    {x_bar : S} {m : ℕ} (hm : 0 < m)
    (h_bot : 0 < (P ^ m : Kernel S S) ⊥ (Set.Icc x_bar ⊤))
    (h_top : 0 < (P ^ m : Kernel S S) ⊤ (Set.Icc ⊥ x_bar)) :
    ∃ π : ProbabilityMeasure S, P.Invariant (π : Measure S) ∧
      (∀ π' : ProbabilityMeasure S, P.Invariant (π' : Measure S) → π' = π) ∧
      (∀ μ : ProbabilityMeasure S,
        Tendsto (fun t : ℕ ↦
          totalOrderedVariation ((P ^ t : Kernel S S) ∘ₘ (μ : Measure S)) (π : Measure S))
          atTop (𝓝 0)) ∧
      (∀ μ : ProbabilityMeasure S,
        Tendsto (fun t : ℕ ↦ powCompProbabilityMeasure P t μ) atTop (𝓝 π)) := by
  let _ : PolishSpace S := polishSpace_of_metricSpace_compactSpace S
  let _ : Nonempty S := ⟨⊥⟩
  have hσ : 0 < orderedErgodicityCoeff (P ^ m) :=
    orderedErgodicityCoeff_pow_pos_of_monotone_mixing hP h_bot h_top
  obtain ⟨π, hπ_inv, hπ_uniq⟩ := existsUnique_stationary_probabilityMeasure hP hσ
  have htov : ∀ μ : ProbabilityMeasure S,
      Tendsto (fun t : ℕ ↦
        totalOrderedVariation ((P ^ t : Kernel S S) ∘ₘ (μ : Measure S)) (π : Measure S))
        atTop (𝓝 0) :=
    fun μ ↦ tendsto_totalOrderedVariation_pow_comp_stationary hP hπ_inv hm hσ (μ : Measure S)
  refine ⟨π, hπ_inv, hπ_uniq, htov, fun μ ↦ ?_⟩
  have htov' : Tendsto (fun t : ℕ ↦
      totalOrderedVariation (powCompProbabilityMeasure P t μ : Measure S) (π : Measure S))
      atTop (𝓝 0) := by
    simpa only [coe_powCompProbabilityMeasure] using htov μ
  exact tendsto_probabilityMeasure_of_isTightMeasureSet_of_tendsto_totalOrderedVariation
    (isTightMeasureSet_of_compactSpace
      (Set.range fun t ↦ (powCompProbabilityMeasure P t μ : Measure S))) htov'

end HopenhaynPrescott

/-! ### Non-Vacuity Sanity Checks -/

section SanityChecks

/-- Concrete non-constant Markov kernel on `ℝ` minorized at `m = 1` by `(1 / 2) • Measure.dirac 0`
instantiating `uniformErgodicity_of_minorization`. -/
theorem uniformErgodicity_minorization_real_witness :
    ∃ (P : Kernel ℝ ℝ) (φ : Measure ℝ),
      IsMarkovKernel P ∧ P 0 ≠ P 1 ∧ IsFiniteMeasure φ ∧ 0 < φ.real Set.univ ∧
      (∀ x : ℝ, φ ≤ (P ^ 1 : Kernel ℝ ℝ) x) ∧ IsUniformlyErgodic P := by
  let ν : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have hprob_ν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ .univ, indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]; exact ENNReal.inv_two_add_inv_two⟩
  let g : Bool → ℝ → ℝ := fun b x ↦ if b then x / 2 else 0
  have hg_meas : Measurable (Function.uncurry g) := by
    refine measurable_from_prod_countable_right fun b ↦ ?_
    cases b <;> dsimp [Function.uncurry, g] <;> fun_prop
  let P : Kernel ℝ ℝ := randomMapKernel ν g hg_meas
  let φ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0
  have hfin_φ : IsFiniteMeasure φ := ⟨by simp [φ]⟩
  have hφ_pos : 0 < φ.real Set.univ := by
    simp only [φ, measureReal_def, smul_apply, Measure.dirac_apply' _ .univ, indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    norm_num
  have hφ_le : ∀ x : ℝ, φ ≤ (P ^ 1 : Kernel ℝ ℝ) x := fun x ↦ by
    rw [pow_one]
    refine Measure.le_iff.2 fun B hB ↦ ?_
    have hg_x : Measurable (fun b : Bool ↦ g b x) :=
      hg_meas.comp (measurable_id.prodMk measurable_const)
    rw [randomMapKernel_apply, Measure.map_apply hg_x hB]
    simp only [ν, φ, add_apply, smul_apply, Measure.dirac_apply' false (hg_x hB),
      Measure.dirac_apply' 0 hB]
    have hmem : (false ∈ (fun b : Bool ↦ g b x) ⁻¹' B) ↔ ((0 : ℝ) ∈ B) := by simp [g]
    by_cases h0 : (0 : ℝ) ∈ B <;> simp [h0, hmem]
  have hne : P 0 ≠ P 1 := by
    intro heq
    have hval := congrArg (fun m : Measure ℝ ↦ m {(0 : ℝ)}) heq
    have hg0 : Measurable (fun b : Bool ↦ g b 0) :=
      hg_meas.comp (measurable_id.prodMk measurable_const)
    have hg1 : Measurable (fun b : Bool ↦ g b 1) :=
      hg_meas.comp (measurable_id.prodMk measurable_const)
    simp only [P, randomMapKernel_apply, Measure.map_apply hg0 (measurableSet_singleton 0),
      Measure.map_apply hg1 (measurableSet_singleton 0), ν, add_apply, smul_apply,
      Measure.dirac_apply' _ (hg0 (measurableSet_singleton 0)),
      Measure.dirac_apply' _ (hg1 (measurableSet_singleton 0))] at hval
    have hf0 : false ∈ (fun b : Bool ↦ g b 0) ⁻¹' {(0 : ℝ)} := by simp [g]
    have ht0 : true ∈ (fun b : Bool ↦ g b 0) ⁻¹' {(0 : ℝ)} := by simp [g]
    have hf1 : false ∈ (fun b : Bool ↦ g b 1) ⁻¹' {(0 : ℝ)} := by simp [g]
    have ht1 : true ∉ (fun b : Bool ↦ g b 1) ⁻¹' {(0 : ℝ)} := by simp [g]
    simp only [indicator_of_mem hf0, indicator_of_mem ht0, indicator_of_mem hf1,
      indicator_of_notMem ht1, Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero,
      ENNReal.inv_two_add_inv_two] at hval
    have hval' := congrArg ENNReal.toReal hval
    norm_num at hval'
  have hue := (uniformErgodicity_of_minorization P Nat.one_pos hφ_pos hφ_le).1
  exact ⟨P, φ, inferInstance, hne, hfin_φ, hφ_pos, hφ_le, hue⟩

/-- Concrete state-dependent monotone random dynamical system on `Fin 2 → ℝ` satisfying the
Bhattacharya–Lee splitting condition around `0 : Fin 2 → ℝ`, instantiating
`bhattacharya_lee_splitting`. -/
theorem bhattacharya_lee_fin_two_witness :
    ∃ (ν : Measure Bool) (g : Bool → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (hg_meas : Measurable (Function.uncurry g)),
      IsProbabilityMeasure ν ∧ (∀ θ : Bool, Monotone (g θ)) ∧
      randomMapKernel ν g hg_meas 0 ≠ randomMapKernel ν g hg_meas 1 ∧
      ∃ π : Measure (Fin 2 → ℝ), IsProbabilityMeasure π ∧
        (randomMapKernel ν g hg_meas).Invariant π ∧
        Tendsto (fun t : ℕ ↦ sSup (Set.range fun x : Fin 2 → ℝ ↦
          bhattacharyaDist ((randomMapKernel ν g hg_meas ^ t : Kernel _ _) x) π))
          atTop (𝓝 0) := by
  let ν : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have hprob_ν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ .univ, indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]; exact ENNReal.inv_two_add_inv_two⟩
  let g : Bool → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun b y i ↦ (if b then (1 : ℝ) else -1) + max (-1 : ℝ) (min 1 (y i))
  have hg_meas : Measurable (Function.uncurry g) := by
    refine measurable_from_prod_countable_right fun b ↦ ?_
    refine measurable_pi_iff.2 fun i ↦ ?_
    cases b <;> dsimp [Function.uncurry, g]
    · exact measurable_const.add
        (measurable_const.max (measurable_const.min (measurable_pi_apply i)))
    · exact measurable_const.add
        (measurable_const.max (measurable_const.min (measurable_pi_apply i)))
  have hg_mono : ∀ θ : Bool, Monotone (g θ) := fun θ y₁ y₂ hy i ↦ by
    dsimp [g]
    linarith [max_le_max_left (-1) (min_le_min_left 1 (hy i))]
  let ν₁ := Measure.pi fun _ : Fin 1 ↦ ν
  have hs₁_sub : ({fun _ : Fin 1 ↦ false} : Set (Fin 1 → Bool)) ⊆
      {ω : Fin 1 → Bool | ∀ y : Fin 2 → ℝ, iteratedRandomMap g ω y ≤ 0} := by
    intro ω hω y i
    rw [mem_singleton_iff.1 hω]
    dsimp [iteratedRandomMap, g]
    have hle : max (-1 : ℝ) (min 1 (y i)) ≤ 1 := max_le (by norm_num) (min_le_left 1 (y i))
    linarith
  have hs₂_sub : ({fun _ : Fin 1 ↦ true} : Set (Fin 1 → Bool)) ⊆
      {ω : Fin 1 → Bool | ∀ y : Fin 2 → ℝ, 0 ≤ iteratedRandomMap g ω y} := by
    intro ω hω y i
    rw [mem_singleton_iff.1 hω]
    dsimp [iteratedRandomMap, g]
    have hge : (-1 : ℝ) ≤ max (-1 : ℝ) (min 1 (y i)) := le_max_left (-1) (min 1 (y i))
    linarith
  have hsing_false : ν₁ {fun _ : Fin 1 ↦ false} = 2⁻¹ := by
    have heq : ({fun _ : Fin 1 ↦ false} : Set (Fin 1 → Bool)) =
        Set.pi Set.univ fun _ : Fin 1 ↦ ({false} : Set Bool) := by
      ext ω; simp [funext_iff]
    rw [heq, Measure.pi_pi]
    simp [ν]
  have hsing_true : ν₁ {fun _ : Fin 1 ↦ true} = 2⁻¹ := by
    have heq : ({fun _ : Fin 1 ↦ true} : Set (Fin 1 → Bool)) =
        Set.pi Set.univ fun _ : Fin 1 ↦ ({true} : Set Bool) := by
      ext ω; simp [funext_iff]
    rw [heq, Measure.pi_pi]
    simp [ν]
  have hs₁_pos :
      0 < ν₁.real {ω : Fin 1 → Bool | ∀ y : Fin 2 → ℝ, iteratedRandomMap g ω y ≤ 0} := by
    have hle : (1 / 2 : ℝ) ≤
        ν₁.real {ω : Fin 1 → Bool | ∀ y : Fin 2 → ℝ, iteratedRandomMap g ω y ≤ 0} := by
      have hm := measureReal_mono (μ := ν₁) hs₁_sub
      rw [measureReal_def, hsing_false] at hm
      norm_num at hm
      exact hm
    linarith
  have hs₂_pos :
      0 < ν₁.real {ω : Fin 1 → Bool | ∀ y : Fin 2 → ℝ, 0 ≤ iteratedRandomMap g ω y} := by
    have hle : (1 / 2 : ℝ) ≤
        ν₁.real {ω : Fin 1 → Bool | ∀ y : Fin 2 → ℝ, 0 ≤ iteratedRandomMap g ω y} := by
      have hm := measureReal_mono (μ := ν₁) hs₂_sub
      rw [measureReal_def, hsing_true] at hm
      norm_num at hm
      exact hm
    linarith
  have hne : randomMapKernel ν g hg_meas 0 ≠ randomMapKernel ν g hg_meas 1 := by
    intro heq
    let s : Set (Fin 2 → ℝ) := {(0 : Fin 2 → ℝ)}
    have hs : MeasurableSet s := measurableSet_singleton 0
    have hval := congrArg (fun m : Measure (Fin 2 → ℝ) ↦ m s) heq
    have hg0 : Measurable (fun b : Bool ↦ g b 0) :=
      hg_meas.comp (measurable_id.prodMk measurable_const)
    have hg1 : Measurable (fun b : Bool ↦ g b 1) :=
      hg_meas.comp (measurable_id.prodMk measurable_const)
    rw [randomMapKernel_apply, randomMapKernel_apply, Measure.map_apply hg0 hs,
      Measure.map_apply hg1 hs] at hval
    have hf0 : false ∉ (fun b : Bool ↦ g b 0) ⁻¹' s := by
      simp [s, g, funext_iff]
    have ht0 : true ∉ (fun b : Bool ↦ g b 0) ⁻¹' s := by
      simp [s, g, funext_iff]
    have hf1 : false ∈ (fun b : Bool ↦ g b 1) ⁻¹' s := by
      simp [s, g, funext_iff]
    have ht1 : true ∉ (fun b : Bool ↦ g b 1) ⁻¹' s := by
      simp [s, g, funext_iff]
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ (hg0 hs),
      Measure.dirac_apply' _ (hg1 hs), indicator_of_notMem hf0, indicator_of_notMem ht0,
      indicator_of_mem hf1, indicator_of_notMem ht1, Pi.one_apply, smul_eq_mul, mul_one,
      mul_zero, add_zero] at hval
    have hval' := congrArg ENNReal.toReal hval
    norm_num at hval'
  obtain ⟨π, hπ_prob, hπ_inv, -, -, -, -, htend_β⟩ :=
    bhattacharya_lee_splitting Nat.one_pos ν hg_meas hg_mono hs₁_pos hs₂_pos
  exact ⟨ν, g, hg_meas, hprob_ν, hg_mono, hne, π, hπ_prob, hπ_inv, htend_β⟩

/-- Concrete state-dependent monotone Markov kernel on the compact interval `Set.Icc (0 : ℝ) 1`
satisfying the Hopenhayn–Prescott monotone mixing condition around `1 / 2`, instantiating
`hopenhayn_prescott_stability`. -/
theorem hopenhayn_prescott_unitInterval_witness :
    ∃ (P : Kernel unitInterval unitInterval) (x_bar : unitInterval) (hmarkov : IsMarkovKernel P),
      IsStochasticallyMonotoneKernel P ∧ P ⊥ ≠ P ⊤ ∧
      0 < (P ^ 1 : Kernel unitInterval unitInterval) ⊥ (Set.Icc x_bar ⊤) ∧
      0 < (P ^ 1 : Kernel unitInterval unitInterval) ⊤ (Set.Icc ⊥ x_bar) ∧
      ∃ π : ProbabilityMeasure unitInterval, P.Invariant (π : Measure unitInterval) ∧
        ∀ μ : ProbabilityMeasure unitInterval,
          Tendsto (fun t : ℕ ↦ @powCompProbabilityMeasure _ _ P hmarkov t μ) atTop (𝓝 π) := by
  let ν : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have hprob_ν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ .univ, indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]; exact ENNReal.inv_two_add_inv_two⟩
  let h : Bool → unitInterval → unitInterval := fun b x ↦
    if b then ⟨(x : ℝ) / 2 + 1 / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
    else ⟨(x : ℝ) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
  have hh_meas : Measurable (Function.uncurry h) := by
    refine measurable_from_prod_countable_right fun b ↦ ?_
    cases b <;> dsimp [Function.uncurry, h]
    · exact Continuous.measurable (Continuous.subtype_mk (by fun_prop) _)
    · exact Continuous.measurable (Continuous.subtype_mk (by fun_prop) _)
  have hh_mono : ∀ b : Bool, Monotone (h b) := fun b x₁ x₂ hx ↦ by
    have hx' : (x₁ : ℝ) ≤ (x₂ : ℝ) := hx
    cases b <;> dsimp [h] <;> exact Subtype.mk_le_mk.2 (by linarith)
  let P : Kernel unitInterval unitInterval := randomMapKernel ν h hh_meas
  have hP_mono : IsStochasticallyMonotoneKernel P :=
    isStochasticallyMonotoneKernel_randomMapKernel ν hh_meas hh_mono
  let x_bar : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h_bot : 0 < (P ^ 1 : Kernel unitInterval unitInterval) ⊥ (Set.Icc x_bar ⊤) := by
    have hh_b : Measurable (fun b : Bool ↦ h b ⊥) :=
      hh_meas.comp (measurable_id.prodMk measurable_const)
    rw [pow_one, randomMapKernel_apply, Measure.map_apply hh_b isClosed_Icc.measurableSet]
    have hmem : true ∈ (fun b : Bool ↦ h b ⊥) ⁻¹' Set.Icc x_bar ⊤ := by
      refine ⟨?_, le_top⟩
      change (1 / 2 : ℝ) ≤ ((⊥ : unitInterval) : ℝ) / 2 + 1 / 2
      have h0 : ((⊥ : unitInterval) : ℝ) = 0 := rfl
      linarith
    have hpos : (2⁻¹ : ℝ≥0∞) ≤ ν ((fun b : Bool ↦ h b ⊥) ⁻¹' Set.Icc x_bar ⊤) := by
      simp only [ν, add_apply, smul_apply,
        Measure.dirac_apply' true (hh_b isClosed_Icc.measurableSet),
        indicator_of_mem hmem, Pi.one_apply, smul_eq_mul, mul_one]
      exact le_add_self
    exact lt_of_lt_of_le (by norm_num) hpos
  have h_top : 0 < (P ^ 1 : Kernel unitInterval unitInterval) ⊤ (Set.Icc ⊥ x_bar) := by
    have hh_t : Measurable (fun b : Bool ↦ h b ⊤) :=
      hh_meas.comp (measurable_id.prodMk measurable_const)
    rw [pow_one, randomMapKernel_apply, Measure.map_apply hh_t isClosed_Icc.measurableSet]
    have hmem : false ∈ (fun b : Bool ↦ h b ⊤) ⁻¹' Set.Icc ⊥ x_bar := by
      refine ⟨bot_le, ?_⟩
      change ((⊤ : unitInterval) : ℝ) / 2 ≤ 1 / 2
      have h1 : ((⊤ : unitInterval) : ℝ) = 1 := rfl
      linarith
    have hpos : (2⁻¹ : ℝ≥0∞) ≤ ν ((fun b : Bool ↦ h b ⊤) ⁻¹' Set.Icc ⊥ x_bar) := by
      simp only [ν, add_apply, smul_apply,
        Measure.dirac_apply' false (hh_t isClosed_Icc.measurableSet),
        indicator_of_mem hmem, Pi.one_apply, smul_eq_mul, mul_one]
      exact le_self_add
    exact lt_of_lt_of_le (by norm_num) hpos
  have hne : P ⊥ ≠ P ⊤ := by
    intro heq
    have hval := congrArg (fun m : Measure unitInterval ↦ m {(⊥ : unitInterval)}) heq
    have hh_b : Measurable (fun b : Bool ↦ h b ⊥) :=
      hh_meas.comp (measurable_id.prodMk measurable_const)
    have hh_t : Measurable (fun b : Bool ↦ h b ⊤) :=
      hh_meas.comp (measurable_id.prodMk measurable_const)
    have hs : MeasurableSet ({(⊥ : unitInterval)} : Set unitInterval) :=
      measurableSet_singleton ⊥
    rw [randomMapKernel_apply, randomMapKernel_apply, Measure.map_apply hh_b hs,
      Measure.map_apply hh_t hs] at hval
    have hfb : false ∈ (fun b : Bool ↦ h b ⊥) ⁻¹' {(⊥ : unitInterval)} := by
      simp only [mem_preimage, mem_singleton_iff, h]
      ext; change (0 : ℝ) / 2 = 0; norm_num
    have hft : false ∉ (fun b : Bool ↦ h b ⊤) ⁻¹' {(⊥ : unitInterval)} := by
      simp only [mem_preimage, mem_singleton_iff, h]
      intro hc
      have hc' : (1 : ℝ) / 2 = 0 := congrArg Subtype.val hc
      norm_num at hc'
    have htt : true ∉ (fun b : Bool ↦ h b ⊤) ⁻¹' {(⊥ : unitInterval)} := by
      simp only [mem_preimage, mem_singleton_iff, h]
      intro hc
      have hc' : (1 : ℝ) / 2 + 1 / 2 = 0 := congrArg Subtype.val hc
      norm_num at hc'
    simp [ν, add_apply, smul_apply, Measure.dirac_apply' _ (hh_b hs),
      Measure.dirac_apply' _ (hh_t hs), hfb, hft, htt] at hval
  obtain ⟨π, hπ_inv, -, -, hweak⟩ :=
    hopenhayn_prescott_stability hP_mono Nat.one_pos h_bot h_top
  exact ⟨P, x_bar, inferInstance, hP_mono, hne, h_bot, h_top, π, hπ_inv, hweak⟩

end SanityChecks

end Papers.arxiv_2410_00472
