module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreyas Jain, V. Arvind Rameshwar, Navin
   Kashyap, "Estimating the Weight Enumerators of Reed-Muller Codes via Sampling",
   arXiv:2403.05893 (v1), https://arxiv.org/abs/2403.05893v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Papers.arxiv_2403_05893.GibbsAndCooling
public import Papers.arxiv_2403_05893.ReedMullerFoundations

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Nearest-Neighbor Metropolis Sampler, Ergodicity, and Spectrum Check

This module formalizes the nearest-neighbor Metropolis Markov chain on linear codes (and
specifically binary Reed–Muller codes `RM(m, r)`), its uniform `(m - r)`-flat proposal generator,
ergodicity (irreducibility, aperiodicity, and primitivity), total-variation convergence, weight
spectrum check soundness, and practical adaptive cooling termination from Sections III-B–III-C
(`mainresults.tex`) and Section IV (`numerics.tex`) of Jain–Rameshwar–Kashyap
(`arXiv:2403.05893v1`):

* Symmetric nearest-neighbor proposal transition matrix `proposalMatrix C Δ` (`eq:proposal`,
  `mainresults.tex:125-130`), row-stochasticity, and exact pushforward equivalence with uniform
  full-rank `(m - r) × m` flat sampling (`alg:sample` Steps 5–7, `mainresults.tex:157-159`).
* Metropolis transition matrix `metropolisMatrix C Δ E β` (`alg:sample` Step 8 &
  `mainresults.tex:132, 144-146, 161`), Gibbs ratio simplification, bridge to
  `ProbabilityTheory.mhKernel` on `Measure.count`, row-stochasticity, detailed balance
  (`IsReversibleMeasure`), and stationarity (`IsStationaryMeasure`).
* Irreducibility (`isIrreducible_metropolisMatrix`) from `Submodule.span (ZMod 2) Δ = C`,
  aperiodicity and primitivity (`isPrimitive_metropolisMatrix_of_strictMono`) from any strictly
  downhill neighbor transition (`mainresults.tex:144-146`), and unconditional primitivity
  (`isPrimitive_rmMetropolis`) and total-variation mixing (`tendsto_maxTvDist_rmMetropolis`,
  `exists_mixing_rmMetropolis`) for `RM(m, r)` across all `1 ≤ r ≤ m`, `0 < β`, and `ω : ℕ`.
* Soundness `sampledSpectrum_subset_weightSpectrum` (`Ŝ ⊆ S`) of the weight-spectrum check
  (`alg:check`, `mainresults.tex:168-187`) and the `⌈|C| / δ⌉` iteration bound
  `practicalTrajectory_terminates_le` for the adaptive cooling loop (`alg:estimateprac`,
  `numerics.tex:6-26`).

## Source correspondence

* `mainresults.tex:125-130, 157-159`: `proposalMatrix`, `proposalMatrix_symm`,
  `isStochasticMatrix_proposalMatrix`, `pmf_map_rmProposalStep_eq_proposalMatrix`.
* `mainresults.tex:132, 144-146, 161`: `metropolisMatrix`, `metropolisMatrix_min_ratio_eq`,
  `metropolisMatrix_eq_toMatrix_mhKernel`, `isStochasticMatrix_metropolisMatrix`,
  `isReversibleMeasure_metropolisMatrix`, `isStationaryMeasure_metropolisMatrix`.
* `mainresults.tex:144-146`: `isIrreducible_metropolisMatrix`, `isIrreducible_rmMetropolis`,
  `isPrimitive_metropolisMatrix_of_strictMono`, `isPrimitive_rmMetropolis`,
  `tendsto_maxTvDist_rmMetropolis`, `exists_mixing_rmMetropolis`.
* `mainresults.tex:168-187`: `sampledSpectrum`, `sampledSpectrum_subset_weightSpectrum`.
* `numerics.tex:6-26`: `practicalStep`, `practicalTrajectory`, `practicalTrajectory_terminates_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05893

open Finset Filter Matrix MeasureTheory ProbabilityTheory Submodule TauCeti
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Symmetric nearest-neighbor proposal matrix (`eq:proposal`) -/

section ProposalMatrix

variable {ι : Type*}

/-- Nearest-neighbor proposal matrix `P(c₁, c₂) = 1 / |Δ|` when `c₂ - c₁ ∈ Δ` and `0` otherwise
(`eq:proposal`, `mainresults.tex:125-130`). -/
@[expose] noncomputable def proposalMatrix (C : LinearCode (ZMod 2) ι) (Δ : Set (ι → ZMod 2)) :
    Matrix ↥C ↥C ℝ :=
  fun c₁ c₂ ↦ Δ.indicator (fun _ ↦ (Nat.card ↥Δ : ℝ)⁻¹) (c₂.1 - c₁.1)

lemma proposalMatrix_def (C : LinearCode (ZMod 2) ι) (Δ : Set (ι → ZMod 2)) :
    proposalMatrix C Δ =
      fun c₁ c₂ ↦ Δ.indicator (fun _ ↦ (Nat.card ↥Δ : ℝ)⁻¹) (c₂.1 - c₁.1) := rfl

lemma proposalMatrix_apply (C : LinearCode (ZMod 2) ι) (Δ : Set (ι → ZMod 2)) (c₁ c₂ : ↥C) :
    proposalMatrix C Δ c₁ c₂ =
      Δ.indicator (fun _ ↦ (Nat.card ↥Δ : ℝ)⁻¹) (c₂.1 - c₁.1) := rfl

lemma proposalMatrix_apply_mem (C : LinearCode (ZMod 2) ι) {Δ : Set (ι → ZMod 2)}
    {c₁ c₂ : ↥C} (h : c₂.1 - c₁.1 ∈ Δ) :
    proposalMatrix C Δ c₁ c₂ = (Nat.card ↥Δ : ℝ)⁻¹ :=
  Set.indicator_of_mem h _

lemma proposalMatrix_apply_notMem (C : LinearCode (ZMod 2) ι) {Δ : Set (ι → ZMod 2)}
    {c₁ c₂ : ↥C} (h : c₂.1 - c₁.1 ∉ Δ) :
    proposalMatrix C Δ c₁ c₂ = 0 :=
  Set.indicator_of_notMem h _

lemma proposalMatrix_nonneg (C : LinearCode (ZMod 2) ι) (Δ : Set (ι → ZMod 2)) (c₁ c₂ : ↥C) :
    0 ≤ proposalMatrix C Δ c₁ c₂ := by
  by_cases h : c₂.1 - c₁.1 ∈ Δ
  · rw [proposalMatrix_apply_mem C h]; positivity
  · rw [proposalMatrix_apply_notMem C h]

private lemma zmod_two_vec_sub_eq_add (x y : ι → ZMod 2) : x - y = x + y := by
  ext i
  have h : x i - y i = x i + y i := by
    generalize x i = a, y i = b
    fin_cases a <;> fin_cases b <;> decide
  exact h

private lemma zmod_two_vec_sub_comm (x y : ι → ZMod 2) : x - y = y - x := by
  rw [zmod_two_vec_sub_eq_add, zmod_two_vec_sub_eq_add, add_comm]

/-- Symmetry of the nearest-neighbor proposal matrix `P(c₁, c₂) = P(c₂, c₁)` over `𝔽_2`
(`mainresults.tex:132`). -/
theorem proposalMatrix_symm (C : LinearCode (ZMod 2) ι) (Δ : Set (ι → ZMod 2)) (c₁ c₂ : ↥C) :
    proposalMatrix C Δ c₁ c₂ = proposalMatrix C Δ c₂ c₁ := by
  simp only [proposalMatrix_apply, zmod_two_vec_sub_comm c₂.1 c₁.1]

/-- When `Δ` is a nonempty subset of `C`, `proposalMatrix C Δ` is row-stochastic
(`mainresults.tex:125-130`). -/
theorem isStochasticMatrix_proposalMatrix (C : LinearCode (ZMod 2) ι) [Fintype ↥C]
    {Δ : Set (ι → ZMod 2)} (hΔ_ne : Δ.Nonempty) (hΔ_sub : Δ ⊆ (C : Set (ι → ZMod 2))) :
    IsStochasticMatrix (proposalMatrix C Δ) := by
  classical
  have hfinΔ : Finite ↥Δ :=
    Finite.of_injective (fun d : ↥Δ ↦ (⟨d.1, hΔ_sub d.2⟩ : ↥C))
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  let _ : Fintype ↥Δ := Fintype.ofFinite ↥Δ
  refine ⟨proposalMatrix_nonneg C Δ, fun c₁ ↦ ?_⟩
  have hbij : #{c₂ : ↥C | c₂.1 - c₁.1 ∈ Δ} = Nat.card ↥Δ := by
    rw [Nat.card_eq_fintype_card]
    refine Finset.card_bij
      (fun c₂ hc ↦ (⟨c₂.1 - c₁.1, (Finset.mem_filter.mp hc).2⟩ : ↥Δ))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)))
      (fun d _ ↦ ?_)
    refine ⟨⟨d.1 + c₁.1, C.add_mem (hΔ_sub d.2) c₁.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_right]
      exact d.2
    · ext i; simp
  have hcard_pos : 0 < Nat.card ↥Δ := by
    rw [Nat.card_eq_fintype_card]
    rcases hΔ_ne with ⟨d₀, hd₀⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨d₀, hd₀⟩⟩
  simp only [proposalMatrix_apply, Set.indicator_apply, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul, hbij]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hcard_pos.ne')

end ProposalMatrix

/-! ### 2. Exact bridge to `alg:sample` Steps 5–7 on `RM(m, r)` -/

section FlatProposalBridge

/-- For `RM(m, r)` (`r ≤ m`), sampling `(A, b)` uniformly from `FullRankAffineMatrix m r × 𝔽_2^m`
(`uniformAffineSamplePMF m r`) and shifting `c₁` by the indicator of the `(m - r)`-flat
`sampleAffineFlat A b` produces `c₂` with exact probability
`proposalMatrix (rmCode m r) (rmMinWeightSet m r) c₁ c₂` (`alg:sample` Steps 5–7,
`mainresults.tex:157-159`). -/
theorem pmf_map_rmProposalStep_eq_proposalMatrix {m r : ℕ} (hrm : r ≤ m)
    (c₁ c₂ : ↥(rmCode m r)) :
    let step : FullRankAffineMatrix m r × (Fin m → ZMod 2) → ↥(rmCode m r) := fun p ↦
      ⟨c₁.1 + flatSampleMap m r p,
        (rmCode m r).add_mem c₁.2
          ((mem_rmMinWeightSet_iff.mp (flatSampleMap_mem_rmMinWeightSet hrm p)).1)⟩
    ((uniformAffineSamplePMF m r).map step) c₂ =
      ENNReal.ofReal (proposalMatrix (rmCode m r) (rmMinWeightSet m r) c₁ c₂) := by
  classical
  dsimp only
  let α := FullRankAffineMatrix m r × (Fin m → ZMod 2)
  let step : α → ↥(rmCode m r) := fun p ↦
    ⟨c₁.1 + flatSampleMap m r p,
      (rmCode m r).add_mem c₁.2
        ((mem_rmMinWeightSet_iff.mp (flatSampleMap_mem_rmMinWeightSet hrm p)).1)⟩
  have hstep_eq (p : α) : step p = c₂ ↔ flatSampleMap m r p = c₂.1 - c₁.1 := by
    rw [Subtype.ext_iff]
    constructor
    · intro h
      have hsub : c₁.1 + flatSampleMap m r p - c₁.1 = c₂.1 - c₁.1 := congrArg (· - c₁.1) h
      simpa using hsub
    · intro h
      dsimp [step]
      rw [h, add_sub_cancel]
  have hmap_eq : ((uniformAffineSamplePMF m r).map step) c₂ =
      ((uniformAffineSamplePMF m r).map (flatSampleMap m r)) (c₂.1 - c₁.1) := by
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : step p = c₂
    · have hp' : flatSampleMap m r p = c₂.1 - c₁.1 := (hstep_eq p).mp hp
      have h1 : c₂ = step p := hp.symm
      have h2 : c₂.1 - c₁.1 = flatSampleMap m r p := hp'.symm
      rw [ite_eq_left h1, ite_eq_left h2]
    · have hp' : flatSampleMap m r p ≠ c₂.1 - c₁.1 := mt (hstep_eq p).mpr hp
      have h1 : c₂ ≠ step p := fun h ↦ hp h.symm
      have h2 : c₂.1 - c₁.1 ≠ flatSampleMap m r p := fun h ↦ hp' h.symm
      rw [ite_eq_right h1, ite_eq_right h2]
  rw [hmap_eq]
  by_cases hmem : c₂.1 - c₁.1 ∈ rmMinWeightSet m r
  · rw [proposalMatrix_apply_mem _ hmem, pmf_map_flatSampleMap_uniform hrm hmem,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (by
        rw [Nat.card_eq_fintype_card]
        rcases rmMinWeightSet_nonempty hrm with ⟨d₀, hd₀⟩
        exact Fintype.card_pos_iff.mpr ⟨⟨d₀, hd₀⟩⟩)),
      ENNReal.ofReal_natCast]
  · rw [proposalMatrix_apply_notMem _ hmem, ENNReal.ofReal_zero, PMF.map_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : c₂.1 - c₁.1 ≠ flatSampleMap m r p := fun h ↦
      hmem (h ▸ flatSampleMap_mem_rmMinWeightSet hrm p)
    simp [hne]

end FlatProposalBridge

/-! ### 3. Metropolis transition matrix, `mhKernel` bridge, and reversibility (`alg:sample`) -/

section MetropolisMatrix

variable {ι : Type*}

/-- Nearest-neighbor Metropolis transition matrix `Q` on `↥C` (`alg:sample` Step 8 &
`mainresults.tex:132, 144-146, 161`). -/
@[expose] noncomputable def metropolisMatrix (C : LinearCode (ZMod 2) ι) (Δ : Set (ι → ZMod 2))
    [Fintype ↥C] [DecidableEq ↥C] (E : (ι → ZMod 2) → ℝ) (β : ℝ) :
    Matrix ↥C ↥C ℝ :=
  fun c₁ c₂ ↦
    if c₁ ≠ c₂ then
      proposalMatrix C Δ c₁ c₂ * min 1 (Real.exp (-β * (E c₂.1 - E c₁.1)))
    else
      1 - ∑ c ∈ Finset.univ.erase c₁,
        proposalMatrix C Δ c₁ c * min 1 (Real.exp (-β * (E c.1 - E c₁.1)))

lemma metropolisMatrix_def (C : LinearCode (ZMod 2) ι) (Δ : Set (ι → ZMod 2))
    [Fintype ↥C] [DecidableEq ↥C] (E : (ι → ZMod 2) → ℝ) (β : ℝ) :
    metropolisMatrix C Δ E β = fun c₁ c₂ ↦
      if c₁ ≠ c₂ then
        proposalMatrix C Δ c₁ c₂ * min 1 (Real.exp (-β * (E c₂.1 - E c₁.1)))
      else
        1 - ∑ c ∈ Finset.univ.erase c₁,
          proposalMatrix C Δ c₁ c * min 1 (Real.exp (-β * (E c.1 - E c₁.1))) := rfl

lemma metropolisMatrix_apply_ne (C : LinearCode (ZMod 2) ι) (Δ : Set (ι → ZMod 2))
    [Fintype ↥C] [DecidableEq ↥C] (E : (ι → ZMod 2) → ℝ) (β : ℝ)
    {c₁ c₂ : ↥C} (hne : c₁ ≠ c₂) :
    metropolisMatrix C Δ E β c₁ c₂ =
      proposalMatrix C Δ c₁ c₂ * min 1 (Real.exp (-β * (E c₂.1 - E c₁.1))) := by
  simp [metropolisMatrix_def, hne]

lemma metropolisMatrix_apply_self (C : LinearCode (ZMod 2) ι) (Δ : Set (ι → ZMod 2))
    [Fintype ↥C] [DecidableEq ↥C] (E : (ι → ZMod 2) → ℝ) (β : ℝ)
    (c₁ : ↥C) :
    metropolisMatrix C Δ E β c₁ c₁ =
      1 - ∑ c ∈ Finset.univ.erase c₁,
        proposalMatrix C Δ c₁ c * min 1 (Real.exp (-β * (E c.1 - E c₁.1))) := by
  simp [metropolisMatrix_def]

/-- Exact equality between the Gibbs probability ratio acceptance factor
`min 1 (p_β(c₂) / p_β(c₁))` and `min 1 (exp(-β (E(c₂) - E(c₁))))` (`mainresults.tex:132, 161`). -/
theorem metropolisMatrix_min_ratio_eq [Fintype ι] (C : LinearCode (ZMod 2) ι)
    (E : (ι → ZMod 2) → ℝ) (β : ℝ) (c₁ c₂ : ↥C) :
    min 1 (gibbsDist C E β c₂.1 / gibbsDist C E β c₁.1) =
      min 1 (Real.exp (-β * (E c₂.1 - E c₁.1))) := by
  have hZ : gibbsPartition C E β ≠ 0 := (gibbsPartition_pos C E β).ne'
  rw [gibbsDist_apply_mem _ _ c₂.2, gibbsDist_apply_mem _ _ c₁.2,
    div_div_div_cancel_right₀ hZ, ← Real.exp_sub]
  congr 2
  ring

private lemma proposalMatrix_diag_eq_zero (C : LinearCode (ZMod 2) ι)
    {Δ : Set (ι → ZMod 2)} (h0 : (0 : ι → ZMod 2) ∉ Δ) (c : ↥C) :
    proposalMatrix C Δ c c = 0 := by
  rw [proposalMatrix_apply_notMem C (by simpa using h0)]

/-- When `Δ ⊆ C` is nonempty, `metropolisMatrix` is row-stochastic. -/
theorem isStochasticMatrix_metropolisMatrix (C : LinearCode (ZMod 2) ι)
    [Fintype ↥C] {Δ : Set (ι → ZMod 2)} [DecidableEq ↥C]
    (hΔ_ne : Δ.Nonempty) (hΔ_sub : Δ ⊆ (C : Set (ι → ZMod 2)))
    (E : (ι → ZMod 2) → ℝ) (β : ℝ) :
    IsStochasticMatrix (metropolisMatrix C Δ E β) := by
  have hP := isStochasticMatrix_proposalMatrix C hΔ_ne hΔ_sub
  refine ⟨fun c₁ c₂ ↦ ?_, fun c₁ ↦ ?_⟩
  · by_cases hne : c₁ ≠ c₂
    · rw [metropolisMatrix_apply_ne _ _ _ _ hne]
      exact mul_nonneg (hP.nonneg c₁ c₂) (le_min zero_le_one (Real.exp_pos _).le)
    · push Not at hne
      subst hne
      rw [metropolisMatrix_apply_self, sub_nonneg]
      have hterm : ∑ c ∈ Finset.univ.erase c₁,
          proposalMatrix C Δ c₁ c * min 1 (Real.exp (-β * (E c.1 - E c₁.1))) ≤
          ∑ c ∈ Finset.univ.erase c₁, proposalMatrix C Δ c₁ c :=
        Finset.sum_le_sum fun c _ ↦
          mul_le_of_le_one_right (hP.nonneg c₁ c) (min_le_left 1 _)
      have hsub : ∑ c ∈ Finset.univ.erase c₁, proposalMatrix C Δ c₁ c ≤
          ∑ c : ↥C, proposalMatrix C Δ c₁ c :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ hP.nonneg _ _
      linarith [hP.row_sum c₁]
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₁), metropolisMatrix_apply_self]
    have hrest : ∑ c ∈ Finset.univ.erase c₁, metropolisMatrix C Δ E β c₁ c =
        ∑ c ∈ Finset.univ.erase c₁,
          proposalMatrix C Δ c₁ c * min 1 (Real.exp (-β * (E c.1 - E c₁.1))) :=
      Finset.sum_congr rfl fun c hc ↦
        metropolisMatrix_apply_ne _ _ _ _ (Finset.mem_erase.mp hc).1.symm
    rw [hrest]
    ring

/-- Bridge from `metropolisMatrix` to `ProbabilityTheory.mhKernel` against `Measure.count` on
`↥C`. -/
theorem metropolisMatrix_eq_toMatrix_mhKernel [Fintype ι] (C : LinearCode (ZMod 2) ι)
    [Fintype ↥C] [MeasurableSpace ↥C] [MeasurableSingletonClass ↥C]
    {Δ : Set (ι → ZMod 2)} [DecidableEq ↥C]
    (h0 : (0 : ι → ZMod 2) ∉ Δ) (hΔ_ne : Δ.Nonempty) (hΔ_sub : Δ ⊆ (C : Set (ι → ZMod 2)))
    (E : (ι → ZMod 2) → ℝ) (β : ℝ) (c₁ c₂ : ↥C) :
    ENNReal.ofReal (metropolisMatrix C Δ E β c₁ c₂) =
      ((mhKernel Measure.count (fun c : ↥C ↦ ENNReal.ofReal (gibbsCodeDist C E β c))
        (fun x y : ↥C ↦ ENNReal.ofReal (proposalMatrix C Δ x y))).toMatrix c₁ c₂ : ℝ≥0∞) := by
  let π : ↥C → ℝ≥0∞ := fun c ↦ ENNReal.ofReal (gibbsCodeDist C E β c)
  let q : ↥C → ↥C → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (proposalMatrix C Δ x y)
  have hP := isStochasticMatrix_proposalMatrix C hΔ_ne hΔ_sub
  have hπ_meas : Measurable π := measurable_of_finite _
  have hq_meas : Measurable (Function.uncurry q) := measurable_of_finite _
  have hq_top : ∀ x y, q x y ≠ ⊤ := fun _ _ ↦ ENNReal.ofReal_ne_top
  have hα_meas : Measurable (Function.uncurry (mhAcceptProb π q)) :=
    measurable_uncurry_mhAcceptProb hπ_meas hq_meas
  have hq_prob : ∀ x, ∫⁻ y, q x y ∂Measure.count = 1 := fun x ↦ by
    rw [lintegral_count, tsum_fintype,
      ← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hP.nonneg x y, hP.row_sum x, ENNReal.ofReal_one]
  have hmk : IsMarkovKernel (mhKernel Measure.count π q) :=
    isMarkovKernel_mhKernel Measure.count hπ_meas hq_meas hq_prob
  have hacc_eq (x y : ↥C) (hxy : proposalMatrix C Δ x y ≠ 0) :
      mhAcceptProb π q x y = ENNReal.ofReal (min 1 (Real.exp (-β * (E y.1 - E x.1)))) := by
    have hπx : 0 < gibbsCodeDist C E β x := gibbsCodeDist_pos C E β x
    have hqx : 0 < proposalMatrix C Δ x y :=
      lt_of_le_of_ne (hP.nonneg x y) (Ne.symm hxy)
    have hprod_pos : 0 < gibbsCodeDist C E β x * proposalMatrix C Δ x y := mul_pos hπx hqx
    have hne0 : π x * q x y ≠ 0 := by
      dsimp [π, q]
      rw [← ENNReal.ofReal_mul hπx.le]
      exact ENNReal.ofReal_ne_zero_iff.mpr hprod_pos
    rw [mhAcceptProb_of_mul_ne_zero hne0]
    have hnum : π y * q y x =
        ENNReal.ofReal (gibbsCodeDist C E β y * proposalMatrix C Δ x y) := by
      change ENNReal.ofReal (gibbsCodeDist C E β y) * ENNReal.ofReal (proposalMatrix C Δ y x) = _
      rw [proposalMatrix_symm C Δ y x, ← ENNReal.ofReal_mul (gibbsCodeDist_pos C E β y).le]
    have hden : π x * q x y =
        ENNReal.ofReal (gibbsCodeDist C E β x * proposalMatrix C Δ x y) := by
      change ENNReal.ofReal (gibbsCodeDist C E β x) * ENNReal.ofReal (proposalMatrix C Δ x y) = _
      rw [← ENNReal.ofReal_mul hπx.le]
    rw [hnum, hden, ← ENNReal.ofReal_div_of_pos hprod_pos, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_min]
    congr 1
    rw [mul_div_mul_right _ _ hqx.ne', ← gibbsDist_coe C E β y, ← gibbsDist_coe C E β x,
      metropolisMatrix_min_ratio_eq C E β x y]
  have hterm_eq (x y : ↥C) :
      q x y * mhAcceptProb π q x y =
        ENNReal.ofReal (proposalMatrix C Δ x y * min 1 (Real.exp (-β * (E y.1 - E x.1)))) := by
    by_cases hPxy : proposalMatrix C Δ x y = 0
    · simp only [q, hPxy, ENNReal.ofReal_zero, zero_mul]
    · rw [hacc_eq x y hPxy, ← ENNReal.ofReal_mul (hP.nonneg x y)]
  have hmk_prop : IsMarkovKernel (proposalDensityKernel Measure.count q) :=
    isMarkovKernel_proposalDensityKernel Measure.count hq_meas hq_prob
  rw [Kernel.coe_toMatrix_apply, mhKernel_apply Measure.count hπ_meas hq_meas hq_top c₁,
    add_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton c₂), smul_eq_mul]
  simp only [withDensity_apply _ (measurableSet_singleton c₂), lintegral_singleton,
    Measure.count_singleton' (measurableSet_singleton c₂), mul_one]
  rw [mul_comm (mhAcceptProb π q c₁ c₂), hterm_eq c₁ c₂]
  by_cases hne : c₁ ≠ c₂
  · have hnot : c₁ ∉ ({c₂} : Set ↥C) := fun h ↦ hne (Set.mem_singleton_iff.mp h)
    rw [metropolisMatrix_apply_ne _ _ _ _ hne, Set.indicator_of_notMem hnot, mul_zero, add_zero]
  · push Not at hne
    subst hne
    have hdiag0 : proposalMatrix C Δ c₁ c₁ * min 1 (Real.exp (-β * (E c₁.1 - E c₁.1))) = 0 := by
      rw [proposalMatrix_diag_eq_zero C h0 c₁, zero_mul]
    rw [hdiag0, ENNReal.ofReal_zero, zero_add, Set.indicator_of_mem (Set.mem_singleton c₁),
      Pi.one_apply, mul_one,
      acceptRejectRejectionProb_eq_one_sub _ hα_meas c₁ (mhAcceptProb_le_one π q c₁),
      proposalDensityKernel_apply Measure.count hq_meas c₁,
      lintegral_withDensity_eq_lintegral_mul Measure.count hq_meas.of_uncurry_left
        hα_meas.of_uncurry_left,
      lintegral_count, tsum_fintype]
    simp only [Pi.mul_apply, hterm_eq c₁]
    have herase : ∑ y : ↥C,
        ENNReal.ofReal (proposalMatrix C Δ c₁ y * min 1 (Real.exp (-β * (E y.1 - E c₁.1)))) =
        ∑ y ∈ Finset.univ.erase c₁,
          ENNReal.ofReal (proposalMatrix C Δ c₁ y * min 1 (Real.exp (-β * (E y.1 - E c₁.1)))) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₁), hdiag0, ENNReal.ofReal_zero,
        zero_add]
    have hsum_nn : 0 ≤ ∑ y ∈ Finset.univ.erase c₁,
        proposalMatrix C Δ c₁ y * min 1 (Real.exp (-β * (E y.1 - E c₁.1))) :=
      Finset.sum_nonneg fun y _ ↦
        mul_nonneg (hP.nonneg c₁ y) (le_min zero_le_one (Real.exp_pos _).le)
    rw [herase, ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦
      mul_nonneg (hP.nonneg c₁ y) (le_min zero_le_one (Real.exp_pos _).le)),
      metropolisMatrix_apply_self, ENNReal.ofReal_sub _ hsum_nn, ENNReal.ofReal_one]

/-- Detailed balance (`IsReversibleMeasure`) of `metropolisMatrix` with respect to
`gibbsCodeDist C E β` (`mainresults.tex:132, 144`). -/
theorem isReversibleMeasure_metropolisMatrix [Fintype ι] (C : LinearCode (ZMod 2) ι)
    [Fintype ↥C] (Δ : Set (ι → ZMod 2)) [DecidableEq ↥C]
    (E : (ι → ZMod 2) → ℝ) (β : ℝ) :
    IsReversibleMeasure (metropolisMatrix C Δ E β) (gibbsCodeDist C E β) := by
  intro c₁ c₂
  by_cases h12 : c₁ = c₂
  · subst h12; rfl
  · have h21 : c₂ ≠ c₁ := Ne.symm h12
    rw [metropolisMatrix_apply_ne _ _ _ _ h12, metropolisMatrix_apply_ne _ _ _ _ h21,
      ← gibbsDist_coe C E β c₁, ← gibbsDist_coe C E β c₂,
      ← metropolisMatrix_min_ratio_eq C E β c₁ c₂,
      ← metropolisMatrix_min_ratio_eq C E β c₂ c₁,
      proposalMatrix_symm C Δ c₂ c₁]
    have hπ₁ : 0 < gibbsDist C E β c₁.1 := by
      rw [gibbsDist_coe]; exact gibbsCodeDist_pos C E β c₁
    have hπ₂ : 0 < gibbsDist C E β c₂.1 := by
      rw [gibbsDist_coe]; exact gibbsCodeDist_pos C E β c₂
    have hlhs : gibbsDist C E β c₁.1 *
        (proposalMatrix C Δ c₁ c₂ * min 1 (gibbsDist C E β c₂.1 / gibbsDist C E β c₁.1)) =
        proposalMatrix C Δ c₁ c₂ * min (gibbsDist C E β c₁.1) (gibbsDist C E β c₂.1) := by
      calc gibbsDist C E β c₁.1 *
          (proposalMatrix C Δ c₁ c₂ * min 1 (gibbsDist C E β c₂.1 / gibbsDist C E β c₁.1))
          = proposalMatrix C Δ c₁ c₂ *
              (gibbsDist C E β c₁.1 *
                min 1 (gibbsDist C E β c₂.1 / gibbsDist C E β c₁.1)) := by ring
        _ = proposalMatrix C Δ c₁ c₂ * min (gibbsDist C E β c₁.1) (gibbsDist C E β c₂.1) := by
            rw [mul_min_of_nonneg _ _ hπ₁.le, mul_one, mul_div_cancel₀ _ hπ₁.ne']
    have hrhs : gibbsDist C E β c₂.1 *
        (proposalMatrix C Δ c₁ c₂ * min 1 (gibbsDist C E β c₁.1 / gibbsDist C E β c₂.1)) =
        proposalMatrix C Δ c₁ c₂ * min (gibbsDist C E β c₁.1) (gibbsDist C E β c₂.1) := by
      calc gibbsDist C E β c₂.1 *
          (proposalMatrix C Δ c₁ c₂ * min 1 (gibbsDist C E β c₁.1 / gibbsDist C E β c₂.1))
          = proposalMatrix C Δ c₁ c₂ *
              (gibbsDist C E β c₂.1 *
                min 1 (gibbsDist C E β c₁.1 / gibbsDist C E β c₂.1)) := by ring
        _ = proposalMatrix C Δ c₁ c₂ * min (gibbsDist C E β c₁.1) (gibbsDist C E β c₂.1) := by
            rw [mul_min_of_nonneg _ _ hπ₂.le, mul_one, mul_div_cancel₀ _ hπ₂.ne', min_comm]
    rw [hlhs, hrhs]

/-- Stationarity (`IsStationaryMeasure`) of `gibbsCodeDist C E β` under `metropolisMatrix`
(`mainresults.tex:144`). -/
theorem isStationaryMeasure_metropolisMatrix [Fintype ι] (C : LinearCode (ZMod 2) ι)
    [Fintype ↥C] {Δ : Set (ι → ZMod 2)} [DecidableEq ↥C]
    (hΔ_ne : Δ.Nonempty) (hΔ_sub : Δ ⊆ (C : Set (ι → ZMod 2)))
    (E : (ι → ZMod 2) → ℝ) (β : ℝ) :
    IsStationaryMeasure (metropolisMatrix C Δ E β) (gibbsCodeDist C E β) :=
  (isReversibleMeasure_metropolisMatrix C Δ E β).isStationaryMeasure
    (isStochasticMatrix_metropolisMatrix C hΔ_ne hΔ_sub E β)

end MetropolisMatrix

/-! ### 4. Irreducibility, aperiodicity, unconditional primitivity on `RM(m, r)`, and mixing -/

section ErgodicityAndMixing

variable {ι : Type*}

private lemma metropolisMatrix_step_pos_of_mem_diff (C : LinearCode (ZMod 2) ι)
    {Δ : Set (ι → ZMod 2)} [Fintype ↥C] [DecidableEq ↥C]
    (hΔ_ne : Δ.Nonempty) (hΔ_sub : Δ ⊆ (C : Set (ι → ZMod 2)))
    (E : (ι → ZMod 2) → ℝ) (β : ℝ)
    {c₁ c₂ : ↥C} (hdiff : c₂.1 - c₁.1 ∈ Δ) (hne : c₁ ≠ c₂) :
    0 < metropolisMatrix C Δ E β c₁ c₂ := by
  classical
  have hfinΔ : Finite ↥Δ :=
    Finite.of_injective (fun d : ↥Δ ↦ (⟨d.1, hΔ_sub d.2⟩ : ↥C))
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  let _ : Fintype ↥Δ := Fintype.ofFinite ↥Δ
  rw [metropolisMatrix_apply_ne _ _ _ _ hne, proposalMatrix_apply_mem C hdiff]
  have hcard_pos : 0 < (Nat.card ↥Δ : ℝ) := by
    rw [Nat.cast_pos, Nat.card_eq_fintype_card]
    rcases hΔ_ne with ⟨d₀, hd₀⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨d₀, hd₀⟩⟩
  exact mul_pos (inv_pos.mpr hcard_pos) (lt_min zero_lt_one (Real.exp_pos _))

/-- Irreducibility of the nearest-neighbor Metropolis chain whenever `Δ` spans `C` over `𝔽_2`
(`mainresults.tex:146`). -/
theorem isIrreducible_metropolisMatrix (C : LinearCode (ZMod 2) ι) [Fintype ↥C]
    {Δ : Set (ι → ZMod 2)} [DecidableEq ↥C]
    (h0 : (0 : ι → ZMod 2) ∉ Δ) (hΔ_ne : Δ.Nonempty) (hΔ_sub : Δ ⊆ (C : Set (ι → ZMod 2)))
    (hspan : Submodule.span (ZMod 2) Δ = C) (E : (ι → ZMod 2) → ℝ) (β : ℝ) :
    (metropolisMatrix C Δ E β).IsIrreducible := by
  set Q := metropolisMatrix C Δ E β
  have hQ_nn : ∀ c₁ c₂ : ↥C, 0 ≤ Q c₁ c₂ :=
    (isStochasticMatrix_metropolisMatrix C hΔ_ne hΔ_sub E β).nonneg
  have hstep_add : ∀ (c : ↥C) {d : ι → ZMod 2} (hd : d ∈ Δ),
      ∃ m : ℕ, 1 ≤ m ∧ 0 < (Q ^ m) c ⟨c.1 + d, C.add_mem c.2 (hΔ_sub hd)⟩ := by
    intro c d hd
    have hd0 : d ≠ 0 := fun h ↦ h0 (h ▸ hd)
    let c' : ↥C := ⟨c.1 + d, C.add_mem c.2 (hΔ_sub hd)⟩
    have hne : c ≠ c' := fun h ↦ hd0 (by
      have hv : c.1 = c.1 + d := congrArg Subtype.val h
      simpa using (add_left_cancel (a := c.1) (by simpa using hv)).symm)
    have hdiff : c'.1 - c.1 ∈ Δ := by
      dsimp [c']; rw [add_sub_cancel_left]; exact hd
    exact ⟨1, le_rfl,
      by simpa using metropolisMatrix_step_pos_of_mem_diff C hΔ_ne hΔ_sub E β hdiff hne⟩
  have hreach_span : ∀ (v : ι → ZMod 2) (hv : v ∈ Submodule.span (ZMod 2) Δ) (c : ↥C),
      ∃ m : ℕ, 1 ≤ m ∧ 0 < (Q ^ m) c ⟨c.1 + v, C.add_mem c.2 (hspan ▸ hv)⟩ := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem d hd =>
      intro c
      exact hstep_add c hd
    | zero =>
      intro c
      rcases hΔ_ne with ⟨d₀, hd₀⟩
      let c₁ : ↥C := ⟨c.1 + d₀, C.add_mem c.2 (hΔ_sub hd₀)⟩
      obtain ⟨m₁, hm₁_pos, hm₁⟩ := hstep_add c hd₀
      obtain ⟨m₂, hm₂_pos, hm₂⟩ := hstep_add c₁ hd₀
      have hc_back : (⟨c₁.1 + d₀, C.add_mem c₁.2 (hΔ_sub hd₀)⟩ : ↥C) =
          ⟨c.1 + 0, C.add_mem c.2 (hspan ▸ Submodule.zero_mem _)⟩ := by
        ext i
        dsimp [c₁]
        have h2 : d₀ i + d₀ i = 0 := by
          generalize d₀ i = a
          fin_cases a <;> decide
        calc c.1 i + d₀ i + d₀ i = c.1 i + (d₀ i + d₀ i) := add_assoc _ _ _
          _ = c.1 i + 0 := by rw [h2]
      rw [hc_back] at hm₂
      exact ⟨m₁ + m₂, by omega, pow_apply_add_pos_of_pos hQ_nn hm₁ hm₂⟩
    | add u w _ _ ihu ihw =>
      intro c
      obtain ⟨m₁, hm₁_pos, hm₁⟩ := ihu c
      let c₁ : ↥C := ⟨c.1 + u, C.add_mem c.2 (hspan ▸ ‹u ∈ Submodule.span (ZMod 2) Δ›)⟩
      obtain ⟨m₂, hm₂_pos, hm₂⟩ := ihw c₁
      have hc_sum : (⟨c₁.1 + w, C.add_mem c₁.2 (hspan ▸ ‹w ∈ Submodule.span (ZMod 2) Δ›)⟩ : ↥C) =
          ⟨c.1 + (u + w), C.add_mem c.2 (hspan ▸ Submodule.add_mem _
            ‹u ∈ Submodule.span (ZMod 2) Δ› ‹w ∈ Submodule.span (ZMod 2) Δ›)⟩ := by
        ext i; dsimp [c₁]; ring
      rw [hc_sum] at hm₂
      exact ⟨m₁ + m₂, by omega, pow_apply_add_pos_of_pos hQ_nn hm₁ hm₂⟩
    | smul a u _ ihu =>
      intro c
      have ha01 : a = 0 ∨ a = 1 := by fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases ha01 with rfl | rfl
      · rcases hΔ_ne with ⟨d₀, hd₀⟩
        let c₁ : ↥C := ⟨c.1 + d₀, C.add_mem c.2 (hΔ_sub hd₀)⟩
        obtain ⟨m₁, hm₁_pos, hm₁⟩ := hstep_add c hd₀
        obtain ⟨m₂, hm₂_pos, hm₂⟩ := hstep_add c₁ hd₀
        have hc_back : (⟨c₁.1 + d₀, C.add_mem c₁.2 (hΔ_sub hd₀)⟩ : ↥C) =
            ⟨c.1 + (0 : ZMod 2) • u, C.add_mem c.2 (hspan ▸ Submodule.smul_mem _ 0
              ‹u ∈ Submodule.span (ZMod 2) Δ›)⟩ := by
          ext i
          dsimp [c₁]
          have h2 : d₀ i + d₀ i = 0 := by
            generalize d₀ i = x
            fin_cases x <;> decide
          calc c.1 i + d₀ i + d₀ i = c.1 i + (d₀ i + d₀ i) := add_assoc _ _ _
            _ = c.1 i + 0 := by rw [h2]
            _ = c.1 i + ((0 : ZMod 2) • u) i := by simp
        rw [hc_back] at hm₂
        exact ⟨m₁ + m₂, by omega, pow_apply_add_pos_of_pos hQ_nn hm₁ hm₂⟩
      · simpa using ihu c
  rw [isIrreducible_iff_forall_hasAccess hQ_nn]
  intro c₁ c₂
  have hv_mem : c₂.1 - c₁.1 ∈ Submodule.span (ZMod 2) Δ := by
    rw [hspan]; exact C.sub_mem c₂.2 c₁.2
  obtain ⟨m, hm1, hm⟩ := hreach_span (c₂.1 - c₁.1) hv_mem c₁
  have heq : (⟨c₁.1 + (c₂.1 - c₁.1), C.add_mem c₁.2 (hspan ▸ hv_mem)⟩ : ↥C) = c₂ := by
    ext i; simp
  rw [heq] at hm
  exact ⟨m, hm1, hm⟩

/-- Irreducibility of the nearest-neighbor Metropolis chain on `RM(m, r)` for all `r ≤ m`
(`mainresults.tex:146`). -/
theorem isIrreducible_rmMetropolis {m r : ℕ} (hrm : r ≤ m)
    (E : ((Fin m → ZMod 2) → ZMod 2) → ℝ) (β : ℝ) :
    (metropolisMatrix (rmCode m r) (rmMinWeightSet m r) E β).IsIrreducible := by
  have h0 : (0 : (Fin m → ZMod 2) → ZMod 2) ∉ rmMinWeightSet m r := by
    intro h
    have hw := (mem_rmMinWeightSet_iff.mp h).2
    simp only [hammingNorm_zero] at hw
    exact Nat.ne_of_lt (Nat.two_pow_pos (m - r)) hw
  exact isIrreducible_metropolisMatrix (rmCode m r) h0 (rmMinWeightSet_nonempty hrm)
    (fun _ h ↦ (mem_rmMinWeightSet_iff.mp h).1) (rmCode_eq_span_rmMinWeightSet hrm).symm E β

/-- Sufficient condition for aperiodicity and primitivity (`mainresults.tex:146`): if `Q` is
irreducible and some neighbor `c₂ = c₁ + c̄` (`c̄ ∈ Δ`) has strictly smaller Gibbs probability
`p_β(c₂) < p_β(c₁)`, then `Q(c₁, c₁) > 0`, `statePeriod Q c₁ = 1`, `matrixPeriod Q = 1`,
`Q.IsAperiodic`, and `Q.IsPrimitive`. -/
theorem isPrimitive_metropolisMatrix_of_strictMono [Fintype ι] (C : LinearCode (ZMod 2) ι)
    [Fintype ↥C] {Δ : Set (ι → ZMod 2)} [DecidableEq ↥C]
    (hΔ_ne : Δ.Nonempty) (hΔ_sub : Δ ⊆ (C : Set (ι → ZMod 2)))
    (E : (ι → ZMod 2) → ℝ) (β : ℝ)
    (hIrr : (metropolisMatrix C Δ E β).IsIrreducible)
    (hstrict : ∃ c₁ c₂ : ↥C, c₂.1 - c₁.1 ∈ Δ ∧ gibbsCodeDist C E β c₂ < gibbsCodeDist C E β c₁) :
    let Q := metropolisMatrix C Δ E β
    (∃ c₁ : ↥C, 0 < Q c₁ c₁ ∧ statePeriod Q c₁ = 1) ∧
      matrixPeriod Q = 1 ∧ Q.IsAperiodic ∧ Q.IsPrimitive := by
  classical
  have hfinΔ : Finite ↥Δ :=
    Finite.of_injective (fun d : ↥Δ ↦ (⟨d.1, hΔ_sub d.2⟩ : ↥C))
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  let _ : Fintype ↥Δ := Fintype.ofFinite ↥Δ
  dsimp only
  set Q := metropolisMatrix C Δ E β
  have hP := isStochasticMatrix_proposalMatrix C hΔ_ne hΔ_sub
  obtain ⟨c₁, c₂, hdiff, hlt⟩ := hstrict
  have hne : c₁ ≠ c₂ := fun h ↦ by subst h; exact lt_irrefl _ hlt
  have hP_pos : 0 < proposalMatrix C Δ c₁ c₂ := by
    rw [proposalMatrix_apply_mem C hdiff]
    have hcard_pos : 0 < (Nat.card ↥Δ : ℝ) := by
      rw [Nat.cast_pos, Nat.card_eq_fintype_card]
      rcases hΔ_ne with ⟨d₀, hd₀⟩
      exact Fintype.card_pos_iff.mpr ⟨⟨d₀, hd₀⟩⟩
    exact inv_pos.mpr hcard_pos
  have hratio_lt : Real.exp (-β * (E c₂.1 - E c₁.1)) < 1 := by
    have hdiv : gibbsCodeDist C E β c₂ / gibbsCodeDist C E β c₁ < 1 :=
      (div_lt_one (gibbsCodeDist_pos C E β c₁)).mpr hlt
    rw [← gibbsDist_coe C E β c₂, ← gibbsDist_coe C E β c₁,
      gibbsDist_apply_mem _ _ c₂.2, gibbsDist_apply_mem _ _ c₁.2,
      div_div_div_cancel_right₀ (gibbsPartition_pos C E β).ne', ← Real.exp_sub] at hdiv
    convert hdiv using 2
    ring
  have hmin_lt : min 1 (Real.exp (-β * (E c₂.1 - E c₁.1))) < 1 :=
    min_lt_of_right_lt hratio_lt
  have hdiag_pos : 0 < Q c₁ c₁ := by
    dsimp [Q]
    rw [metropolisMatrix_apply_self, sub_pos]
    have hterm_le : ∀ c ∈ Finset.univ.erase c₁,
        proposalMatrix C Δ c₁ c * min 1 (Real.exp (-β * (E c.1 - E c₁.1))) ≤
          proposalMatrix C Δ c₁ c := fun c _ ↦
      mul_le_of_le_one_right (hP.nonneg c₁ c) (min_le_left 1 _)
    have hterm_lt :
        proposalMatrix C Δ c₁ c₂ * min 1 (Real.exp (-β * (E c₂.1 - E c₁.1))) <
          proposalMatrix C Δ c₁ c₂ :=
      mul_lt_of_lt_one_right hP_pos hmin_lt
    have hsum_lt : ∑ c ∈ Finset.univ.erase c₁,
        proposalMatrix C Δ c₁ c * min 1 (Real.exp (-β * (E c.1 - E c₁.1))) <
        ∑ c ∈ Finset.univ.erase c₁, proposalMatrix C Δ c₁ c :=
      Finset.sum_lt_sum hterm_le
        ⟨c₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₂⟩, hterm_lt⟩
    have hsub_le : ∑ c ∈ Finset.univ.erase c₁, proposalMatrix C Δ c₁ c ≤
        ∑ c : ↥C, proposalMatrix C Δ c₁ c :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ hP.nonneg _ _
    linarith [hP.row_sum c₁]
  have hper_c₁ : statePeriod Q c₁ = 1 :=
    Nat.dvd_one.mp
      (statePeriod_dvd_of_pow_pos (A := Q) (i := c₁) (k := 1) le_rfl (by simpa using hdiag_pos))
  have hmper : matrixPeriod Q = 1 :=
    (matrixPeriod_eq_statePeriod hIrr c₁).trans hper_c₁
  have hAp : Q.IsAperiodic := by
    have : Nonempty ↥C := ⟨c₁⟩
    exact (isAperiodic_iff_matrixPeriod_eq_one hIrr).mpr hmper
  have hPrim : Q.IsPrimitive :=
    (isPrimitive_iff_isIrreducible_and_isAperiodic Q).mpr ⟨hIrr, hAp⟩
  exact ⟨⟨c₁, hdiag_pos, hper_c₁⟩, hmper, hAp, hPrim⟩

private lemma exists_rm_adjacent_strict_energy {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (ω : ℕ) :
    ∃ c₁ c₂ : ↥(rmCode m r),
      c₂.1 - c₁.1 ∈ rmMinWeightSet m r ∧ weightEnergy ω c₁.1 < weightEnergy ω c₂.1 := by
  by_cases htop : r = m
  · let d : (Fin m → ZMod 2) → ZMod 2 := Pi.single (0 : Fin m → ZMod 2) (1 : ZMod 2)
    have hd_wt : hammingNorm d = 1 := by
      simp [d, hammingNorm, Finset.card_filter, Pi.single_apply]
    have hd_mem : d ∈ rmMinWeightSet m r := by
      refine mem_rmMinWeightSet_iff.mpr ⟨?_, by simp [htop, hd_wt]⟩
      rw [rmCode_def, htop,
        reedMullerCode_eq_top_of_le (ZMod 2)
          (by simp : (m : ℤ) * ((Fintype.card (ZMod 2) : ℤ) - 1) ≤ (m : ℤ))]
      trivial
    let c₀ : ↥(rmCode m r) := ⟨0, (rmCode m r).zero_mem⟩
    let c₁ : ↥(rmCode m r) := ⟨d, (mem_rmMinWeightSet_iff.mp hd_mem).1⟩
    by_cases hω : ω = 0
    · refine ⟨c₀, c₁, ?_, ?_⟩
      · simpa [c₀, c₁] using hd_mem
      · have hw₀ : weightEnergy ω c₀.1 = 0 := by simp [c₀, hω, weightEnergy_apply]
        have hw₁ : weightEnergy ω c₁.1 = 1 := by simp [c₁, hω, weightEnergy_apply, hd_wt]
        linarith
    · refine ⟨c₁, c₀, ?_, ?_⟩
      · have hdiff : c₀.1 - c₁.1 = d := by
          dsimp [c₀, c₁]
          rw [zmod_two_vec_sub_comm, sub_zero]
        rwa [hdiff]
      · have hw₀ : weightEnergy ω c₀.1 = (ω : ℝ) := by
          simp only [c₀, weightEnergy_apply, hammingNorm_zero, Nat.cast_zero, zero_sub,
            abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ω)]
        have hw₁ : weightEnergy ω c₁.1 = (ω : ℝ) - 1 := by
          simp only [c₁, weightEnergy_apply, hd_wt, Nat.cast_one]
          have hω1 : (1 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast (show 1 ≤ ω by omega)
          rw [abs_of_nonpos (by linarith)]
          ring
        linarith
  · have hlt : r < m := lt_of_le_of_ne hrm htop
    let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.1 < r)
    have hS : #S = r := by
      rw [Finset.card_filter]
      have hsum : (∑ i : Fin m, if i.1 < r then 1 else 0) =
          ∑ i ∈ Finset.range m, if i < r then 1 else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if i < r then 1 else 0)]
      rw [hsum, ← Finset.card_filter]
      have hf : (Finset.range m).filter (fun i ↦ i < r) = Finset.range r := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf, Finset.card_range]
    let j₀ : Fin m := ⟨0, by omega⟩
    have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
    let b : Fin m → ZMod 2 := Pi.single j₀ 1
    let L₁ := coordZeroFlat S
    let L₂ := coordAffineSubspace S b
    let d₁ := flatIndicator (ZMod 2) (L₁ : Set (Fin m → ZMod 2))
    let d₂ := flatIndicator (ZMod 2) (L₂ : Set (Fin m → ZMod 2))
    have hd₁_mem : d₁ ∈ rmMinWeightSet m r :=
      (mem_rmMinWeightSet_iff_flatIndicator hrm).mpr
        ⟨L₁, coordAffineSubspace_nonempty S 0, by rw [finrank_direction_coordZeroFlat, hS], rfl⟩
    have hd₂_mem : d₂ ∈ rmMinWeightSet m r :=
      (mem_rmMinWeightSet_iff_flatIndicator hrm).mpr
        ⟨L₂, coordAffineSubspace_nonempty S b,
          by rw [finrank_direction_coordAffineSubspace, hS], rfl⟩
    have hd₁_wt : hammingNorm d₁ = 2 ^ (m - r) := (mem_rmMinWeightSet_iff.mp hd₁_mem).2
    have hdisj : Disjoint (L₁ : Set (Fin m → ZMod 2)) (L₂ : Set (Fin m → ZMod 2)) := by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have h0 : x j₀ = 0 := (mem_coordZeroFlat_iff.mp hx₁) j₀ hj₀S
      have h1 : x j₀ = 1 := by
        have := (mem_coordAffineSubspace_iff.mp hx₂) j₀ hj₀S
        simpa [b] using this
      rw [h0] at h1
      exact zero_ne_one h1
    have hd₁₂_wt : hammingNorm (d₁ + d₂) = 2 * 2 ^ (m - r) := by
      have hsupp_disj :
          (Finset.univ.filter fun i ↦ d₁ i ≠ 0 ∧ d₂ i ≠ 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have h := (Finset.mem_filter.mp hx).2
        have hx₁ : x ∈ (L₁ : Set (Fin m → ZMod 2)) := by
          by_contra hn; exact h.1 (flatIndicator_of_notMem hn)
        have hx₂ : x ∈ (L₂ : Set (Fin m → ZMod 2)) := by
          by_contra hn; exact h.2 (flatIndicator_of_notMem hn)
        exact Set.disjoint_left.mp hdisj hx₁ hx₂
      have hadd := hammingNorm_add_add_two_mul_card_support_inter d₁ d₂
      rw [hsupp_disj, mul_zero, add_zero, hd₁_wt, (mem_rmMinWeightSet_iff.mp hd₂_mem).2] at hadd
      omega
    set d : ℕ := 2 ^ (m - r)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos (m - r))
    let c₀ : ↥(rmCode m r) := ⟨0, (rmCode m r).zero_mem⟩
    let c₁ : ↥(rmCode m r) := ⟨d₁, (mem_rmMinWeightSet_iff.mp hd₁_mem).1⟩
    let c₂ : ↥(rmCode m r) := ⟨d₁ + d₂, (rmCode m r).add_mem c₁.2
      (mem_rmMinWeightSet_iff.mp hd₂_mem).1⟩
    have hc₁₀ : c₁.1 - c₀.1 ∈ rmMinWeightSet m r := by simpa [c₀, c₁] using hd₁_mem
    have hc₀₁ : c₀.1 - c₁.1 ∈ rmMinWeightSet m r := by
      have hdiff : c₀.1 - c₁.1 = d₁ := by
        dsimp [c₀, c₁]
        rw [zmod_two_vec_sub_comm, sub_zero]
      rwa [hdiff]
    have hc₂₁ : c₂.1 - c₁.1 ∈ rmMinWeightSet m r := by
      have hdiff : c₂.1 - c₁.1 = d₂ := by dsimp [c₁, c₂]; rw [add_sub_cancel_left]
      rwa [hdiff]
    by_cases heq01 : weightEnergy ω c₀.1 = weightEnergy ω c₁.1
    · have hw₀ : weightEnergy ω c₀.1 = |(0 : ℝ) - (ω : ℝ)| := by
        simp [c₀, weightEnergy_apply]
      have hw₁ : weightEnergy ω c₁.1 = |(d : ℝ) - (ω : ℝ)| := by
        simp [c₁, weightEnergy_apply, hd₁_wt, d]
      have hw₂ : weightEnergy ω c₂.1 = |(2 * (d : ℝ)) - (ω : ℝ)| := by
        simp [c₂, weightEnergy_apply, hd₁₂_wt, d]
      rw [hw₀, hw₁] at heq01
      have hmid : (2 : ℝ) * (ω : ℝ) = (d : ℝ) := by
        rcases abs_eq_abs.mp heq01 with h1 | h2 <;> linarith
      have hlt12 : weightEnergy ω c₁.1 < weightEnergy ω c₂.1 := by
        rw [hw₁, hw₂, abs_of_pos (by linarith), abs_of_pos (by linarith)]
        linarith
      exact ⟨c₁, c₂, hc₂₁, hlt12⟩
    · rcases lt_or_gt_of_ne heq01 with hlt01 | hgt01
      · exact ⟨c₀, c₁, hc₁₀, hlt01⟩
      · exact ⟨c₁, c₀, hc₀₁, hgt01⟩

/-- Unconditional primitivity (irreducibility + aperiodicity) of the nearest-neighbor Metropolis
chain on `RM(m, r)` for every `1 ≤ r ≤ m`, every inverse temperature `0 < β`, and every target
weight `ω : ℕ` (`mainresults.tex:146`). -/
theorem isPrimitive_rmMetropolis {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (ω : ℕ) {β : ℝ}
    (hβ : 0 < β) :
    (metropolisMatrix (rmCode m r) (rmMinWeightSet m r) (weightEnergy ω) β).IsPrimitive := by
  have hIrr := isIrreducible_rmMetropolis hrm (weightEnergy ω) β
  rcases exists_rm_adjacent_strict_energy hr hrm ω with ⟨c₁, c₂, hdiff, hElt⟩
  have hprob_lt :
      gibbsCodeDist (rmCode m r) (weightEnergy ω) β c₂ <
        gibbsCodeDist (rmCode m r) (weightEnergy ω) β c₁ := by
    simp only [gibbsCodeDist_apply]
    refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) (gibbsPartition_pos _ _ _)
    nlinarith
  exact (isPrimitive_metropolisMatrix_of_strictMono (rmCode m r)
    (rmMinWeightSet_nonempty hrm) (fun _ h ↦ (mem_rmMinWeightSet_iff.mp h).1)
    (weightEnergy ω) β hIrr ⟨c₁, c₂, hdiff, hprob_lt⟩).2.2.2

/-- Total-variation convergence of the `RM(m, r)` Metropolis chain to the Gibbs distribution
`gibbsCodeDist (rmCode m r) (weightEnergy ω) β` (`mainresults.tex:144`). -/
theorem tendsto_maxTvDist_rmMetropolis {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (ω : ℕ) {β : ℝ}
    (hβ : 0 < β) :
    let Q := metropolisMatrix (rmCode m r) (rmMinWeightSet m r) (weightEnergy ω) β
    let π := gibbsCodeDist (rmCode m r) (weightEnergy ω) β
    Tendsto (Q.maxTvDist π) atTop (𝓝 0) := by
  dsimp only
  have hQ := isStochasticMatrix_metropolisMatrix (rmCode m r) (rmMinWeightSet_nonempty hrm)
    (fun _ h ↦ (mem_rmMinWeightSet_iff.mp h).1) (weightEnergy ω) β
  have hPrim := isPrimitive_rmMetropolis hr hrm ω hβ
  have hstat := isStationaryMeasure_metropolisMatrix (rmCode m r) (rmMinWeightSet_nonempty hrm)
    (fun _ h ↦ (mem_rmMinWeightSet_iff.mp h).1) (weightEnergy ω) β
  have hprob := isProbDist_gibbsCodeDist (rmCode m r) (weightEnergy ω) β
  exact hPrim.tendsto_maxTvDist hQ hstat hprob

/-- Finite-time total-variation mixing guarantee for the `RM(m, r)` Metropolis chain: for every
`ε > 0`, there exists `τ : ℕ` such that starting from any initial distribution `ν`, `ν ᵥ* Q ^ τ`
is within `ε` in total-variation distance of `gibbsCodeDist` (`mainresults.tex:144`). -/
theorem exists_mixing_rmMetropolis {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (ω : ℕ) {β : ℝ}
    (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    let Q := metropolisMatrix (rmCode m r) (rmMinWeightSet m r) (weightEnergy ω) β
    let π := gibbsCodeDist (rmCode m r) (weightEnergy ω) β
    ∃ τ : ℕ, ∀ ν : ↥(rmCode m r) → ℝ, IsProbDist ν → tvDistVec (ν ᵥ* Q ^ τ) π ≤ ε := by
  dsimp only
  have hQ := isStochasticMatrix_metropolisMatrix (rmCode m r) (rmMinWeightSet_nonempty hrm)
    (fun _ h ↦ (mem_rmMinWeightSet_iff.mp h).1) (weightEnergy ω) β
  have hPrim := isPrimitive_rmMetropolis hr hrm ω hβ
  have hstat := isStationaryMeasure_metropolisMatrix (rmCode m r) (rmMinWeightSet_nonempty hrm)
    (fun _ h ↦ (mem_rmMinWeightSet_iff.mp h).1) (weightEnergy ω) β
  have hprob := isProbDist_gibbsCodeDist (rmCode m r) (weightEnergy ω) β
  exact hPrim.exists_forall_tvDistVec_vecMul_pow_le hQ hstat hprob hε

end ErgodicityAndMixing

/-! ### 5. Weight spectrum check (`alg:check`) and adaptive loop bound (`alg:estimateprac`) -/

section SpectrumCheckAndPracticalTermination

/-- Estimated weight spectrum `Ŝ` produced by aggregating weights `ω ≤ n` where `alg:check`
witnesses a codeword `c ∈ C` of Hamming weight `ω` (`alg:check`, `mainresults.tex:168-187`). -/
@[expose] def sampledSpectrum {ι : Type*} [Fintype ι] (C : LinearCode (ZMod 2) ι)
    (witness : ℕ → Option ↥C) : Set ℕ :=
  {ω | ω ≤ Fintype.card ι ∧ ∃ c : ↥C, witness ω = some c ∧ hammingNorm c.1 = ω}

lemma mem_sampledSpectrum_iff {ι : Type*} [Fintype ι] (C : LinearCode (ZMod 2) ι)
    (witness : ℕ → Option ↥C) {ω : ℕ} :
    ω ∈ sampledSpectrum C witness ↔
      ω ≤ Fintype.card ι ∧ ∃ c : ↥C, witness ω = some c ∧ hammingNorm c.1 = ω :=
  Iff.rfl

/-- Soundness of `alg:check` (`mainresults.tex:169`): every weight admitted to `Ŝ` belongs to the
true weight spectrum `S` (`Ŝ ⊆ S`). -/
theorem sampledSpectrum_subset_weightSpectrum {ι : Type*} [Fintype ι] (C : LinearCode (ZMod 2) ι)
    (witness : ℕ → Option ↥C) :
    sampledSpectrum C witness ⊆ weightSpectrum C := by
  intro ω ⟨_, c, _, hwc⟩
  exact mem_weightSpectrum_iff_exists.mpr ⟨c.1, c.2, hwc⟩

/-- Single state update `curr ↦ (Y * curr, curr)` of `(curr, prev)` in the adaptive cooling loop
of `alg:estimateprac` (`numerics.tex:21`). -/
@[expose] def practicalStep (curr Y : ℝ) : ℝ × ℝ :=
  (Y * curr, curr)

@[simp] lemma practicalStep_apply (curr Y : ℝ) :
    practicalStep curr Y = (Y * curr, curr) := rfl

/-- Trajectory `(curr_k, prev_k)` after `k` iterations of `alg:estimateprac` initialized at
`(|C|, 0)` (`numerics.tex:15-22`). -/
@[expose] noncomputable def practicalTrajectory {ι : Type*} (C : LinearCode (ZMod 2) ι)
    (Y : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => ((Nat.card ↥C : ℝ), 0)
  | k + 1 => practicalStep (practicalTrajectory C Y k).1 (Y k)

@[simp] lemma practicalTrajectory_zero {ι : Type*} (C : LinearCode (ZMod 2) ι) (Y : ℕ → ℝ) :
    practicalTrajectory C Y 0 = ((Nat.card ↥C : ℝ), 0) := rfl

@[simp] lemma practicalTrajectory_succ {ι : Type*} (C : LinearCode (ZMod 2) ι) (Y : ℕ → ℝ)
    (k : ℕ) :
    practicalTrajectory C Y (k + 1) =
      practicalStep (practicalTrajectory C Y k).1 (Y k) := rfl

private lemma practicalTrajectory_bounds {ι : Type*} (C : LinearCode (ZMod 2) ι) {Y : ℕ → ℝ}
    (hY0 : ∀ k, 0 ≤ Y k) (hY1 : ∀ k, Y k ≤ 1) (k : ℕ) :
    0 ≤ (practicalTrajectory C Y k).1 ∧
      (practicalTrajectory C Y k).1 ≤ (Nat.card ↥C : ℝ) ∧
      (practicalTrajectory C Y (k + 1)).1 ≤ (practicalTrajectory C Y k).1 := by
  induction k with
  | zero =>
    have hC : (0 : ℝ) ≤ (Nat.card ↥C : ℝ) := Nat.cast_nonneg _
    simp only [practicalTrajectory_zero, practicalTrajectory_succ, practicalStep_apply]
    refine ⟨hC, le_rfl, mul_le_of_le_one_left hC (hY1 0)⟩
  | succ k ih =>
    obtain ⟨h1, h2, _⟩ := ih
    simp only [practicalTrajectory_succ, practicalStep_apply] at h1 h2 ⊢
    have hnext0 : 0 ≤ Y k * (practicalTrajectory C Y k).1 := mul_nonneg (hY0 k) h1
    have hnext_le : Y k * (practicalTrajectory C Y k).1 ≤ (practicalTrajectory C Y k).1 :=
      mul_le_of_le_one_left h1 (hY1 k)
    refine ⟨hnext0, hnext_le.trans h2, mul_le_of_le_one_left hnext0 (hY1 (k + 1))⟩

/-- Termination bound for `alg:estimateprac` (`numerics.tex:16-22`): when step ratios satisfy
`Y_k ∈ [0, 1]` (which holds whenever `0 ≤ E(c)` and `0 ≤ Δβ`), for any `δ > 0`, if the `while`
guard `|curr_k - prev_k| > δ` holds prior to each of the first `N` iterations (`0 ≤ k < N`),
then `N ≤ ⌈|C| / δ⌉₊`. -/
theorem practicalTrajectory_terminates_le {ι : Type*} (C : LinearCode (ZMod 2) ι) {Y : ℕ → ℝ}
    (hY0 : ∀ k, 0 ≤ Y k) (hY1 : ∀ k, Y k ≤ 1) {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hcont : ∀ k < N, δ < |(practicalTrajectory C Y k).1 - (practicalTrajectory C Y k).2|) :
    N ≤ ⌈(Nat.card ↥C : ℝ) / δ⌉₊ := by
  rcases N with _ | M
  · exact Nat.zero_le _
  · rcases M with _ | M'
    · have h0 := hcont 0 (Nat.zero_lt_one)
      have hC_nn : (0 : ℝ) ≤ (Nat.card ↥C : ℝ) := Nat.cast_nonneg _
      simp only [practicalTrajectory_zero, sub_zero, abs_of_nonneg hC_nn] at h0
      have hgt : (0 : ℝ) < (Nat.card ↥C : ℝ) / δ := div_pos (hδ.trans h0) hδ
      exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr hgt)
    · have hstep_drop : ∀ k < M' + 1,
          δ < (practicalTrajectory C Y k).1 - (practicalTrajectory C Y (k + 1)).1 := by
        intro k hk
        have h := hcont (k + 1) (Nat.add_lt_add_right hk 1)
        have hprev : (practicalTrajectory C Y (k + 1)).2 = (practicalTrajectory C Y k).1 := rfl
        have hle := (practicalTrajectory_bounds C hY0 hY1 k).2.2
        rwa [hprev, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at h
      have htele : ∀ n ≤ M' + 1,
          (n : ℝ) * δ ≤ (practicalTrajectory C Y 0).1 - (practicalTrajectory C Y n).1 := by
        intro n hn
        induction n with
        | zero => simp
        | succ k ih =>
          have hk : k < M' + 1 := Nat.lt_of_succ_le hn
          have h1 := ih (Nat.le_of_succ_le hn)
          have h2 := (hstep_drop k hk).le
          push_cast
          linarith
      have hlast := hstep_drop M' (Nat.lt_succ_self M')
      have hinit := htele M' (Nat.le_succ M')
      have hNN := (practicalTrajectory_bounds C hY0 hY1 (M' + 1)).1
      have h0_eq : (practicalTrajectory C Y 0).1 = (Nat.card ↥C : ℝ) := rfl
      have hstrict : ((M' + 1 : ℕ) : ℝ) * δ < (Nat.card ↥C : ℝ) := by
        push_cast
        linarith
      have hdiv : ((M' + 1 : ℕ) : ℝ) < (Nat.card ↥C : ℝ) / δ := (lt_div_iff₀ hδ).mpr hstrict
      have hceil : M' + 1 < ⌈(Nat.card ↥C : ℝ) / δ⌉₊ := by
        have hle : (Nat.card ↥C : ℝ) / δ ≤ (⌈(Nat.card ↥C : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
        exact_mod_cast hdiv.trans_le hle
      exact Nat.succ_le_of_lt hceil

end SpectrumCheckAndPracticalTermination

end Papers.arxiv_2403_05893
