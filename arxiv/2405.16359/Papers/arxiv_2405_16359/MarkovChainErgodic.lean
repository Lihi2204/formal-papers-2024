module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Sanz-Alonso, Omar Al-Ghattas, "A
   First Course in Monte Carlo Methods", arXiv:2405.16359 (v1),
   https://arxiv.org/abs/2405.16359. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16359.MarkovChainBasics
public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import PaperLib.Probability.MarkovChain.NummelinOrey

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import TauCeti.Probability.Kernel.ClosedClass.Basic
import TauCeti.Probability.MarkovChain.ClosedClass
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# General-State-Space Ergodicity and Law of Large Numbers

Formalization of general-state-space Markov chain ergodicity, $\varphi$-irreducibility,
Harris recurrence, geometric and uniform ergodicity, the Nummelin–Orey total-variation limit
theorems, and the Markov chain law of large numbers.

## Main declarations

* `IsPhiIrreducible`, `isIrreducible_of_isPhiIrreducible_of_invariant`,
  `IsGeometricallyErgodic`, `IsUniformlyErgodic`, `IsUniformlyErgodic.isGeometricallyErgodic`.
* `phiIrreducible_aperiodic_ae_tv_tendsto` (Theorem A.7, repaired with invariant probability
  measure $\pi$ and countably generated measurable space).
* `harrisRecurrent_aperiodic_tv_tendsto` (Theorem A.8, repaired with invariant probability
  measure $\pi$ and countably generated measurable space).
* `harrisRecurrent_aperiodic_ergodic` (Corollary A.9).
* `ergodic_shift_markovChainLaw_of_isErgodicMarkovKernel`, `ergodic_markovChain_lln_from_zero`,
  `ergodic_markovChain_lln`, `harrisRecurrent_markovChain_lln` (Theorem A.10).

## Source correspondence

Appendix A, Sections A.5–A.6 (`\label{sec:markovgeneral}`, `\label{sec:LLNCLT}`,
`booksamp.tex`, `arXiv:2405.16359v1`): Theorems A.7–A.10 and Corollary A.9.
See `README.md#formalization-notes` and `MarkovChainVariance.lean` for counterexamples
documenting the omitted invariant-probability-measure hypotheses in Theorems A.7 and A.8.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Set
open scoped ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2405_16359

@[expose] public section

/-! ### General-State-Space Definitions -/

section Definitions

variable {E : Type*} [MeasurableSpace E]

/-- A Markov kernel $\kappa$ is $\varphi$-irreducible for a nonzero measure $\varphi$ if every
measurable set $A$ with $\varphi(A) > 0$ can be reached from every state $x$ in some positive
number of steps $n \ge 1$. -/
def IsPhiIrreducible (κ : Kernel E E) (φ : Measure E) : Prop :=
  φ ≠ 0 ∧ ∀ ⦃A : Set E⦄, MeasurableSet A → 0 < φ A → ∀ x : E, ∃ n : ℕ, 0 < n ∧ 0 < (κ ^ n) x A

theorem isPhiIrreducible_def (κ : Kernel E E) (φ : Measure E) :
    IsPhiIrreducible κ φ =
      (φ ≠ 0 ∧ ∀ ⦃A : Set E⦄, MeasurableSet A → 0 < φ A →
        ∀ x : E, ∃ n : ℕ, 0 < n ∧ 0 < (κ ^ n) x A) := rfl

theorem isPhiIrreducible_iff {κ : Kernel E E} {φ : Measure E} :
    IsPhiIrreducible κ φ ↔
      φ ≠ 0 ∧ ∀ ⦃A : Set E⦄, MeasurableSet A → 0 < φ A →
        ∀ x : E, ∃ n : ℕ, 0 < n ∧ 0 < (κ ^ n) x A := Iff.rfl

/-- Every $\varphi$-irreducible kernel is `Kernel.IsIrreducible φ κ`. -/
theorem IsPhiIrreducible.isIrreducible {κ : Kernel E E} {φ : Measure E}
    (h : IsPhiIrreducible κ φ) : Kernel.IsIrreducible φ κ where
  irreducible _ hA hφA x := let ⟨n, _, hn⟩ := h.2 hA hφA x; ⟨n, hn⟩

/-- If a Markov kernel is $\varphi$-irreducible for some nonzero measure $\varphi$ and admits an
invariant probability measure $\pi$, then it is $\pi$-irreducible. -/
theorem isIrreducible_of_isPhiIrreducible_of_invariant {κ : Kernel E E} [IsMarkovKernel κ]
    {φ π : Measure E} [IsProbabilityMeasure π] (hφ : IsPhiIrreducible κ φ)
    (hinv : κ.Invariant π) : Kernel.IsIrreducible π κ := by
  refine ⟨fun A hA hπA x ↦ ?_⟩
  let B : Set E := {y : E | ∀ n : ℕ, (κ ^ n) y A = 0}
  have hBm : MeasurableSet B := by
    rw [show B = ⋂ n : ℕ, {y : E | (κ ^ n) y A = 0} by ext y; simp [B]]
    exact MeasurableSet.iInter fun n ↦
      (measurableSet_singleton 0).preimage ((κ ^ n).measurable_coe hA)
  have hdisj : Disjoint B A := disjoint_left.mpr fun y hyB hyA ↦ by
    have h0 := hyB 0
    rw [pow_zero, show (1 : Kernel E E) = Kernel.id from rfl, Kernel.id_apply,
      Measure.dirac_apply' _ hA, Set.indicator_of_mem hyA] at h0
    exact one_ne_zero h0
  have hclosed : κ.IsClosedSet B := by
    rw [Kernel.isClosedSet_def]
    intro y hyB
    have h1 : ∀ m : ℕ, κ y {z : E | 0 < (κ ^ m) z A} = 0 := fun m ↦ by
      have hlint : ∫⁻ z, (κ ^ m) z A ∂(κ y) = 0 := by
        have hstep : (κ ^ (m + 1)) y A = ∫⁻ z, (κ ^ m) z A ∂(κ y) := by
          rw [Kernel.pow_add κ m 1, pow_one, Kernel.comp_apply' _ _ _ hA]
        rw [← hstep]; exact hyB (m + 1)
      have hnull := (lintegral_eq_zero_iff ((κ ^ m).measurable_coe hA)).mp hlint
      rw [Filter.EventuallyEq, ae_iff] at hnull
      simpa [pos_iff_ne_zero] using hnull
    rw [show Bᶜ = ⋃ m : ℕ, {z : E | 0 < (κ ^ m) z A} by
      ext z; simp [B, pos_iff_ne_zero]]
    exact measure_iUnion_null h1
  by_contra hno
  have hxB : x ∈ B := fun n ↦ by
    by_contra hne; exact hno ⟨n, pos_iff_ne_zero.mpr hne⟩
  have hφBc : φ Bᶜ = 0 := by
    by_contra hne
    obtain ⟨n, _, hn⟩ := hφ.2 hBm.compl (pos_iff_ne_zero.mpr hne) x
    exact hn.ne' (Kernel.pow_apply_compl_eq_zero κ hBm hclosed n hxB)
  have hφB_pos : 0 < φ B := by
    have htot : φ univ ≠ 0 := fun hu ↦ hφ.1 (Measure.measure_univ_eq_zero.mp hu)
    have hsplit := measure_add_measure_compl (μ := φ) hBm
    rw [hφBc, add_zero] at hsplit
    exact pos_iff_ne_zero.mpr (hsplit.symm ▸ htot)
  have hπBc_null : ∀ n : ℕ, ∫⁻ y in Bᶜ, (κ ^ n) y B ∂π = 0 := fun n ↦ by
    have hinv_n : π B = ∫⁻ y, (κ ^ n) y B ∂π := by
      simpa [Measure.bind_apply hBm (Kernel.aemeasurable _)] using
        congrArg (fun μ : Measure E ↦ μ B) (hinv.pow_comp n).symm
    have hsplit : ∫⁻ y, (κ ^ n) y B ∂π =
        (∫⁻ y in B, (κ ^ n) y B ∂π) + ∫⁻ y in Bᶜ, (κ ^ n) y B ∂π :=
      (lintegral_add_compl (fun y ↦ (κ ^ n) y B) hBm).symm
    have hB_one : ∫⁻ y in B, (κ ^ n) y B ∂π = π B := by
      have hcongr : ∫⁻ y in B, (κ ^ n) y B ∂π = ∫⁻ _ in B, (1 : ℝ≥0∞) ∂π :=
        setLIntegral_congr_fun hBm fun y hy ↦
          (prob_compl_eq_zero_iff hBm).mp (Kernel.pow_apply_compl_eq_zero κ hBm hclosed n hy)
      rw [hcongr, setLIntegral_one]
    rw [hsplit, hB_one] at hinv_n
    exact (ENNReal.add_right_inj (measure_ne_top π B)).mp (hinv_n.symm.trans (add_zero _).symm)
  have hπBc : π Bᶜ = 0 := by
    have hcov : Bᶜ ⊆ ⋃ n : ℕ, {y ∈ Bᶜ | 0 < (κ ^ n) y B} := fun y hy ↦ by
      obtain ⟨n, _, hn⟩ := hφ.2 hBm hφB_pos y
      exact mem_iUnion.mpr ⟨n, hy, hn⟩
    refine measure_mono_null hcov (measure_iUnion_null fun n ↦ ?_)
    have hnull : ∀ᵐ y ∂π, y ∈ Bᶜ → (κ ^ n) y B = 0 :=
      (setLIntegral_eq_zero_iff hBm.compl ((κ ^ n).measurable_coe hBm)).mp (hπBc_null n)
    rw [ae_iff] at hnull
    refine measure_mono_null (fun y ⟨hyBc, hypos⟩ ↦ ?_) hnull
    exact fun h ↦ hypos.ne' (h hyBc)
  exact hπA.ne' (measure_mono_null hdisj.subset_compl_left hπBc)

/-- A Markov kernel $\kappa$ with invariant distribution $\pi$ is geometrically ergodic if
$d_{\mathrm{TV}}(\kappa^n(x, \cdot), \pi) \le M(x) r^n$ for some $r \in (0, 1)$ and nonnegative
$\pi$-integrable $M$. -/
def IsGeometricallyErgodic (κ : Kernel E E) (π : Measure E) : Prop :=
  κ.Invariant π ∧ ∃ (M : E → ℝ) (r : ℝ), Measurable M ∧ (∀ x, 0 ≤ M x) ∧ Integrable M π ∧
    0 < r ∧ r < 1 ∧ ∀ (x : E) (n : ℕ), probTvDist ((κ ^ n) x) π ≤ M x * r ^ n

/-- A Markov kernel $\kappa$ with invariant distribution $\pi$ is uniformly ergodic if
$d_{\mathrm{TV}}(\kappa^n(x, \cdot), \pi) \le M r^n$ for constants $M \ge 0$ and $r \in (0, 1)$
independent of $x$. -/
def IsUniformlyErgodic (κ : Kernel E E) (π : Measure E) : Prop :=
  κ.Invariant π ∧ ∃ (M r : ℝ), 0 ≤ M ∧ 0 < r ∧ r < 1 ∧
    ∀ (x : E) (n : ℕ), probTvDist ((κ ^ n) x) π ≤ M * r ^ n

/-- Every uniformly ergodic Markov kernel on a probability space is geometrically ergodic. -/
theorem IsUniformlyErgodic.isGeometricallyErgodic {κ : Kernel E E} {π : Measure E}
    [IsProbabilityMeasure π] (h : IsUniformlyErgodic κ π) : IsGeometricallyErgodic κ π := by
  obtain ⟨hinv, M, r, hM, hr0, hr1, hbd⟩ := h
  exact ⟨hinv, fun _ ↦ M, r, measurable_const, fun _ ↦ hM, integrable_const M, hr0, hr1, hbd⟩

end Definitions

/-! ### Theorems A.7, A.8, and Corollary A.9: Limit Distribution Theorems -/

section LimitDistributions

variable {E : Type*} [MeasurableSpace E]

private lemma prob_real_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  rw [measureReal_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

/-- Probability-normalized TV distance equals half of `MeasureTheory.tvDist`. -/
private lemma probTvDist_eq_half_tvDist (μ ν : Measure E) :
    probTvDist μ ν = (1 / 2 : ℝ) * tvDist μ ν :=
  probTvDist_def μ ν

/-- Harmonicity of the probability of a shift-invariant event under `markovChainLaw`. -/
private lemma markovChainLaw_dirac_shift_invariant_harmonic {κ : Kernel E E} [IsMarkovKernel κ]
    {S : Set (ℕ → E)} (hS : MeasurableSet S) (hshift : shift E ⁻¹' S = S) (x : E) :
    markovChainLaw (Measure.dirac x) κ S =
      ∫⁻ y, markovChainLaw (Measure.dirac y) κ S ∂(κ x) := by
  have h1 : markovChainLaw (Measure.dirac x) κ S =
      markovChainLaw (Measure.dirac x) κ (shift E ⁻¹' S) := by rw [hshift]
  rw [h1, ← Measure.map_apply measurable_shift hS,
    show shift E = (shift E)^[1] from rfl,
    Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) κ 1, pow_one,
    Measure.dirac_bind (Kernel.measurable _), Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hS (Kernel.aemeasurable _)]
  exact lintegral_congr fun y ↦ by rw [Kernel.markovChainKernel_apply]

/-- Iterated harmonicity of a shift-invariant event probability. -/
private lemma markovChainLaw_dirac_shift_invariant_harmonic_pow {κ : Kernel E E} [IsMarkovKernel κ]
    {S : Set (ℕ → E)} (hS : MeasurableSet S) (hshift : shift E ⁻¹' S = S) (n : ℕ) (x : E) :
    markovChainLaw (Measure.dirac x) κ S =
      ∫⁻ y, markovChainLaw (Measure.dirac y) κ S ∂((κ ^ n) x) := by
  have hshift_n : (shift E)^[n] ⁻¹' S = S := by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ', preimage_comp, hshift, ih]
  have h1 : markovChainLaw (Measure.dirac x) κ S =
      markovChainLaw (Measure.dirac x) κ ((shift E)^[n] ⁻¹' S) := by rw [hshift_n]
  rw [h1, ← Measure.map_apply (measurable_shift_iterate n) hS,
    Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) κ n,
    Measure.dirac_bind (Kernel.measurable _), Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hS (Kernel.aemeasurable _)]
  exact lintegral_congr fun y ↦ by rw [Kernel.markovChainKernel_apply]

/-- Measurability of `x ↦ markovChainLaw (Measure.dirac x) κ S` for measurable `S`. -/
private lemma measurable_markovChainLaw_dirac_apply (κ : Kernel E E) [IsMarkovKernel κ]
    {S : Set (ℕ → E)} (hS : MeasurableSet S) :
    Measurable fun x : E ↦ markovChainLaw (Measure.dirac x) κ S := by
  simpa only [← Kernel.markovChainKernel_apply] using κ.markovChainKernel.measurable_coe hS

/-- Measurability of the event `{ω | ∃ᶠ n in atTop, ω n ∈ A}`. -/
private lemma measurableSet_frequently_mem {A : Set E} (hA : MeasurableSet A) :
    MeasurableSet {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ A} := by
  rw [show {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ A} =
      ⋂ m : ℕ, ⋃ n ≥ m, (fun ω : ℕ → E ↦ ω n) ⁻¹' A by
    ext ω; simp [Filter.frequently_atTop]]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun _ ↦ hA.preimage (measurable_pi_apply n)

omit [MeasurableSpace E] in
/-- Shift invariance of `{ω | ∃ᶠ n in atTop, ω n ∈ A}`. -/
private lemma preimage_shift_frequently_mem (A : Set E) :
    shift E ⁻¹' {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ A} = {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ A} := by
  ext ω; simp only [mem_preimage, mem_ofPred_eq, Filter.frequently_atTop, shift_apply]
  refine ⟨fun h m ↦ let ⟨n, hn, hm⟩ := h m; ⟨n + 1, by omega, hm⟩, fun h m ↦ ?_⟩
  obtain ⟨n, hn, hm⟩ := h (m + 1)
  exact ⟨n - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩

/-- Every state in the full-measure recurrent set `H₀` of a small set `C` visits every
`π`-positive measurable set infinitely often a.s. under a stationary `π`-irreducible kernel. -/
private lemma harris_on_smallSet_recurrent_set {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hinv : κ.Invariant π) [Kernel.IsIrreducible π κ]
    {C : Set E} (hC : MeasurableSet C) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : Measure E} (hmin : IsSmallSetDoeblinMinorized κ C δ ν) (hπC : 0 < π C) :
    let E_C : Set (ℕ → E) := {ω | ∃ᶠ k in atTop, ω k ∈ C}
    let H₀ : Set E := {x : E | markovChainLaw (Measure.dirac x) κ E_C = 1}
    MeasurableSet H₀ ∧ π H₀ = 1 ∧ κ.IsClosedSet H₀ ∧ ν H₀ = 1 ∧
      ∀ x ∈ H₀, ∀ ⦃A : Set E⦄, MeasurableSet A → 0 < π A →
        markovChainLaw (Measure.dirac x) κ {ω | ∃ᶠ k in atTop, ω k ∈ A} = 1 := by
  have := hmin.isProbabilityMeasure
  let E_C : Set (ℕ → E) := {ω | ∃ᶠ k in atTop, ω k ∈ C}
  let H₀ : Set E := {x : E | markovChainLaw (Measure.dirac x) κ E_C = 1}
  have hEC_m : MeasurableSet E_C := measurableSet_frequently_mem hC
  have hEC_sh : shift E ⁻¹' E_C = E_C := preimage_shift_frequently_mem C
  have hH₀_m : MeasurableSet H₀ :=
    (measurableSet_singleton 1).preimage (measurable_markovChainLaw_dirac_apply κ hEC_m)
  have hπH₀ : π H₀ = 1 := by
    have hPπ : markovChainLaw π κ E_C = 1 :=
      hinv.markovChainLaw_frequently_eq_one_of_isIrreducible hC hπC
    rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hEC_m (Kernel.aemeasurable _)] at hPπ
    have hPπ' : ∫⁻ x, markovChainLaw (Measure.dirac x) κ E_C ∂π = 1 := by
      have hcongr : ∫⁻ x, κ.markovChainKernel x E_C ∂π =
          ∫⁻ x, markovChainLaw (Measure.dirac x) κ E_C ∂π :=
        lintegral_congr fun x ↦ by rw [Kernel.markovChainKernel_apply]
      exact hcongr.symm.trans hPπ
    have hae : ∀ᵐ x ∂π, markovChainLaw (Measure.dirac x) κ E_C = 1 := by
      have hzero : ∫⁻ x, (1 - markovChainLaw (Measure.dirac x) κ E_C) ∂π = 0 := by
        rw [lintegral_sub (measurable_markovChainLaw_dirac_apply κ hEC_m)
          (hPπ'.symm ▸ ENNReal.one_ne_top) (ae_of_all _ fun x ↦ prob_le_one),
          lintegral_one, measure_univ, hPπ', tsub_self]
      have hsub0 := (lintegral_eq_zero_iff (measurable_const.sub
        (measurable_markovChainLaw_dirac_apply κ hEC_m))).mp hzero
      filter_upwards [hsub0] with x hx
      exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hx)
    exact (prob_compl_eq_zero_iff hH₀_m).mp (ae_iff.mp hae)
  have hclosed : κ.IsClosedSet H₀ := by
    rw [Kernel.isClosedSet_def]
    intro x hx
    have hharm := markovChainLaw_dirac_shift_invariant_harmonic (κ := κ) hEC_m hEC_sh x
    rw [show markovChainLaw (Measure.dirac x) κ E_C = 1 from hx] at hharm
    have hzero : ∫⁻ y, (1 - markovChainLaw (Measure.dirac y) κ E_C) ∂(κ x) = 0 := by
      rw [lintegral_sub (measurable_markovChainLaw_dirac_apply κ hEC_m)
        (hharm ▸ ENNReal.one_ne_top) (ae_of_all _ fun y ↦ prob_le_one),
        lintegral_one, measure_univ, ← hharm, tsub_self]
    have hsub0 := (lintegral_eq_zero_iff (measurable_const.sub
      (measurable_markovChainLaw_dirac_apply κ hEC_m))).mp hzero
    refine ae_iff.mp ?_
    filter_upwards [hsub0] with y hy
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hy)
  have hνH₀ : ν H₀ = 1 := by
    have hπCH₀ : 0 < π (C ∩ H₀) := by
      have hdiff : π (C \ H₀) = 0 :=
        measure_mono_null (fun y hy ↦ hy.2) ((prob_compl_eq_zero_iff hH₀_m).mpr hπH₀)
      have hunion := measure_union (s₁ := C ∩ H₀) (s₂ := C \ H₀)
        (disjoint_sdiff_self_right.mono_left inter_subset_right) (hC.diff hH₀_m) (μ := π)
      rw [inter_union_sdiff, hdiff, add_zero] at hunion
      exact hunion ▸ hπC
    obtain ⟨x₀, hx₀C, hx₀H₀⟩ := nonempty_of_measure_ne_zero hπCH₀.ne'
    have hle : ENNReal.ofReal δ * ν H₀ᶜ ≤ κ x₀ H₀ᶜ := hmin.le_apply hx₀C hH₀_m.compl
    rw [Kernel.isClosedSet_def] at hclosed
    rw [hclosed x₀ hx₀H₀, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact (prob_compl_eq_zero_iff hH₀_m).mp (hle.resolve_left (ENNReal.ofReal_pos.mpr hδ).ne')
  refine ⟨hH₀_m, hπH₀, hclosed, hνH₀, fun x hx A hA hπA ↦ ?_⟩
  let E_A : Set (ℕ → E) := {ω | ∃ᶠ k in atTop, ω k ∈ A}
  have hEA_m : MeasurableSet E_A := measurableSet_frequently_mem hA
  have hEA_sh : shift E ⁻¹' E_A = E_A := preimage_shift_frequently_mem A
  let h : E → ℝ := fun y ↦ 1 - (markovChainLaw (Measure.dirac y) κ).real E_A
  have hh_m : Measurable h := measurable_const.sub
    (ENNReal.measurable_toReal.comp (measurable_markovChainLaw_dirac_apply κ hEA_m))
  have hh_nn : ∀ y, 0 ≤ h y := fun y ↦ sub_nonneg.mpr (prob_real_le_one _ _)
  have hh_le1 : ∀ y, h y ≤ 1 := fun y ↦ sub_le_self 1 measureReal_nonneg
  have hh_harm : ∀ y, h y = ∫ z, h z ∂(κ y) := fun y ↦ by
    have hharm := markovChainLaw_dirac_shift_invariant_harmonic (κ := κ) hEA_m hEA_sh y
    have hint_g : Integrable (fun z ↦ (markovChainLaw (Measure.dirac z) κ).real E_A) (κ y) :=
      Integrable.of_bound (ENNReal.measurable_toReal.comp
        (measurable_markovChainLaw_dirac_apply κ hEA_m)).aestronglyMeasurable 1
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact prob_real_le_one _ _)
    have htoReal : (markovChainLaw (Measure.dirac y) κ).real E_A =
        ∫ z, (markovChainLaw (Measure.dirac z) κ).real E_A ∂(κ y) := by
      rw [measureReal_def, hharm,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
          hint_g.aestronglyMeasurable]
      congr 1; refine lintegral_congr fun z ↦ ?_
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp only [h]
    rw [integral_sub (integrable_const 1) hint_g, integral_const, probReal_univ, one_smul, htoReal]
  have hν_zero : ∀ᵐ z ∂ν, h z = 0 := by
    have hπ_zero : ∀ᵐ z ∂π, h z = 0 := by
      have hPπ : markovChainLaw π κ E_A = 1 :=
        hinv.markovChainLaw_frequently_eq_one_of_isIrreducible hA hπA
      rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hEA_m (Kernel.aemeasurable _)] at hPπ
      have hPπ' : ∫⁻ z, markovChainLaw (Measure.dirac z) κ E_A ∂π = 1 := by
        simpa only [Kernel.markovChainKernel_apply] using hPπ
      have hzero : ∫⁻ z, (1 - markovChainLaw (Measure.dirac z) κ E_A) ∂π = 0 := by
        rw [lintegral_sub (measurable_markovChainLaw_dirac_apply κ hEA_m)
          (hPπ'.symm ▸ ENNReal.one_ne_top) (ae_of_all _ fun z ↦ prob_le_one),
          lintegral_one, measure_univ, hPπ', tsub_self]
      filter_upwards [(lintegral_eq_zero_iff (measurable_const.sub
        (measurable_markovChainLaw_dirac_apply κ hEA_m))).mp hzero] with z hz
      have hz1 : markovChainLaw (Measure.dirac z) κ E_A = 1 :=
        le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hz)
      simp [h, measureReal_def, hz1]
    have hν_ac : ν ≪ π := Measure.AbsolutelyContinuous.mk fun s hs hπs ↦ by
      have hinv_s : π s = ∫⁻ y, κ y s ∂π := by
        simpa [Measure.bind_apply hs (Kernel.aemeasurable _)] using
          congrArg (fun μ : Measure E ↦ μ s) hinv.symm
      have hle : ENNReal.ofReal δ * π C * ν s ≤ π s := by
        calc ENNReal.ofReal δ * π C * ν s
            = ∫⁻ _ in C, ENNReal.ofReal δ * ν s ∂π := by
              rw [setLIntegral_const]; ring
          _ ≤ ∫⁻ y in C, κ y s ∂π := lintegral_mono_ae
              (ae_restrict_of_forall_mem hC fun y hy ↦ hmin.le_apply hy hs)
          _ ≤ ∫⁻ y, κ y s ∂π := setLIntegral_le_lintegral C _
          _ = π s := hinv_s.symm
      rw [hπs, nonpos_iff_eq_zero, mul_eq_zero, mul_eq_zero] at hle
      exact hle.resolve_left (not_or.mpr ⟨(ENNReal.ofReal_pos.mpr hδ).ne', hπC.ne'⟩)
    exact hν_ac hπ_zero
  have hstep_C : ∀ (c : ℝ), 0 ≤ c → (∀ y ∈ H₀, h y ≤ c) → ∀ y ∈ C ∩ H₀, h y ≤ (1 - δ) * c := by
    intro c hc hbd y ⟨hyC, hyH₀⟩
    have hle_enn : ∫⁻ z, ENNReal.ofReal (h z) ∂(κ y) ≤
        ENNReal.ofReal ((1 - δ) * c) := by
      have hZ_m : MeasurableSet {z : E | h z = 0} := (measurableSet_singleton 0).preimage hh_m
      have hbound_C : ∫⁻ z, ENNReal.ofReal (h z) ∂(κ y) ≤
          ∫⁻ z, ENNReal.ofReal c * ({z : E | h z = 0}ᶜ).indicator
            (fun _ : E ↦ (1 : ℝ≥0∞)) z ∂(κ y) := by
        refine lintegral_mono_ae ?_
        have hH₀_ae : ∀ᵐ z ∂(κ y), z ∈ H₀ :=
          ae_iff.mpr ((Kernel.isClosedSet_def κ H₀).mp hclosed y hyH₀)
        filter_upwards [hH₀_ae] with z hz
        by_cases h0 : h z = 0
        · simp [h0]
        · simp [Set.indicator, h0, ENNReal.ofReal_le_ofReal (hbd z hz)]
      have hν_S : ν {z : E | h z = 0}ᶜ = 0 := ae_iff.mp hν_zero
      have hκ_S_le : κ y {z : E | h z = 0}ᶜ ≤ ENNReal.ofReal (1 - δ) := by
        have hcomp : ENNReal.ofReal δ ≤ κ y {z : E | h z = 0} := by
          have h1 := hmin.le_apply hyC hZ_m
          rwa [(prob_compl_eq_zero_iff hZ_m).mp hν_S, mul_one] at h1
        have hadd := measure_add_measure_compl (μ := κ y) hZ_m
        rw [measure_univ] at hadd
        have h1 : κ y {z : E | h z = 0}ᶜ = 1 - κ y {z : E | h z = 0} :=
          ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) (by rw [add_comm]; exact hadd)
        rw [h1, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hδ.le]
        exact tsub_le_tsub_left hcomp _
      calc ∫⁻ z, ENNReal.ofReal (h z) ∂(κ y)
          ≤ ∫⁻ z, ENNReal.ofReal c * ({z : E | h z = 0}ᶜ).indicator
              (fun _ : E ↦ (1 : ℝ≥0∞)) z ∂(κ y) := hbound_C
        _ = ENNReal.ofReal c * κ y {z : E | h z = 0}ᶜ := by
            rw [lintegral_const_mul _ (measurable_const.indicator hZ_m.compl),
              lintegral_indicator_const hZ_m.compl, one_mul]
        _ ≤ ENNReal.ofReal c * ENNReal.ofReal (1 - δ) := mul_le_mul_right hκ_S_le _
        _ = ENNReal.ofReal ((1 - δ) * c) := by
            rw [mul_comm, ← ENNReal.ofReal_mul (sub_nonneg.mpr hδ1)]
    have hEq : ENNReal.ofReal (h y) = ∫⁻ z, ENNReal.ofReal (h z) ∂(κ y) := by
      rw [hh_harm y, ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_bound hh_m.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (hh_nn z)]; exact hh_le1 z))
        (ae_of_all _ hh_nn)]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.mpr hδ1) hc)).mp (hEq ▸ hle_enn)
  have hpow : ∀ m : ℕ, ∀ y ∈ H₀, h y ≤ (1 - δ) ^ m := by
    intro m
    induction m with
    | zero => intro y _; simpa using hh_le1 y
    | succ m ih =>
      set c : ℝ := (1 - δ) ^ m
      have hc : 0 ≤ c := pow_nonneg (sub_nonneg.mpr hδ1) m
      let noHit (N : ℕ) : Set (ℕ → E) := {ω : ℕ → E | ∀ k < N, ω k ∉ C}
      have hnoHit_m (N : ℕ) : MeasurableSet (noHit N) := by
        rw [show noHit N = ⋂ k ∈ Finset.range N, (fun ω : ℕ → E ↦ ω k) ⁻¹' Cᶜ by
          ext ω; simp [noHit]]
        exact Finset.measurableSet_biInter _ fun k _ ↦ hC.compl.preimage (measurable_pi_apply k)
      have hN_bound : ∀ N : ℕ, ∀ y ∈ H₀,
          h y ≤ (markovChainLaw (Measure.dirac y) κ).real (noHit N) * c + (1 - δ) * c := by
        intro N
        induction N with
        | zero =>
          intro y hy
          have hno0 : noHit 0 = univ := by ext ω; simp [noHit]
          rw [hno0, probReal_univ, one_mul]
          linarith [ih y hy, mul_nonneg (sub_nonneg.mpr hδ1) hc]
        | succ N ihN =>
          intro y hy
          by_cases hyC : y ∈ C
          · have h1 := hstep_C c hc ih y ⟨hyC, hy⟩
            linarith [mul_nonneg (measureReal_nonneg
              (μ := markovChainLaw (Measure.dirac y) κ) (s := noHit (N + 1))) hc]
          · have hstep_noHit :
                (markovChainLaw (Measure.dirac y) κ).real (noHit (N + 1)) =
                  ∫ z, (markovChainLaw (Measure.dirac z) κ).real (noHit N) ∂(κ y) := by
              have hset_eq : (noHit (N + 1) : Set (ℕ → E)) =
                  (fun ω : ℕ → E ↦ ω 0) ⁻¹' Cᶜ ∩ shift E ⁻¹' noHit N := by
                ext ω; simp only [noHit, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff,
                  shift_apply]
                refine ⟨fun h0 ↦ ⟨h0 0 (Nat.zero_lt_succ N),
                  fun k hk ↦ h0 (k + 1) (Nat.succ_lt_succ hk)⟩, fun ⟨h0, hS⟩ k hk ↦ ?_⟩
                cases k with
                | zero => exact h0
                | succ k => exact hS k (Nat.lt_of_succ_lt_succ hk)
              have h0_ae : markovChainLaw (Measure.dirac y) κ
                  ((fun ω : ℕ → E ↦ ω 0) ⁻¹' Cᶜ) = 1 := by
                rw [← Measure.map_apply (measurable_pi_apply 0) hC.compl,
                  markovChainLaw_map_eval_zero (Measure.dirac y) κ,
                  Measure.dirac_apply' _ hC.compl, Set.indicator_of_mem (Set.mem_compl hyC),
                  Pi.one_apply]
              have hmeas_eq : markovChainLaw (Measure.dirac y) κ (noHit (N + 1)) =
                  markovChainLaw (Measure.dirac y) κ (shift E ⁻¹' noHit N) := by
                rw [hset_eq]
                have hnull :=
                  (prob_compl_eq_zero_iff (hC.compl.preimage (measurable_pi_apply 0))).mpr h0_ae
                have hinter :
                    ((fun ω : ℕ → E ↦ ω 0) ⁻¹' Cᶜ ∩ shift E ⁻¹' noHit N) =ᵐ[
                      markovChainLaw (Measure.dirac y) κ]
                      (univ ∩ shift E ⁻¹' noHit N) :=
                  Filter.EventuallyEqSet.inter (ae_eq_univ.mpr hnull) (ae_of_all _ fun _ ↦ Iff.rfl)
                exact (measure_congr hinter).trans (by rw [univ_inter])
              rw [measureReal_def, hmeas_eq, ← Measure.map_apply measurable_shift (hnoHit_m N),
                show shift E = (shift E)^[1] from rfl,
                Measure.markovChainLaw_map_shift_iterate (Measure.dirac y) κ 1, pow_one,
                Measure.dirac_bind (Kernel.measurable _), Measure.markovChainLaw_eq_comp,
                Measure.bind_apply (hnoHit_m N) (Kernel.aemeasurable _)]
              have hint_no : Integrable
                  (fun z ↦ (markovChainLaw (Measure.dirac z) κ).real (noHit N)) (κ y) :=
                Integrable.of_bound (ENNReal.measurable_toReal.comp
                  (measurable_markovChainLaw_dirac_apply κ (hnoHit_m N))).aestronglyMeasurable 1
                  (ae_of_all _ fun z ↦ by
                    rw [Real.norm_of_nonneg measureReal_nonneg]
                    exact prob_real_le_one _ _)
              simp_rw [Kernel.markovChainKernel_apply]
              rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
                hint_no.aestronglyMeasurable]
              congr 1; refine lintegral_congr fun z ↦ ?_
              rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
            have hint_h : Integrable h (κ y) :=
              Integrable.of_bound hh_m.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
                rw [Real.norm_of_nonneg (hh_nn z)]; exact hh_le1 z)
            have hint_no : Integrable
                (fun z ↦ (markovChainLaw (Measure.dirac z) κ).real (noHit N)) (κ y) :=
              Integrable.of_bound (ENNReal.measurable_toReal.comp
                (measurable_markovChainLaw_dirac_apply κ (hnoHit_m N))).aestronglyMeasurable 1
                (ae_of_all _ fun z ↦ by
                  rw [Real.norm_of_nonneg measureReal_nonneg]; exact prob_real_le_one _ _)
            calc h y = ∫ z, h z ∂(κ y) := hh_harm y
              _ ≤ ∫ z, ((markovChainLaw (Measure.dirac z) κ).real (noHit N) * c +
                    (1 - δ) * c) ∂(κ y) :=
                  integral_mono_ae hint_h ((hint_no.mul_const c).add (integrable_const _))
                    ((ae_iff.mpr ((Kernel.isClosedSet_def κ H₀).mp hclosed y hy)).mono
                      fun z hz ↦ ihN z hz)
              _ = (markovChainLaw (Measure.dirac y) κ).real (noHit (N + 1)) * c +
                    (1 - δ) * c := by
                  rw [integral_add (hint_no.mul_const c) (integrable_const _),
                    integral_mul_const, integral_const, probReal_univ, one_smul, ← hstep_noHit]
      intro y hy
      have htend_no : Tendsto
          (fun N ↦ (markovChainLaw (Measure.dirac y) κ).real (noHit N)) atTop (𝓝 0) := by
        have ht_enn := tendsto_measure_iInter_atTop (μ := markovChainLaw (Measure.dirac y) κ)
          (s := noHit) (fun N ↦ (hnoHit_m N).nullMeasurableSet)
          (fun N₁ N₂ hN ω hω k hk ↦ hω k (lt_of_lt_of_le hk hN)) ⟨0, measure_ne_top _ _⟩
        have hinter_sub : (⋂ N : ℕ, noHit N) ⊆ E_Cᶜ := fun ω hω hfreq ↦ by
          obtain ⟨k, _, hk⟩ := Filter.frequently_atTop.mp hfreq 0
          exact (mem_iInter.mp hω (k + 1) k (Nat.lt_succ_self k)) hk
        have hnull : markovChainLaw (Measure.dirac y) κ (⋂ N : ℕ, noHit N) = 0 :=
          measure_mono_null hinter_sub ((prob_compl_eq_zero_iff hEC_m).mpr hy)
        rw [hnull] at ht_enn
        exact ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht_enn
      have htend_rhs : Tendsto (fun N ↦ (markovChainLaw (Measure.dirac y) κ).real (noHit N) * c +
          (1 - δ) * c) atTop (𝓝 ((1 - δ) * c)) := by
        simpa [zero_mul, zero_add] using (htend_no.mul_const c).add_const ((1 - δ) * c)
      calc h y ≤ (1 - δ) * c := ge_of_tendsto' htend_rhs (fun N ↦ hN_bound N y hy)
        _ = (1 - δ) ^ (m + 1) := by simp only [c, pow_succ']
  have hhx0 : h x = 0 := by
    have htend : Tendsto (fun m : ℕ ↦ (1 - δ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ1) (by linarith)
    exact le_antisymm (ge_of_tendsto' htend (fun m ↦ hpow m x hx)) (hh_nn x)
  have hreal1 : (markovChainLaw (Measure.dirac x) κ).real E_A = 1 := by
    simp only [h] at hhx0; linarith
  rw [measureReal_def] at hreal1
  exact (ENNReal.toReal_eq_one_iff (markovChainLaw (Measure.dirac x) κ E_A)).mp hreal1

/-- **Theorem A.7 (Appendix A.5, repaired)**: Let $\kappa$ be a $\varphi$-irreducible, aperiodic
Markov kernel on a countably generated measurable space with invariant probability measure $\pi$.
Then for $\pi$-almost every initial state $x$, $d_{\mathrm{TV}}(\kappa^n(x, \cdot), \pi) \to 0$.

*(Repaired from `booksamp.tex:4704-4709`, which omits the invariant probability measure $\pi$
and countably generated assumption; see `no_limit_probMeasure_lazySymmIntegerWalk`.)* -/
theorem phiIrreducible_aperiodic_ae_tv_tendsto [MeasurableSpace.CountablyGenerated E]
    {κ : Kernel E E} [IsMarkovKernel κ] {φ π : Measure E} [IsProbabilityMeasure π]
    (hφ : IsPhiIrreducible κ φ) (hinv : κ.Invariant π) (haper : κ.IsAperiodicGeneral) :
    ∀ᵐ x ∂π, Tendsto (fun n : ℕ ↦ probTvDist ((κ ^ n) x) π) atTop (𝓝 0) := by
  have hirr : Kernel.IsIrreducible π κ := isIrreducible_of_isPhiIrreducible_of_invariant hφ hinv
  obtain ⟨C, ν, L, hC_m, hπC, hν_prob, hνC, hL, hsmall, hL_irr⟩ :=
    exists_eventually_smallSet_pow_of_isAperiodicGeneral hinv haper
  obtain ⟨δ, hδ, hδ1, hmin⟩ := hsmall L le_rfl
  obtain ⟨hH₀_m, hπH₀, hclosed, hνH₀, hharris_on⟩ :=
    harris_on_smallSet_recurrent_set (hinv.pow L) hC_m hδ hδ1 hmin hπC
  let E_C : Set (ℕ → E) := {ω | ∃ᶠ k in atTop, ω k ∈ C}
  let H₀ : Set E := {x : E | markovChainLaw (Measure.dirac x) (κ ^ L) E_C = 1}
  change MeasurableSet H₀ at hH₀_m
  change π H₀ = 1 at hπH₀
  change (κ ^ L).IsClosedSet H₀ at hclosed
  change ν H₀ = 1 at hνH₀
  let κ' : Kernel H₀ H₀ := (κ ^ L).subtype hH₀_m
  have hκ'_markov : IsMarkovKernel κ' :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet hH₀_m).mpr hclosed
  let emb : MeasurableEmbedding (Subtype.val : H₀ → E) := MeasurableEmbedding.subtype_coe hH₀_m
  let π' : Measure H₀ := π.comap Subtype.val
  let ν' : Measure H₀ := ν.comap Subtype.val
  have hπ'_map : π'.map Subtype.val = π := by
    rw [map_comap_subtype_coe hH₀_m]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ((prob_compl_eq_zero_iff hH₀_m).mpr hπH₀))
  have hν'_map : ν'.map Subtype.val = ν := by
    rw [map_comap_subtype_coe hH₀_m]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ((prob_compl_eq_zero_iff hH₀_m).mpr hνH₀))
  have hπ'_prob : IsProbabilityMeasure π' := ⟨by
    rw [emb.comap_apply, image_univ, Subtype.range_coe, hπH₀]⟩
  have hν'_prob : IsProbabilityMeasure ν' := ⟨by
    rw [emb.comap_apply, image_univ, Subtype.range_coe, hνH₀]⟩
  have hπ'_inv : κ'.Invariant π' := by
    ext A hA
    rw [Measure.bind_apply hA (Kernel.aemeasurable _), emb.comap_apply]
    have hL_inv := congrArg (fun μ : Measure E ↦ μ (Subtype.val '' A)) (hinv.pow L)
    rw [Measure.bind_apply (emb.measurableSet_image.mpr hA) (Kernel.aemeasurable _)] at hL_inv
    rw [← hL_inv, ← hπ'_map, lintegral_map ((κ ^ L).measurable_coe (emb.measurableSet_image.mpr hA))
      measurable_subtype_coe]
    exact lintegral_congr fun x ↦ Kernel.subtype_apply' (κ ^ L) hH₀_m x A
  let C' : Set H₀ := Subtype.val ⁻¹' C
  have hC'_m : MeasurableSet C' := hC_m.preimage measurable_subtype_coe
  have hπ'C' : 0 < π' C' := by
    rw [emb.comap_apply, Subtype.image_preimage_coe]
    have hdiff : π (C \ H₀) = 0 :=
      measure_mono_null (fun y hy ↦ hy.2) ((prob_compl_eq_zero_iff hH₀_m).mpr hπH₀)
    have hunion := measure_union (s₁ := C ∩ H₀) (s₂ := C \ H₀)
      (disjoint_sdiff_self_right.mono_left inter_subset_right) (hC_m.diff hH₀_m) (μ := π)
    rw [inter_union_sdiff, hdiff, add_zero, inter_comm] at hunion
    exact hunion ▸ hπC
  have hν'C' : 0 < ν' C' := by
    rw [emb.comap_apply, Subtype.image_preimage_coe]
    have hdiff : ν (C \ H₀) = 0 :=
      measure_mono_null (fun y hy ↦ hy.2) ((prob_compl_eq_zero_iff hH₀_m).mpr hνH₀)
    have hunion := measure_union (s₁ := C ∩ H₀) (s₂ := C \ H₀)
      (disjoint_sdiff_self_right.mono_left inter_subset_right) (hC_m.diff hH₀_m) (μ := ν)
    rw [inter_union_sdiff, hdiff, add_zero, inter_comm] at hunion
    rw [← hunion, hνC]; exact zero_lt_one
  have hmin' : IsSmallSetDoeblinMinorized κ' C' δ ν' :=
    isSmallSetDoeblinMinorized_iff.mpr ⟨hδ.le, hν'_prob, fun x hx A hA ↦ by
      rw [Kernel.subtype_apply', emb.comap_apply]
      exact hmin.le_apply hx (emb.measurableSet_image.mpr hA)⟩
  have hharris' : κ'.IsHarrisRecurrent π' := by
    rw [Kernel.isHarrisRecurrent_iff]; intro x A hA hπ'A
    have hA_im : MeasurableSet (Subtype.val '' A) := emb.measurableSet_image.mpr hA
    have hπA_im : 0 < π (Subtype.val '' A) := by rwa [emb.comap_apply] at hπ'A
    have hmap := Kernel.markovChainLaw_map_subtype (κ := κ ^ L) (hs := hH₀_m)
      (Measure.dirac x)
    have hpre : (fun ω : ℕ → H₀ ↦ fun n ↦ (ω n).1) ⁻¹'
        {w : ℕ → E | ∃ᶠ k in atTop, w k ∈ Subtype.val '' A} =
        {ω : ℕ → H₀ | ∃ᶠ k in atTop, ω k ∈ A} := by
      ext ω; simp
    have hmap_m : Measurable (fun ω : ℕ → H₀ ↦ fun n ↦ (ω n).1) :=
      measurable_pi_iff.mpr fun n ↦ measurable_subtype_coe.comp (measurable_pi_apply n)
    rw [← hpre, ← Measure.map_apply hmap_m (measurableSet_frequently_mem hA_im), hmap,
      Measure.map_dirac' measurable_subtype_coe]
    exact hharris_on x.1 x.2 hA_im hπA_im
  have hH₀_ae : ∀ᵐ x ∂π, x ∈ H₀ := ae_iff.mpr ((prob_compl_eq_zero_iff hH₀_m).mpr hπH₀)
  filter_upwards [hH₀_ae] with x hx
  have hsub_tv : Tendsto (fun m : ℕ ↦ probTvDist ((κ' ^ m) ⟨x, hx⟩) π') atTop (𝓝 0) := by
    have ht := hharris'.tendsto_tvDist_pow_of_smallSet_pos hπ'_inv hC'_m hδ hδ1 hmin' hπ'C' hν'C'
      ⟨x, hx⟩
    simpa only [probTvDist_eq_half_tvDist, mul_zero] using ht.const_mul (1 / 2 : ℝ)
  have hL_tv : Tendsto (fun m : ℕ ↦ probTvDist (((κ ^ L) ^ m) x) π) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ probTvDist_nonneg _ _) (fun m ↦ ?_) hsub_tv
    have hpow_map : ((κ' ^ m) ⟨x, hx⟩).map Subtype.val = ((κ ^ L) ^ m) x := by
      have h := congrArg (fun η : Kernel H₀ E ↦ η ⟨x, hx⟩)
        (Kernel.map_subtype_pow (κ ^ L) hH₀_m hclosed m)
      simpa [Kernel.map_apply _ measurable_subtype_coe, Kernel.comap_apply] using h
    rw [← hpow_map, ← hπ'_map]
    exact probTvDist_map_le measurable_subtype_coe _ _
  refine squeeze_zero (fun _ ↦ probTvDist_nonneg _ _) (fun n ↦ ?_)
    (hL_tv.comp (tendsto_atTop_atTop.mpr fun k ↦
      ⟨k * L, fun n hn ↦ (Nat.le_div_iff_mul_le hL).mpr hn⟩))
  have hpow : (κ ^ n) x = (κ ^ (n % L) : Kernel E E) ∘ₘ (((κ ^ L) ^ (n / L)) x) := by
    have h1 : κ ^ n = (κ ^ (n % L)) ∘ₖ ((κ ^ L) ^ (n / L)) := by
      rw [← pow_mul, ← Kernel.pow_add, Nat.mod_add_div]
    rw [h1, Kernel.comp_apply]
  dsimp only [Function.comp_def]
  conv_lhs => rw [hpow, ← hinv.pow_comp (n % L)]
  rw [probTvDist_eq_half_tvDist, probTvDist_eq_half_tvDist]
  exact mul_le_mul_of_nonneg_left
    (ProbabilityTheory.tvDist_comp_le (κ ^ (n % L)) (by rw [measure_univ, measure_univ]))
    (by positivity)

/-- **Theorem A.8 (Appendix A.5, repaired)**: If $\kappa$ is Harris recurrent with invariant
probability measure $\pi$ and aperiodic on a countably generated measurable space, then
$d_{\mathrm{TV}}(\kappa^n(x, \cdot), \pi) \to 0$ for every initial state $x \in E$.

*(Repaired from `booksamp.tex:4721-4726`, which omits the invariant probability measure $\pi$
and countably generated assumption; see `no_limit_probMeasure_lazySymmIntegerWalk`.)* -/
theorem harrisRecurrent_aperiodic_tv_tendsto [MeasurableSpace.CountablyGenerated E]
    {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hharris : κ.IsHarrisRecurrent π) (hinv : κ.Invariant π) (haper : κ.IsAperiodicGeneral)
    (x : E) :
    Tendsto (fun n : ℕ ↦ probTvDist ((κ ^ n) x) π) atTop (𝓝 0) := by
  have ht := hharris.tendsto_tvDist_pow hinv haper x
  simpa only [probTvDist_eq_half_tvDist, mul_zero] using ht.const_mul (1 / 2 : ℝ)

/-- **Corollary A.9 (Appendix A.5)**: A positive Harris recurrent, aperiodic Markov chain on a
countably generated measurable space is ergodic in total variation from every initial distribution
$\pi_0$, and in particular satisfies `IsErgodicMarkovKernel κ π`. -/
theorem harrisRecurrent_aperiodic_ergodic [MeasurableSpace.CountablyGenerated E]
    {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hharris : κ.IsHarrisRecurrent π) (hinv : κ.Invariant π) (haper : κ.IsAperiodicGeneral) :
    (∀ (π₀ : Measure E) [IsProbabilityMeasure π₀],
      Tendsto (fun n : ℕ ↦ probTvDist ((κ ^ n) ∘ₘ π₀) π) atTop (𝓝 0)) ∧
      IsErgodicMarkovKernel κ π := by
  have hcomp : ∀ (π₀ : Measure E) [IsProbabilityMeasure π₀],
      Tendsto (fun n : ℕ ↦ probTvDist ((κ ^ n) ∘ₘ π₀) π) atTop (𝓝 0) := fun π₀ _ ↦ by
    have ht := hharris.tendsto_tvDist_pow_comp hinv haper π₀
    simpa only [probTvDist_eq_half_tvDist, mul_zero] using ht.const_mul (1 / 2 : ℝ)
  exact ⟨hcomp, isErgodicMarkovKernel_of_tendsto_probTvDist fun π₀ _ ↦ hcomp π₀⟩

end LimitDistributions

/-! ### Theorem A.10: Law of Large Numbers for Ergodic Markov Chains -/

section LawOfLargeNumbers

variable {E : Type*} [MeasurableSpace E]

/-- Bounded measurable test functions $[0, 1]$ integrate to their $\pi$-integral under the
$n$-step law of an ergodic Markov kernel. -/
private lemma tendsto_integral_of_isErgodicMarkovKernel {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (herg : IsErgodicMarkovKernel κ π)
    {f : E → ℝ} (hf_m : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (x : E) :
    Tendsto (fun n : ℕ ↦ ∫ y, f y ∂((κ ^ n) x)) atTop (𝓝 (∫ y, f y ∂π)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk_pos, hk_lt⟩ : ∃ k : ℕ, 0 < k ∧ (3 : ℝ) / k < ε := by
    obtain ⟨k, hk⟩ := exists_nat_gt (3 / ε)
    refine ⟨max k 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right k 1), ?_⟩
    have hk_pos' : (0 : ℝ) < (max k 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hk_pos']
    have hlt : 3 / ε < (max k 1 : ℕ) :=
      lt_of_lt_of_le hk (Nat.cast_le.mpr (le_max_left k 1))
    linarith [(div_lt_iff₀ hε).mp hlt]
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  let A : Fin k → Set E := fun j ↦ {y : E | ((j.1 + 1 : ℕ) : ℝ) / k ≤ f y}
  have hAm : ∀ j : Fin k, MeasurableSet (A j) := fun j ↦
    measurableSet_le measurable_const hf_m
  let fk : E → ℝ := fun y ↦ (k : ℝ)⁻¹ * ∑ j : Fin k, (A j).indicator (fun _ ↦ (1 : ℝ)) y
  have hfk_bd : ∀ y, fk y ≤ f y ∧ f y ≤ fk y + (k : ℝ)⁻¹ := fun y ↦ by
    let m : ℕ := min k (Nat.floor ((k : ℝ) * f y))
    have hm_le : m ≤ k := min_le_left _ _
    have hsum_eq : ∑ j : Fin k, (A j).indicator (fun _ ↦ (1 : ℝ)) y = (m : ℝ) := by
      have hcard : (Finset.univ.filter fun j : Fin k ↦ y ∈ A j).card = m := by
        have hiff : ∀ j : Fin k, y ∈ A j ↔ j.1 < m := fun j ↦ by
          simp only [A, mem_ofPred_eq, div_le_iff₀ hk_real, mul_comm (f y), m, lt_min_iff]
          constructor
          · intro hle
            refine ⟨j.2, ?_⟩
            have hle' : j.1 + 1 ≤ Nat.floor ((k : ℝ) * f y) :=
              Nat.le_floor (by exact_mod_cast hle)
            omega
          · intro ⟨_, hlt⟩
            have hle' : j.1 + 1 ≤ Nat.floor ((k : ℝ) * f y) := hlt
            exact (Nat.le_floor_iff (mul_nonneg hk_real.le (hf0 y))).mp hle'
        calc (Finset.univ.filter fun j : Fin k ↦ y ∈ A j).card
            = (Finset.univ.filter fun j : Fin k ↦ j.1 < m).card := by
              congr 1; ext j; simp [hiff j]
          _ = m := by
              let embFin : {a : ℕ // a ∈ Finset.range m} → Fin k := fun a ↦
                ⟨a.1, lt_of_lt_of_le (Finset.mem_range.mp a.2) hm_le⟩
              rw [show (Finset.univ.filter fun j : Fin k ↦ j.1 < m) =
                (Finset.range m).attach.image embFin by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                    Finset.mem_attach, Subtype.exists, Finset.mem_range, embFin]
                  exact ⟨fun hj ↦ ⟨j.1, hj, rfl⟩, fun ⟨a, ha, hEq⟩ ↦ by subst hEq; exact ha⟩,
                Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
                Finset.card_attach, Finset.card_range]
      simp only [Set.indicator, Finset.sum_boole, hcard]
    simp only [fk, hsum_eq]
    constructor
    · rw [inv_mul_le_iff₀ hk_real]
      exact (Nat.le_floor_iff (mul_nonneg hk_real.le (hf0 y))).mp (min_le_right _ _)
    · rw [show (k : ℝ)⁻¹ * (m : ℝ) + (k : ℝ)⁻¹ = ((m : ℝ) + 1) / (k : ℝ) by ring,
        le_div_iff₀ hk_real, mul_comm (f y)]
      by_cases hfl : k ≤ Nat.floor ((k : ℝ) * f y)
      · have hm_eq : m = k := min_eq_left hfl
        rw [hm_eq]; nlinarith [hf1 y]
      · have hm_eq : m = Nat.floor ((k : ℝ) * f y) := min_eq_right (le_of_not_ge hfl)
        rw [hm_eq]
        exact le_of_lt (Nat.lt_floor_add_one _)
  have hfk_int : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      ∫ y, fk y ∂μ = (k : ℝ)⁻¹ * ∑ j : Fin k, μ.real (A j) := fun μ _ ↦ by
    simp only [fk]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
      (integrable_const (1 : ℝ)).indicator (hAm j)]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_indicator_const _ (hAm j), smul_eq_mul, mul_one]
  have hf_int : ∀ (μ : Measure E) [IsProbabilityMeasure μ], Integrable f μ := fun μ _ ↦
    Integrable.of_bound hf_m.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (hf0 y)]; exact hf1 y)
  have hfk_int' : ∀ (μ : Measure E) [IsProbabilityMeasure μ], Integrable fk μ := fun μ _ ↦
    (integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_const (1 : ℝ)).indicator (hAm j)).const_mul _
  have happrox : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      |∫ y, f y ∂μ - ∫ y, fk y ∂μ| ≤ (k : ℝ)⁻¹ := fun μ _ ↦ by
    have h1 : ∫ y, fk y ∂μ ≤ ∫ y, f y ∂μ :=
      integral_mono (hfk_int' μ) (hf_int μ) fun y ↦ (hfk_bd y).1
    have h2 : ∫ y, f y ∂μ ≤ ∫ y, fk y ∂μ + (k : ℝ)⁻¹ := by
      calc ∫ y, f y ∂μ ≤ ∫ y, (fk y + (k : ℝ)⁻¹) ∂μ :=
            integral_mono (hf_int μ) ((hfk_int' μ).add (integrable_const _)) fun y ↦ (hfk_bd y).2
        _ = ∫ y, fk y ∂μ + (k : ℝ)⁻¹ := by
            rw [integral_add (hfk_int' μ) (integrable_const _), integral_const, probReal_univ,
              one_smul]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htend_j : ∀ j : Fin k,
      Tendsto (fun n : ℕ ↦ ((κ ^ n) x).real (A j)) atTop (𝓝 (π.real (A j))) := fun j ↦ by
    simpa [Measure.dirac_bind (Kernel.measurable _)] using herg.2 (Measure.dirac x) (hAm j)
  have htend_sum : ∀ s : Finset (Fin k),
      Tendsto (fun n : ℕ ↦ ∑ j ∈ s, ((κ ^ n) x).real (A j)) atTop
        (𝓝 (∑ j ∈ s, π.real (A j))) := fun s ↦ by
    refine Finset.induction_on s ?_ (fun a s ha ih ↦ ?_)
    · simp
    · simp only [Finset.sum_insert ha]; exact (htend_j a).add ih
  have htend_fk : Tendsto (fun n : ℕ ↦ ∫ y, fk y ∂((κ ^ n) x)) atTop (𝓝 (∫ y, fk y ∂π)) := by
    simp_rw [hfk_int]
    exact (htend_sum Finset.univ).const_mul (k : ℝ)⁻¹
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_fk) ((k : ℝ)⁻¹) (inv_pos.mpr hk_real)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hstep := hN n hn
  rw [Real.dist_eq] at hstep ⊢
  have h1 := happrox ((κ ^ n) x)
  have h2 := happrox π
  have htri : |∫ y, f y ∂((κ ^ n) x) - ∫ y, f y ∂π| ≤
      |∫ y, f y ∂((κ ^ n) x) - ∫ y, fk y ∂((κ ^ n) x)| +
        |∫ y, fk y ∂((κ ^ n) x) - ∫ y, fk y ∂π| +
        |∫ y, f y ∂π - ∫ y, fk y ∂π| := by
    have ha := abs_add_le (∫ y, f y ∂((κ ^ n) x) - ∫ y, fk y ∂((κ ^ n) x))
      ((∫ y, fk y ∂((κ ^ n) x) - ∫ y, fk y ∂π) - (∫ y, f y ∂π - ∫ y, fk y ∂π))
    have hb := abs_sub (∫ y, fk y ∂((κ ^ n) x) - ∫ y, fk y ∂π)
      (∫ y, f y ∂π - ∫ y, fk y ∂π)
    have heq : (∫ y, f y ∂((κ ^ n) x) - ∫ y, fk y ∂((κ ^ n) x)) +
        ((∫ y, fk y ∂((κ ^ n) x) - ∫ y, fk y ∂π) - (∫ y, f y ∂π - ∫ y, fk y ∂π)) =
        ∫ y, f y ∂((κ ^ n) x) - ∫ y, f y ∂π := by ring
    rw [heq] at ha; linarith
  have h3k : (k : ℝ)⁻¹ + (k : ℝ)⁻¹ + (k : ℝ)⁻¹ = (3 : ℝ) / k := by ring
  linarith

/-- For an ergodic Markov kernel $\kappa$ with stationary distribution $\pi$, the coordinate shift
on path space is ergodic with respect to `markovChainLaw π κ`. -/
theorem ergodic_shift_markovChainLaw_of_isErgodicMarkovKernel {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (herg : IsErgodicMarkovKernel κ π) :
    Ergodic (shift E) (markovChainLaw π κ) := by
  have hinv : κ.Invariant π := isInvariant_of_isErgodicMarkovKernel herg
  have hmp : MeasurePreserving (shift E) (markovChainLaw π κ) (markovChainLaw π κ) := by
    refine ⟨measurable_shift, ?_⟩
    rw [show shift E = (shift E)^[1] from rfl,
      Measure.markovChainLaw_map_shift_iterate π κ 1, pow_one, hinv]
  refine Ergodic.of_preimage_eq hmp fun S hSm hshift ↦ ?_
  let P := markovChainLaw π κ
  let f : E → ℝ := fun x ↦ (markovChainLaw (Measure.dirac x) κ).real S
  have hf_m : Measurable f :=
    ENNReal.measurable_toReal.comp (measurable_markovChainLaw_dirac_apply κ hSm)
  have hf0 : ∀ x, 0 ≤ f x := fun _ ↦ measureReal_nonneg
  have hf1 : ∀ x, f x ≤ 1 := fun _ ↦ prob_real_le_one _ _
  have hf_const_eq : ∀ x n, ∫ y, f y ∂((κ ^ n) x) = f x := fun x n ↦ by
    have hharm := markovChainLaw_dirac_shift_invariant_harmonic_pow (κ := κ) hSm hshift n x
    have hint : Integrable f ((κ ^ n) x) :=
      Integrable.of_bound hf_m.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (hf0 y)]; exact hf1 y)
    rw [← ENNReal.toReal_ofReal (integral_nonneg hf0),
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf0)]
    have hl : ∫⁻ y, ENNReal.ofReal (f y) ∂((κ ^ n) x) =
        ∫⁻ y, markovChainLaw (Measure.dirac y) κ S ∂((κ ^ n) x) :=
      lintegral_congr fun y ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [hl, ← hharm]
    rfl
  have hf_eq_int : ∀ x : E, f x = ∫ y, f y ∂π := fun x ↦ by
    have ht := tendsto_integral_of_isErgodicMarkovKernel herg hf_m hf0 hf1 x
    simp_rw [hf_const_eq x] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  have hf_eq_PS : ∀ x : E, markovChainLaw (Measure.dirac x) κ S = P S := fun x ↦ by
    have hint : Integrable f π :=
      Integrable.of_bound hf_m.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (hf0 y)]; exact hf1 y)
    have hP_real : P.real S = ∫ y, f y ∂π := by
      rw [measureReal_def, show P S = ∫⁻ y, markovChainLaw (Measure.dirac y) κ S ∂π by
        dsimp only [P]
        rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hSm (Kernel.aemeasurable _)]
        exact lintegral_congr fun y ↦ by rw [Kernel.markovChainKernel_apply]]
      rw [← ENNReal.toReal_ofReal (integral_nonneg hf0),
        ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf0)]
      congr 1; exact lintegral_congr fun y ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have heq_r : (markovChainLaw (Measure.dirac x) κ).real S = P.real S :=
      (hf_eq_int x).trans hP_real.symm
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq_r
  have hshift_n : ∀ m : ℕ, (shift E)^[m] ⁻¹' S = S := fun m ↦ by
    induction m with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ', preimage_comp, hshift, ih]
  have hindep_prefix : ∀ (m : ℕ) (B : Set (Fin (m + 1) → E)), MeasurableSet B →
      P (((fun ω : ℕ → E ↦ fun i : Fin (m + 1) ↦ ω i.1) ⁻¹' B) ∩ S) =
        P ((fun ω : ℕ → E ↦ fun i : Fin (m + 1) ↦ ω i.1) ⁻¹' B) * P S := by
    intro m B hB
    have hpre : Measurable (fun ω : ℕ → E ↦ fun i : Fin (m + 1) ↦ ω i.1) := by fun_prop
    have hset : ((fun ω : ℕ → E ↦ fun i : Fin (m + 1) ↦ ω i.1) ⁻¹' B) ∩ S =
        (fun ω : ℕ → E ↦ ((fun i : Fin (m + 1) ↦ ω i.1), (shift E)^[m] ω)) ⁻¹' (B ×ˢ S) := by
      ext ω
      have hmem : (shift E)^[m] ω ∈ S ↔ ω ∈ S := by rw [← Set.mem_preimage, hshift_n m]
      simp [hmem]
    rw [hset, ← Measure.map_apply (hpre.prodMk (measurable_shift_iterate m)) (hB.prod hSm),
      Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd π κ m,
      Measure.compProd_apply_prod hB hSm]
    have hcongr : ∫⁻ w in B, (κ.markovChainKernel.comap (fun w : Fin (m + 1) → E ↦ w (Fin.last m))
        (measurable_pi_apply _)) w S ∂(P.map fun ω (i : Fin (m + 1)) ↦ ω i.1) =
        ∫⁻ _ in B, P S ∂(P.map fun ω (i : Fin (m + 1)) ↦ ω i.1) :=
      setLIntegral_congr_fun hB fun w _ ↦ by
        simp only [Kernel.comap_apply, Kernel.markovChainKernel_apply]
        exact hf_eq_PS (w (Fin.last m))
    rw [hcongr, setLIntegral_const, Measure.map_apply hpre hB, mul_comm]
  let C : Set (Set (ℕ → E)) :=
    {T | ∃ (m : ℕ) (B : Set (Fin (m + 1) → E)), MeasurableSet B ∧
      T = (fun ω : ℕ → E ↦ fun i : Fin (m + 1) ↦ ω i.1) ⁻¹' B}
  have hpi : IsPiSystem C := by
    rintro _ ⟨m₁, B₁, hB₁, rfl⟩ _ ⟨m₂, B₂, hB₂, rfl⟩ _
    let m := max m₁ m₂
    let p₁ : (Fin (m + 1) → E) → (Fin (m₁ + 1) → E) :=
      fun w i ↦ w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ (le_max_left m₁ m₂))⟩
    let p₂ : (Fin (m + 1) → E) → (Fin (m₂ + 1) → E) :=
      fun w i ↦ w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ (le_max_right m₁ m₂))⟩
    refine ⟨m, p₁ ⁻¹' B₁ ∩ p₂ ⁻¹' B₂,
      (hB₁.preimage (by fun_prop)).inter (hB₂.preimage (by fun_prop)), ?_⟩
    ext ω; simp [p₁, p₂]
  have hgen : (MeasurableSpace.pi : MeasurableSpace (ℕ → E)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨n, A, hA, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨n, (fun w : Fin (n + 1) → E ↦ w (Fin.last n)) ⁻¹' A,
          hA.preimage (measurable_pi_apply _), ?_⟩
      ext ω; simp [Fin.last]
    · rintro _ ⟨m, B, hB, rfl⟩
      exact hB.preimage (by fun_prop)
  have hindep_all : ∀ T : Set (ℕ → E), MeasurableSet T → P (T ∩ S) = P T * P S := by
    intro T hT
    refine MeasurableSpace.induction_on_inter hgen hpi (by simp)
      (fun _ ⟨m, B, hB, hEq⟩ ↦ hEq ▸ hindep_prefix m B hB)
      (fun U hUm hU ↦ ?_) (fun f hdisj hfm hf ↦ ?_) T hT
    · have h1 : P (U ∩ S) + P (Uᶜ ∩ S) = P S := by
        rw [← measure_union (Disjoint.mono inter_subset_left inter_subset_left disjoint_compl_right)
          (hUm.compl.inter hSm), ← union_inter_distrib_right, union_compl_self, univ_inter]
      have h2 : P U * P S + P Uᶜ * P S = P S := by
        rw [← add_mul, measure_add_measure_compl hUm, measure_univ, one_mul]
      rw [hU] at h1
      exact ENNReal.add_right_inj (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
        |>.mp (h1.trans h2.symm)
    · rw [iUnion_inter, measure_iUnion (fun i j hij ↦
            Disjoint.mono inter_subset_left inter_subset_left (hdisj hij))
          (fun i ↦ (hfm i).inter hSm),
        measure_iUnion hdisj hfm, ← ENNReal.tsum_mul_right]
      exact tsum_congr hf
  have hsq : P S = P S * P S := by simpa [inter_self] using hindep_all S hSm
  have hsq_r : P.real S = P.real S * P.real S := by
    simpa [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal hsq
  rcases mul_eq_zero.mp (show P.real S * (P.real S - 1) = 0 by linarith) with h0 | h1
  · exact Filter.eventuallyEmptyOrUniv_iff'.mpr <| Or.inl <|
      ae_eq_empty.mpr ((ENNReal.toReal_eq_zero_iff (P S)).mp h0 |>.resolve_right
        (measure_ne_top P S))
  · have hP1 : P S = 1 :=
      (ENNReal.toReal_eq_one_iff (P S)).mp (by rw [← measureReal_def]; linarith)
    exact Filter.eventuallyEmptyOrUniv_iff'.mpr <| Or.inr <|
      ae_eq_univ.mpr ((prob_compl_eq_zero_iff hSm).mpr hP1)

/-- **Theorem A.10 (`thm:LLN`, Appendix A.6)**: Law of Large Numbers for ergodic Markov chains
started in stationarity: for any `IsErgodicMarkovKernel κ π` and $\pi$-integrable
$h : E \to \mathbb{R}$, $\frac{1}{N} \sum_{n=0}^{N-1} h(X_n) \to \int h \, d\pi$ almost surely. -/
theorem ergodic_markovChain_lln_from_zero {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (herg : IsErgodicMarkovKernel κ π)
    {h : E → ℝ} (hh : Integrable h π) :
    ∀ᵐ ω ∂markovChainLaw π κ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, h (ω n)) atTop
        (𝓝 (∫ x, h x ∂π)) := by
  have hErg := ergodic_shift_markovChainLaw_of_isErgodicMarkovKernel herg
  have hlaw : HasLaw (fun ω : ℕ → E ↦ ω 0) π (markovChainLaw π κ) :=
    ⟨(measurable_pi_apply 0).aemeasurable, markovChainLaw_map_eval_zero π κ⟩
  have hInt : Integrable (fun ω : ℕ → E ↦ h (ω 0)) (markovChainLaw π κ) :=
    hlaw.integrable_fun_comp hh
  have hmean : ∫ ω, h (ω 0) ∂markovChainLaw π κ = ∫ x, h x ∂π :=
    hlaw.integral_comp hh.aestronglyMeasurable
  filter_upwards [hErg.ae_tendsto_birkhoffAverage_integral hInt] with ω hω
  rw [hmean] at hω
  refine hω.congr fun N ↦ ?_
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, shift_iterate_apply, zero_add]

/-- **Theorem A.10 (`thm:LLN`, Appendix A.6, 1-indexed form)**:
$\frac{1}{N} \sum_{n=1}^{N} h(X_n) \to \int h \, d\pi$ a.s. for any ergodic Markov chain. -/
theorem ergodic_markovChain_lln {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (herg : IsErgodicMarkovKernel κ π)
    {h : E → ℝ} (hh : Integrable h π) :
    ∀ᵐ ω ∂markovChainLaw π κ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, h (ω (n + 1))) atTop
        (𝓝 (∫ x, h x ∂π)) := by
  have hinv : κ.Invariant π := isInvariant_of_isErgodicMarkovKernel herg
  have hmp : MeasurePreserving (shift E) (markovChainLaw π κ) (markovChainLaw π κ) := by
    refine ⟨measurable_shift, ?_⟩
    rw [show shift E = (shift E)^[1] from rfl,
      Measure.markovChainLaw_map_shift_iterate π κ 1, pow_one, hinv]
  have h0 := hmp.quasiMeasurePreserving.ae (ergodic_markovChain_lln_from_zero herg hh)
  filter_upwards [h0] with ω hω
  simpa only [shift_apply, add_comm] using hω

/-- **Theorem A.10 (Harris-recurrent arbitrary initial distribution form)**: for a positive Harris
recurrent chain, the ergodic average $\frac{1}{N} \sum_{n=1}^N h(X_n)$ converges almost surely to
$\int h \, d\pi$ from every initial probability distribution $\mu$. -/
theorem harrisRecurrent_markovChain_lln {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hharris : κ.IsHarrisRecurrent π)
    (hinv : κ.Invariant π) {h : E → ℝ} (hh : Integrable h π)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂markovChainLaw μ κ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, h (ω (n + 1))) atTop
        (𝓝 (∫ x, h x ∂π)) :=
  hharris.ae_tendsto_cesaro_succ hinv hh μ

end LawOfLargeNumbers

end

end Papers.arxiv_2405_16359
