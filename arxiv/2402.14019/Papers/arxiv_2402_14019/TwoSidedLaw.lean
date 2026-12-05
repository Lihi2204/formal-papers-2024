module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Collet, Servet Martínez, "Maxentropy
   completion and properties of some partially defined Stationary Markov chains",
   arXiv:2402.14019, https://arxiv.org/abs/2402.14019. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Papers.arxiv_2402_14019.MaxEntropy
public import Papers.arxiv_2402_14019.RenewalTheorem
public import TauCeti.Probability.MarkovChain.Stationary

import TauCeti.Probability.Kernel.Invariance

/-!
# Stationary Two-Sided Markov Law and Measure-Level Remark 2.1

This module constructs the stationary two-sided Markov chain law on `ℤ → α` via Kolmogorov's
projective extension (`MeasureTheory.projectiveLimitExtension`), proves its uniqueness from shift
invariance and its one-sided restriction `natProj`, specializes it to `twoSidedChainLaw` on
`ℤ → I ⊕ E`, and establishes the measure-level non-POMP conditional probability statements of
Remark 2.1 in Pierre Collet and Servet Martínez, *"Maxentropy
completion and properties of some partially defined Stationary Markov chains"* (`arXiv:2402.14019`).

## Main declarations

* `Papers.arxiv_2402_14019.shiftInt`, `Papers.arxiv_2402_14019.shiftIntEquiv`,
  `Papers.arxiv_2402_14019.natProj`: two-sided shift and nonnegative-time restriction on `ℤ → α`.
* `Papers.arxiv_2402_14019.twoSidedMarkovLaw`,
  `Papers.arxiv_2402_14019.twoSidedMarkovLaw_map_natProj`,
  `Papers.arxiv_2402_14019.twoSidedMarkovLaw_shift_invariant`,
  `Papers.arxiv_2402_14019.twoSidedMarkovLaw_eq_of_shift_invariant_nat_eq`: generic stationary
  two-sided Markov law and its characterization.
* `Papers.arxiv_2402_14019.initialMeasure_invariant`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw_window_cyl`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw_eval_singleton`: stationary two-sided law for
  `(P, pi)` on `I ⊕ E` and exact window cylinder probabilities.
* `Papers.arxiv_2402_14019.measurable_visibleProcess`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw_visibleProcess_none_given_prev_inl`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw_visibleProcess_none_inter_state`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw_visibleProcess_none_cond_state`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw_nonPOMP`,
  `Papers.arxiv_2402_14019.diagonalCompletion_visibleProcess_nonPOMP`: measure-level Remark 2.1
  and its specialization to the Theorem 3.3 diagonal-scaling completion.

## Source correspondence

* Section 2, Remark 2.1 (`\label{rem0}`, `obsres6.7.tex` lines 413–471),
  and Theorem 3.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_14019

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

section TwoSidedShifts

variable {α : Type*}

/-- Two-sided left shift `(shiftInt x) n = x (n + 1)` on `ℤ → α`. -/
@[expose] def shiftInt (x : ℤ → α) : ℤ → α :=
  fun n ↦ x (n + 1)

theorem shiftInt_def (x : ℤ → α) :
    shiftInt x = fun n ↦ x (n + 1) := rfl

@[simp]
theorem shiftInt_apply (x : ℤ → α) (n : ℤ) :
    shiftInt x n = x (n + 1) := rfl

theorem shiftInt_iterate_apply (k : ℕ) (x : ℤ → α) (n : ℤ) :
    (shiftInt^[k]) x n = x (n + k) := by
  induction k generalizing x n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, shiftInt_apply]
    congr 1
    omega

@[fun_prop]
theorem measurable_shiftInt [MeasurableSpace α] :
    Measurable (shiftInt (α := α)) :=
  measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)

/-- The two-sided left shift as a measurable equivalence `(ℤ → α) ≃ᵐ (ℤ → α)`. -/
@[expose] def shiftIntEquiv (α : Type*) [MeasurableSpace α] : (ℤ → α) ≃ᵐ (ℤ → α) where
  toFun := fun x n ↦ x (n + 1)
  invFun := fun x n ↦ x (n - 1)
  left_inv x := funext fun n ↦ by simp
  right_inv x := funext fun n ↦ by simp
  measurable_toFun := measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)
  measurable_invFun := measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n - 1)

theorem shiftIntEquiv_apply [MeasurableSpace α] (x : ℤ → α) :
    shiftIntEquiv α x = shiftInt x := rfl

theorem shiftIntEquiv_symm_apply [MeasurableSpace α] (x : ℤ → α) (n : ℤ) :
    (shiftIntEquiv α).symm x n = x (n - 1) := rfl

@[fun_prop]
theorem measurable_shiftIntEquiv (α : Type*) [MeasurableSpace α] :
    Measurable (shiftIntEquiv α) :=
  (shiftIntEquiv α).measurable

/-- Restriction of a two-sided path `x : ℤ → α` to nonnegative times `ℕ → α`. -/
@[expose] def natProj (x : ℤ → α) : ℕ → α :=
  fun n : ℕ ↦ x (n : ℤ)

theorem natProj_def (x : ℤ → α) :
    natProj x = fun n : ℕ ↦ x (n : ℤ) := rfl

@[simp]
theorem natProj_apply (x : ℤ → α) (n : ℕ) :
    natProj x n = x (n : ℤ) := rfl

@[fun_prop]
theorem measurable_natProj [MeasurableSpace α] :
    Measurable (natProj (α := α)) :=
  measurable_pi_iff.mpr fun n : ℕ ↦ measurable_pi_apply (n : ℤ)

end TwoSidedShifts

section GenericTwoSidedMarkov

variable {α : Type*} [MeasurableSpace α]

/-- Canonical starting time `min J` of a finite window `J : Finset ℤ` (or `0` when `J = ∅`). -/
@[expose] def stationaryWindowStart (J : Finset ℤ) : ℤ :=
  if h : J.Nonempty then J.min' h else 0

theorem stationaryWindowStart_def (J : Finset ℤ) :
    stationaryWindowStart J = if h : J.Nonempty then J.min' h else 0 := rfl

private theorem stationaryWindowStart_of_nonempty {J : Finset ℤ} (hJ : J.Nonempty) :
    stationaryWindowStart J = J.min' hJ := by
  rw [stationaryWindowStart_def]
  exact dite_eq_left_of_eq_true (eq_true hJ)

private theorem stationaryWindowStart_le {J : Finset ℤ} {j : ℤ} (hj : j ∈ J) :
    stationaryWindowStart J ≤ j := by
  have hJ : J.Nonempty := ⟨j, hj⟩
  rw [stationaryWindowStart_of_nonempty hJ]
  exact Finset.min'_le J j hj

private theorem stationaryWindowStart_mono {I J : Finset ℤ} (hJI : J ⊆ I) (hJ : J.Nonempty) :
    stationaryWindowStart I ≤ stationaryWindowStart J := by
  have ⟨j, hj⟩ := hJ
  have hI : I.Nonempty := ⟨j, hJI hj⟩
  rw [stationaryWindowStart_of_nonempty hI, stationaryWindowStart_of_nonempty hJ]
  exact Finset.le_min' J hJ (I.min' hI) fun x hx ↦ Finset.min'_le I x (hJI hx)

/-- Finite-dimensional marginal on `J → α` obtained by shifting the one-sided Markov chain law
`TauCeti.Probability.markovChainLaw μ₀ κ` to start at `stationaryWindowStart J`. -/
noncomputable def stationaryWindowFamily (μ₀ : Measure α) (κ : Kernel α α) [IsMarkovKernel κ]
    (J : Finset ℤ) : Measure (J → α) :=
  (TauCeti.Probability.markovChainLaw μ₀ κ).map
    fun (y : ℕ → α) (j : J) ↦ y (j.1 - stationaryWindowStart J).toNat

theorem stationaryWindowFamily_def (μ₀ : Measure α) (κ : Kernel α α) [IsMarkovKernel κ]
    (J : Finset ℤ) :
    stationaryWindowFamily μ₀ κ J =
      (TauCeti.Probability.markovChainLaw μ₀ κ).map
        fun (y : ℕ → α) (j : J) ↦ y (j.1 - stationaryWindowStart J).toNat := by
  rw [stationaryWindowFamily]

instance instIsProbabilityMeasure_stationaryWindowFamily (μ₀ : Measure α)
    [IsProbabilityMeasure μ₀] (κ : Kernel α α) [IsMarkovKernel κ] (J : Finset ℤ) :
    IsProbabilityMeasure (stationaryWindowFamily μ₀ κ J) := by
  rw [stationaryWindowFamily_def]
  infer_instance

private theorem eq_of_isProbabilityMeasure_subsingleton {β : Type*} [MeasurableSpace β]
    [Subsingleton β] (μ ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ = ν := by
  ext s _
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
    rw [hs, measure_univ, measure_univ]

/-- Projectivity of `stationaryWindowFamily μ₀ κ` when `μ₀` is invariant under `κ`. -/
theorem isProjectiveMeasureFamily_stationaryWindowFamily {μ₀ : Measure α}
    [IsProbabilityMeasure μ₀] {κ : Kernel α α} [IsMarkovKernel κ] (hinv : κ.Invariant μ₀) :
    IsProjectiveMeasureFamily (α := fun _ : ℤ ↦ α) (stationaryWindowFamily μ₀ κ) := by
  intro I J hJI
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · exact eq_of_isProbabilityMeasure_subsingleton _ _
  · let k : ℕ := (stationaryWindowStart J - stationaryWindowStart I).toNat
    have hle : stationaryWindowStart I ≤ stationaryWindowStart J :=
      stationaryWindowStart_mono hJI hJ
    have hk : (k : ℤ) = stationaryWindowStart J - stationaryWindowStart I :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    let pI : (ℕ → α) → (I → α) := fun y i ↦ y (i.1 - stationaryWindowStart I).toNat
    let pJ : (ℕ → α) → (J → α) := fun y j ↦ y (j.1 - stationaryWindowStart J).toNat
    have hpI : Measurable pI := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hpJ : Measurable pJ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hcomp : Finset.restrict₂ (π := fun _ : ℤ ↦ α) hJI ∘ pI =
        pJ ∘ (TauCeti.Probability.shift α)^[k] := by
      funext y j
      simp only [Function.comp_apply, pI, pJ, TauCeti.Probability.shift_iterate_apply]
      have h1 : 0 ≤ j.1 - stationaryWindowStart J :=
        sub_nonneg.mpr (stationaryWindowStart_le j.2)
      have h2 : 0 ≤ j.1 - stationaryWindowStart I :=
        sub_nonneg.mpr (le_trans hle (stationaryWindowStart_le j.2))
      change pI y ⟨j.1, hJI j.2⟩ = y ((j.1 - stationaryWindowStart J).toNat + k)
      dsimp only [pI]
      congr 1
      apply Int.ofNat.inj
      simp only [Int.ofNat_eq_natCast, Nat.cast_add, Int.toNat_of_nonneg h1, hk,
        Int.toNat_of_nonneg h2]
      ring
    have hmp : MeasurePreserving ((TauCeti.Probability.shift α)^[k])
        (TauCeti.Probability.markovChainLaw μ₀ κ) (TauCeti.Probability.markovChainLaw μ₀ κ) :=
      (ProbabilityTheory.Kernel.Invariant.measurePreserving_shift_markovChainLaw hinv).iterate k
    rw [stationaryWindowFamily_def, stationaryWindowFamily_def]
    calc
      (TauCeti.Probability.markovChainLaw μ₀ κ).map pJ
        = ((TauCeti.Probability.markovChainLaw μ₀ κ).map
            ((TauCeti.Probability.shift α)^[k])).map pJ := by rw [hmp.map_eq]
      _ = (TauCeti.Probability.markovChainLaw μ₀ κ).map
            (pJ ∘ (TauCeti.Probability.shift α)^[k]) :=
          Measure.map_map hpJ (TauCeti.Probability.measurable_shift_iterate k)
      _ = (TauCeti.Probability.markovChainLaw μ₀ κ).map
            (Finset.restrict₂ (π := fun _ : ℤ ↦ α) hJI ∘ pI) := by rw [hcomp]
      _ = ((TauCeti.Probability.markovChainLaw μ₀ κ).map pI).map
            (Finset.restrict₂ (π := fun _ : ℤ ↦ α) hJI) :=
          (Measure.map_map (Finset.measurable_restrict₂ hJI) hpI).symm

variable [StandardBorelSpace α]

/-- Stationary two-sided Markov chain law on `ℤ → α` extending `markovChainLaw μ₀ κ` via
Kolmogorov's projective extension theorem (`MeasureTheory.projectiveLimitExtension`). -/
@[expose] noncomputable def twoSidedMarkovLaw (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (κ : Kernel α α) [IsMarkovKernel κ] (hinv : κ.Invariant μ₀) : Measure (ℤ → α) :=
  MeasureTheory.projectiveLimitExtension (α := fun _ : ℤ ↦ α) (stationaryWindowFamily μ₀ κ)
    (isProjectiveMeasureFamily_stationaryWindowFamily hinv)

theorem twoSidedMarkovLaw_def (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (κ : Kernel α α) [IsMarkovKernel κ] (hinv : κ.Invariant μ₀) :
    twoSidedMarkovLaw μ₀ κ hinv =
      MeasureTheory.projectiveLimitExtension (α := fun _ : ℤ ↦ α) (stationaryWindowFamily μ₀ κ)
        (isProjectiveMeasureFamily_stationaryWindowFamily hinv) := rfl

instance twoSidedMarkovLaw_isProbability (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (κ : Kernel α α) [IsMarkovKernel κ] (hinv : κ.Invariant μ₀) :
    IsProbabilityMeasure (twoSidedMarkovLaw μ₀ κ hinv) := by
  refine ⟨?_⟩
  rw [twoSidedMarkovLaw_def, MeasureTheory.projectiveLimit_univ]
  exact measure_univ

theorem twoSidedMarkovLaw_map_restrict (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (κ : Kernel α α) [IsMarkovKernel κ] (hinv : κ.Invariant μ₀) (J : Finset ℤ) :
    (twoSidedMarkovLaw μ₀ κ hinv).map J.restrict = stationaryWindowFamily μ₀ κ J :=
  MeasureTheory.map_restrict_projectiveLimit (α := fun _ : ℤ ↦ α) (stationaryWindowFamily μ₀ κ)
    (isProjectiveMeasureFamily_stationaryWindowFamily hinv) J

/-- Pushing `twoSidedMarkovLaw μ₀ κ hinv` forward along `natProj` recovers the one-sided Markov
path law `TauCeti.Probability.markovChainLaw μ₀ κ`. -/
theorem twoSidedMarkovLaw_map_natProj (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (κ : Kernel α α) [IsMarkovKernel κ] (hinv : κ.Invariant μ₀) :
    (twoSidedMarkovLaw μ₀ κ hinv).map natProj = TauCeti.Probability.markovChainLaw μ₀ κ := by
  refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦ ?_
  rcases n with _ | m
  · exact eq_of_isProbabilityMeasure_subsingleton _ _
  · let J : Finset ℤ := (Finset.range (m + 1)).image (Nat.cast : ℕ → ℤ)
    have h0J : (0 : ℤ) ∈ J := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), rfl⟩
    have hJ_ne : J.Nonempty := ⟨0, h0J⟩
    have hstart : stationaryWindowStart J = 0 := by
      rw [stationaryWindowStart_of_nonempty hJ_ne]
      refine le_antisymm (Finset.min'_le J 0 h0J) (Finset.le_min' J hJ_ne 0 fun z hz ↦ ?_)
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      exact Nat.cast_nonneg k
    let toPref : (J → α) → (Fin (m + 1) → α) :=
      fun z i ↦ z ⟨(i.1 : ℤ), Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩⟩
    have htoPref : Measurable toPref := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hcomp1 : TauCeti.Probability.prefixProj α (m + 1) ∘ natProj = toPref ∘ J.restrict := by
      funext x i; rfl
    have hcomp2 : toPref ∘ (fun (y : ℕ → α) (j : J) ↦ y (j.1 - stationaryWindowStart J).toNat) =
        TauCeti.Probability.prefixProj α (m + 1) := by
      funext y i
      simp [toPref, hstart, TauCeti.Probability.prefixProj_apply]
    rw [Measure.map_map (TauCeti.Probability.measurable_prefixProj (m + 1)) measurable_natProj,
      hcomp1, ← Measure.map_map htoPref (Finset.measurable_restrict J),
      twoSidedMarkovLaw_map_restrict, stationaryWindowFamily_def,
      Measure.map_map htoPref (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _), hcomp2]

/-- Shift invariance of `twoSidedMarkovLaw μ₀ κ hinv` under `shiftInt`. -/
theorem twoSidedMarkovLaw_shift_invariant (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (κ : Kernel α α) [IsMarkovKernel κ] (hinv : κ.Invariant μ₀) :
    MeasurePreserving shiftInt (twoSidedMarkovLaw μ₀ κ hinv) (twoSidedMarkovLaw μ₀ κ hinv) := by
  refine ⟨measurable_shiftInt, ?_⟩
  rw [twoSidedMarkovLaw_def]
  refine MeasureTheory.projectiveLimit_eq_of_isProjectiveLimit (α := fun _ : ℤ ↦ α)
    (isProjectiveMeasureFamily_stationaryWindowFamily hinv) fun J ↦ ?_
  rw [Measure.map_map (Finset.measurable_restrict J) measurable_shiftInt]
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · exact eq_of_isProbabilityMeasure_subsingleton _ _
  · let J' : Finset ℤ := J.image (fun z : ℤ ↦ z + 1)
    have hJ'_ne : J'.Nonempty := hJ.image _
    have hstart : stationaryWindowStart J' = stationaryWindowStart J + 1 := by
      rw [stationaryWindowStart_of_nonempty hJ'_ne, stationaryWindowStart_of_nonempty hJ]
      refine le_antisymm ?_ ?_
      · exact Finset.min'_le J' (J.min' hJ + 1) (Finset.mem_image_of_mem _ (Finset.min'_mem J hJ))
      · refine Finset.le_min' J' hJ'_ne (J.min' hJ + 1) fun z hz ↦ ?_
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        have := Finset.min'_le J w hw
        omega
    let shiftRestr : (J' → α) → (J → α) :=
      fun z j ↦ z ⟨j.1 + 1, Finset.mem_image_of_mem _ j.2⟩
    have hshiftRestr : Measurable shiftRestr :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hcomp1 : J.restrict ∘ shiftInt = shiftRestr ∘ J'.restrict := by
      funext x j; rfl
    have hcomp2 : shiftRestr ∘
        (fun (y : ℕ → α) (j' : J') ↦ y (j'.1 - stationaryWindowStart J').toNat) =
        fun (y : ℕ → α) (j : J) ↦ y (j.1 - stationaryWindowStart J).toNat := by
      funext y j
      simp only [Function.comp_apply, shiftRestr, hstart]
      congr 1
      omega
    rw [hcomp1, ← Measure.map_map hshiftRestr (Finset.measurable_restrict J'),
      ← twoSidedMarkovLaw_def μ₀ κ hinv, twoSidedMarkovLaw_map_restrict, stationaryWindowFamily_def,
      Measure.map_map hshiftRestr (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _), hcomp2,
      ← stationaryWindowFamily_def]

/-- Uniqueness of `twoSidedMarkovLaw`: any shift-invariant probability measure on `ℤ → α` whose
pushforward along `natProj` equals `TauCeti.Probability.markovChainLaw μ₀ κ` coincides with
`twoSidedMarkovLaw μ₀ κ hinv`. -/
theorem twoSidedMarkovLaw_eq_of_shift_invariant_nat_eq (μ₀ : Measure α)
    [IsProbabilityMeasure μ₀] (κ : Kernel α α) [IsMarkovKernel κ] (hinv : κ.Invariant μ₀)
    {μ : Measure (ℤ → α)} [IsProbabilityMeasure μ]
    (hshift : MeasurePreserving shiftInt μ μ)
    (hnat : μ.map natProj = TauCeti.Probability.markovChainLaw μ₀ κ) :
    μ = twoSidedMarkovLaw μ₀ κ hinv := by
  rw [twoSidedMarkovLaw_def]
  refine MeasureTheory.projectiveLimit_eq_of_isProjectiveLimit (α := fun _ : ℤ ↦ α)
    (isProjectiveMeasureFamily_stationaryWindowFamily hinv) fun J ↦ ?_
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · exact eq_of_isProbabilityMeasure_subsingleton _ _
  · let a : ℤ := stationaryWindowStart J
    let k : ℕ := (-a).toNat
    have hak : 0 ≤ a + k := by
      have : -a ≤ (k : ℤ) := Int.self_le_toNat (-a)
      omega
    let m : ℕ := (a + k).toNat
    have hm : (m : ℤ) = a + k := Int.toNat_of_nonneg hak
    let g : (ℕ → α) → (∀ j : J, α) := fun y j ↦ y (j.1 + k).toNat
    have hg : Measurable g := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hcomp1 : J.restrict ∘ (shiftInt^[k]) = g ∘ natProj := by
      funext x j
      simp only [Function.comp_apply, Finset.restrict_def, shiftInt_iterate_apply, g, natProj_apply]
      have hj : 0 ≤ j.1 + k := by have := stationaryWindowStart_le j.2; omega
      rw [Int.toNat_of_nonneg hj]
    have hcomp2 : g =
        (fun (y : ℕ → α) (j : J) ↦ y (j.1 - stationaryWindowStart J).toNat) ∘
          ((TauCeti.Probability.shift α)^[m]) := by
      funext y j
      simp only [Function.comp_apply, g, TauCeti.Probability.shift_iterate_apply]
      have hj1 : 0 ≤ j.1 - stationaryWindowStart J := sub_nonneg.mpr (stationaryWindowStart_le j.2)
      have hj2 : 0 ≤ j.1 + k := by have := stationaryWindowStart_le j.2; omega
      congr 1
      change (j.1 + k).toNat = (j.1 - a).toNat + m
      omega
    have hmp_int : MeasurePreserving (shiftInt^[k]) μ μ := hshift.iterate k
    have hmp_nat : MeasurePreserving ((TauCeti.Probability.shift α)^[m])
        (TauCeti.Probability.markovChainLaw μ₀ κ) (TauCeti.Probability.markovChainLaw μ₀ κ) :=
      (ProbabilityTheory.Kernel.Invariant.measurePreserving_shift_markovChainLaw hinv).iterate m
    calc
      μ.map J.restrict
        = (μ.map (shiftInt^[k])).map J.restrict := by rw [hmp_int.map_eq]
      _ = μ.map (J.restrict ∘ (shiftInt^[k])) :=
          Measure.map_map (Finset.measurable_restrict J) (measurable_shiftInt.iterate k)
      _ = μ.map (g ∘ natProj) := by rw [hcomp1]
      _ = (μ.map natProj).map g := (Measure.map_map hg measurable_natProj).symm
      _ = (TauCeti.Probability.markovChainLaw μ₀ κ).map g := by rw [hnat]
      _ = ((TauCeti.Probability.markovChainLaw μ₀ κ).map
            ((TauCeti.Probability.shift α)^[m])).map
            (fun (y : ℕ → α) (j : J) ↦ y (j.1 - stationaryWindowStart J).toNat) := by
          rw [hcomp2, ← Measure.map_map (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
            (TauCeti.Probability.measurable_shift_iterate m)]
      _ = stationaryWindowFamily μ₀ κ J := by
          rw [hmp_nat.map_eq, ← stationaryWindowFamily_def]

end GenericTwoSidedMarkov

section TwoSidedChainLaw

variable {I E : Type*}

private theorem initialMeasure_apply_singleton_gen {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (mu : α → ℝ) (a : α) :
    initialMeasure mu {a} = ENNReal.ofReal (mu a) := by
  classical
  have := Fintype.ofFinite α
  rw [initialMeasure_def, Measure.sum_apply _ (measurableSet_singleton a), tsum_fintype,
    Finset.sum_eq_single a]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton a)]
  · intro b _ hba
    simp [Measure.dirac_apply' _ (measurableSet_singleton a), Ne.symm hba]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- `initialMeasure mu` is a probability measure whenever `IsProbDist mu`. -/
theorem initialMeasure_isProbability {α : Type*} [Fintype α] [MeasurableSpace α]
    {mu : α → ℝ} (hmu : IsProbDist mu) :
    IsProbabilityMeasure (initialMeasure mu) := ⟨by
  simp only [initialMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype,
    smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hmu.1 a), hmu.2, ENNReal.ofReal_one]⟩

/-- Stationarity `pi^t P = pi^t` makes `initialMeasure pi` invariant for the transition kernel
associated with `P`. -/
theorem initialMeasure_invariant {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P : Matrix α α ℝ} (hP : IsStochasticMatrix P)
    {pi : α → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi) :
    (Matrix.rowStochastic.toKernel hP.toRowStochastic).Invariant (initialMeasure pi) := by
  rw [ProbabilityTheory.Kernel.invariant_iff_singleton]
  intro y
  rw [tsum_fintype]
  simp_rw [initialMeasure_apply_singleton_gen, Matrix.rowStochastic.toKernel_apply_singleton]
  have hcoe : ∀ x : α,
      ((hP.toRowStochastic).val x y : ℝ≥0∞) = ENNReal.ofReal (P x y) := fun _ ↦ by
    rw [← ENNReal.ofReal_coe_nnreal, IsStochasticMatrix.coe_toRowStochastic_apply]
  have hst := congr_fun hstat y
  change ∑ x : α, pi x * P x y = pi y at hst
  simp_rw [hcoe, ← ENNReal.ofReal_mul (hpi.1 _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ mul_nonneg (hpi.1 x) (hP.1 x y)), hst]

/-- Stationary two-sided Markov path measure on `ℤ → I ⊕ E` for `(P, pi)`. -/
noncomputable def twoSidedChainLaw [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi) :
    Measure (ℤ → I ⊕ E) :=
  @twoSidedMarkovLaw (I ⊕ E) _ _ (initialMeasure pi) (initialMeasure_isProbability hpi)
    (Matrix.rowStochastic.toKernel hP.toRowStochastic) _
    (initialMeasure_invariant hP hstat hpi)

theorem twoSidedChainLaw_def [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi) :
    twoSidedChainLaw hP hstat hpi =
      @twoSidedMarkovLaw (I ⊕ E) _ _ (initialMeasure pi) (initialMeasure_isProbability hpi)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic) _
        (initialMeasure_invariant hP hstat hpi) := by
  rw [twoSidedChainLaw]

instance twoSidedChainLaw_isProbability [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi) :
    IsProbabilityMeasure (twoSidedChainLaw hP hstat hpi) := by
  have := initialMeasure_isProbability hpi
  rw [twoSidedChainLaw_def]
  exact twoSidedMarkovLaw_isProbability (initialMeasure pi)
    (Matrix.rowStochastic.toKernel hP.toRowStochastic)
    (initialMeasure_invariant hP hstat hpi)

theorem twoSidedChainLaw_shift_invariant [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi) :
    MeasurePreserving shiftInt (twoSidedChainLaw hP hstat hpi)
      (twoSidedChainLaw hP hstat hpi) := by
  have := initialMeasure_isProbability hpi
  rw [twoSidedChainLaw_def]
  exact twoSidedMarkovLaw_shift_invariant (initialMeasure pi)
    (Matrix.rowStochastic.toKernel hP.toRowStochastic)
    (initialMeasure_invariant hP hstat hpi)

theorem twoSidedChainLaw_map_natProj [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi) :
    (twoSidedChainLaw hP hstat hpi).map natProj = chainPathLaw hP pi := by
  have := initialMeasure_isProbability hpi
  rw [twoSidedChainLaw_def, chainPathLaw_def]
  exact twoSidedMarkovLaw_map_natProj (initialMeasure pi)
    (Matrix.rowStochastic.toKernel hP.toRowStochastic)
    (initialMeasure_invariant hP hstat hpi)

theorem twoSidedChainLaw_eq_of_shift_invariant_nat_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ}
    (hP : IsStochasticMatrix P) {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi)
    (hpi : IsProbDist pi) {μ : Measure (ℤ → I ⊕ E)} [IsProbabilityMeasure μ]
    (hshift : MeasurePreserving shiftInt μ μ) (hnat : μ.map natProj = chainPathLaw hP pi) :
    μ = twoSidedChainLaw hP hstat hpi := by
  have := initialMeasure_isProbability hpi
  rw [twoSidedChainLaw_def]
  exact twoSidedMarkovLaw_eq_of_shift_invariant_nat_eq (initialMeasure pi)
    (Matrix.rowStochastic.toKernel hP.toRowStochastic)
    (initialMeasure_invariant hP hstat hpi) hshift (chainPathLaw_def hP pi ▸ hnat)

/-- Exact finite-window cylinder probability under `twoSidedChainLaw`:
for any starting time `a : ℤ`, length `N + 1`, and word `w : Fin (N + 1) → I ⊕ E`,
`ℙ(X_{a+0} = w_0, ..., X_{a+N} = w_N) = π(w_0) ∏_{k=0}^{N-1} P(w_k, w_{k+1})`. -/
theorem twoSidedChainLaw_window_cyl [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi)
    (a : ℤ) (N : ℕ) (w : Fin (N + 1) → I ⊕ E) :
    twoSidedChainLaw hP hstat hpi {x : ℤ → I ⊕ E | ∀ k : Fin (N + 1), x (a + k.1) = w k} =
      ENNReal.ofReal (pi (w 0) * ∏ k : Fin N, P (w k.castSucc) (w k.succ)) := by
  have := initialMeasure_isProbability hpi
  let J : Finset ℤ := (Finset.univ : Finset (Fin (N + 1))).image fun k ↦ a + k.1
  have haJ : a ∈ J := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩
  have hJ_ne : J.Nonempty := ⟨a, haJ⟩
  have hstart : stationaryWindowStart J = a := by
    rw [stationaryWindowStart_of_nonempty hJ_ne]
    refine le_antisymm (Finset.min'_le J a haJ) (Finset.le_min' J hJ_ne a fun z hz ↦ ?_)
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
    omega
  let toWin : (∀ j : J, I ⊕ E) → (Fin (N + 1) → I ⊕ E) :=
    fun z k ↦ z ⟨a + k.1, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
  have htoWin : Measurable toWin := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hpre1 : (toWin ∘ J.restrict) ⁻¹' {w} =
      {x : ℤ → I ⊕ E | ∀ k : Fin (N + 1), x (a + k.1) = w k} := by
    ext x
    simp [toWin, funext_iff]
  have hmap_win : (twoSidedChainLaw hP hstat hpi).map (toWin ∘ J.restrict) =
      (chainPathLaw hP pi).map fun (y : ℕ → I ⊕ E) (k : Fin (N + 1)) ↦ y k.1 := by
    have hmapJ : (twoSidedChainLaw hP hstat hpi).map J.restrict =
        stationaryWindowFamily (initialMeasure pi)
          (Matrix.rowStochastic.toKernel hP.toRowStochastic) J := by
      rw [twoSidedChainLaw_def]
      exact twoSidedMarkovLaw_map_restrict _ _ _ J
    rw [← Measure.map_map htoWin (Finset.measurable_restrict J), hmapJ,
      stationaryWindowFamily_def,
      Measure.map_map htoWin (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _),
      chainPathLaw_def]
    congr 1
    funext y k
    simp [toWin, hstart]
  rw [← hpre1, ← Measure.map_apply (htoWin.comp (Finset.measurable_restrict J))
    (measurableSet_singleton w), hmap_win,
    Measure.map_apply (by fun_prop) (measurableSet_singleton w)]
  have hpre_nat : ((fun (y : ℕ → I ⊕ E) (k : Fin (N + 1)) ↦ y k.1) ⁻¹' {w}) =
      {y : ℕ → I ⊕ E | ∀ k : Fin (N + 1), y k.1 = w k} := by
    ext y; simp [funext_iff]
  rw [hpre_nat]
  exact chainPathLaw_prefix_singleton hP hpi.1 N w

/-- One-time marginal under `twoSidedChainLaw`: `ℙ(X_t = a) = π(a)`. -/
theorem twoSidedChainLaw_eval_singleton [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi)
    (t : ℤ) (a : I ⊕ E) :
    twoSidedChainLaw hP hstat hpi {x : ℤ → I ⊕ E | x t = a} = ENNReal.ofReal (pi a) := by
  have heq : {x : ℤ → I ⊕ E | x t = a} =
      {x : ℤ → I ⊕ E | ∀ k : Fin 1, x (t + k.1) = (fun _ ↦ a) k} := by
    ext x
    simp
  rw [heq, twoSidedChainLaw_window_cyl hP hstat hpi t 0 (fun _ ↦ a)]
  simp

end TwoSidedChainLaw

section MeasureLevelRemark21

variable {I E : Type*}

/-- Measurability of the visible-process coordinate `x ↦ visibleProcess x n` for any measurable
structure on `Option (I ⊕ E)`. -/
theorem measurable_visibleProcess [Countable I] [Countable E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] {mOpt : MeasurableSpace (Option (I ⊕ E))} (n : ℤ) :
    @Measurable (ℤ → I ⊕ E) (Option (I ⊕ E)) _ mOpt (fun x ↦ visibleProcess x n) := by
  let := mOpt
  let g : (I ⊕ E) × (I ⊕ E) × (I ⊕ E) → Option (I ⊕ E) := fun p ↦
    match p.2.1 with
    | .inl i => some (.inl i)
    | .inr d =>
      match p.1, p.2.2 with
      | .inr _, .inr _ => none
      | _, _ => some (.inr d)
  have hcomp : (fun x : ℤ → I ⊕ E ↦ visibleProcess x n) =
      g ∘ fun x : ℤ → I ⊕ E ↦ (x (n - 1), x n, x (n + 1)) := by
    funext x
    rfl
  rw [hcomp]
  exact (measurable_of_countable g).comp
    ((measurable_pi_apply (n - 1)).prodMk
      ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))))

private theorem measurableSet_visibleProcess_none [Countable E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] (n : ℤ) :
    MeasurableSet {x : ℤ → I ⊕ E | visibleProcess x n = none} := by
  have heq : {x : ℤ → I ⊕ E | visibleProcess x n = none} =
      (⋃ d₁ : E, {x | x (n - 1) = .inr d₁}) ∩
        (⋃ d₂ : E, {x | x n = .inr d₂}) ∩
        (⋃ d₃ : E, {x | x (n + 1) = .inr d₃}) := by
    ext x
    simp [visibleProcess_eq_none_iff, and_assoc]
  rw [heq]
  refine ((MeasurableSet.iUnion fun d₁ ↦ ?_).inter (MeasurableSet.iUnion fun d₂ ↦ ?_)).inter
    (MeasurableSet.iUnion fun d₃ ↦ ?_) <;>
    exact (measurableSet_singleton _).preimage (measurable_pi_apply _)

/-- Whenever `A` forces `X_{n-1} ∈ I`, the event `{O_n = e} ∩ A` is empty and
`ℙ(O_n = e | A) = 0`. -/
theorem twoSidedChainLaw_visibleProcess_none_given_prev_inl [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi)
    (n : ℤ) {A : Set (ℤ → I ⊕ E)} (hA : A ⊆ {x | (x (n - 1)).isLeft}) :
    twoSidedChainLaw hP hstat hpi ({x | visibleProcess x n = none} ∩ A) = 0 ∧
      (twoSidedChainLaw hP hstat hpi)[{x | visibleProcess x n = none} | A] = 0 := by
  have hinter : {x : ℤ → I ⊕ E | visibleProcess x n = none} ∩ A = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hnone hxA
    have hleft := hA hxA
    cases hprev : x (n - 1) with
    | inl i => exact visibleProcess_ne_none_of_prev_inl hprev hnone
    | inr d => simp [hprev] at hleft
  refine ⟨by rw [hinter, measure_empty], ?_⟩
  rw [ProbabilityTheory.cond_apply' (measurableSet_visibleProcess_none n), Set.inter_comm, hinter,
    measure_empty, mul_zero]

/-- Stationary joint probability `ℙ(O_n = e, X_n = d) = π(E)^2 π(d)` under `(H1)` and `(H2)`.
-/
theorem twoSidedChainLaw_visibleProcess_none_inter_state [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) (n : ℤ) (d : E) :
    (twoSidedChainLaw hP hstat hpi).real
        ({x : ℤ → I ⊕ E | visibleProcess x n = none} ∩ {x | x n = .inr d}) =
      (piMassE pi) ^ 2 * pi (.inr d) := by
  let cyl : E × E → Set (ℤ → I ⊕ E) :=
    fun p ↦ {x | ∀ k : Fin 3, x ((n - 1) + k.1) = ![.inr p.1, .inr d, .inr p.2] k}
  have hcyl_iff : ∀ (x : ℤ → I ⊕ E) (p : E × E),
      x ∈ cyl p ↔ x (n - 1) = .inr p.1 ∧ x n = .inr d ∧ x (n + 1) = .inr p.2 := by
    intro x p
    have hidx : n - 1 + (2 : ℤ) = n + 1 := by omega
    constructor
    · intro hx
      refine ⟨by simpa using hx 0, by simpa using hx 1, ?_⟩
      simpa [hidx] using hx 2
    · rintro ⟨h0, h1, h2⟩ k
      fin_cases k
      · simpa using h0
      · simpa using h1
      · simpa [hidx] using h2
  have hunion : {x : ℤ → I ⊕ E | visibleProcess x n = none} ∩ {x | x n = .inr d} =
      ⋃ p ∈ (Finset.univ : Finset (E × E)), cyl p := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, visibleProcess_eq_none_iff, Set.mem_iUnion,
      Finset.mem_univ, hcyl_iff]
    constructor
    · rintro ⟨⟨⟨c, hc⟩, _, ⟨e, he⟩⟩, hd⟩
      exact ⟨(c, e), trivial, hc, hd, he⟩
    · rintro ⟨⟨c, e⟩, _, hc, hd, he⟩
      exact ⟨⟨⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩⟩, hd⟩
  have hdisj : ((Finset.univ : Finset (E × E)) : Set (E × E)).PairwiseDisjoint cyl := by
    intro p₁ _ p₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    have h0 := (hcyl_iff x p₁).mp hx₁
    have h2 := (hcyl_iff x p₂).mp hx₂
    exact Prod.ext (Sum.inr.inj (h0.1.symm.trans h2.1))
      (Sum.inr.inj (h0.2.2.symm.trans h2.2.2))
  have hmeas : ∀ p : E × E, MeasurableSet (cyl p) := by
    intro p
    have hpre : ((fun (x : ℤ → I ⊕ E) (k : Fin 3) ↦ x ((n - 1) + k.1)) ⁻¹'
        {![.inr p.1, .inr d, .inr p.2]}) = cyl p := by
      ext x; simp [cyl, funext_iff]
    rw [← hpre]
    exact (measurableSet_singleton _).preimage (by fun_prop)
  rw [hunion, measureReal_biUnion_finset hdisj fun p _ ↦ hmeas p]
  have hterm : ∀ p : E × E,
      (twoSidedChainLaw hP hstat hpi).real (cyl p) =
        pi (.inr p.1) * P (.inr p.1) (.inr d) * P (.inr d) (.inr p.2) := by
    intro p
    rw [Measure.real,
      twoSidedChainLaw_window_cyl hP hstat hpi (n - 1) 2 ![.inr p.1, .inr d, .inr p.2],
      ENNReal.toReal_ofReal (mul_nonneg (hpi.1 _) (Finset.prod_nonneg fun k _ ↦ hP.1 _ _))]
    simp [Fin.prod_univ_two, mul_assoc]
  simp_rw [hterm, Fintype.sum_prod_type]
  exact stationary_three_step_labyrinth_prob hP hpi hH1 hH2 d

/-- Conditional probability `ℙ(O_n = e | X_n = d) = π(E)^2 > 0` under `(H1)`, `(H2)`, and strict
positivity of `pi`. -/
theorem twoSidedChainLaw_visibleProcess_none_cond_state [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    [Nonempty E] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) (n : ℤ) (d : E) :
    ((twoSidedChainLaw hP hstat hpi.isProbDist)[{x | visibleProcess x n = none} |
        {x | x n = .inr d}]).toReal = (piMassE pi) ^ 2 ∧
      0 < (piMassE pi) ^ 2 := by
  let μ := twoSidedChainLaw hP hstat hpi.isProbDist
  have hmeas_cur : MeasurableSet {x : ℤ → I ⊕ E | x n = .inr d} :=
    (measurableSet_singleton _).preimage (measurable_pi_apply n)
  have hcur_real : μ.real {x | x n = .inr d} = pi (.inr d) := by
    rw [Measure.real, twoSidedChainLaw_eval_singleton hP hstat hpi.isProbDist n (.inr d),
      ENNReal.toReal_ofReal (hpi.1 (.inr d)).le]
  have hinter_real :
      μ.real ({x | x n = .inr d} ∩ {x | visibleProcess x n = none}) =
        (piMassE pi) ^ 2 * pi (.inr d) := by
    rw [Set.inter_comm]
    exact twoSidedChainLaw_visibleProcess_none_inter_state hP hstat hpi.isProbDist hH1 hH2 n d
  have hcond : (μ[{x | visibleProcess x n = none} | {x | x n = .inr d}]).toReal =
      (piMassE pi) ^ 2 := by
    rw [cond_apply hmeas_cur, ENNReal.toReal_mul, ENNReal.toReal_inv]
    change (μ.real {x | x n = .inr d})⁻¹ *
      μ.real ({x | x n = .inr d} ∩ {x | visibleProcess x n = none}) = (piMassE pi) ^ 2
    rw [hcur_real, hinter_real]
    have hpid : pi (.inr d) ≠ 0 := (hpi.1 (.inr d)).ne'
    field_simp [hpid]
  exact ⟨hcond, sq_pos_of_pos (piMassE_pos hpi.1)⟩

/-- Under positive exit probability from `I` to `E`, `(H1)`, `(H2)`, and strict positivity of
`pi`, the pair `(O, X)` violates the POMP Markov condition
`ℙ(O_n = e | X_{n-1} = i, X_n = d) = ℙ(O_n = e | X_n = d)` at every time `n : ℤ`. -/
theorem twoSidedChainLaw_nonPOMP [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    [Nonempty E] {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi)
    (hexit : ∃ i : I, 0 < ∑ d : E, blockIE P i d) (n : ℤ) :
    ∃ (i : I) (d : E),
      let A_past : Set (ℤ → I ⊕ E) := {x | x (n - 1) = .inl i ∧ x n = .inr d}
      let A_cur : Set (ℤ → I ⊕ E) := {x | x n = .inr d}
      0 < twoSidedChainLaw hP hstat hpi.isProbDist A_past ∧
        0 < twoSidedChainLaw hP hstat hpi.isProbDist A_cur ∧
        ((twoSidedChainLaw hP hstat hpi.isProbDist)[{x | visibleProcess x n = none} |
            A_past]).toReal = 0 ∧
        ((twoSidedChainLaw hP hstat hpi.isProbDist)[{x | visibleProcess x n = none} |
            A_cur]).toReal = (piMassE pi) ^ 2 ∧
        0 < (piMassE pi) ^ 2 := by
  obtain ⟨i, hi_exit⟩ := hexit
  have hex_d : ∃ d ∈ (Finset.univ : Finset E), (0 : ℝ) < blockIE P i d :=
    Finset.exists_lt_of_sum_lt (by simpa using hi_exit)
  obtain ⟨d, _, hd_pos⟩ := hex_d
  refine ⟨i, d, ?_, ?_, ?_, ?_⟩
  · have hcyl : {x : ℤ → I ⊕ E | x (n - 1) = .inl i ∧ x n = .inr d} =
        {x : ℤ → I ⊕ E | ∀ k : Fin 2, x ((n - 1) + k.1) = ![.inl i, .inr d] k} := by
      ext x
      simp [Fin.forall_fin_two]
    rw [hcyl, twoSidedChainLaw_window_cyl hP hstat hpi.isProbDist (n - 1) 1 ![.inl i, .inr d]]
    simp only [Fin.prod_univ_one, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, ENNReal.ofReal_pos]
    exact mul_pos (hpi.1 (.inl i)) hd_pos
  · rw [twoSidedChainLaw_eval_singleton hP hstat hpi.isProbDist n (.inr d), ENNReal.ofReal_pos]
    exact hpi.1 (.inr d)
  · have hsub : {x : ℤ → I ⊕ E | x (n - 1) = .inl i ∧ x n = .inr d} ⊆
        {x : ℤ → I ⊕ E | (x (n - 1)).isLeft} := by
      intro x hx
      simp [hx.1]
    rw [(twoSidedChainLaw_visibleProcess_none_given_prev_inl hP hstat hpi.isProbDist n hsub).2,
      ENNReal.toReal_zero]
  · exact twoSidedChainLaw_visibleProcess_none_cond_state hP hstat hpi hH1 hH2 n d

/-- Any strictly positive fixed-point pair `(alpha, beta)` of `IsScalingFixedPoint` produces a
feasible completion `diagonalCompletion L alpha beta`. -/
theorem labyrinthFeasible_of_isScalingFixedPoint [Fintype E] {L : Matrix E E ℝ}
    {piHatE alpha beta : E → ℝ} (halpha : ∀ d, 0 < alpha d) (hbeta : ∀ e, 0 < beta e)
    (hfix : IsScalingFixedPoint L piHatE alpha beta) :
    LabyrinthFeasible L piHatE (diagonalCompletion L alpha beta) := by
  refine ⟨fun d e ↦ ?_, fun d ↦ ?_, fun e ↦ ?_, fun d e h0 ↦ by simp [h0]⟩
  · rw [diagonalCompletion_apply]
    refine mul_nonneg (mul_nonneg (halpha d).le (hbeta e).le) ?_
    split_ifs <;> norm_num
  · have hsum_ne : ∑ e : E, (if L d e = 1 then (1 : ℝ) else 0) * beta e ≠ 0 := by
      intro h0
      have hα0 := hfix.1 d
      rw [h0, inv_zero] at hα0
      exact (halpha d).ne' hα0
    calc
      ∑ e : E, diagonalCompletion L alpha beta d e
        = alpha d * ∑ e : E, (if L d e = 1 then (1 : ℝ) else 0) * beta e := by
          simp_rw [diagonalCompletion_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ by ring
      _ = (∑ e : E, (if L d e = 1 then (1 : ℝ) else 0) * beta e)⁻¹ *
            ∑ e : E, (if L d e = 1 then (1 : ℝ) else 0) * beta e := by rw [hfix.1 d]
      _ = 1 := inv_mul_cancel₀ hsum_ne
  · have hden_ne :
        ∑ d : E, piHatE d *
          ((∑ c : E, (if L d c = 1 then (1 : ℝ) else 0) * beta c)⁻¹ *
            (if L d e = 1 then (1 : ℝ) else 0)) ≠ 0 := by
      intro h0
      have hβ0 := hfix.2 e
      rw [h0, div_zero] at hβ0
      exact (hbeta e).ne' hβ0
    have hmul := (eq_div_iff hden_ne).mp (hfix.2 e)
    calc
      ∑ d : E, piHatE d * diagonalCompletion L alpha beta d e
        = beta e * ∑ d : E, piHatE d *
            ((∑ c : E, (if L d c = 1 then (1 : ℝ) else 0) * beta c)⁻¹ *
              (if L d e = 1 then (1 : ℝ) else 0)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [diagonalCompletion_apply, ← hfix.1 d]
          ring
      _ = piHatE e := hmul

private lemma isIrreducible_of_pos_iff_twoSided {A B : Matrix E E ℝ}
    (hA : ∀ d e, 0 ≤ A d e) (hB : B.IsIrreducible)
    (hiff : ∀ d e, 0 < A d e ↔ 0 < B d e) :
    A.IsIrreducible := by
  refine ⟨hA, fun d e ↦ ?_⟩
  obtain ⟨p, hp⟩ := hB.connected d e
  have hq : Matrix.toQuiver A = Matrix.toQuiver B := by
    simp only [Matrix.toQuiver]
    congr 1
    ext x y
    exact congrArg PLift (propext (hiff x y))
  rw [hq]
  exact ⟨p, hp⟩

/-- Specialization of the non-POMP visible-process property to a matrix `P` whose labyrinth block
satisfies `blockEE P = (piMassE pi) • diagonalCompletion L alpha beta` for a scaling fixed-point
pair `(alpha, beta)`: `blockEE P` inherits irreducibility from `L`, `SatisfiesH2 P pi` holds,
every labyrinth state `d` admits positive three-step labyrinth trajectories `(c, d, e)`, and
`(O, X)` fails the POMP Markov condition at every time `n : ℤ`. -/
theorem diagonalCompletion_visibleProcess_nonPOMP [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    {L : Matrix E E ℝ} {alpha beta : E → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P pi)
    (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi)
    (hexit : ∃ i : I, 0 < ∑ d : E, blockIE P i d)
    (hL : Matrix.IsZeroOneMatrix L) (hL_irr : L.IsIrreducible)
    (halpha : ∀ d, 0 < alpha d) (hbeta : ∀ e, 0 < beta e)
    (hfix : IsScalingFixedPoint L (piHatE pi) alpha beta)
    (hblockEE : blockEE P = (piMassE pi) • diagonalCompletion L alpha beta) :
    SatisfiesH2 P pi ∧
      (blockEE P).IsIrreducible ∧
      ∀ n : ℤ, ∃ (i : I) (c d e : E),
        let A_past : Set (ℤ → I ⊕ E) := {x | x (n - 1) = .inl i ∧ x n = .inr d}
        let A_cur : Set (ℤ → I ⊕ E) := {x | x n = .inr d}
        0 < twoSidedChainLaw hP hstat hpi.isProbDist A_past ∧
          0 < twoSidedChainLaw hP hstat hpi.isProbDist A_cur ∧
          0 < twoSidedChainLaw hP hstat hpi.isProbDist
            {x | x (n - 1) = .inr c ∧ x n = .inr d ∧ x (n + 1) = .inr e} ∧
          ((twoSidedChainLaw hP hstat hpi.isProbDist)[{x | visibleProcess x n = none} |
              A_past]).toReal = 0 ∧
          ((twoSidedChainLaw hP hstat hpi.isProbDist)[{x | visibleProcess x n = none} |
              A_cur]).toReal = (piMassE pi) ^ 2 ∧
          0 < (piMassE pi) ^ 2 := by
  have hE_pos : 0 < piMassE pi := piMassE_pos hpi.1
  have hfeas : LabyrinthFeasible L (piHatE pi) (diagonalCompletion L alpha beta) :=
    labyrinthFeasible_of_isScalingFixedPoint halpha hbeta hfix
  have hrescaled : rescaledLabyrinthMatrix P pi = diagonalCompletion L alpha beta := by
    rw [rescaledLabyrinthMatrix_def, hblockEE, smul_smul, inv_mul_cancel₀ hE_pos.ne', one_smul]
  have hH2 : SatisfiesH2 P pi :=
    (satisfiesH2_iff_stationary_rescaled hE_pos.ne').mpr
      (hrescaled ▸ funext fun e ↦ hfeas.2.2.1 e)
  have hblock_irr : (blockEE P).IsIrreducible := by
    refine isIrreducible_of_pos_iff_twoSided (fun d e ↦ hP.1 (.inr d) (.inr e)) hL_irr fun d e ↦ ?_
    have hbd : blockEE P d e = piMassE pi * diagonalCompletion L alpha beta d e := by
      rw [hblockEE, Matrix.smul_apply, smul_eq_mul]
    rw [hbd, diagonalCompletion_apply]
    rcases hL d e with h0 | h1
    · simp [h0]
    · simp [h1, mul_pos hE_pos (mul_pos (halpha d) (hbeta e))]
  refine ⟨hH2, hblock_irr, fun n ↦ ?_⟩
  obtain ⟨i, d, hpast, hcur, hcond_past, hcond_cur, hE2⟩ :=
    twoSidedChainLaw_nonPOMP hP hstat hpi hH1 hH2 hexit n
  obtain ⟨p_in, hp_in_len⟩ := hblock_irr.connected d d
  have h_in : ∃ c : E, 0 < blockEE P c d := by
    cases p_in with
    | nil => simp at hp_in_len
    | @cons c _ q e_in => exact ⟨c, e_in.down⟩
  obtain ⟨c, hcd_pos⟩ := h_in
  obtain ⟨p_out, hp_out_len⟩ := hblock_irr.transpose.connected d d
  have h_out : ∃ e : E, 0 < blockEE P d e := by
    cases p_out with
    | nil => simp at hp_out_len
    | @cons e _ q e_out => exact ⟨e, by simpa [Matrix.transpose_apply] using e_out.down⟩
  obtain ⟨e, hde_pos⟩ := h_out
  refine ⟨i, c, d, e, hpast, hcur, ?_, hcond_past, hcond_cur, hE2⟩
  have hcyl3 : {x : ℤ → I ⊕ E | x (n - 1) = .inr c ∧ x n = .inr d ∧ x (n + 1) = .inr e} =
      {x : ℤ → I ⊕ E | ∀ k : Fin 3, x ((n - 1) + k.1) = ![.inr c, .inr d, .inr e] k} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    have hidx : n - 1 + (2 : ℤ) = n + 1 := by omega
    constructor
    · rintro ⟨hc, hd, he⟩ k
      fin_cases k
      · simpa using hc
      · simpa using hd
      · simpa [hidx] using he
    · intro hx
      refine ⟨by simpa using hx 0, by simpa using hx 1, ?_⟩
      simpa [hidx] using hx 2
  rw [hcyl3,
    twoSidedChainLaw_window_cyl hP hstat hpi.isProbDist (n - 1) 2 ![.inr c, .inr d, .inr e]]
  simp only [Fin.prod_univ_two, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one,
    Fin.castSucc_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, ENNReal.ofReal_pos]
  exact mul_pos (hpi.1 (.inr c)) (mul_pos hcd_pos hde_pos)

end MeasureLevelRemark21

end Papers.arxiv_2402_14019
