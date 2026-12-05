module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, "Optimal Transport for
   $ε$-Contaminated Credal Sets: To the Memory of Sayan Mukherjee", arXiv:2410.03267 (v1),
   https://arxiv.org/abs/2410.03267. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03267.FinitelyAdditive
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Cores, Pushforward Lower Probabilities, and Choquet Integrals

Formalizes Section 2 and Appendix C of Michele Caprio,
*Optimal Transport for $\epsilon$-Contaminated Credal Sets: To the Memory of Sayan Mukherjee*
(`arXiv:2410.03267v1`):

1. **Finitely additive probability charges and cores**: `IsFinitelyAdditiveProbCharge`, `core`,
   `lowerEnvelopeCharges`, `IsCoherentLowerProb`, and `convexHull_subset_core_lowerEnvelope`
   showing that the convex hull of a finite nonempty family of finitely additive probability
   charges lies inside the core of its lower envelope (`\eqref{core_first}`).
2. **Pushforward lower probabilities (PLPs)**: `pushforwardLowerProb`, `mapCharge`,
   `isCoherentLowerProb_pushforwardLowerProb`, and weak*-compactness of the pushed-forward core
   `isCompact_weakStar_core`.
3. **Choquet integrals**: `innerLowerProb`, `choquetIntegral`, level-set characterization
   `choquetIntegral_eq_Ioi_add_Iic`, and
   simplifications for nonnegative measurable and bounded functions.

## Main declarations

- `Papers.arxiv_2410_03267.IsFinitelyAdditiveProbCharge`,
  `Papers.arxiv_2410_03267.core`, `Papers.arxiv_2410_03267.lowerEnvelopeCharges`,
  `Papers.arxiv_2410_03267.IsCoherentLowerProb`,
  `Papers.arxiv_2410_03267.convexHull_subset_core_lowerEnvelope`.
- `Papers.arxiv_2410_03267.pushforwardLowerProb`, `Papers.arxiv_2410_03267.mapCharge`,
  `Papers.arxiv_2410_03267.isCoherentLowerProb_pushforwardLowerProb`,
  `Papers.arxiv_2410_03267.isCompact_weakStar_core`.
- `Papers.arxiv_2410_03267.innerLowerProb`, `Papers.arxiv_2410_03267.choquetIntegral`,
  `Papers.arxiv_2410_03267.choquetIntegral_eq_Ioi_add_Iic`,
  `Papers.arxiv_2410_03267.choquetIntegral_eq_Ioi_nonneg`,
  `Papers.arxiv_2410_03267.choquetIntegral_eq_Ioi_strict`.

## Source correspondence

- `main.tex` (`arXiv:2410.03267v1`, Section 2 and Appendix C):
  - `\eqref{core_first}` (lines 139–144): `IsFinitelyAdditiveProbCharge`, `core`,
    `convexHull_subset_core_lowerEnvelope`.
  - Definition 1 (`\label{pf}`, lines 160–165): `pushforwardLowerProb`.
  - Lemma 2 (`\label{well-def}`, lines 166–168) and Appendix C (`\label{extra-proof}`,
    lines 702–723): `mapCharge`, `isCoherentLowerProb_pushforwardLowerProb`,
    `isCompact_weakStar_core`.
  - Definition 3 (`\label{choq_int}`, lines 174–184): `innerLowerProb`, `choquetIntegral`.
  - Proposition 4 (`\label{choq-characteriz}`, lines 187–194): `choquetIntegral_eq_Ioi_add_Iic`.
  - Corollary 5 (`\label{simpl}`, lines 196–199): `choquetIntegral_eq_Ioi_nonneg`,
    `choquetIntegral_eq_Ioi_strict`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03267

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Finitely additive probability charges and cores -/

section Cores

variable {X : Type*} [MeasurableSpace X]

/-- A bounded charge `μ : BoundedCharge X` is a finitely additive probability
(`μ ∈ Δ^\mathrm{fa}_X`) when it is nonnegative on measurable sets and assigns mass `1` to
`Set.univ`. -/
def IsFinitelyAdditiveProbCharge (μ : BoundedCharge X) : Prop :=
  0 ≤ μ ∧ μ Set.univ = 1

/-- Definitional unfolding of `IsFinitelyAdditiveProbCharge`. -/
theorem isFinitelyAdditiveProbCharge_def (μ : BoundedCharge X) :
    IsFinitelyAdditiveProbCharge μ = (0 ≤ μ ∧ μ Set.univ = 1) := by rfl

/-- Characterization of `IsFinitelyAdditiveProbCharge`. -/
@[simp, grind =]
theorem isFinitelyAdditiveProbCharge_iff {μ : BoundedCharge X} :
    IsFinitelyAdditiveProbCharge μ ↔ 0 ≤ μ ∧ μ Set.univ = 1 := by rfl

/-- Every countably additive probability measure `P` defines a finitely additive probability
charge `BoundedCharge.ofMeasure P` (`Δ^\mathrm{ca}_X ⊂ Δ^\mathrm{fa}_X`). -/
theorem isFinitelyAdditiveProbCharge_ofMeasure (P : Measure X) [IsProbabilityMeasure P] :
    IsFinitelyAdditiveProbCharge (BoundedCharge.ofMeasure P) :=
  ⟨BoundedCharge.ofMeasure_nonneg P, by
    rw [BoundedCharge.ofMeasure_apply P MeasurableSet.univ]; simp⟩

/-- Every Dirac point-mass charge `BoundedCharge.dirac x` is a finitely additive probability
charge. -/
theorem isFinitelyAdditiveProbCharge_dirac (x : X) :
    IsFinitelyAdditiveProbCharge (BoundedCharge.dirac x) :=
  ⟨BoundedCharge.dirac_nonneg x, BoundedCharge.dirac_apply_of_mem x MeasurableSet.univ (mem_univ x)⟩

/-- Total-variation norm of a finitely additive probability charge equals `1`. -/
theorem norm_eq_one_of_isFinitelyAdditiveProbCharge {μ : BoundedCharge X}
    (hμ : IsFinitelyAdditiveProbCharge μ) : ‖μ‖ = 1 := by
  rw [BoundedCharge.norm_eq_apply_univ_of_nonneg hμ.1, hμ.2]

/-- Evaluation of a finitely additive probability charge on any event lies in `[0, 1]`. -/
theorem mem_Icc_of_isFinitelyAdditiveProbCharge {μ : BoundedCharge X}
    (hμ : IsFinitelyAdditiveProbCharge μ) (A : Set X) : μ A ∈ Icc (0 : ℝ) 1 := by
  refine ⟨BoundedCharge.nonneg_apply hμ.1 A, ?_⟩
  calc μ A ≤ μ Set.univ := BoundedCharge.apply_le_univ_of_nonneg hμ.1 A
    _ = 1 := hμ.2

/-- The finitely additive core `\mathcal{M}^\mathrm{fa}(\underline{P})` of a set function
`P_low : Set X → ℝ`, consisting of all finitely additive probability charges dominating `P_low`
on measurable events (`\eqref{core_first}`). -/
def core (P_low : Set X → ℝ) : Set (BoundedCharge X) :=
  {μ : BoundedCharge X | IsFinitelyAdditiveProbCharge μ ∧ ∀ A, MeasurableSet A → P_low A ≤ μ A}

/-- Definitional unfolding of `core`. -/
theorem core_def (P_low : Set X → ℝ) :
    core P_low = {μ | IsFinitelyAdditiveProbCharge μ ∧ ∀ A, MeasurableSet A → P_low A ≤ μ A} := by
  rfl

/-- Membership characterization for `core P_low`. -/
@[simp, grind =]
theorem mem_core_iff {P_low : Set X → ℝ} {μ : BoundedCharge X} :
    μ ∈ core P_low ↔ IsFinitelyAdditiveProbCharge μ ∧ ∀ A, MeasurableSet A → P_low A ≤ μ A := by
  rfl

/-- Lower envelope `A ↦ inf_{μ ∈ M} μ(A)` of a set `M` of bounded charges. -/
def lowerEnvelopeCharges (M : Set (BoundedCharge X)) (A : Set X) : ℝ :=
  sInf ((fun μ : BoundedCharge X ↦ μ A) '' M)

/-- Definitional unfolding of `lowerEnvelopeCharges`. -/
theorem lowerEnvelopeCharges_def (M : Set (BoundedCharge X)) :
    lowerEnvelopeCharges M = fun A ↦ sInf ((fun μ : BoundedCharge X ↦ μ A) '' M) := by rfl

/-- Pointwise evaluation of `lowerEnvelopeCharges`. -/
@[simp, grind =]
theorem lowerEnvelopeCharges_apply (M : Set (BoundedCharge X)) (A : Set X) :
    lowerEnvelopeCharges M A = sInf ((fun μ : BoundedCharge X ↦ μ A) '' M) := by rfl

/-- A set function `P_low : Set X → ℝ` is a coherent lower probability (in the sense of
Section 2) when its core is nonempty and `P_low` equals the lower envelope of its core on all
measurable events. -/
def IsCoherentLowerProb (P_low : Set X → ℝ) : Prop :=
  (core P_low).Nonempty ∧ ∀ A, MeasurableSet A → P_low A = lowerEnvelopeCharges (core P_low) A

/-- Definitional unfolding of `IsCoherentLowerProb`. -/
theorem isCoherentLowerProb_def (P_low : Set X → ℝ) :
    IsCoherentLowerProb P_low =
      ((core P_low).Nonempty ∧
        ∀ A, MeasurableSet A → P_low A = lowerEnvelopeCharges (core P_low) A) := by rfl

/-- Characterization of `IsCoherentLowerProb`. -/
@[simp, grind =]
theorem isCoherentLowerProb_iff {P_low : Set X → ℝ} :
    IsCoherentLowerProb P_low ↔
      (core P_low).Nonempty ∧
        ∀ A, MeasurableSet A → P_low A = lowerEnvelopeCharges (core P_low) A := by rfl

/-- For any finite nonempty family of finitely additive probability charges, every convex
combination lies in the core of the lower envelope of the family
(Section 2, `\eqref{core_first}`). -/
theorem convexHull_subset_core_lowerEnvelope {M : Set (BoundedCharge X)}
    (hprob : ∀ μ ∈ M, IsFinitelyAdditiveProbCharge μ) :
    convexHull ℝ M ⊆ core (lowerEnvelopeCharges M) := by
  intro μ hμ
  rw [convexHull_eq] at hμ
  obtain ⟨ι, s, w, z, hw0, hw1, hz, rfl⟩ := hμ
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
  refine ⟨⟨fun A hA ↦ ?_, ?_⟩, fun A hA ↦ ?_⟩
  · rw [BoundedCharge.finset_sum_apply]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw0 i hi) ((hprob (z i) (hz i hi)).1 A hA)
  · rw [BoundedCharge.finset_sum_apply]
    calc ∑ i ∈ s, (w i • z i) Set.univ
        = ∑ i ∈ s, w i * 1 := Finset.sum_congr rfl fun i hi ↦ by
            change w i * (z i Set.univ) = w i * 1
            rw [(hprob (z i) (hz i hi)).2]
      _ = 1 := by simpa using hw1
  · have hbdd : BddBelow ((fun ν : BoundedCharge X ↦ ν A) '' M) :=
      ⟨0, by rintro _ ⟨ν, hν, rfl⟩; exact (hprob ν hν).1 A hA⟩
    rw [lowerEnvelopeCharges_apply, BoundedCharge.finset_sum_apply]
    calc sInf ((fun ν : BoundedCharge X ↦ ν A) '' M)
        = (∑ i ∈ s, w i) * sInf ((fun ν : BoundedCharge X ↦ ν A) '' M) := by rw [hw1, one_mul]
      _ = ∑ i ∈ s, w i * sInf ((fun ν : BoundedCharge X ↦ ν A) '' M) := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ s, w i * z i A := by
          refine Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨z i, hz i hi, rfl⟩) (hw0 i hi)
      _ = ∑ i ∈ s, (w i • z i) A := rfl

/-- On any measurable event `A`, the lower envelope of `convexHull ℝ M` coincides with the lower
envelope of `M` itself (Section 2, `\eqref{core_first}`, line 144). -/
theorem lowerEnvelopeCharges_convexHull_eq {M : Set (BoundedCharge X)} (hne : M.Nonempty)
    (hprob : ∀ μ ∈ M, IsFinitelyAdditiveProbCharge μ) {A : Set X} (hA : MeasurableSet A) :
    lowerEnvelopeCharges (convexHull ℝ M) A = lowerEnvelopeCharges M A := by
  obtain ⟨μ₀, hμ₀⟩ := hne
  have hbddM : BddBelow ((fun ν : BoundedCharge X ↦ ν A) '' M) :=
    ⟨0, by rintro _ ⟨ν, hν, rfl⟩; exact (hprob ν hν).1 A hA⟩
  have hbddCH : BddBelow ((fun ν : BoundedCharge X ↦ ν A) '' convexHull ℝ M) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ν, hν, rfl⟩
    have hcore := convexHull_subset_core_lowerEnvelope hprob hν
    exact (mem_core_iff.1 hcore).1.1 A hA
  rw [lowerEnvelopeCharges_apply, lowerEnvelopeCharges_apply]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨μ₀ A, μ₀, hμ₀, rfl⟩ ?_
    rintro _ ⟨ν, hν, rfl⟩
    exact csInf_le hbddCH ⟨ν, subset_convexHull ℝ M hν, rfl⟩
  · refine le_csInf ⟨μ₀ A, μ₀, subset_convexHull ℝ M hμ₀, rfl⟩ ?_
    rintro _ ⟨ν, hν, rfl⟩
    have hcore := convexHull_subset_core_lowerEnvelope hprob hν
    exact (mem_core_iff.1 hcore).2 A hA

/-- **Proper inclusion of a finite convex hull inside its core** (Section 2, line 144,
following Amarante & Maccheroni 2006, Example 1): there exists a finite nonempty set `M` of
finitely additive probability charges on `Fin 3` whose convex hull is a strict subset of the core
of its lower envelope. -/
theorem exists_finite_convexHull_ssubset_core_lowerEnvelope :
    ∃ M : Set (BoundedCharge (Fin 3)),
      M.Finite ∧ M.Nonempty ∧ (∀ μ ∈ M, IsFinitelyAdditiveProbCharge μ) ∧
        convexHull ℝ M ⊂ core (lowerEnvelopeCharges (convexHull ℝ M)) := by
  let μ₁ : BoundedCharge (Fin 3) :=
    (1 / 2 : ℝ) • BoundedCharge.dirac 0 + (1 / 2 : ℝ) • BoundedCharge.dirac 1
  let μ₂ : BoundedCharge (Fin 3) :=
    (1 / 2 : ℝ) • BoundedCharge.dirac 0 + (1 / 2 : ℝ) • BoundedCharge.dirac 2
  let μ₃ : BoundedCharge (Fin 3) := BoundedCharge.dirac 1
  let q : BoundedCharge (Fin 3) :=
    (1 / 2 : ℝ) • BoundedCharge.dirac 1 + (1 / 2 : ℝ) • BoundedCharge.dirac 2
  let M : Set (BoundedCharge (Fin 3)) := {μ₁, μ₂, μ₃}
  have hpair_fa (i j : Fin 3) :
      IsFinitelyAdditiveProbCharge
        ((1 / 2 : ℝ) • BoundedCharge.dirac i + (1 / 2 : ℝ) • BoundedCharge.dirac j) := by
    rw [isFinitelyAdditiveProbCharge_iff]
    refine ⟨add_nonneg (smul_nonneg (by norm_num) (BoundedCharge.dirac_nonneg i))
      (smul_nonneg (by norm_num) (BoundedCharge.dirac_nonneg j)), ?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem _ MeasurableSet.univ (mem_univ _)]
    norm_num
  have hM_prob : ∀ μ ∈ M, IsFinitelyAdditiveProbCharge μ := by
    rintro μ (rfl | rfl | rfl)
    · exact hpair_fa 0 1
    · exact hpair_fa 0 2
    · exact isFinitelyAdditiveProbCharge_dirac 1
  have hM_ne : M.Nonempty := ⟨μ₁, Or.inl rfl⟩
  have hM_fin : M.Finite := (finite_singleton μ₃).insert μ₂ |>.insert μ₁
  refine ⟨M, hM_fin, hM_ne, hM_prob, ?_⟩
  have hcore_eq : core (lowerEnvelopeCharges (convexHull ℝ M)) = core (lowerEnvelopeCharges M) := by
    ext ν
    simp only [mem_core_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun A hA ↦ ?_
    rw [lowerEnvelopeCharges_convexHull_eq hM_ne hM_prob hA]
  rw [hcore_eq, ssubset_iff_subset_not_subset]
  refine ⟨convexHull_subset_core_lowerEnvelope hM_prob, fun hsub ↦ ?_⟩
  have hq_core : q ∈ core (lowerEnvelopeCharges M) := by
    rw [mem_core_iff]
    refine ⟨hpair_fa 1 2, fun A hA ↦ ?_⟩
    have hbdd : BddBelow ((fun ν : BoundedCharge (Fin 3) ↦ ν A) '' M) :=
      ⟨0, by rintro _ ⟨ν, hν, rfl⟩; exact (hM_prob ν hν).1 A hA⟩
    rw [lowerEnvelopeCharges_apply]
    by_cases h1 : (1 : Fin 3) ∈ A
    · by_cases h2 : (2 : Fin 3) ∈ A
      · have hqA : q A = 1 := by
          simp only [q, add_apply, smul_apply, smul_eq_mul,
            BoundedCharge.dirac_apply_of_mem 1 hA h1, BoundedCharge.dirac_apply_of_mem 2 hA h2]
          norm_num
        rw [hqA]
        exact (csInf_le hbdd ⟨μ₁, Or.inl rfl, rfl⟩).trans
          (mem_Icc_of_isFinitelyAdditiveProbCharge (hpair_fa 0 1) A).2
      · have hqA : q A = 1 / 2 := by
          simp only [q, add_apply, smul_apply, smul_eq_mul,
            BoundedCharge.dirac_apply_of_mem 1 hA h1, BoundedCharge.dirac_apply_of_notMem 2 h2]
          norm_num
        have hμ₂A : μ₂ A ≤ 1 / 2 := by
          have hd0 : BoundedCharge.dirac (0 : Fin 3) A ≤ 1 :=
            (mem_Icc_of_isFinitelyAdditiveProbCharge (isFinitelyAdditiveProbCharge_dirac 0) A).2
          simp only [μ₂, add_apply, smul_apply, smul_eq_mul,
            BoundedCharge.dirac_apply_of_notMem 2 h2, mul_zero, add_zero]
          linarith
        rw [hqA]
        exact (csInf_le hbdd ⟨μ₂, Or.inr (Or.inl rfl), rfl⟩).trans hμ₂A
    · have hμ₃A : μ₃ A = 0 := BoundedCharge.dirac_apply_of_notMem 1 h1
      calc sInf ((fun ν : BoundedCharge (Fin 3) ↦ ν A) '' M)
          ≤ μ₃ A := csInf_le hbdd ⟨μ₃, Or.inr (Or.inr rfl), rfl⟩
        _ = 0 := hμ₃A
        _ ≤ q A := (hpair_fa 1 2).1 A hA
  have hq_ch : q ∈ convexHull ℝ M := hsub hq_core
  have hle_M : ∀ μ ∈ M, μ {(2 : Fin 3)} ≤ μ {(0 : Fin 3)} := by
    have h0_ne_1 : (0 : Fin 3) ≠ 1 := by decide
    have h0_ne_2 : (0 : Fin 3) ≠ 2 := by decide
    have h1_ne_0 : (1 : Fin 3) ≠ 0 := by decide
    have h1_ne_2 : (1 : Fin 3) ≠ 2 := by decide
    have h2_ne_0 : (2 : Fin 3) ≠ 0 := by decide
    rintro μ (rfl | rfl | rfl)
    · simp [μ₁, BoundedCharge.dirac_apply_of_mem _ (MeasurableSet.singleton _) (mem_singleton _),
        BoundedCharge.dirac_apply_of_notMem 0 (mem_singleton_iff.not.2 h0_ne_2),
        BoundedCharge.dirac_apply_of_notMem 1 (mem_singleton_iff.not.2 h1_ne_2),
        BoundedCharge.dirac_apply_of_notMem 1 (mem_singleton_iff.not.2 h1_ne_0)]
    · simp [μ₂, BoundedCharge.dirac_apply_of_mem _ (MeasurableSet.singleton _) (mem_singleton _),
        BoundedCharge.dirac_apply_of_notMem 0 (mem_singleton_iff.not.2 h0_ne_2),
        BoundedCharge.dirac_apply_of_notMem 2 (mem_singleton_iff.not.2 h2_ne_0)]
    · simp [μ₃, BoundedCharge.dirac_apply_of_notMem 1 (mem_singleton_iff.not.2 h1_ne_2),
        BoundedCharge.dirac_apply_of_notMem 1 (mem_singleton_iff.not.2 h1_ne_0)]
  rw [convexHull_eq] at hq_ch
  obtain ⟨ι, s, w, z, hw0, hw1, hz, hq_eq⟩ := hq_ch
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hq_eq
  have hq_le : q {(2 : Fin 3)} ≤ q {(0 : Fin 3)} := by
    rw [← hq_eq, BoundedCharge.finset_sum_apply, BoundedCharge.finset_sum_apply]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    exact mul_le_mul_of_nonneg_left (hle_M (z i) (hz i hi)) (hw0 i hi)
  have h1_ne_0 : (1 : Fin 3) ≠ 0 := by decide
  have h1_ne_2 : (1 : Fin 3) ≠ 2 := by decide
  have h2_ne_0 : (2 : Fin 3) ≠ 0 := by decide
  have hq2 : q {(2 : Fin 3)} = 1 / 2 := by
    simp [q, BoundedCharge.dirac_apply_of_notMem 1 (mem_singleton_iff.not.2 h1_ne_2)]
  have hq0 : q {(0 : Fin 3)} = 0 := by
    simp [q, BoundedCharge.dirac_apply_of_notMem 1 (mem_singleton_iff.not.2 h1_ne_0),
      BoundedCharge.dirac_apply_of_notMem 2 (mem_singleton_iff.not.2 h2_ne_0)]
  linarith

/-- A coherent lower probability takes values in `[0, 1]` on measurable events. -/
theorem IsCoherentLowerProb.mem_Icc {P_low : Set X → ℝ} (hP : IsCoherentLowerProb P_low)
    {A : Set X} (hA : MeasurableSet A) : P_low A ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨⟨μ₀, hμ₀⟩, hP_env⟩ := isCoherentLowerProb_iff.1 hP
  rw [hP_env A hA, lowerEnvelopeCharges_apply]
  have hbdd : BddBelow ((fun μ : BoundedCharge X ↦ μ A) '' core P_low) :=
    ⟨0, by rintro _ ⟨μ, hμ, rfl⟩; exact (mem_core_iff.1 hμ).1.1 A hA⟩
  refine ⟨le_csInf ⟨μ₀ A, μ₀, hμ₀, rfl⟩ ?_, ?_⟩
  · rintro _ ⟨μ, hμ, rfl⟩
    exact (mem_core_iff.1 hμ).1.1 A hA
  · exact (csInf_le hbdd ⟨μ₀, hμ₀, rfl⟩).trans
      (mem_Icc_of_isFinitelyAdditiveProbCharge (mem_core_iff.1 hμ₀).1 A).2

/-- A coherent lower probability assigns `0` to `∅`. -/
theorem IsCoherentLowerProb.empty {P_low : Set X → ℝ} (hP : IsCoherentLowerProb P_low) :
    P_low ∅ = 0 := by
  obtain ⟨⟨μ₀, hμ₀⟩, hP_env⟩ := isCoherentLowerProb_iff.1 hP
  have himg : ((fun μ : BoundedCharge X ↦ μ ∅) '' core P_low) = {0} := by
    ext y
    simp only [mem_image, mem_singleton_iff]
    exact ⟨by rintro ⟨μ, _, rfl⟩; exact μ.apply_empty,
      by rintro rfl; exact ⟨μ₀, hμ₀, μ₀.apply_empty⟩⟩
  rw [hP_env ∅ MeasurableSet.empty, lowerEnvelopeCharges_apply, himg, csInf_singleton]

/-- A coherent lower probability assigns `1` to `Set.univ`. -/
theorem IsCoherentLowerProb.univ {P_low : Set X → ℝ} (hP : IsCoherentLowerProb P_low) :
    P_low Set.univ = 1 := by
  obtain ⟨⟨μ₀, hμ₀⟩, hP_env⟩ := isCoherentLowerProb_iff.1 hP
  have himg : ((fun μ : BoundedCharge X ↦ μ Set.univ) '' core P_low) = {1} := by
    ext y
    simp only [mem_image, mem_singleton_iff]
    exact ⟨by rintro ⟨μ, hμ, rfl⟩; exact (mem_core_iff.1 hμ).1.2,
      by rintro rfl; exact ⟨μ₀, hμ₀, (mem_core_iff.1 hμ₀).1.2⟩⟩
  rw [hP_env Set.univ MeasurableSet.univ, lowerEnvelopeCharges_apply, himg, csInf_singleton]

/-- Monotonicity of a coherent lower probability on measurable events. -/
theorem IsCoherentLowerProb.mono {P_low : Set X → ℝ} (hP : IsCoherentLowerProb P_low)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    P_low A ≤ P_low B := by
  obtain ⟨⟨μ₀, hμ₀⟩, hP_env⟩ := isCoherentLowerProb_iff.1 hP
  rw [hP_env A hA, hP_env B hB, lowerEnvelopeCharges_apply, lowerEnvelopeCharges_apply]
  have hbddA : BddBelow ((fun μ : BoundedCharge X ↦ μ A) '' core P_low) :=
    ⟨0, by rintro _ ⟨μ, hμ, rfl⟩; exact (mem_core_iff.1 hμ).1.1 A hA⟩
  refine le_csInf ⟨μ₀ B, μ₀, hμ₀, rfl⟩ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact (csInf_le hbddA ⟨μ, hμ, rfl⟩).trans
    (BoundedCharge.mono_of_nonneg (mem_core_iff.1 hμ).1.1 hA hB hAB)

/-- Superadditivity of a coherent lower probability on disjoint measurable events
(Section 2, line 172, citing Walley 1991, Section 1.6.4). -/
theorem IsCoherentLowerProb.add_le_union_of_disjoint {P_low : Set X → ℝ}
    (hP : IsCoherentLowerProb P_low) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hdisj : Disjoint A B) :
    P_low A + P_low B ≤ P_low (A ∪ B) := by
  obtain ⟨⟨μ₀, hμ₀⟩, hP_env⟩ := isCoherentLowerProb_iff.1 hP
  rw [hP_env (A ∪ B) (hA.union hB), lowerEnvelopeCharges_apply]
  refine le_csInf ⟨μ₀ (A ∪ B), μ₀, hμ₀, rfl⟩ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  dsimp only
  rw [μ.apply_union hA hB hdisj]
  exact add_le_add ((mem_core_iff.1 hμ).2 A hA) ((mem_core_iff.1 hμ).2 B hB)

/-- **Unique identification of the core by its coherent lower probability** (Section 2, line 146,
citing Gong & Meng 2021): two coherent lower probabilities have the same core if and only if they
agree on every measurable event. -/
theorem core_eq_core_iff_eq_on_measurable {P₁ P₂ : Set X → ℝ}
    (hP₁ : IsCoherentLowerProb P₁) (hP₂ : IsCoherentLowerProb P₂) :
    core P₁ = core P₂ ↔ ∀ A, MeasurableSet A → P₁ A = P₂ A := by
  constructor
  · intro hcore A hA
    rw [(isCoherentLowerProb_iff.1 hP₁).2 A hA, (isCoherentLowerProb_iff.1 hP₂).2 A hA, hcore]
  · intro heq
    ext μ
    simp only [mem_core_iff]
    exact and_congr_right fun _ ↦ forall₂_congr fun A hA ↦ by rw [heq A hA]

end Cores

/-! ### 2. Pushforward lower probabilities and weak*-compactness of cores -/

section Pushforward

/-- Pushforward lower probability `(T_# \underline{P})(B) = \underline{P}(T^{-1}(B))`
(Definition 1). -/
def pushforwardLowerProb {X Y : Type*} (T : X → Y) (P_low : Set X → ℝ) (B : Set Y) : ℝ :=
  P_low (T ⁻¹' B)

/-- Definitional unfolding of `pushforwardLowerProb`. -/
theorem pushforwardLowerProb_def {X Y : Type*} (T : X → Y) (P_low : Set X → ℝ) :
    pushforwardLowerProb T P_low = fun B ↦ P_low (T ⁻¹' B) := by rfl

/-- Pointwise evaluation of `pushforwardLowerProb`. -/
@[simp, grind =]
theorem pushforwardLowerProb_apply {X Y : Type*} (T : X → Y) (P_low : Set X → ℝ) (B : Set Y) :
    pushforwardLowerProb T P_low B = P_low (T ⁻¹' B) := by rfl

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Pushforward of a bounded charge `μ : BoundedCharge X` along a measurable map `T : X → Y`,
assigning `μ (T ⁻¹' B)` to measurable `B` and `0` to non-measurable sets. -/
def mapCharge (T : X → Y) (hT : Measurable T) (μ : BoundedCharge X) : BoundedCharge Y where
  toFun B := by classical exact if MeasurableSet B then μ (T ⁻¹' B) else 0
  empty' := by simp
  not_measurable' B hB := by classical simp [hB]
  union' B₁ B₂ hB₁ hB₂ hdisj := by
    classical
    simp only [hB₁, hB₂, hB₁.union hB₂, ↓reduceIte, preimage_union]
    exact μ.apply_union (hT hB₁) (hT hB₂) (hdisj.preimage T)
  bounded' := by
    obtain ⟨C, hC⟩ := μ.bounded
    refine ⟨C, fun B hB ↦ ?_⟩
    classical
    simp only [hB, ↓reduceIte]
    exact hC (T ⁻¹' B) (hT hB)

/-- Evaluation of `mapCharge` on a measurable set. -/
@[simp, grind =]
theorem mapCharge_apply (T : X → Y) (hT : Measurable T) (μ : BoundedCharge X) {B : Set Y}
    (hB : MeasurableSet B) : mapCharge T hT μ B = μ (T ⁻¹' B) := by
  classical rw [mapCharge]; exact ite_eq_left hB

/-- `mapCharge` preserves finitely additive probability charges. -/
theorem isFinitelyAdditiveProbCharge_mapCharge {T : X → Y} (hT : Measurable T)
    {μ : BoundedCharge X} (hμ : IsFinitelyAdditiveProbCharge μ) :
    IsFinitelyAdditiveProbCharge (mapCharge T hT μ) := by
  refine ⟨fun B hB ↦ ?_, ?_⟩
  · rw [mapCharge_apply T hT μ hB]; exact hμ.1 (T ⁻¹' B) (hT hB)
  · rw [mapCharge_apply T hT μ MeasurableSet.univ, preimage_univ]; exact hμ.2

/-- Pushing forward a charge in `core P_low` yields a charge in
`core (pushforwardLowerProb T P_low)` (Appendix C). -/
theorem mapCharge_mem_core_pushforwardLowerProb {T : X → Y} (hT : Measurable T)
    {P_low : Set X → ℝ} {μ : BoundedCharge X} (hμ : μ ∈ core P_low) :
    mapCharge T hT μ ∈ core (pushforwardLowerProb T P_low) := by
  rw [mem_core_iff] at hμ ⊢
  refine ⟨isFinitelyAdditiveProbCharge_mapCharge hT hμ.1, fun B hB ↦ ?_⟩
  rw [mapCharge_apply T hT μ hB, pushforwardLowerProb_apply]
  exact hμ.2 (T ⁻¹' B) (hT hB)

/-- The image of `core P_low` in `WeakDual ℝ (BoundedBorelMap X ℝ)` is weak*-compact for any
set function `P_low : Set X → ℝ` (Appendix C). -/
theorem isCompact_weakStar_core (P_low : Set X → ℝ) :
    IsCompact
      ((fun μ : BoundedCharge X ↦ (BoundedCharge.dualEquiv μ).toWeakDual) '' core P_low) := by
  let emb : BoundedCharge X → WeakDual ℝ (BoundedBorelMap X ℝ) :=
    fun μ ↦ (BoundedCharge.dualEquiv μ).toWeakDual
  let K : Set (WeakDual ℝ (BoundedBorelMap X ℝ)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  have hK : IsCompact K := WeakDual.isCompact_closedBall 0 1
  let S : Set (WeakDual ℝ (BoundedBorelMap X ℝ)) :=
    K ∩
      (⋂ (A : Set X) (hA : MeasurableSet A),
        {L : WeakDual ℝ (BoundedBorelMap X ℝ) |
          0 ≤ L (BoundedBorelMap.indicator A hA) ∧
          P_low A ≤ L (BoundedBorelMap.indicator A hA)}) ∩
      {L : WeakDual ℝ (BoundedBorelMap X ℝ) |
        L (BoundedBorelMap.indicator Set.univ MeasurableSet.univ) = 1} ∩
      (⋂ (A : Set X) (B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B)
        (_ : Disjoint A B),
        {L : WeakDual ℝ (BoundedBorelMap X ℝ) |
          L (BoundedBorelMap.indicator (A ∪ B) (hA.union hB)) =
            L (BoundedBorelMap.indicator A hA) + L (BoundedBorelMap.indicator B hB)})
  have hS_closed : IsClosed S := by
    refine (((hK.isClosed.inter ?_).inter ?_).inter ?_)
    · refine isClosed_iInter fun A ↦ isClosed_iInter fun hA ↦ ?_
      exact (isClosed_le continuous_const (WeakDual.eval_continuous _)).inter
        (isClosed_le continuous_const (WeakDual.eval_continuous _))
    · exact isClosed_eq (WeakDual.eval_continuous _) continuous_const
    · refine isClosed_iInter fun A ↦ isClosed_iInter fun B ↦ isClosed_iInter fun hA ↦
        isClosed_iInter fun hB ↦ isClosed_iInter fun _ ↦ ?_
      exact isClosed_eq (WeakDual.eval_continuous _)
        ((WeakDual.eval_continuous _).add (WeakDual.eval_continuous _))
  have himg : emb '' core P_low = S := by
    ext L
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      rw [mem_core_iff] at hμ
      have hnorm : ‖(emb μ).toStrongDual‖ ≤ 1 := by
        change ‖BoundedCharge.dualEquiv μ‖ ≤ 1
        rw [LinearIsometryEquiv.norm_map, norm_eq_one_of_isFinitelyAdditiveProbCharge hμ.1]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simpa [K, Metric.mem_closedBall, dist_zero_right] using hnorm
      · simp only [mem_iInter, mem_ofPred_eq]
        intro A hA
        have hev : emb μ (BoundedBorelMap.indicator A hA) = μ A := by
          change BoundedCharge.dualEquiv μ (BoundedBorelMap.indicator A hA) = μ A
          rw [BoundedCharge.dualEquiv_apply, BoundedCharge.integral_indicator μ hA]
        rw [hev]
        exact ⟨hμ.1.1 A hA, hμ.2 A hA⟩
      · simp only [mem_ofPred_eq]
        change BoundedCharge.dualEquiv μ
          (BoundedBorelMap.indicator Set.univ MeasurableSet.univ) = 1
        rw [BoundedCharge.dualEquiv_apply,
          BoundedCharge.integral_indicator μ MeasurableSet.univ, hμ.1.2]
      · simp only [mem_iInter, mem_ofPred_eq]
        intro A B hA hB hdisj
        have hev (E : Set X) (hE : MeasurableSet E) :
            emb μ (BoundedBorelMap.indicator E hE) = μ E := by
          change BoundedCharge.dualEquiv μ (BoundedBorelMap.indicator E hE) = μ E
          rw [BoundedCharge.dualEquiv_apply, BoundedCharge.integral_indicator μ hE]
        rw [hev _ (hA.union hB), hev A hA, hev B hB, μ.apply_union hA hB hdisj]
    · rintro ⟨⟨⟨_, h1⟩, h2⟩, h3⟩
      simp only [mem_iInter, mem_ofPred_eq] at h1 h2 h3
      let μ : BoundedCharge X := BoundedCharge.dualEquiv.symm L.toStrongDual
      have hμ_eval (A : Set X) (hA : MeasurableSet A) :
          μ A = L (BoundedBorelMap.indicator A hA) :=
        BoundedCharge.dualEquiv_symm_apply L.toStrongDual hA
      have hμ_mem : μ ∈ core P_low := by
        rw [mem_core_iff]
        refine ⟨⟨fun A hA ↦ ?_, ?_⟩, fun A hA ↦ ?_⟩
        · rw [hμ_eval A hA]; exact (h1 A hA).1
        · rw [hμ_eval Set.univ MeasurableSet.univ]; exact h2
        · rw [hμ_eval A hA]; exact (h1 A hA).2
      refine ⟨μ, hμ_mem, ?_⟩
      apply WeakDual.toStrongDual.injective
      change BoundedCharge.dualEquiv (BoundedCharge.dualEquiv.symm L.toStrongDual) = L.toStrongDual
      exact BoundedCharge.dualEquiv.apply_symm_apply L.toStrongDual
  rw [himg]
  exact hK.of_isClosed_subset hS_closed fun _ h ↦ h.1.1.1

omit [MeasurableSpace X] in
/-- Weak*-compactness of the pushed-forward core `\mathcal{M}^\mathrm{fa}(T_# \underline{P})`
(Appendix C, line 720). -/
theorem isCompact_weakStar_core_pushforwardLowerProb (T : X → Y) (P_low : Set X → ℝ) :
    IsCompact
      ((fun μ : BoundedCharge Y ↦ (BoundedCharge.dualEquiv μ).toWeakDual) ''
        core (pushforwardLowerProb T P_low)) :=
  isCompact_weakStar_core (pushforwardLowerProb T P_low)

/-- **Minimum attainment on the weak*-compact core** (Appendix C,
line 722, citing Cerreia-Vioglio et al. 2015, Section 2.1.(viii)): whenever `core P_low` is
nonempty and `A` is measurable, some finitely additive probability charge `μ ∈ core P_low`
attains `\min_{\nu \in \mathcal{M}^\mathrm{fa}(\underline{P})} \nu(A)`. -/
theorem exists_isLeast_core_apply {P_low : Set X → ℝ} (hne : (core P_low).Nonempty)
    {A : Set X} (hA : MeasurableSet A) :
    ∃ μ ∈ core P_low, IsLeast ((fun ν : BoundedCharge X ↦ ν A) '' core P_low) (μ A) := by
  let emb : BoundedCharge X → WeakDual ℝ (BoundedBorelMap X ℝ) :=
    fun μ ↦ (BoundedCharge.dualEquiv μ).toWeakDual
  let ev : WeakDual ℝ (BoundedBorelMap X ℝ) → ℝ :=
    fun L ↦ L (BoundedBorelMap.indicator A hA)
  have hcomp : IsCompact (ev '' (emb '' core P_low)) :=
    (isCompact_weakStar_core P_low).image (WeakDual.eval_continuous _)
  have himg : ev '' (emb '' core P_low) = (fun ν : BoundedCharge X ↦ ν A) '' core P_low := by
    rw [← image_comp]
    refine image_congr fun ν _ ↦ ?_
    change BoundedCharge.dualEquiv ν (BoundedBorelMap.indicator A hA) = ν A
    rw [BoundedCharge.dualEquiv_apply, BoundedCharge.integral_indicator ν hA]
  rw [himg] at hcomp
  obtain ⟨y, hy⟩ := hcomp.exists_isLeast (hne.image _)
  obtain ⟨μ, hμ, rfl⟩ := hy.1
  exact ⟨μ, hμ, hy⟩

/-- **Pushforward lower probabilities are well-defined** (Lemma 2, and
Appendix C): if `P_low` is a coherent lower probability on `X` and
`T : X → Y` is measurable, then `pushforwardLowerProb T P_low` is a coherent lower probability on
`Y` (and its core has compact weak*-image by `isCompact_weakStar_core`). -/
theorem isCoherentLowerProb_pushforwardLowerProb {T : X → Y} (hT : Measurable T)
    {P_low : Set X → ℝ} (hP : IsCoherentLowerProb P_low) :
    IsCoherentLowerProb (pushforwardLowerProb T P_low) := by
  rw [isCoherentLowerProb_iff] at hP ⊢
  obtain ⟨⟨μ₀, hμ₀⟩, hP_env⟩ := hP
  refine ⟨⟨mapCharge T hT μ₀, mapCharge_mem_core_pushforwardLowerProb hT hμ₀⟩, fun B hB ↦ ?_⟩
  have hne : ((fun Q : BoundedCharge Y ↦ Q B) '' core (pushforwardLowerProb T P_low)).Nonempty :=
    ⟨mapCharge T hT μ₀ B, ⟨mapCharge T hT μ₀, mapCharge_mem_core_pushforwardLowerProb hT hμ₀, rfl⟩⟩
  refine le_antisymm (le_csInf hne ?_) ?_
  · rintro _ ⟨Q, hQ, rfl⟩
    exact (mem_core_iff.1 hQ).2 B hB
  · rw [pushforwardLowerProb_apply, hP_env (T ⁻¹' B) (hT hB), lowerEnvelopeCharges_apply]
    have hbdd : BddBelow ((fun Q : BoundedCharge Y ↦ Q B) '' core (pushforwardLowerProb T P_low)) :=
      ⟨pushforwardLowerProb T P_low B, by rintro _ ⟨Q, hQ, rfl⟩; exact (mem_core_iff.1 hQ).2 B hB⟩
    refine le_csInf ⟨μ₀ (T ⁻¹' B), ⟨μ₀, hμ₀, rfl⟩⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    calc sInf ((fun Q : BoundedCharge Y ↦ Q B) '' core (pushforwardLowerProb T P_low))
        ≤ mapCharge T hT μ B := csInf_le hbdd
          ⟨mapCharge T hT μ, mapCharge_mem_core_pushforwardLowerProb hT hμ, rfl⟩
      _ = μ (T ⁻¹' B) := mapCharge_apply T hT μ hB

end Pushforward

/-! ### 3. Choquet integrals and level-set simplifications -/

section Choquet

variable {Z : Type*} [MeasurableSpace Z]

/-- Inner lower probability `\underline{P}^\star(A) = \sup \{ \underline{P}(B) \mid B \subseteq A,\,
B \in \mathcal{H} \}` (Definition 3). -/
def innerLowerProb (P_low : Set Z → ℝ) (A : Set Z) : ℝ :=
  sSup ((fun B : Set Z ↦ P_low B) '' {B : Set Z | B ⊆ A ∧ MeasurableSet B})

/-- Definitional unfolding of `innerLowerProb`. -/
theorem innerLowerProb_def (P_low : Set Z → ℝ) :
    innerLowerProb P_low =
      fun A ↦ sSup ((fun B : Set Z ↦ P_low B) '' {B : Set Z | B ⊆ A ∧ MeasurableSet B}) := by rfl

/-- Pointwise evaluation of `innerLowerProb`. -/
@[simp, grind =]
theorem innerLowerProb_apply (P_low : Set Z → ℝ) (A : Set Z) :
    innerLowerProb P_low A =
      sSup ((fun B : Set Z ↦ P_low B) '' {B : Set Z | B ⊆ A ∧ MeasurableSet B}) := by rfl

/-- When `P_low` is monotone on measurable sets, `innerLowerProb P_low A = P_low A`
on every measurable set `A` (Definition 3 footnote 3). -/
theorem innerLowerProb_eq_of_measurable {P_low : Set Z → ℝ}
    (hmono : ∀ A B, MeasurableSet A → MeasurableSet B → A ⊆ B → P_low A ≤ P_low B)
    {A : Set Z} (hA : MeasurableSet A) :
    innerLowerProb P_low A = P_low A := by
  rw [innerLowerProb_apply]
  refine le_antisymm (csSup_le ⟨P_low ∅, ⟨∅, ⟨empty_subset A, MeasurableSet.empty⟩, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨B, ⟨hBA, hB⟩, rfl⟩
    exact hmono B A hB hA hBA
  · exact le_csSup ⟨P_low A, by rintro _ ⟨B, ⟨hBA, hB⟩, rfl⟩; exact hmono B A hB hA hBA⟩
      ⟨A, ⟨Subset.rfl, hA⟩, rfl⟩

/-- `innerLowerProb P_low` is monotone on all subsets of `Z` whenever `P_low` is bounded above. -/
theorem innerLowerProb_mono {P_low : Set Z → ℝ}
    (hbdd : BddAbove (range P_low)) {A B : Set Z} (hAB : A ⊆ B) :
    innerLowerProb P_low A ≤ innerLowerProb P_low B := by
  rw [innerLowerProb_apply, innerLowerProb_apply]
  refine csSup_le ⟨P_low ∅, ⟨∅, ⟨empty_subset A, MeasurableSet.empty⟩, rfl⟩⟩ ?_
  rintro _ ⟨E, ⟨hEA, hE⟩, rfl⟩
  exact le_csSup (hbdd.mono (image_subset_range _ _)) ⟨E, ⟨hEA.trans hAB, hE⟩, rfl⟩

/-- Choquet integral `\int_{\mathcal{Z}} f \, \mathrm{d}\underline{P}` of `f : Z → ℝ` with respect
to `P_low : Set Z → ℝ` (Definition 3). -/
def choquetIntegral (P_low : Set Z → ℝ) (f : Z → ℝ) : ℝ :=
  (∫ t in Ioi (0 : ℝ), innerLowerProb P_low {z | t ≤ max 0 (f z)}) -
    ∫ t in Ioi (0 : ℝ),
      (innerLowerProb P_low Set.univ - innerLowerProb P_low ({z | t ≤ max 0 (-f z)}ᶜ))

/-- Definitional unfolding of `choquetIntegral`. -/
theorem choquetIntegral_def (P_low : Set Z → ℝ) (f : Z → ℝ) :
    choquetIntegral P_low f =
      (∫ t in Ioi (0 : ℝ), innerLowerProb P_low {z | t ≤ max 0 (f z)}) -
        ∫ t in Ioi (0 : ℝ),
          (innerLowerProb P_low Set.univ - innerLowerProb P_low ({z | t ≤ max 0 (-f z)}ᶜ)) := by
  rfl

private lemma antitone_innerLowerProb_level {P_low : Set Z → ℝ}
    (hbdd : BddAbove (range P_low)) (f : Z → ℝ) :
    Antitone (fun t : ℝ ↦ innerLowerProb P_low {z | t ≤ f z}) := by
  intro s t hst
  exact innerLowerProb_mono hbdd fun z (hz : t ≤ f z) ↦ hst.trans hz

private lemma ae_eq_innerLowerProb_lt_of_le {P_low : Set Z → ℝ}
    (hbdd : BddAbove (range P_low)) (f : Z → ℝ) :
    (fun t : ℝ ↦ innerLowerProb P_low {z | t < f z}) =ᵐ[volume]
      fun t : ℝ ↦ innerLowerProb P_low {z | t ≤ f z} := by
  let g : ℝ → ℝ := fun t ↦ innerLowerProb P_low {z | t ≤ f z}
  have hg_anti : Antitone g := antitone_innerLowerProb_level hbdd f
  have hcount : {t : ℝ | ¬ ContinuousAt g t}.Countable := hg_anti.countable_not_continuousAt
  filter_upwards [ae_iff.2 (hcount.measure_zero volume)] with t ht
  refine le_antisymm (innerLowerProb_mono hbdd fun z (hz : t < f z) ↦ hz.le) ?_
  have ht_right : Tendsto g (𝓝[>] t) (𝓝 (g t)) := ht.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht_right ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
  exact innerLowerProb_mono hbdd
    (show {z | s ≤ f z} ⊆ {z | t < f z} from fun _ (hz : s ≤ f _) ↦ lt_of_lt_of_le hs hz)

/-- **Characterization of the Choquet integral** (Proposition 4):
for a bounded-above set function `P_low`, the Choquet integral decomposes into upper (`t > 0`) and
lower (`t ≤ 0`) level-set integrals. -/
theorem choquetIntegral_eq_Ioi_add_Iic {P_low : Set Z → ℝ}
    (hbdd : BddAbove (range P_low)) (f : Z → ℝ) :
    choquetIntegral P_low f =
      (∫ t in Ioi (0 : ℝ), innerLowerProb P_low {z | t ≤ f z}) +
        ∫ t in Iic (0 : ℝ),
          (innerLowerProb P_low {z | t ≤ f z} - innerLowerProb P_low Set.univ) := by
  rw [choquetIntegral_def]
  have hpos_eq :
      (∫ t in Ioi (0 : ℝ), innerLowerProb P_low {z | t ≤ max 0 (f z)}) =
        ∫ t in Ioi (0 : ℝ), innerLowerProb P_low {z | t ≤ f z} := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    congr 1; ext z; simp [ht.not_ge]
  have hneg_ae :
      ∀ᵐ t : ℝ ∂volume, t ∈ Ioi (0 : ℝ) →
        innerLowerProb P_low Set.univ - innerLowerProb P_low ({z | t ≤ max 0 (-f z)}ᶜ) =
          innerLowerProb P_low Set.univ - innerLowerProb P_low {z | -t ≤ f z} := by
    let g_neg : ℝ → ℝ := fun t ↦ innerLowerProb P_low {z | -t ≤ f z}
    have hg_mono : Monotone g_neg := fun s t hst ↦
      innerLowerProb_mono hbdd fun _ (hz : -s ≤ f _) ↦ (neg_le_neg hst).trans hz
    have hcount : {t : ℝ | ¬ ContinuousAt g_neg t}.Countable :=
      hg_mono.countable_not_continuousAt
    filter_upwards [ae_iff.2 (hcount.measure_zero volume)] with t ht (ht0 : 0 < t)
    have hset : ({z | t ≤ max 0 (-f z)}ᶜ : Set Z) = {z | -t < f z} := by
      ext z; simp [ht0.not_ge, neg_lt]
    rw [hset]
    congr 1
    refine le_antisymm
      (innerLowerProb_mono hbdd fun _ (hz : -t < f _) ↦ le_of_lt hz) ?_
    have ht_left : Tendsto g_neg (𝓝[<] t) (𝓝 (g_neg t)) :=
      ht.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht_left ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    exact innerLowerProb_mono hbdd
      (show {z | -s ≤ f z} ⊆ {z | -t < f z} from
        fun _ (hz : -s ≤ f _) ↦ lt_of_lt_of_le (neg_lt_neg hs) hz)
  have hneg_eq :
      (∫ t in Ioi (0 : ℝ),
        (innerLowerProb P_low Set.univ - innerLowerProb P_low ({z | t ≤ max 0 (-f z)}ᶜ))) =
      - ∫ t in Iic (0 : ℝ),
        (innerLowerProb P_low {z | t ≤ f z} - innerLowerProb P_low Set.univ) := by
    rw [setIntegral_congr_ae measurableSet_Ioi hneg_ae]
    let φ : ℝ → ℝ := fun t ↦ innerLowerProb P_low Set.univ - innerLowerProb P_low {z | t ≤ f z}
    have hφ_meas : Measurable φ :=
      measurable_const.sub (antitone_innerLowerProb_level hbdd f).measurable
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext t; simp
    have hrefl : (∫ t in Ioi (0 : ℝ), φ (-t)) = ∫ t in Iic (0 : ℝ), φ t := by
      have hmap : (∫ u in Iic (0 : ℝ), φ u ∂Measure.map (fun t : ℝ ↦ -t) volume) =
          ∫ t in (fun t : ℝ ↦ -t) ⁻¹' Iic (0 : ℝ), φ (-t) :=
        setIntegral_map measurableSet_Iic hφ_meas.aestronglyMeasurable
          (measurable_neg (G := ℝ)).aemeasurable
      rw [Measure.map_neg_eq_self (volume : Measure ℝ), hpre, integral_Ici_eq_integral_Ioi] at hmap
      exact hmap.symm
    rw [hrefl, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Iic fun t _ ↦ by simp [φ]
  rw [hpos_eq, hneg_eq]; ring

/-- Finite (real-valued) Choquet integrability of `f : Z → ℝ` with respect to `P_low`
(Definition 3 & Proposition 4): both positive and negative improper
level-set integrals on `(0, ∞)` are Lebesgue integrable. -/
def IsFiniteChoquetIntegrable (P_low : Set Z → ℝ) (f : Z → ℝ) : Prop :=
  IntegrableOn (fun t : ℝ ↦ innerLowerProb P_low {z | t ≤ max 0 (f z)}) (Ioi (0 : ℝ)) volume ∧
    IntegrableOn
      (fun t : ℝ ↦ innerLowerProb P_low Set.univ - innerLowerProb P_low ({z | t ≤ max 0 (-f z)}ᶜ))
      (Ioi (0 : ℝ)) volume

/-- **Bounded functions are Choquet integrable** (Proposition 4,
bounded case): if `P_low ∅ = 0`, `P_low` is nonnegative on measurable events and bounded above,
and `f` is bounded (`∀ z, |f z| ≤ M`), then `IsFiniteChoquetIntegrable P_low f` holds. -/
theorem isFiniteChoquetIntegrable_of_bounded {P_low : Set Z → ℝ}
    (hemp : P_low ∅ = 0) (hbdd : BddAbove (range P_low)) {f : Z → ℝ} {M : ℝ}
    (hf : ∀ z, |f z| ≤ M) :
    IsFiniteChoquetIntegrable P_low f := by
  let B := max M 0
  have hfB : ∀ z, |f z| ≤ B := fun z ↦ (hf z).trans (le_max_left M 0)
  have hinner_emp : innerLowerProb P_low ∅ = 0 := by
    rw [innerLowerProb_apply]
    have himg :
        ((fun E : Set Z ↦ P_low E) '' {E : Set Z | E ⊆ (∅ : Set Z) ∧ MeasurableSet E}) = {0} := by
      ext y
      simp only [subset_empty_iff, mem_image, mem_ofPred_eq, mem_singleton_iff]
      exact ⟨by rintro ⟨E, ⟨rfl, _⟩, rfl⟩; exact hemp,
        by rintro rfl; exact ⟨∅, ⟨rfl, MeasurableSet.empty⟩, hemp⟩⟩
    rw [himg, csSup_singleton]
  have hinner_nonneg (A : Set Z) : 0 ≤ innerLowerProb P_low A := by
    rw [← hinner_emp]
    exact innerLowerProb_mono hbdd (empty_subset A)
  have hinner_le_univ (A : Set Z) : innerLowerProb P_low A ≤ innerLowerProb P_low Set.univ :=
    innerLowerProb_mono hbdd (subset_univ A)
  refine ⟨?_, ?_⟩
  · have hanti : Antitone (fun t : ℝ ↦ innerLowerProb P_low {z | t ≤ max 0 (f z)}) :=
      antitone_innerLowerProb_level hbdd (fun z ↦ max 0 (f z))
    refine ⟨hanti.measurable.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 ?_⟩
    have hdom :
        (∫⁻ t in Ioi (0 : ℝ), ‖innerLowerProb P_low {z | t ≤ max 0 (f z)}‖ₑ) ≤
          ENNReal.ofReal (innerLowerProb P_low Set.univ) * volume (Ioc (0 : ℝ) B) := by
      calc (∫⁻ t in Ioi (0 : ℝ), ‖innerLowerProb P_low {z | t ≤ max 0 (f z)}‖ₑ)
          ≤ ∫⁻ t in Ioi (0 : ℝ),
              (Ioc (0 : ℝ) B).indicator
                (fun _ ↦ ENNReal.ofReal (innerLowerProb P_low Set.univ)) t := by
            refine setLIntegral_mono (measurable_const.indicator measurableSet_Ioc)
              fun t (ht0 : 0 < t) ↦ ?_
            rw [Real.eNorm_eq_ofReal (hinner_nonneg _)]
            by_cases htB : t ≤ B
            · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) B from ⟨ht0, htB⟩)]
              exact ENNReal.ofReal_le_ofReal (hinner_le_univ _)
            · have hset_emp : {z | t ≤ max 0 (f z)} = ∅ := by
                ext z
                simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, max_lt_iff]
                exact ⟨ht0, lt_of_le_of_lt ((le_abs_self (f z)).trans (hfB z)) (not_le.1 htB)⟩
              rw [hset_emp, hinner_emp, ENNReal.ofReal_zero]
              exact zero_le
        _ = ENNReal.ofReal (innerLowerProb P_low Set.univ) *
              volume (Ioc (0 : ℝ) B ∩ Ioi (0 : ℝ)) := by
            rw [setLIntegral_indicator measurableSet_Ioc, lintegral_const,
              Measure.restrict_apply_univ]
        _ ≤ ENNReal.ofReal (innerLowerProb P_low Set.univ) * volume (Ioc (0 : ℝ) B) :=
            mul_le_mul_right (measure_mono inter_subset_left) _
    exact lt_of_le_of_lt hdom (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top)
  · have hanti : Antitone
        (fun t : ℝ ↦
          innerLowerProb P_low Set.univ - innerLowerProb P_low ({z | t ≤ max 0 (-f z)}ᶜ)) := by
      intro s t hst
      refine sub_le_sub_left ?_ _
      exact innerLowerProb_mono hbdd fun z hz ↦ by
        simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hz ⊢
        exact lt_of_lt_of_le hz hst
    refine ⟨hanti.measurable.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 ?_⟩
    have hdom :
        (∫⁻ t in Ioi (0 : ℝ),
          ‖innerLowerProb P_low Set.univ - innerLowerProb P_low ({z | t ≤ max 0 (-f z)}ᶜ)‖ₑ) ≤
          ENNReal.ofReal (innerLowerProb P_low Set.univ) * volume (Ioc (0 : ℝ) B) := by
      calc (∫⁻ t in Ioi (0 : ℝ),
            ‖innerLowerProb P_low Set.univ - innerLowerProb P_low ({z | t ≤ max 0 (-f z)}ᶜ)‖ₑ)
          ≤ ∫⁻ t in Ioi (0 : ℝ),
              (Ioc (0 : ℝ) B).indicator
                (fun _ ↦ ENNReal.ofReal (innerLowerProb P_low Set.univ)) t := by
            refine setLIntegral_mono (measurable_const.indicator measurableSet_Ioc)
              fun t (ht0 : 0 < t) ↦ ?_
            have hdiff_nn :
                0 ≤ innerLowerProb P_low Set.univ -
                  innerLowerProb P_low ({z | t ≤ max 0 (-f z)}ᶜ) :=
              sub_nonneg.2 (hinner_le_univ _)
            rw [Real.eNorm_eq_ofReal hdiff_nn]
            by_cases htB : t ≤ B
            · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) B from ⟨ht0, htB⟩)]
              exact ENNReal.ofReal_le_ofReal (sub_le_self _ (hinner_nonneg _))
            · have hset_univ : ({z | t ≤ max 0 (-f z)}ᶜ : Set Z) = Set.univ := by
                ext z
                simp only [mem_compl_iff, mem_ofPred_eq, mem_univ, iff_true, not_le, max_lt_iff]
                have hnf : -f z ≤ B := (neg_le_abs (f z)).trans (hfB z)
                exact ⟨ht0, lt_of_le_of_lt hnf (not_le.1 htB)⟩
              rw [hset_univ, sub_self, ENNReal.ofReal_zero]
              exact zero_le
        _ = ENNReal.ofReal (innerLowerProb P_low Set.univ) *
              volume (Ioc (0 : ℝ) B ∩ Ioi (0 : ℝ)) := by
            rw [setLIntegral_indicator measurableSet_Ioc, lintegral_const,
              Measure.restrict_apply_univ]
        _ ≤ ENNReal.ofReal (innerLowerProb P_low Set.univ) * volume (Ioc (0 : ℝ) B) :=
            mul_le_mul_right (measure_mono inter_subset_left) _
    exact lt_of_le_of_lt hdom (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top)

/-- Extended-nonnegative `[0, ∞]` positive level-set integral
`\int_0^\infty \underline{P}^\star(\{f^+ \ge t\})\,\mathrm{d}t` in Definition 3. -/
def posChoquetLIntegral (P_low : Set Z → ℝ) (f : Z → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (innerLowerProb P_low {z | t ≤ max 0 (f z)})

/-- Definitional unfolding of `posChoquetLIntegral`. -/
theorem posChoquetLIntegral_def (P_low : Set Z → ℝ) (f : Z → ℝ) :
    posChoquetLIntegral P_low f =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (innerLowerProb P_low {z | t ≤ max 0 (f z)}) := by rfl

/-- Extended-nonnegative `[0, ∞]` negative level-set integral
`\int_0^\infty [\underline{P}^\star(\mathcal{Z}) - \underline{P}^\star(\{f^- \ge t\}^c)]`
in Definition 3. -/
def negChoquetLIntegral (P_low : Set Z → ℝ) (f : Z → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ),
    ENNReal.ofReal (innerLowerProb P_low Set.univ - innerLowerProb P_low ({z | t ≤ max 0 (-f z)}ᶜ))

/-- Definitional unfolding of `negChoquetLIntegral`. -/
theorem negChoquetLIntegral_def (P_low : Set Z → ℝ) (f : Z → ℝ) :
    negChoquetLIntegral P_low f =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal
          (innerLowerProb P_low Set.univ - innerLowerProb P_low ({z | t ≤ max 0 (-f z)}ᶜ)) := by
  rfl

/-- Existence condition for the extended-real Choquet integral in Definition 3: the difference of
the positive and negative improper level-set integrals is not `\infty - \infty`. -/
def ChoquetIntegralExists (P_low : Set Z → ℝ) (f : Z → ℝ) : Prop :=
  posChoquetLIntegral P_low f ≠ ⊤ ∨ negChoquetLIntegral P_low f ≠ ⊤

/-- Characterization of `ChoquetIntegralExists`. -/
@[simp, grind =]
theorem choquetIntegralExists_iff {P_low : Set Z → ℝ} {f : Z → ℝ} :
    ChoquetIntegralExists P_low f ↔
      posChoquetLIntegral P_low f ≠ ⊤ ∨ negChoquetLIntegral P_low f ≠ ⊤ := by rfl

/-- Extended-real Choquet integral in `EReal` (`[-\infty, +\infty]`) from Definition 3, avoiding
Bochner `0`-clamping when one part diverges to `+\infty`. -/
def erealChoquetIntegral (P_low : Set Z → ℝ) (f : Z → ℝ) : EReal :=
  (posChoquetLIntegral P_low f : EReal) - (negChoquetLIntegral P_low f : EReal)

/-- Definitional unfolding of `erealChoquetIntegral`. -/
theorem erealChoquetIntegral_def (P_low : Set Z → ℝ) (f : Z → ℝ) :
    erealChoquetIntegral P_low f =
      (posChoquetLIntegral P_low f : EReal) - (negChoquetLIntegral P_low f : EReal) := by rfl

/-- Every bounded-below function `f : Z → ℝ` (in particular every nonnegative cost `f ≥ 0`,
Section 3 line 211) satisfies `ChoquetIntegralExists P_low f` whenever `P_low` is bounded above. -/
theorem choquetIntegralExists_of_bddBelow {P_low : Set Z → ℝ}
    (hbdd_P : BddAbove (range P_low)) {f : Z → ℝ} (hf : BddBelow (range f)) :
    ChoquetIntegralExists P_low f := by
  right
  obtain ⟨m, hm⟩ := hf
  let B := max (-m) 0
  have hneg_le : ∀ z, -f z ≤ B := fun z ↦
    (neg_le_neg (hm ⟨z, rfl⟩)).trans (le_max_left (-m) 0)
  rw [negChoquetLIntegral]
  have hdom :
      (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal
          (innerLowerProb P_low Set.univ - innerLowerProb P_low ({z | t ≤ max 0 (-f z)}ᶜ))) ≤
        ENNReal.ofReal (max (innerLowerProb P_low Set.univ - innerLowerProb P_low ∅) 0) *
          volume (Ioc (0 : ℝ) B) := by
    calc (∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal
            (innerLowerProb P_low Set.univ - innerLowerProb P_low ({z | t ≤ max 0 (-f z)}ᶜ)))
        ≤ ∫⁻ t in Ioi (0 : ℝ),
            (Ioc (0 : ℝ) B).indicator
              (fun _ ↦
                ENNReal.ofReal (max (innerLowerProb P_low Set.univ - innerLowerProb P_low ∅) 0))
              t := by
          refine setLIntegral_mono (measurable_const.indicator measurableSet_Ioc)
            fun t (ht0 : 0 < t) ↦ ?_
          by_cases htB : t ≤ B
          · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) B from ⟨ht0, htB⟩)]
            refine ENNReal.ofReal_le_ofReal ((sub_le_sub_left
              (innerLowerProb_mono hbdd_P (empty_subset _)) _).trans (le_max_left _ 0))
          · have hset_univ : ({z | t ≤ max 0 (-f z)}ᶜ : Set Z) = Set.univ := by
              ext z
              simp only [mem_compl_iff, mem_ofPred_eq, mem_univ, iff_true, not_le, max_lt_iff]
              exact ⟨ht0, lt_of_le_of_lt (hneg_le z) (not_le.1 htB)⟩
            rw [hset_univ, sub_self, ENNReal.ofReal_zero]
            exact zero_le
      _ = ENNReal.ofReal (max (innerLowerProb P_low Set.univ - innerLowerProb P_low ∅) 0) *
            volume (Ioc (0 : ℝ) B ∩ Ioi (0 : ℝ)) := by
          rw [setLIntegral_indicator measurableSet_Ioc, lintegral_const,
            Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (max (innerLowerProb P_low Set.univ - innerLowerProb P_low ∅) 0) *
            volume (Ioc (0 : ℝ) B) :=
          mul_le_mul_right (measure_mono inter_subset_left) _
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Ioc_lt_top.ne) hdom

/-- Extended-real level-set characterization of the Choquet integral without Bochner `0`-clamping
(Proposition 4). -/
theorem erealChoquetIntegral_eq_Ioi_add_Iic {P_low : Set Z → ℝ}
    (hbdd : BddAbove (range P_low)) (f : Z → ℝ) :
    erealChoquetIntegral P_low f =
      ((∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (innerLowerProb P_low {z | t ≤ f z}) : ℝ≥0∞) : EReal) -
        ((∫⁻ t in Iic (0 : ℝ),
          ENNReal.ofReal (innerLowerProb P_low Set.univ - innerLowerProb P_low {z | t ≤ f z}) :
            ℝ≥0∞) : EReal) := by
  rw [erealChoquetIntegral, posChoquetLIntegral, negChoquetLIntegral]
  have hpos_eq :
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (innerLowerProb P_low {z | t ≤ max 0 (f z)})) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (innerLowerProb P_low {z | t ≤ f z}) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    congr 2
    ext z
    simp [ht.not_ge]
  have hneg_ae :
      ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
        ENNReal.ofReal
          (innerLowerProb P_low Set.univ - innerLowerProb P_low ({z | t ≤ max 0 (-f z)}ᶜ)) =
        ENNReal.ofReal
          (innerLowerProb P_low Set.univ - innerLowerProb P_low {z | -t ≤ f z}) := by
    let g_neg : ℝ → ℝ := fun t ↦ innerLowerProb P_low {z | -t ≤ f z}
    have hg_mono : Monotone g_neg := fun s t hst ↦
      innerLowerProb_mono hbdd fun _ (hz : -s ≤ f _) ↦ (neg_le_neg hst).trans hz
    have hcount : {t : ℝ | ¬ ContinuousAt g_neg t}.Countable :=
      hg_mono.countable_not_continuousAt
    have hae_vol : ∀ᵐ t : ℝ ∂volume, ContinuousAt g_neg t := ae_iff.2 (hcount.measure_zero volume)
    filter_upwards [ae_restrict_of_ae hae_vol, ae_restrict_mem measurableSet_Ioi] with t ht ht0
    have ht0' : 0 < t := ht0
    have hset : ({z | t ≤ max 0 (-f z)}ᶜ : Set Z) = {z | -t < f z} := by
      ext z
      simp [ht0'.not_ge, neg_lt]
    rw [hset]
    congr 2
    refine le_antisymm (innerLowerProb_mono hbdd fun _ (hz : -t < f _) ↦ le_of_lt hz) ?_
    have ht_left : Tendsto g_neg (𝓝[<] t) (𝓝 (g_neg t)) :=
      ht.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht_left ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    exact innerLowerProb_mono hbdd
      (show {z | -s ≤ f z} ⊆ {z | -t < f z} from
        fun _ (hz : -s ≤ f _) ↦ lt_of_lt_of_le (neg_lt_neg hs) hz)
  have hneg_eq :
      (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal
          (innerLowerProb P_low Set.univ - innerLowerProb P_low ({z | t ≤ max 0 (-f z)}ᶜ))) =
      ∫⁻ t in Iic (0 : ℝ),
        ENNReal.ofReal (innerLowerProb P_low Set.univ - innerLowerProb P_low {z | t ≤ f z}) := by
    rw [lintegral_congr_ae hneg_ae]
    let φ : ℝ → ℝ≥0∞ := fun t ↦
      ENNReal.ofReal (innerLowerProb P_low Set.univ - innerLowerProb P_low {z | t ≤ f z})
    have hφ_meas : Measurable φ :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.sub (antitone_innerLowerProb_level hbdd f).measurable)
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext t; simp
    have hmap : (∫⁻ u in Iic (0 : ℝ), φ u ∂Measure.map (fun t : ℝ ↦ -t) volume) =
        ∫⁻ t in (fun t : ℝ ↦ -t) ⁻¹' Iic (0 : ℝ), φ (-t) :=
      setLIntegral_map measurableSet_Iic hφ_meas (measurable_neg (G := ℝ))
    rw [Measure.map_neg_eq_self (volume : Measure ℝ), hpre,
      ← Measure.restrict_congr_set Ioi_ae_eq_Ici] at hmap
    exact hmap.symm
  rw [hpos_eq, hneg_eq]

/-- **Simplification of the Choquet integral for nonnegative measurable functions**
(Corollary 5, part 1): if `P_low` is monotone on measurable sets and `f ≥ 0`
is measurable, then `\int f \, \mathrm{d}\underline{P} = \int_0^\infty \underline{P}(\{f \geq t\})
\, \mathrm{d}t`. -/
theorem choquetIntegral_eq_Ioi_nonneg {P_low : Set Z → ℝ}
    (hmono : ∀ A B, MeasurableSet A → MeasurableSet B → A ⊆ B → P_low A ≤ P_low B)
    {f : Z → ℝ} (hf_nonneg : ∀ z, 0 ≤ f z) (hf_meas : Measurable f) :
    choquetIntegral P_low f = ∫ t in Ioi (0 : ℝ), P_low {z | t ≤ f z} := by
  rw [choquetIntegral_def]
  have hpos :
      (∫ t in Ioi (0 : ℝ), innerLowerProb P_low {z | t ≤ max 0 (f z)}) =
        ∫ t in Ioi (0 : ℝ), P_low {z | t ≤ f z} := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hset : {z | t ≤ max 0 (f z)} = {z | t ≤ f z} := by
      ext z; simp [ht.not_ge]
    rw [hset]
    exact innerLowerProb_eq_of_measurable hmono (hf_meas measurableSet_Ici)
  have hneg :
      (∫ t in Ioi (0 : ℝ),
        (innerLowerProb P_low Set.univ - innerLowerProb P_low ({z | t ≤ max 0 (-f z)}ᶜ))) = 0 := by
    have hzero : EqOn
        (fun t : ℝ ↦
          innerLowerProb P_low Set.univ - innerLowerProb P_low ({z | t ≤ max 0 (-f z)}ᶜ))
        0 (Ioi (0 : ℝ)) := by
      intro t (ht : 0 < t)
      have hset : ({z | t ≤ max 0 (-f z)}ᶜ : Set Z) = Set.univ := by
        ext z
        simp only [mem_compl_iff, mem_ofPred_eq, mem_univ, iff_true, not_le, max_lt_iff]
        exact ⟨ht, by linarith [hf_nonneg z]⟩
      dsimp only [Pi.zero_apply]
      rw [hset, sub_self]
    rw [setIntegral_congr_fun measurableSet_Ioi hzero]
    simp
  rw [hpos, hneg, sub_zero]

/-- **Strict-inequality form of the Choquet integral** (Corollary 5, part 2):
for any nonnegative measurable `f`, the upper level-set integral with `t ≤ f z` equals the one
with strict inequality `t < f z`. -/
theorem choquetIntegral_eq_Ioi_strict {P_low : Set Z → ℝ}
    (hmono : ∀ A B, MeasurableSet A → MeasurableSet B → A ⊆ B → P_low A ≤ P_low B)
    {f : Z → ℝ} (hf_nonneg : ∀ z, 0 ≤ f z) (hf_meas : Measurable f) :
    choquetIntegral P_low f = ∫ t in Ioi (0 : ℝ), P_low {z | t < f z} := by
  rw [choquetIntegral_eq_Ioi_nonneg hmono hf_nonneg hf_meas]
  have hmeas_bdd :
      BddAbove ((fun B : Set Z ↦ P_low B) '' {B : Set Z | B ⊆ Set.univ ∧ MeasurableSet B}) :=
    ⟨P_low Set.univ, by rintro _ ⟨E, ⟨_, hE⟩, rfl⟩; exact hmono E _ hE .univ (subset_univ E)⟩
  have hbdd : BddAbove (range (innerLowerProb P_low)) := ⟨P_low Set.univ, by
    rintro _ ⟨A, rfl⟩
    rw [← innerLowerProb_eq_of_measurable hmono MeasurableSet.univ, innerLowerProb_apply]
    refine csSup_le ⟨P_low ∅, ⟨∅, ⟨empty_subset A, MeasurableSet.empty⟩, rfl⟩⟩ ?_
    rintro _ ⟨B, ⟨_, hB⟩, rfl⟩
    exact le_csSup hmeas_bdd ⟨B, ⟨subset_univ B, hB⟩, rfl⟩⟩
  have hinner_id (A : Set Z) :
      innerLowerProb (innerLowerProb P_low) A = innerLowerProb P_low A := by
    rw [innerLowerProb_apply, innerLowerProb_apply]
    refine le_antisymm (csSup_le ⟨innerLowerProb P_low ∅, ⟨∅, ⟨empty_subset A, .empty⟩, rfl⟩⟩ ?_) ?_
    · rintro _ ⟨B, ⟨hBA, hB⟩, rfl⟩
      have hB_eq : (fun E : Set Z ↦ innerLowerProb P_low E) B = P_low B :=
        innerLowerProb_eq_of_measurable hmono hB
      rw [hB_eq]
      have hsub_univ :
          {E : Set Z | E ⊆ A ∧ MeasurableSet E} ⊆ {E : Set Z | E ⊆ Set.univ ∧ MeasurableSet E} :=
        fun _ h ↦ ⟨subset_univ _, h.2⟩
      exact le_csSup (hmeas_bdd.mono (image_mono hsub_univ)) ⟨B, ⟨hBA, hB⟩, rfl⟩
    · refine csSup_le ⟨P_low ∅, ⟨∅, ⟨empty_subset A, .empty⟩, rfl⟩⟩ ?_
      rintro _ ⟨B, ⟨hBA, hB⟩, rfl⟩
      have hB_eq : (fun E : Set Z ↦ P_low E) B = innerLowerProb P_low B :=
        (innerLowerProb_eq_of_measurable hmono hB).symm
      rw [hB_eq]
      exact le_csSup (hbdd.mono (image_subset_range _ _)) ⟨B, ⟨hBA, hB⟩, rfl⟩
  have hae : ∀ᵐ t : ℝ ∂volume, t ∈ Ioi (0 : ℝ) → P_low {z | t < f z} = P_low {z | t ≤ f z} := by
    filter_upwards [ae_eq_innerLowerProb_lt_of_le hbdd f] with t ht _
    have hlt : P_low {z | t < f z} = innerLowerProb (innerLowerProb P_low) {z | t < f z} := by
      rw [hinner_id]
      exact (innerLowerProb_eq_of_measurable hmono (hf_meas measurableSet_Ioi)).symm
    have hle : P_low {z | t ≤ f z} = innerLowerProb (innerLowerProb P_low) {z | t ≤ f z} := by
      rw [hinner_id]
      exact (innerLowerProb_eq_of_measurable hmono (hf_meas measurableSet_Ici)).symm
    rw [hlt, hle]
    exact ht
  exact (setIntegral_congr_ae measurableSet_Ioi hae).symm

end Choquet

end Papers.arxiv_2410_03267
