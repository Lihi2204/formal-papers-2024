module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taha El Hajji, Antti Lehikoinen, Anouar
   Belahcen, "Circulating Currents in Electric Machines: Positive Impact of The End Windings
   Length on Losses", arXiv:2411.07235 (v1), https://arxiv.org/abs/2411.07235v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.LinearAlgebra.Matrix.BlockBorder

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Core Definitions and Hybrid Circuit–FEM Model for End-Winding Circulating Currents

Foundational time-domain, geometric, combinatorial, and frequency-domain hybrid circuit–FEM
definitions and structural identities for circulating currents in parallel-connected stator
windings, formalized under standard Lean axioms from Sections 2 and 3 of El Hajji, Lehikoinen,
and Belahcen (*Circulating Currents in Electric Machines: Positive Impact of The End Windings
Length on Losses*, `arXiv:2411.07235v1`).

## Main declarations

* **Time-domain RMS currents and Kirchhoff current sharing**: `rmsCurrent`,
  `bundleRmsCurrent`, `strandRmsCurrent`, `rmsCurrent_nonneg`, `bundleRmsCurrent_nonneg`,
  `strandRmsCurrent_nonneg`, `sq_rmsCurrent_eq`, `sq_bundleRmsCurrent_eq`,
  `sq_strandRmsCurrent_eq`, `circulatingComponent`, `IsKirchhoffCurrentSharing`,
  `sum_circulatingComponent_eq_zero`, `sum_strandRmsCurrent_sq`,
  `sum_strandRmsCurrent_sq_of_intervalIntegrable`,
  `bundleRmsCurrent_sq_div_le_sum_strandRmsCurrent_sq`.
* **Circulating-current occurrence predicates**: `HasCirculatingCurrents`,
  `NoCirculatingCurrents`, `not_hasCirculatingCurrents_iff`, `not_noCirculatingCurrents_iff`,
  `noCirculatingCurrents_iff_circulatingComponent_eq_zero`,
  `hasCirculatingCurrents_iff_exists_circulatingComponent_ne_zero`,
  `rmsCurrent_circulatingComponent_eq_zero`, `sum_strandRmsCurrent_sq_of_noCirculatingCurrents`.
* **Coil geometry and end-winding ratio**: `coilTurnLength`, `endWindingRatio`,
  `endWindingRatio_eq_one_add`, `endWindingRatio_zero_lEW`, `one_le_endWindingRatio`,
  `endWindingRatio_pos`, `endWindingRatio_strictMono_lEW`.
* **Stator winding combinatorics and strand impedance scaling**: `strandsInHand`,
  `slotsPerPolePerPhase`, `strandImpedance`, `activeStrandImpedance`,
  `strandImpedance_re`, `strandImpedance_im`, `activeStrandImpedance_re`,
  `activeStrandImpedance_im`, `strandImpedance_eq_mul_active`,
  `activeStrandImpedance_eq_inv_mul_strandImpedance`,
  `activeStrandImpedance_ne_zero_of_pos_res`, `strandImpedance_ne_zero_of_pos_res`.
* **Hybrid circuit–FEM matrices and multi-harmonic block system**: `allOnesMatrix`,
  `potentialDiffVec`, `IsWindingMatrix`, `slotResistanceMatrix`, `slotResistanceMatrix_isSymm`,
  `slotResistanceMatrix_posSemidef`, `slotResistanceMatrix_posDef`, `slotInductanceMatrix`,
  `slotInductanceMatrix_isSymm`, `slotExternalFlux`, `slotPhaseResistance`,
  `slotPhaseResistance_isSymm`, `slotPhaseResistance_posSemidef`, `slotPhaseInductance`,
  `slotPhaseInductance_isSymm`, `slotPhaseFlux`, `phaseResistanceMatrix`,
  `phaseResistanceMatrix_isSymm`, `phaseResistanceMatrix_posSemidef`,
  `phaseInductanceMatrix`, `phaseInductanceMatrix_isSymm`, `phaseExternalFlux`,
  `phaseImpedanceMatrix`, `phaseImpedanceMatrix_isSymm`, `harmonicSystemMatrix`,
  `harmonicSystemMatrix_isSymm_iff`, `harmonicUnknownVec`, `harmonicRhsVec`,
  `harmonicSystem_mulVec_eq_iff`, `hybridSystemMatrix`, `hybridSystemMatrix_mulVec`,
  `hybridUnknownVec`, `hybridRhsVec`, `hybridSystem_mulVec_eq_iff`.

## Source correspondence

Corresponds to `Doc_CC_EW.tex` (`arXiv:2411.07235v1`), Sections 2–3
(and the geometric identity at the start of Section 4):

* Section 2, `\label{RMSexpression1}` and `\label{RMSexpression2}` (and Figure `\ref{CC_EW}`):
  `rmsCurrent`, `bundleRmsCurrent`, `strandRmsCurrent`, `circulatingComponent`,
  `IsKirchhoffCurrentSharing`, `sum_circulatingComponent_eq_zero`, `sum_strandRmsCurrent_sq`,
  `bundleRmsCurrent_sq_div_le_sum_strandRmsCurrent_sq`.
* Section 2, `\label{equ_alpha}` (and Figure `\ref{alpha}`), plus Section 4 identity
  $\alpha_w = 1 + l_{EW} / l_{active}$: `coilTurnLength`, `endWindingRatio`,
  `endWindingRatio_eq_one_add`, `one_le_endWindingRatio`, `endWindingRatio_pos`,
  `endWindingRatio_strictMono_lEW`.
* Section 2, winding counts and strand self-impedances $N_{sh}$, $SPP$, $Z_{strd,k}$, and
  $Z_{strd,act,k}$: `strandsInHand`, `slotsPerPolePerPhase`, `strandImpedance`,
  `activeStrandImpedance`, `strandImpedance_eq_mul_active`,
  `activeStrandImpedance_eq_inv_mul_strandImpedance`, `activeStrandImpedance_ne_zero_of_pos_res`.
* Section 2, slot and phase matrices/vectors $\mathbf{J}_{n,m}$, $\mathbf{\Delta}\varphi$,
  $\mathbf{M}_{A-i}$, $\mathbf{R}_i$, $\mathbf{L}_i$, $\mathbf{\phi}_i$,
  $\mathbf{R}_{A-i}$, $\mathbf{L}_{A-i}$, $\mathbf{\phi}_{A-i}$, $\mathbf{R}_A$,
  $\mathbf{L}_A$, $\mathbf{\phi}_A$, $\mathbf{Z}_{A,k}$: `allOnesMatrix`, `potentialDiffVec`,
  `IsWindingMatrix`, `slotResistanceMatrix`, `slotInductanceMatrix`, `slotExternalFlux`,
  `slotPhaseResistance`, `slotPhaseInductance`, `slotPhaseFlux`, `phaseResistanceMatrix`,
  `phaseInductanceMatrix`, `phaseExternalFlux`, `phaseImpedanceMatrix`.
* Section 2, `\label{Xk}` and system matrices $\mathbf{A}_k, \mathbf{X}_k, \mathbf{B}_k,
  \mathbf{A}, \mathbf{X}, \mathbf{B}$, and Section 3, `\label{HM}` ($\mathbf{A} \cdot
  \mathbf{X} = \mathbf{B}$): `harmonicSystemMatrix`, `harmonicUnknownVec`, `harmonicRhsVec`,
  `harmonicSystem_mulVec_eq_iff`, `hybridSystemMatrix`, `hybridUnknownVec`, `hybridRhsVec`,
  `hybridSystem_mulVec_eq_iff`.
* Section 3, Definitions 1 and 2:
  `HasCirculatingCurrents`, `NoCirculatingCurrents`, `not_hasCirculatingCurrents_iff`,
  `not_noCirculatingCurrents_iff`.

## Formalization Notes

In `arXiv:2411.07235v1`, Section 2 lists the external flux vectors $\mathbf{\phi}_{A-i}$,
$\mathbf{\phi}_A$, and $\mathbf{\phi}_{A,k}$ as belonging to $\mathbb{R}^{Nsh \times Nsh}$
rather than column vectors of length $Nsh$, and writes $\mathbb{R}$ for the scalar field of the
complex harmonic quantities $\mathbf{Z}_{A,k}$, $\mathbf{A}_k$, $\mathbf{X}_k$, and
$\mathbf{B}_k$. Here `slotPhaseFlux`, `phaseExternalFlux`, and the harmonic/hybrid system vectors
and matrices use length-`Nsh` vectors and complex entries `ℂ` consistent with the matrix-vector
products in Sections 2–4.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2411_07235

/-! ### 1. Time-Domain RMS Currents and Kirchhoff Current Sharing -/

section RmsCurrents

/-- Root-mean-square (RMS) value of a real-valued current waveform over `[0, T]`. -/
def rmsCurrent (T : ℝ) (I : ℝ → ℝ) : ℝ :=
  Real.sqrt ((1 / T) * ∫ t in (0 : ℝ)..T, (I t) ^ 2)

/-- Definitional equation for `rmsCurrent`. -/
theorem rmsCurrent_def (T : ℝ) (I : ℝ → ℝ) :
    rmsCurrent T I = Real.sqrt ((1 / T) * ∫ t in (0 : ℝ)..T, (I t) ^ 2) := rfl

/-- RMS value of the total current flowing in the phase bundle over `[0, T]`. -/
def bundleRmsCurrent (T : ℝ) (Ibundle : ℝ → ℝ) : ℝ :=
  rmsCurrent T Ibundle

/-- Definitional equation for `bundleRmsCurrent`. -/
theorem bundleRmsCurrent_def (T : ℝ) (Ibundle : ℝ → ℝ) :
    bundleRmsCurrent T Ibundle = rmsCurrent T Ibundle := rfl

/-- RMS value of the instantaneous current in parallel strand `i` over `[0, T]`. -/
def strandRmsCurrent (T : ℝ) {Nsh : ℕ} (I : Fin Nsh → ℝ → ℝ) (i : Fin Nsh) : ℝ :=
  rmsCurrent T (I i)

/-- Definitional equation for `strandRmsCurrent`. -/
theorem strandRmsCurrent_def (T : ℝ) {Nsh : ℕ} (I : Fin Nsh → ℝ → ℝ) (i : Fin Nsh) :
    strandRmsCurrent T I i = rmsCurrent T (I i) := rfl

/-- Any RMS current is nonnegative. -/
theorem rmsCurrent_nonneg (T : ℝ) (I : ℝ → ℝ) : 0 ≤ rmsCurrent T I :=
  Real.sqrt_nonneg _

/-- Any bundle RMS current is nonnegative. -/
theorem bundleRmsCurrent_nonneg (T : ℝ) (Ibundle : ℝ → ℝ) : 0 ≤ bundleRmsCurrent T Ibundle :=
  rmsCurrent_nonneg T Ibundle

/-- Any strand RMS current is nonnegative. -/
theorem strandRmsCurrent_nonneg (T : ℝ) {Nsh : ℕ} (I : Fin Nsh → ℝ → ℝ) (i : Fin Nsh) :
    0 ≤ strandRmsCurrent T I i :=
  rmsCurrent_nonneg T (I i)

/-- Square of the RMS current over a nonnegative fundamental period `T`. -/
theorem sq_rmsCurrent_eq {T : ℝ} (hT : 0 ≤ T) (I : ℝ → ℝ) :
    (rmsCurrent T I) ^ 2 = (1 / T) * ∫ t in (0 : ℝ)..T, (I t) ^ 2 := by
  rw [rmsCurrent_def, Real.sq_sqrt]
  exact mul_nonneg (one_div_nonneg.mpr hT)
    (intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg (I t))

/-- Square of the bundle RMS current over a nonnegative fundamental period `T`. -/
theorem sq_bundleRmsCurrent_eq {T : ℝ} (hT : 0 ≤ T) (Ibundle : ℝ → ℝ) :
    (bundleRmsCurrent T Ibundle) ^ 2 = (1 / T) * ∫ t in (0 : ℝ)..T, (Ibundle t) ^ 2 :=
  sq_rmsCurrent_eq hT Ibundle

/-- Square of the strand RMS current over a nonnegative fundamental period `T`. -/
theorem sq_strandRmsCurrent_eq {T : ℝ} (hT : 0 ≤ T) {Nsh : ℕ} (I : Fin Nsh → ℝ → ℝ)
    (i : Fin Nsh) :
    (strandRmsCurrent T I i) ^ 2 = (1 / T) * ∫ t in (0 : ℝ)..T, (I i t) ^ 2 :=
  sq_rmsCurrent_eq hT (I i)

/-- Instantaneous circulating current component in strand `i`, defined as the deviation of the
strand current from uniform sharing `Ibundle t / Nsh`. -/
def circulatingComponent (Nsh : ℕ) (Ibundle : ℝ → ℝ) (I : Fin Nsh → ℝ → ℝ)
    (i : Fin Nsh) (t : ℝ) : ℝ :=
  I i t - Ibundle t / (Nsh : ℝ)

/-- Definitional equation for `circulatingComponent`. -/
theorem circulatingComponent_def (Nsh : ℕ) (Ibundle : ℝ → ℝ) (I : Fin Nsh → ℝ → ℝ)
    (i : Fin Nsh) (t : ℝ) :
    circulatingComponent Nsh Ibundle I i t = I i t - Ibundle t / (Nsh : ℝ) := rfl

/-- Kirchhoff current-sharing relation on `[0, T]`: the instantaneous strand currents sum to the
total bundle current at every time `t ∈ [0, T]`. -/
def IsKirchhoffCurrentSharing (T : ℝ) {Nsh : ℕ} (Ibundle : ℝ → ℝ)
    (I : Fin Nsh → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∑ i : Fin Nsh, I i t = Ibundle t

/-- Definitional equivalence for `IsKirchhoffCurrentSharing`. -/
theorem isKirchhoffCurrentSharing_def (T : ℝ) {Nsh : ℕ} (Ibundle : ℝ → ℝ)
    (I : Fin Nsh → ℝ → ℝ) :
    IsKirchhoffCurrentSharing T Ibundle I ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∑ i : Fin Nsh, I i t = Ibundle t := Iff.rfl

/-- Under Kirchhoff current sharing with `Nsh ≠ 0`, the instantaneous circulating components
across all `Nsh` strands sum to zero at every `t ∈ [0, T]`. -/
theorem sum_circulatingComponent_eq_zero {T : ℝ} {Nsh : ℕ} {Ibundle : ℝ → ℝ}
    {I : Fin Nsh → ℝ → ℝ} (hN : Nsh ≠ 0) (hkcl : IsKirchhoffCurrentSharing T Ibundle I)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∑ i : Fin Nsh, circulatingComponent Nsh Ibundle I i t = 0 := by
  have hN_real : (Nsh : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [circulatingComponent_def, Finset.sum_sub_distrib, hkcl t ht, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_real]
  ring

/-- Time-domain Pythagorean RMS identity: the sum of squared strand RMS currents decomposes into
the uniform-sharing contribution `(bundleRmsCurrent T Ibundle) ^ 2 / Nsh` plus the sum of squared
RMS circulating components. -/
theorem sum_strandRmsCurrent_sq {T : ℝ} {Nsh : ℕ} {Ibundle : ℝ → ℝ}
    {I : Fin Nsh → ℝ → ℝ} (hT : 0 < T) (hN : Nsh ≠ 0)
    (hkcl : IsKirchhoffCurrentSharing T Ibundle I)
    (hI : ∀ i, MeasureTheory.MemLp (I i) 2 (MeasureTheory.volume.restrict (Set.Ioc 0 T))) :
    ∑ i : Fin Nsh, (strandRmsCurrent T I i) ^ 2 =
      (bundleRmsCurrent T Ibundle) ^ 2 / (Nsh : ℝ) +
        ∑ i : Fin Nsh, (rmsCurrent T (circulatingComponent Nsh Ibundle I i)) ^ 2 := by
  have hIb : MeasureTheory.MemLp Ibundle 2 (MeasureTheory.volume.restrict (Set.Ioc 0 T)) := by
    have hsum : MeasureTheory.MemLp (fun t ↦ ∑ i : Fin Nsh, I i t) 2
        (MeasureTheory.volume.restrict (Set.Ioc 0 T)) :=
      MeasureTheory.memLp_finsetSum Finset.univ fun i _ ↦ hI i
    have hae : (fun t ↦ ∑ i : Fin Nsh, I i t) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 T)]
        Ibundle := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun t ht ↦ hkcl t (Set.Ioc_subset_Icc_self ht)
    exact hsum.ae_eq hae
  have hδ : ∀ i : Fin Nsh, MeasureTheory.MemLp (circulatingComponent Nsh Ibundle I i) 2
      (MeasureTheory.volume.restrict (Set.Ioc 0 T)) := by
    intro i
    have hdiv : MeasureTheory.MemLp (fun t ↦ Ibundle t / (Nsh : ℝ)) 2
        (MeasureTheory.volume.restrict (Set.Ioc 0 T)) := by
      simpa only [div_eq_mul_inv] using hIb.mul_const (Nsh : ℝ)⁻¹
    exact (hI i).sub hdiv
  have hIb_int : IntervalIntegrable (fun t ↦ (Ibundle t) ^ 2) MeasureTheory.volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hIb.integrable_sq
  have hI_int : ∀ i, IntervalIntegrable (fun t ↦ (I i t) ^ 2) MeasureTheory.volume 0 T :=
    fun i ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (hI i).integrable_sq
  have hδ_int : ∀ i,
      IntervalIntegrable (fun t ↦ (circulatingComponent Nsh Ibundle I i t) ^ 2)
        MeasureTheory.volume 0 T :=
    fun i ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (hδ i).integrable_sq
  have hpt : Set.EqOn (fun t ↦ ∑ i : Fin Nsh, (I i t) ^ 2)
      (fun t ↦ (Ibundle t) ^ 2 / (Nsh : ℝ) +
        ∑ i : Fin Nsh, (circulatingComponent Nsh Ibundle I i t) ^ 2) (Set.Icc 0 T) := by
    intro t ht
    have hN_real : (Nsh : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hsum0 : ∑ i : Fin Nsh, circulatingComponent Nsh Ibundle I i t = 0 :=
      sum_circulatingComponent_eq_zero hN hkcl ht
    have hrew : ∀ i : Fin Nsh,
        (I i t) ^ 2 = (Ibundle t / (Nsh : ℝ)) ^ 2 +
          2 * (Ibundle t / (Nsh : ℝ)) * circulatingComponent Nsh Ibundle I i t +
          (circulatingComponent Nsh Ibundle I i t) ^ 2 := by
      intro i
      simp only [circulatingComponent]
      ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hsum0, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_real]
  have hint_eq : ∫ t in (0 : ℝ)..T, ∑ i : Fin Nsh, (I i t) ^ 2 =
      ∫ t in (0 : ℝ)..T, ((Ibundle t) ^ 2 / (Nsh : ℝ) +
        ∑ i : Fin Nsh, (circulatingComponent Nsh Ibundle I i t) ^ 2) :=
    intervalIntegral.integral_congr (Set.uIcc_of_le hT.le ▸ hpt)
  have hsum_δ_int : IntervalIntegrable
      (fun t ↦ ∑ i : Fin Nsh, (circulatingComponent Nsh Ibundle I i t) ^ 2)
      MeasureTheory.volume 0 T := by
    convert IntervalIntegrable.sum Finset.univ fun i _ ↦ hδ_int i using 1
    ext t
    simp
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ hI_int i),
    intervalIntegral.integral_add (hIb_int.div_const _) hsum_δ_int,
    intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum (fun i _ ↦ hδ_int i)] at hint_eq
  simp_rw [sq_strandRmsCurrent_eq hT.le, sq_bundleRmsCurrent_eq hT.le, sq_rmsCurrent_eq hT.le]
  have hmul := congrArg ((1 / T) * ·) hint_eq
  simpa only [Finset.mul_sum, mul_add, mul_div_assoc] using hmul

/-- Variant of `sum_strandRmsCurrent_sq` assuming interval integrability of the squared strand
currents together with `AEStronglyMeasurable` on `(0, T]`. -/
theorem sum_strandRmsCurrent_sq_of_intervalIntegrable {T : ℝ} {Nsh : ℕ} {Ibundle : ℝ → ℝ}
    {I : Fin Nsh → ℝ → ℝ} (hT : 0 < T) (hN : Nsh ≠ 0)
    (hkcl : IsKirchhoffCurrentSharing T Ibundle I)
    (hI_meas : ∀ i, MeasureTheory.AEStronglyMeasurable (I i)
      (MeasureTheory.volume.restrict (Set.Ioc 0 T)))
    (hI_int : ∀ i, IntervalIntegrable (fun t ↦ (I i t) ^ 2) MeasureTheory.volume 0 T) :
    ∑ i : Fin Nsh, (strandRmsCurrent T I i) ^ 2 =
      (bundleRmsCurrent T Ibundle) ^ 2 / (Nsh : ℝ) +
        ∑ i : Fin Nsh, (rmsCurrent T (circulatingComponent Nsh Ibundle I i)) ^ 2 := by
  refine sum_strandRmsCurrent_sq hT hN hkcl fun i ↦ ?_
  exact (MeasureTheory.memLp_two_iff_integrable_sq (hI_meas i)).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hI_int i))

/-- Uneven current sharing never decreases the sum of squared strand RMS currents below the
uniform-sharing lower bound `(bundleRmsCurrent T Ibundle) ^ 2 / Nsh`. -/
theorem bundleRmsCurrent_sq_div_le_sum_strandRmsCurrent_sq {T : ℝ} {Nsh : ℕ}
    {Ibundle : ℝ → ℝ} {I : Fin Nsh → ℝ → ℝ} (hT : 0 < T)
    (hkcl : IsKirchhoffCurrentSharing T Ibundle I)
    (hI : ∀ i, MeasureTheory.MemLp (I i) 2 (MeasureTheory.volume.restrict (Set.Ioc 0 T))) :
    (bundleRmsCurrent T Ibundle) ^ 2 / (Nsh : ℝ) ≤
      ∑ i : Fin Nsh, (strandRmsCurrent T I i) ^ 2 := by
  by_cases hN : Nsh = 0
  · subst hN
    simp
  · rw [sum_strandRmsCurrent_sq hT hN hkcl hI]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

end RmsCurrents

/-! ### 2. Circulating Currents Occurrence Predicates -/

section CirculatingPredicates

/-- Circulating currents occur between `Nsh` parallel-connected strands over `[0, T]` when at
least one strand deviates from uniform sharing `Ibundle t / Nsh` at some instant `t ∈ [0, T]`. -/
def HasCirculatingCurrents (T : ℝ) {Nsh : ℕ} (Ibundle : ℝ → ℝ)
    (I : Fin Nsh → ℝ → ℝ) : Prop :=
  ∃ i : Fin Nsh, ∃ t ∈ Set.Icc (0 : ℝ) T, I i t ≠ Ibundle t / (Nsh : ℝ)

/-- Definitional equivalence for `HasCirculatingCurrents`. -/
theorem hasCirculatingCurrents_def (T : ℝ) {Nsh : ℕ} (Ibundle : ℝ → ℝ)
    (I : Fin Nsh → ℝ → ℝ) :
    HasCirculatingCurrents T Ibundle I ↔
      ∃ i : Fin Nsh, ∃ t ∈ Set.Icc (0 : ℝ) T, I i t ≠ Ibundle t / (Nsh : ℝ) := Iff.rfl

/-- No circulating currents occur between `Nsh` parallel-connected strands over `[0, T]` when
every strand carries `Ibundle t / Nsh` at every instant `t ∈ [0, T]`. -/
def NoCirculatingCurrents (T : ℝ) {Nsh : ℕ} (Ibundle : ℝ → ℝ)
    (I : Fin Nsh → ℝ → ℝ) : Prop :=
  ∀ i : Fin Nsh, ∀ t ∈ Set.Icc (0 : ℝ) T, I i t = Ibundle t / (Nsh : ℝ)

/-- Definitional equivalence for `NoCirculatingCurrents`. -/
theorem noCirculatingCurrents_def (T : ℝ) {Nsh : ℕ} (Ibundle : ℝ → ℝ)
    (I : Fin Nsh → ℝ → ℝ) :
    NoCirculatingCurrents T Ibundle I ↔
      ∀ i : Fin Nsh, ∀ t ∈ Set.Icc (0 : ℝ) T, I i t = Ibundle t / (Nsh : ℝ) := Iff.rfl

/-- Negation of `HasCirculatingCurrents` is equivalent to `NoCirculatingCurrents`. -/
theorem not_hasCirculatingCurrents_iff (T : ℝ) {Nsh : ℕ} (Ibundle : ℝ → ℝ)
    (I : Fin Nsh → ℝ → ℝ) :
    ¬ HasCirculatingCurrents T Ibundle I ↔ NoCirculatingCurrents T Ibundle I := by
  simp [HasCirculatingCurrents, NoCirculatingCurrents]

/-- Negation of `NoCirculatingCurrents` is equivalent to `HasCirculatingCurrents`. -/
theorem not_noCirculatingCurrents_iff (T : ℝ) {Nsh : ℕ} (Ibundle : ℝ → ℝ)
    (I : Fin Nsh → ℝ → ℝ) :
    ¬ NoCirculatingCurrents T Ibundle I ↔ HasCirculatingCurrents T Ibundle I := by
  rw [← not_hasCirculatingCurrents_iff, not_not]

/-- `NoCirculatingCurrents` holds iff every strand's circulating component vanishes on `[0, T]`. -/
theorem noCirculatingCurrents_iff_circulatingComponent_eq_zero (T : ℝ) {Nsh : ℕ}
    (Ibundle : ℝ → ℝ) (I : Fin Nsh → ℝ → ℝ) :
    NoCirculatingCurrents T Ibundle I ↔
      ∀ i : Fin Nsh, ∀ t ∈ Set.Icc (0 : ℝ) T, circulatingComponent Nsh Ibundle I i t = 0 := by
  simp [NoCirculatingCurrents, circulatingComponent, sub_eq_zero]

/-- `HasCirculatingCurrents` holds iff some strand's circulating component is nonzero on
`[0, T]`. -/
theorem hasCirculatingCurrents_iff_exists_circulatingComponent_ne_zero (T : ℝ) {Nsh : ℕ}
    (Ibundle : ℝ → ℝ) (I : Fin Nsh → ℝ → ℝ) :
    HasCirculatingCurrents T Ibundle I ↔
      ∃ i : Fin Nsh, ∃ t ∈ Set.Icc (0 : ℝ) T, circulatingComponent Nsh Ibundle I i t ≠ 0 := by
  simp [HasCirculatingCurrents, circulatingComponent, sub_ne_zero]

/-- When no circulating currents occur over `[0, T]` (`0 ≤ T`), the RMS circulating component
of every strand is zero. -/
theorem rmsCurrent_circulatingComponent_eq_zero {T : ℝ} (hT : 0 ≤ T) {Nsh : ℕ}
    {Ibundle : ℝ → ℝ} {I : Fin Nsh → ℝ → ℝ} (hno : NoCirculatingCurrents T Ibundle I)
    (i : Fin Nsh) :
    rmsCurrent T (circulatingComponent Nsh Ibundle I i) = 0 := by
  have hzero : Set.EqOn (fun t ↦ (circulatingComponent Nsh Ibundle I i t) ^ 2)
      (fun _ ↦ 0) (Set.Icc 0 T) := by
    intro t ht
    dsimp only
    rw [(noCirculatingCurrents_iff_circulatingComponent_eq_zero T Ibundle I).mp hno i t ht]
    ring
  rw [rmsCurrent_def, intervalIntegral.integral_congr (Set.uIcc_of_le hT ▸ hzero),
    intervalIntegral.integral_zero, mul_zero, Real.sqrt_zero]

/-- When no circulating currents occur over `[0, T]` (`0 ≤ T`) and `Nsh ≠ 0`, the sum of squared
strand RMS currents equals `(bundleRmsCurrent T Ibundle) ^ 2 / Nsh`. -/
theorem sum_strandRmsCurrent_sq_of_noCirculatingCurrents {T : ℝ} (hT : 0 ≤ T) {Nsh : ℕ}
    (hN : Nsh ≠ 0) {Ibundle : ℝ → ℝ} {I : Fin Nsh → ℝ → ℝ}
    (hno : NoCirculatingCurrents T Ibundle I) :
    ∑ i : Fin Nsh, (strandRmsCurrent T I i) ^ 2 =
      (bundleRmsCurrent T Ibundle) ^ 2 / (Nsh : ℝ) := by
  have hN_real : (Nsh : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hstrand : ∀ i : Fin Nsh,
      (strandRmsCurrent T I i) ^ 2 = (bundleRmsCurrent T Ibundle) ^ 2 / (Nsh : ℝ) ^ 2 := by
    intro i
    have hpt : Set.EqOn (fun t ↦ (I i t) ^ 2)
        (fun t ↦ (Ibundle t) ^ 2 / (Nsh : ℝ) ^ 2) (Set.Icc 0 T) := by
      intro t ht
      dsimp only
      rw [hno i t ht, div_pow]
    rw [sq_strandRmsCurrent_eq hT, sq_bundleRmsCurrent_eq hT,
      intervalIntegral.integral_congr (Set.uIcc_of_le hT ▸ hpt),
      intervalIntegral.integral_div]
    ring
  simp_rw [hstrand, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_real]

end CirculatingPredicates

/-! ### 3. Coil Geometry and End-Winding Ratio -/

section CoilGeometry

/-- Total length `2 * (lActive + lEW)` of one coil turn having active core length `lActive` and
single-side end-winding overhang length `lEW`. -/
def coilTurnLength (lActive lEW : ℝ) : ℝ :=
  2 * (lActive + lEW)

/-- Definitional equation for `coilTurnLength`. -/
theorem coilTurnLength_def (lActive lEW : ℝ) :
    coilTurnLength lActive lEW = 2 * (lActive + lEW) := rfl

/-- End-winding ratio `α_w = l_coil / (2 * l_active)` measuring the ratio of half a coil turn
length to the active core length. -/
def endWindingRatio (lActive lEW : ℝ) : ℝ :=
  coilTurnLength lActive lEW / (2 * lActive)

/-- Definitional equation for `endWindingRatio`. -/
theorem endWindingRatio_def (lActive lEW : ℝ) :
    endWindingRatio lActive lEW = coilTurnLength lActive lEW / (2 * lActive) := rfl

/-- Simplified form `endWindingRatio lActive lEW = 1 + lEW / lActive` for nonzero `lActive`. -/
theorem endWindingRatio_eq_one_add {lActive : ℝ} (hl : lActive ≠ 0) (lEW : ℝ) :
    endWindingRatio lActive lEW = 1 + lEW / lActive := by
  rw [endWindingRatio_def, coilTurnLength_def]
  field_simp [hl]

/-- When end windings are neglected (`lEW = 0`) and `lActive ≠ 0`, `endWindingRatio` is `1`. -/
theorem endWindingRatio_zero_lEW {lActive : ℝ} (hl : lActive ≠ 0) :
    endWindingRatio lActive 0 = 1 := by
  simp [endWindingRatio_eq_one_add hl]

/-- For `0 < lActive` and `0 ≤ lEW`, the end-winding ratio satisfies `1 ≤ endWindingRatio`. -/
theorem one_le_endWindingRatio {lActive lEW : ℝ} (hla : 0 < lActive) (hlew : 0 ≤ lEW) :
    1 ≤ endWindingRatio lActive lEW := by
  rw [endWindingRatio_eq_one_add hla.ne']
  exact le_add_of_nonneg_right (div_nonneg hlew hla.le)

/-- For `0 < lActive` and `0 ≤ lEW`, the end-winding ratio is strictly positive. -/
theorem endWindingRatio_pos {lActive lEW : ℝ} (hla : 0 < lActive) (hlew : 0 ≤ lEW) :
    0 < endWindingRatio lActive lEW :=
  lt_of_lt_of_le zero_lt_one (one_le_endWindingRatio hla hlew)

/-- For fixed `0 < lActive`, `endWindingRatio lActive` is strictly increasing in `lEW`. -/
theorem endWindingRatio_strictMono_lEW {lActive : ℝ} (hla : 0 < lActive) :
    StrictMono (endWindingRatio lActive) := by
  intro a b hab
  rw [endWindingRatio_eq_one_add hla.ne', endWindingRatio_eq_one_add hla.ne']
  linarith [div_lt_div_of_pos_right hab hla]

end CoilGeometry

/-! ### 4. Stator Winding Combinatorics and Strand Impedance Scaling -/

section StrandImpedance

/-- Total number of parallel strands in hand per phase, `N_sh = N_{p-s} * N_{sh,A,i}`. -/
def strandsInHand (nParallelSlots strandsPerSlot : ℕ) : ℕ :=
  nParallelSlots * strandsPerSlot

/-- Definitional equation for `strandsInHand`. -/
theorem strandsInHand_def (nParallelSlots strandsPerSlot : ℕ) :
    strandsInHand nParallelSlots strandsPerSlot = nParallelSlots * strandsPerSlot := rfl

/-- Number of stator slots per pole and per phase, `SPP = N_slots / (m * p)`. -/
def slotsPerPolePerPhase (nSlots nPhases nPoles : ℕ) : ℕ :=
  nSlots / (nPhases * nPoles)

/-- Definitional equation for `slotsPerPolePerPhase`. -/
theorem slotsPerPolePerPhase_def (nSlots nPhases nPoles : ℕ) :
    slotsPerPolePerPhase nSlots nPhases nPoles = nSlots / (nPhases * nPoles) := rfl

/-- Total self-impedance `R_strd + j * k * ω * L_strd` of a single strand at harmonic order `k`
and fundamental electrical angular frequency `ω`. -/
def strandImpedance (Rstrd Lstrd ω : ℝ) (k : ℕ) : ℂ :=
  (Rstrd : ℂ) + Complex.I * (k : ℂ) * (ω : ℂ) * (Lstrd : ℂ)

/-- Definitional equation for `strandImpedance`. -/
theorem strandImpedance_def (Rstrd Lstrd ω : ℝ) (k : ℕ) :
    strandImpedance Rstrd Lstrd ω k =
      (Rstrd : ℂ) + Complex.I * (k : ℂ) * (ω : ℂ) * (Lstrd : ℂ) := rfl

/-- Active-part self-impedance `R_{strd,act} + j * k * ω * L_{strd,act}` of a single strand
considering only the active core length. -/
def activeStrandImpedance (RstrdAct LstrdAct ω : ℝ) (k : ℕ) : ℂ :=
  (RstrdAct : ℂ) + Complex.I * (k : ℂ) * (ω : ℂ) * (LstrdAct : ℂ)

/-- Definitional equation for `activeStrandImpedance`. -/
theorem activeStrandImpedance_def (RstrdAct LstrdAct ω : ℝ) (k : ℕ) :
    activeStrandImpedance RstrdAct LstrdAct ω k =
      (RstrdAct : ℂ) + Complex.I * (k : ℂ) * (ω : ℂ) * (LstrdAct : ℂ) := rfl

/-- Real part of `strandImpedance`. -/
@[simp] theorem strandImpedance_re (Rstrd Lstrd ω : ℝ) (k : ℕ) :
    (strandImpedance Rstrd Lstrd ω k).re = Rstrd := by
  simp [strandImpedance_def]

/-- Imaginary part of `strandImpedance`. -/
@[simp] theorem strandImpedance_im (Rstrd Lstrd ω : ℝ) (k : ℕ) :
    (strandImpedance Rstrd Lstrd ω k).im = (k : ℝ) * ω * Lstrd := by
  simp [strandImpedance_def, mul_assoc]

/-- Real part of `activeStrandImpedance`. -/
@[simp] theorem activeStrandImpedance_re (RstrdAct LstrdAct ω : ℝ) (k : ℕ) :
    (activeStrandImpedance RstrdAct LstrdAct ω k).re = RstrdAct := by
  simp [activeStrandImpedance_def]

/-- Imaginary part of `activeStrandImpedance`. -/
@[simp] theorem activeStrandImpedance_im (RstrdAct LstrdAct ω : ℝ) (k : ℕ) :
    (activeStrandImpedance RstrdAct LstrdAct ω k).im = (k : ℝ) * ω * LstrdAct := by
  simp [activeStrandImpedance_def, mul_assoc]

/-- Scaling relation `Z_{strd,k} = α_w * Z_{strd,act,k}` when `R_strd = α_w * R_{strd,act}` and
`L_strd = α_w * L_{strd,act}`. -/
theorem strandImpedance_eq_mul_active {αw Rstrd RstrdAct Lstrd LstrdAct : ℝ}
    (hR : Rstrd = αw * RstrdAct) (hL : Lstrd = αw * LstrdAct) (ω : ℝ) (k : ℕ) :
    strandImpedance Rstrd Lstrd ω k = (αw : ℂ) * activeStrandImpedance RstrdAct LstrdAct ω k := by
  simp only [strandImpedance_def, activeStrandImpedance_def, hR, hL, Complex.ofReal_mul]
  ring

/-- Inverse scaling relation `Z_{strd,act,k} = α_w⁻¹ * Z_{strd,k}` for `α_w ≠ 0`. -/
theorem activeStrandImpedance_eq_inv_mul_strandImpedance {αw Rstrd RstrdAct Lstrd LstrdAct : ℝ}
    (hα : αw ≠ 0) (hR : Rstrd = αw * RstrdAct) (hL : Lstrd = αw * LstrdAct) (ω : ℝ) (k : ℕ) :
    activeStrandImpedance RstrdAct LstrdAct ω k =
      (αw : ℂ)⁻¹ * strandImpedance Rstrd Lstrd ω k := by
  rw [strandImpedance_eq_mul_active hR hL ω k, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hα)]

/-- Active-part strand impedance is nonzero whenever the active strand resistance is positive. -/
theorem activeStrandImpedance_ne_zero_of_pos_res {RstrdAct : ℝ} (hR : 0 < RstrdAct)
    (LstrdAct ω : ℝ) (k : ℕ) :
    activeStrandImpedance RstrdAct LstrdAct ω k ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [activeStrandImpedance_re, Complex.zero_re] at hre
  linarith

/-- Total strand impedance is nonzero whenever the strand resistance is positive. -/
theorem strandImpedance_ne_zero_of_pos_res {Rstrd : ℝ} (hR : 0 < Rstrd)
    (Lstrd ω : ℝ) (k : ℕ) :
    strandImpedance Rstrd Lstrd ω k ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [strandImpedance_re, Complex.zero_re] at hre
  linarith

end StrandImpedance

/-! ### 5. Hybrid Circuit–FEM Matrix Model -/

section HybridModel

/-- All-ones matrix `J_{n,m}` of size `n × m`. -/
def allOnesMatrix (n m : ℕ) (R : Type*) [One R] : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional equation for `allOnesMatrix`. -/
theorem allOnesMatrix_def (n m : ℕ) (R : Type*) [One R] :
    allOnesMatrix n m R = Matrix.of fun _ _ ↦ 1 := rfl

/-- Entry evaluation for `allOnesMatrix`. -/
@[simp, grind =] theorem allOnesMatrix_apply (n m : ℕ) (R : Type*) [One R] (i : Fin n)
    (j : Fin m) :
    allOnesMatrix n m R i j = 1 := rfl

/-- Potential difference vector `Δφ * [1, ..., 1]ᵀ` across `Nsh` parallel-connected strands. -/
def potentialDiffVec (Nsh : ℕ) (Δφ : ℂ) : Fin Nsh → ℂ :=
  fun _ ↦ Δφ

/-- Definitional equation for `potentialDiffVec`. -/
theorem potentialDiffVec_def (Nsh : ℕ) (Δφ : ℂ) :
    potentialDiffVec Nsh Δφ = fun _ ↦ Δφ := rfl

/-- Entry evaluation for `potentialDiffVec`. -/
@[simp, grind =] theorem potentialDiffVec_apply (Nsh : ℕ) (Δφ : ℂ) (i : Fin Nsh) :
    potentialDiffVec Nsh Δφ i = Δφ := rfl

/-- A slot winding incidence matrix `M ∈ ℝ^{Nc × Nsh}` has entries in `{-1, 0, 1}`, indicating
negative coil-side linkage (`-1`), no linkage (`0`), or positive coil-side linkage (`1`). -/
def IsWindingMatrix {Nc Nsh : ℕ} (M : Matrix (Fin Nc) (Fin Nsh) ℝ) : Prop :=
  ∀ k l, M k l ∈ ({-1, 0, 1} : Set ℝ)

/-- Definitional equivalence for `IsWindingMatrix`. -/
theorem isWindingMatrix_def {Nc Nsh : ℕ} (M : Matrix (Fin Nc) (Fin Nsh) ℝ) :
    IsWindingMatrix M ↔ ∀ k l, M k l ∈ ({-1, 0, 1} : Set ℝ) := Iff.rfl

/-- Diagonal resistance matrix `R_i` of `Nc` conductors of length `lCond`, conductivity `σ`,
and cross-sectional area `S` inside a stator slot. -/
def slotResistanceMatrix (Nc : ℕ) (lCond σ S : ℝ) : Matrix (Fin Nc) (Fin Nc) ℝ :=
  Matrix.diagonal fun _ ↦ lCond / (σ * S)

/-- Definitional equation for `slotResistanceMatrix`. -/
theorem slotResistanceMatrix_def (Nc : ℕ) (lCond σ S : ℝ) :
    slotResistanceMatrix Nc lCond σ S = Matrix.diagonal fun _ ↦ lCond / (σ * S) := rfl

/-- The slot conductor resistance matrix is symmetric. -/
theorem slotResistanceMatrix_isSymm (Nc : ℕ) (lCond σ S : ℝ) :
    (slotResistanceMatrix Nc lCond σ S).IsSymm :=
  Matrix.isSymm_diagonal _

/-- The slot conductor resistance matrix is positive semidefinite when `0 ≤ lCond / (σ * S)`. -/
theorem slotResistanceMatrix_posSemidef {Nc : ℕ} {lCond σ S : ℝ} (h : 0 ≤ lCond / (σ * S)) :
    (slotResistanceMatrix Nc lCond σ S).PosSemidef :=
  Matrix.PosSemidef.diagonal fun _ ↦ h

/-- The slot conductor resistance matrix is positive definite when `lCond`, `σ`, and `S` are
strictly positive. -/
theorem slotResistanceMatrix_posDef {Nc : ℕ} {lCond σ S : ℝ} (hl : 0 < lCond) (hσ : 0 < σ)
    (hS : 0 < S) :
    (slotResistanceMatrix Nc lCond σ S).PosDef :=
  Matrix.PosDef.diagonal fun _ ↦ div_pos hl (mul_pos hσ hS)

/-- Conductor inductance matrix `L_i` in a stator slot with 2D conductor positions `pos`,
permeability `μ₀`, conductor length `lCond`, and strand radius `rStrd`. -/
def slotInductanceMatrix {Nc : ℕ} (pos : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (μ₀ lCond rStrd : ℝ) : Matrix (Fin Nc) (Fin Nc) ℝ :=
  Matrix.of fun k l ↦
    if k = l then
      -(μ₀ * lCond / (8 * Real.pi))
    else
      -(μ₀ * lCond / (4 * Real.pi)) * (Real.log ((dist (pos k) (pos l)) ^ 2 / rStrd ^ 2) + 1)

/-- Definitional equation for `slotInductanceMatrix`. -/
theorem slotInductanceMatrix_def {Nc : ℕ} (pos : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (μ₀ lCond rStrd : ℝ) :
    slotInductanceMatrix pos μ₀ lCond rStrd =
      Matrix.of fun k l ↦
        if k = l then
          -(μ₀ * lCond / (8 * Real.pi))
        else
          -(μ₀ * lCond / (4 * Real.pi)) *
            (Real.log ((dist (pos k) (pos l)) ^ 2 / rStrd ^ 2) + 1) := rfl

/-- Diagonal entry of `slotInductanceMatrix`. -/
@[simp] theorem slotInductanceMatrix_apply_diag {Nc : ℕ}
    (pos : Fin Nc → EuclideanSpace ℝ (Fin 2)) (μ₀ lCond rStrd : ℝ) (k : Fin Nc) :
    slotInductanceMatrix pos μ₀ lCond rStrd k k = -(μ₀ * lCond / (8 * Real.pi)) := by
  simp [slotInductanceMatrix_def]

/-- Off-diagonal entry of `slotInductanceMatrix`. -/
theorem slotInductanceMatrix_apply_of_ne {Nc : ℕ} (pos : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (μ₀ lCond rStrd : ℝ) {k l : Fin Nc} (hkl : k ≠ l) :
    slotInductanceMatrix pos μ₀ lCond rStrd k l =
      -(μ₀ * lCond / (4 * Real.pi)) * (Real.log ((dist (pos k) (pos l)) ^ 2 / rStrd ^ 2) + 1) := by
  simp [slotInductanceMatrix_def, hkl]

/-- The slot conductor inductance matrix is symmetric. -/
theorem slotInductanceMatrix_isSymm {Nc : ℕ} (pos : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (μ₀ lCond rStrd : ℝ) :
    (slotInductanceMatrix pos μ₀ lCond rStrd).IsSymm := by
  ext k l
  simp only [Matrix.transpose_apply, slotInductanceMatrix_def, Matrix.of_apply]
  by_cases hkl : k = l
  · subst hkl
    rfl
  · simp [hkl, Ne.symm hkl, dist_comm]

/-- External magnetic flux vector `φ_i = lActive • A_{z,e,i}` at the conductors of a slot. -/
def slotExternalFlux (lActive : ℝ) {Nc : ℕ} (Aze : Fin Nc → ℂ) : Fin Nc → ℂ :=
  (lActive : ℂ) • Aze

/-- Definitional equation for `slotExternalFlux`. -/
theorem slotExternalFlux_def (lActive : ℝ) {Nc : ℕ} (Aze : Fin Nc → ℂ) :
    slotExternalFlux lActive Aze = (lActive : ℂ) • Aze := rfl

/-- Slot-level phase resistance matrix `R_{A-i} = M_{A-i}ᵀ * R_i * M_{A-i}`. -/
def slotPhaseResistance {Nc Nsh : ℕ} (M : Matrix (Fin Nc) (Fin Nsh) ℝ)
    (R : Matrix (Fin Nc) (Fin Nc) ℝ) : Matrix (Fin Nsh) (Fin Nsh) ℝ :=
  Mᵀ * R * M

/-- Definitional equation for `slotPhaseResistance`. -/
theorem slotPhaseResistance_def {Nc Nsh : ℕ} (M : Matrix (Fin Nc) (Fin Nsh) ℝ)
    (R : Matrix (Fin Nc) (Fin Nc) ℝ) :
    slotPhaseResistance M R = Mᵀ * R * M := rfl

/-- Slot-level phase inductance matrix `L_{A-i} = M_{A-i}ᵀ * L_i * M_{A-i}`. -/
def slotPhaseInductance {Nc Nsh : ℕ} (M : Matrix (Fin Nc) (Fin Nsh) ℝ)
    (L : Matrix (Fin Nc) (Fin Nc) ℝ) : Matrix (Fin Nsh) (Fin Nsh) ℝ :=
  Mᵀ * L * M

/-- Definitional equation for `slotPhaseInductance`. -/
theorem slotPhaseInductance_def {Nc Nsh : ℕ} (M : Matrix (Fin Nc) (Fin Nsh) ℝ)
    (L : Matrix (Fin Nc) (Fin Nc) ℝ) :
    slotPhaseInductance M L = Mᵀ * L * M := rfl

/-- Slot-level phase external flux vector `φ_{A-i} = M_{A-i}ᵀ *ᵥ φ_i`. -/
def slotPhaseFlux {Nc Nsh : ℕ} (M : Matrix (Fin Nc) (Fin Nsh) ℝ)
    (φ : Fin Nc → ℂ) : Fin Nsh → ℂ :=
  (Mᵀ.map Complex.ofReal) *ᵥ φ

/-- Definitional equation for `slotPhaseFlux`. -/
theorem slotPhaseFlux_def {Nc Nsh : ℕ} (M : Matrix (Fin Nc) (Fin Nsh) ℝ)
    (φ : Fin Nc → ℂ) :
    slotPhaseFlux M φ = (Mᵀ.map Complex.ofReal) *ᵥ φ := rfl

/-- Symmetry of `slotPhaseResistance` when the slot conductor resistance matrix is symmetric. -/
theorem slotPhaseResistance_isSymm {Nc Nsh : ℕ} (M : Matrix (Fin Nc) (Fin Nsh) ℝ)
    {R : Matrix (Fin Nc) (Fin Nc) ℝ} (hR : R.IsSymm) :
    (slotPhaseResistance M R).IsSymm := by
  rw [slotPhaseResistance_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hR.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `slotPhaseResistance` when `R` is positive semidefinite. -/
theorem slotPhaseResistance_posSemidef {Nc Nsh : ℕ} (M : Matrix (Fin Nc) (Fin Nsh) ℝ)
    {R : Matrix (Fin Nc) (Fin Nc) ℝ} (hR : R.PosSemidef) :
    (slotPhaseResistance M R).PosSemidef := by
  simpa only [slotPhaseResistance_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hR.conjTranspose_mul_mul_same M

/-- Symmetry of `slotPhaseInductance` when the slot conductor inductance matrix is symmetric. -/
theorem slotPhaseInductance_isSymm {Nc Nsh : ℕ} (M : Matrix (Fin Nc) (Fin Nsh) ℝ)
    {L : Matrix (Fin Nc) (Fin Nc) ℝ} (hL : L.IsSymm) :
    (slotPhaseInductance M L).IsSymm := by
  rw [slotPhaseInductance_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hL.eq, Matrix.mul_assoc]

/-- Total phase resistance matrix `R_A = ∑ i, R_{A-i}` summed over all `NsA` phase slots. -/
def phaseResistanceMatrix {NsA Nc Nsh : ℕ} (M : Fin NsA → Matrix (Fin Nc) (Fin Nsh) ℝ)
    (R : Fin NsA → Matrix (Fin Nc) (Fin Nc) ℝ) : Matrix (Fin Nsh) (Fin Nsh) ℝ :=
  ∑ i : Fin NsA, slotPhaseResistance (M i) (R i)

/-- Definitional equation for `phaseResistanceMatrix`. -/
theorem phaseResistanceMatrix_def {NsA Nc Nsh : ℕ} (M : Fin NsA → Matrix (Fin Nc) (Fin Nsh) ℝ)
    (R : Fin NsA → Matrix (Fin Nc) (Fin Nc) ℝ) :
    phaseResistanceMatrix M R = ∑ i : Fin NsA, slotPhaseResistance (M i) (R i) := rfl

/-- Total phase inductance matrix `L_A = ∑ i, L_{A-i}` summed over all `NsA` phase slots. -/
def phaseInductanceMatrix {NsA Nc Nsh : ℕ} (M : Fin NsA → Matrix (Fin Nc) (Fin Nsh) ℝ)
    (L : Fin NsA → Matrix (Fin Nc) (Fin Nc) ℝ) : Matrix (Fin Nsh) (Fin Nsh) ℝ :=
  ∑ i : Fin NsA, slotPhaseInductance (M i) (L i)

/-- Definitional equation for `phaseInductanceMatrix`. -/
theorem phaseInductanceMatrix_def {NsA Nc Nsh : ℕ} (M : Fin NsA → Matrix (Fin Nc) (Fin Nsh) ℝ)
    (L : Fin NsA → Matrix (Fin Nc) (Fin Nc) ℝ) :
    phaseInductanceMatrix M L = ∑ i : Fin NsA, slotPhaseInductance (M i) (L i) := rfl

/-- Total phase external flux vector `φ_A = ∑ i, φ_{A-i}` summed over all `NsA` phase slots. -/
def phaseExternalFlux {NsA Nc Nsh : ℕ} (M : Fin NsA → Matrix (Fin Nc) (Fin Nsh) ℝ)
    (φ : Fin NsA → Fin Nc → ℂ) : Fin Nsh → ℂ :=
  ∑ i : Fin NsA, slotPhaseFlux (M i) (φ i)

/-- Definitional equation for `phaseExternalFlux`. -/
theorem phaseExternalFlux_def {NsA Nc Nsh : ℕ} (M : Fin NsA → Matrix (Fin Nc) (Fin Nsh) ℝ)
    (φ : Fin NsA → Fin Nc → ℂ) :
    phaseExternalFlux M φ = ∑ i : Fin NsA, slotPhaseFlux (M i) (φ i) := rfl

/-- Symmetry of `phaseResistanceMatrix` when each slot resistance matrix is symmetric. -/
theorem phaseResistanceMatrix_isSymm {NsA Nc Nsh : ℕ}
    (M : Fin NsA → Matrix (Fin Nc) (Fin Nsh) ℝ)
    {R : Fin NsA → Matrix (Fin Nc) (Fin Nc) ℝ} (hR : ∀ i, (R i).IsSymm) :
    (phaseResistanceMatrix M R).IsSymm := by
  rw [phaseResistanceMatrix_def, Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (slotPhaseResistance_isSymm (M i) (hR i)).eq

/-- Positive semidefiniteness of `phaseResistanceMatrix` when each slot resistance matrix is
positive semidefinite. -/
theorem phaseResistanceMatrix_posSemidef {NsA Nc Nsh : ℕ}
    (M : Fin NsA → Matrix (Fin Nc) (Fin Nsh) ℝ)
    {R : Fin NsA → Matrix (Fin Nc) (Fin Nc) ℝ} (hR : ∀ i, (R i).PosSemidef) :
    (phaseResistanceMatrix M R).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun i _ ↦ slotPhaseResistance_posSemidef (M i) (hR i)

/-- Symmetry of `phaseInductanceMatrix` when each slot inductance matrix is symmetric. -/
theorem phaseInductanceMatrix_isSymm {NsA Nc Nsh : ℕ}
    (M : Fin NsA → Matrix (Fin Nc) (Fin Nsh) ℝ)
    {L : Fin NsA → Matrix (Fin Nc) (Fin Nc) ℝ} (hL : ∀ i, (L i).IsSymm) :
    (phaseInductanceMatrix M L).IsSymm := by
  rw [phaseInductanceMatrix_def, Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (slotPhaseInductance_isSymm (M i) (hL i)).eq

/-- Phase impedance matrix `Z_{A,k} = R_A + j * k * ω * L_A` at harmonic order `k`. -/
def phaseImpedanceMatrix {Nsh : ℕ} (RA LA : Matrix (Fin Nsh) (Fin Nsh) ℝ) (ω : ℝ) (k : ℕ) :
    Matrix (Fin Nsh) (Fin Nsh) ℂ :=
  RA.map Complex.ofReal + (Complex.I * (k : ℂ) * (ω : ℂ)) • LA.map Complex.ofReal

/-- Definitional equation for `phaseImpedanceMatrix`. -/
theorem phaseImpedanceMatrix_def {Nsh : ℕ} (RA LA : Matrix (Fin Nsh) (Fin Nsh) ℝ) (ω : ℝ)
    (k : ℕ) :
    phaseImpedanceMatrix RA LA ω k =
      RA.map Complex.ofReal + (Complex.I * (k : ℂ) * (ω : ℂ)) • LA.map Complex.ofReal := rfl

/-- Complex symmetry of `phaseImpedanceMatrix` when `RA` and `LA` are symmetric. -/
theorem phaseImpedanceMatrix_isSymm {Nsh : ℕ} {RA LA : Matrix (Fin Nsh) (Fin Nsh) ℝ}
    (hR : RA.IsSymm) (hL : LA.IsSymm) (ω : ℝ) (k : ℕ) :
    (phaseImpedanceMatrix RA LA ω k).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, phaseImpedanceMatrix_def, Matrix.add_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [hR.apply i j, hL.apply i j]

/-- Single-harmonic block-bordered system matrix `A_k` of size `(Nsh + 1) × (Nsh + 1)` with
leading block `ZA`, all-ones border column/row, and zero `(2, 2)` entry. -/
def harmonicSystemMatrix {Nsh : ℕ} (ZA : Matrix (Fin Nsh) (Fin Nsh) ℂ) :
    Matrix (Fin Nsh ⊕ Unit) (Fin Nsh ⊕ Unit) ℂ :=
  Matrix.blockBorder ZA (fun _ ↦ 1) 0

/-- Definitional equation for `harmonicSystemMatrix`. -/
theorem harmonicSystemMatrix_def {Nsh : ℕ} (ZA : Matrix (Fin Nsh) (Fin Nsh) ℂ) :
    harmonicSystemMatrix ZA = Matrix.blockBorder ZA (fun _ ↦ 1) 0 := rfl

/-- Symmetry of `harmonicSystemMatrix` is equivalent to symmetry of `ZA`. -/
theorem harmonicSystemMatrix_isSymm_iff {Nsh : ℕ} (ZA : Matrix (Fin Nsh) (Fin Nsh) ℂ) :
    (harmonicSystemMatrix ZA).IsSymm ↔ ZA.IsSymm :=
  Matrix.isSymm_blockBorder_iff ZA (fun _ ↦ 1) 0

/-- Single-harmonic unknown vector `X_k` stacking the `Nsh` strand current phasors `I` and the
common terminal potential difference `Δφ`. -/
def harmonicUnknownVec {Nsh : ℕ} (I : Fin Nsh → ℂ) (Δφ : ℂ) : Fin Nsh ⊕ Unit → ℂ :=
  Sum.elim I (fun _ ↦ Δφ)

/-- Definitional equation for `harmonicUnknownVec`. -/
theorem harmonicUnknownVec_def {Nsh : ℕ} (I : Fin Nsh → ℂ) (Δφ : ℂ) :
    harmonicUnknownVec I Δφ = Sum.elim I (fun _ ↦ Δφ) := rfl

/-- Single-harmonic right-hand-side vector `B_k` stacking `-j * k * ω * φA` and the prescribed
total bundle current `Ibundle`. -/
def harmonicRhsVec {Nsh : ℕ} (φA : Fin Nsh → ℂ) (Ibundle ω : ℂ) (k : ℕ) :
    Fin Nsh ⊕ Unit → ℂ :=
  Sum.elim ((-Complex.I * (k : ℂ) * ω) • φA) (fun _ ↦ Ibundle)

/-- Definitional equation for `harmonicRhsVec`. -/
theorem harmonicRhsVec_def {Nsh : ℕ} (φA : Fin Nsh → ℂ) (Ibundle ω : ℂ) (k : ℕ) :
    harmonicRhsVec φA Ibundle ω k =
      Sum.elim ((-Complex.I * (k : ℂ) * ω) • φA) (fun _ ↦ Ibundle) := rfl

/-- Multi-harmonic block-diagonal system matrix `A` assembling `harmonicSystemMatrix (ZA h)`
across `Nh` harmonics. -/
def hybridSystemMatrix {Nsh Nh : ℕ} (ZA : Fin Nh → Matrix (Fin Nsh) (Fin Nsh) ℂ) :
    Matrix ((Fin Nsh ⊕ Unit) × Fin Nh) ((Fin Nsh ⊕ Unit) × Fin Nh) ℂ :=
  Matrix.blockDiagonal fun h ↦ harmonicSystemMatrix (ZA h)

/-- Definitional equation for `hybridSystemMatrix`. -/
theorem hybridSystemMatrix_def {Nsh Nh : ℕ} (ZA : Fin Nh → Matrix (Fin Nsh) (Fin Nsh) ℂ) :
    hybridSystemMatrix ZA = Matrix.blockDiagonal fun h ↦ harmonicSystemMatrix (ZA h) := rfl

/-- Multi-harmonic unknown vector `X` assembling `harmonicUnknownVec (I h) (Δφ h)` across `Nh`
harmonics. -/
def hybridUnknownVec {Nsh Nh : ℕ} (I : Fin Nh → Fin Nsh → ℂ) (Δφ : Fin Nh → ℂ) :
    (Fin Nsh ⊕ Unit) × Fin Nh → ℂ :=
  fun p ↦ harmonicUnknownVec (I p.2) (Δφ p.2) p.1

/-- Definitional equation for `hybridUnknownVec`. -/
theorem hybridUnknownVec_def {Nsh Nh : ℕ} (I : Fin Nh → Fin Nsh → ℂ) (Δφ : Fin Nh → ℂ) :
    hybridUnknownVec I Δφ = fun p ↦ harmonicUnknownVec (I p.2) (Δφ p.2) p.1 := rfl

/-- Multi-harmonic right-hand-side vector `B` assembling
`harmonicRhsVec (φA h) (Ibundle h) ω (harm h)` across `Nh` harmonics. -/
def hybridRhsVec {Nsh Nh : ℕ} (φA : Fin Nh → Fin Nsh → ℂ) (Ibundle : Fin Nh → ℂ) (ω : ℂ)
    (harm : Fin Nh → ℕ) : (Fin Nsh ⊕ Unit) × Fin Nh → ℂ :=
  fun p ↦ harmonicRhsVec (φA p.2) (Ibundle p.2) ω (harm p.2) p.1

/-- Definitional equation for `hybridRhsVec`. -/
theorem hybridRhsVec_def {Nsh Nh : ℕ} (φA : Fin Nh → Fin Nsh → ℂ) (Ibundle : Fin Nh → ℂ)
    (ω : ℂ) (harm : Fin Nh → ℕ) :
    hybridRhsVec φA Ibundle ω harm =
      fun p ↦ harmonicRhsVec (φA p.2) (Ibundle p.2) ω (harm p.2) p.1 := rfl

/-- KVL + KCL decomposition of the single-harmonic hybrid circuit–FEM linear system
`A_k *ᵥ X_k = B_k`: the bordered system holds iff Kirchhoff's voltage law
`ZA *ᵥ I + potentialDiffVec Nsh Δφ = (-j * k * ω) • φA` and Kirchhoff's current law
`∑ j, I j = Ibundle` both hold. -/
theorem harmonicSystem_mulVec_eq_iff {Nsh : ℕ} (ZA : Matrix (Fin Nsh) (Fin Nsh) ℂ)
    (I : Fin Nsh → ℂ) (Δφ : ℂ) (φA : Fin Nsh → ℂ) (Ibundle ω : ℂ) (k : ℕ) :
    harmonicSystemMatrix ZA *ᵥ harmonicUnknownVec I Δφ = harmonicRhsVec φA Ibundle ω k ↔
      ZA *ᵥ I + potentialDiffVec Nsh Δφ = (-Complex.I * (k : ℂ) * ω) • φA ∧
        ∑ j : Fin Nsh, I j = Ibundle := by
  rw [harmonicSystemMatrix_def, harmonicUnknownVec_def, harmonicRhsVec_def,
    Matrix.blockBorder_mulVec]
  have hpot : Δφ • (fun _ : Fin Nsh ↦ (1 : ℂ)) = potentialDiffVec Nsh Δφ := by
    ext j
    simp
  have hkcl : (fun _ : Fin Nsh ↦ (1 : ℂ)) ⬝ᵥ I + Δφ * 0 = ∑ j : Fin Nsh, I j := by
    simp [dotProduct]
  rw [hpot, hkcl]
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · ext j
      exact congrFun heq (Sum.inl j)
    · exact congrFun heq (Sum.inr ())
  · rintro ⟨hkvl, hsum⟩
    ext (j | _)
    · exact congrFun hkvl j
    · exact hsum

/-- Block action of `hybridSystemMatrix ZA` on `hybridUnknownVec I Δφ`. -/
theorem hybridSystemMatrix_mulVec {Nsh Nh : ℕ} (ZA : Fin Nh → Matrix (Fin Nsh) (Fin Nsh) ℂ)
    (I : Fin Nh → Fin Nsh → ℂ) (Δφ : Fin Nh → ℂ) (p : (Fin Nsh ⊕ Unit) × Fin Nh) :
    (hybridSystemMatrix ZA *ᵥ hybridUnknownVec I Δφ) p =
      (harmonicSystemMatrix (ZA p.2) *ᵥ harmonicUnknownVec (I p.2) (Δφ p.2)) p.1 := by
  classical
  simp only [hybridSystemMatrix_def, hybridUnknownVec_def, Matrix.mulVec, dotProduct,
    Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single p.2]
  · simp
  · intro h _ hne
    simp [hne.symm]
  · intro hmem
    exact absurd (Finset.mem_univ p.2) hmem

/-- Block-diagonal decoupling of the full multi-harmonic hybrid circuit–FEM equation
`A *ᵥ X = B`: the global system holds iff the single-harmonic subsystem `A_h *ᵥ X_h = B_h`
holds for every harmonic index `h : Fin Nh`. -/
theorem hybridSystem_mulVec_eq_iff {Nsh Nh : ℕ} (ZA : Fin Nh → Matrix (Fin Nsh) (Fin Nsh) ℂ)
    (I : Fin Nh → Fin Nsh → ℂ) (Δφ : Fin Nh → ℂ) (φA : Fin Nh → Fin Nsh → ℂ)
    (Ibundle : Fin Nh → ℂ) (ω : ℂ) (harm : Fin Nh → ℕ) :
    hybridSystemMatrix ZA *ᵥ hybridUnknownVec I Δφ = hybridRhsVec φA Ibundle ω harm ↔
      ∀ h : Fin Nh,
        harmonicSystemMatrix (ZA h) *ᵥ harmonicUnknownVec (I h) (Δφ h) =
          harmonicRhsVec (φA h) (Ibundle h) ω (harm h) := by
  constructor
  · intro heq h
    ext i
    simpa only [hybridSystemMatrix_mulVec, hybridRhsVec_def] using congrFun heq (i, h)
  · intro hall
    ext ⟨i, h⟩
    simpa only [hybridSystemMatrix_mulVec, hybridRhsVec_def] using congrFun (hall h) i

end HybridModel

end Papers.arxiv_2411_07235
