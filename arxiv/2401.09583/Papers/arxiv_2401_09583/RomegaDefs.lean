module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.DistributionalIso.OrthogonalFactor
public import PaperLib.Probability.Martingale.SharpBurkholder.Bellman
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2401_09583.HaarDyadic

import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.UnitIntervalMap

/-!
# Shared Definitions for `R_ω^p`, `R_ω^{p,0}`, Duality Pairing, and Diagonal Operators

This module provides the foundational definitions and basic algebraic/norm API for Section 4.3,
Section 5, and Section 6 of `arXiv:2401.09583`:
- the Bourgain–Rosenthal–Schechtman constant `brsConst p = (p^* - 1)^2 * (p^* / 2)^{3/2}` and
  `romegaConst p = 2 * brsConst p`,
- the concrete independent sequence of Haar systems `(h_I^n)_{(n, I) ∈ 𝒟_ω}` inside `L^p[0, 1]`,
- the subspaces `romegaSubspace p` (`R_ω^p`), `romegaZeroSubspace p` (`R_ω^{p,0}`),
  `romegaLevelSubspace p n` (`L_p^n`), and `romegaLevelZeroSubspace p n` (`L_p^{n,0}`),
- the `L_q × L_p` duality pairing `lpDualPairing`, diagonal operators `IsRomegaDiagonal`,
  diagonal entries `romegaDiagEntry`, diagonal set `romegaDiagSet` (`𝒟(T)`), and finite averages
  `romegaDiagAvgSet` (`𝒜(𝒟(T))`).

## Source correspondence

Formalizes Notation 4.9, Section 2 duality
pairing (`R_omega_p.tex:259`), Notation 5.1(b), and Notation 6.1
(`R_omega_p.tex:1235-1244`) of `arXiv:2401.09583`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.unitInterval
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2401_09583.BRS

/-! ### Part 1: Bourgain–Rosenthal–Schechtman constants -/

/-- The Bourgain–Rosenthal–Schechtman orthogonal complementation constant
`(p^* - 1)^2 * (p^* / 2)^{3/2}` for `R_α^p` (`1 < p < ∞`). -/
def brsConst (p : ℝ) : ℝ :=
  (burkholderPStar p - 1) ^ 2 * (burkholderPStar p / 2) ^ (3 / 2 : ℝ)

/-- Definitional unfolding of `brsConst`. -/
theorem brsConst_def (p : ℝ) :
    brsConst p = (burkholderPStar p - 1) ^ 2 * (burkholderPStar p / 2) ^ (3 / 2 : ℝ) :=
  (rfl)

/-- For `1 < p`, `1 ≤ brsConst p`. -/
theorem one_le_brsConst {p : ℝ} (hp : 1 < p) : 1 ≤ brsConst p := by
  have hp2 : 2 ≤ burkholderPStar p := two_le_burkholderPStar hp
  have h1 : 1 ≤ (burkholderPStar p - 1) ^ 2 := by
    have : 1 ≤ burkholderPStar p - 1 := by linarith
    nlinarith
  have h2 : 1 ≤ (burkholderPStar p / 2) ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith) (by positivity)
  rw [brsConst_def]
  nlinarith

/-- For `1 < p`, `0 < brsConst p`. -/
theorem brsConst_pos {p : ℝ} (hp : 1 < p) : 0 < brsConst p :=
  zero_lt_one.trans_le (one_le_brsConst hp)

/-- The orthogonal complementation constant `2 * (p^* - 1)^2 * (p^* / 2)^{3/2}` of `R_ω^{p,0}`
in `L_p[0, 1]`. -/
def romegaConst (p : ℝ) : ℝ :=
  2 * brsConst p

/-- Definitional unfolding of `romegaConst`. -/
theorem romegaConst_def (p : ℝ) : romegaConst p = 2 * brsConst p :=
  (rfl)

/-- For `1 < p`, `2 ≤ romegaConst p`. -/
theorem two_le_romegaConst {p : ℝ} (hp : 1 < p) : 2 ≤ romegaConst p := by
  rw [romegaConst_def]; linarith [one_le_brsConst hp]

/-- For `1 < p`, `0 < romegaConst p`. -/
theorem romegaConst_pos {p : ℝ} (hp : 1 < p) : 0 < romegaConst p := by
  linarith [two_le_romegaConst hp]

/-! ### Part 2: Independent coordinate sequence on `[0, 1]` and `(h_I^n)` -/

/-- Measure-preserving map `unitInterval → (ℕ → unitInterval)` realizing an independent sequence
of uniform `[0, 1]` coordinates on `[0, 1]`. -/
def romegaSeqMap : unitInterval → (ℕ → unitInterval) :=
  have : StandardBorelSpace unitInterval :=
    (measurableSet_Icc : MeasurableSet (unitInterval : Set ℝ)).standardBorel
  (Measure.exists_measurePreserving_from_unitInterval
    (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))).choose

/-- `romegaSeqMap` is measurable. -/
theorem measurable_romegaSeqMap : Measurable romegaSeqMap :=
  have : StandardBorelSpace unitInterval :=
    (measurableSet_Icc : MeasurableSet (unitInterval : Set ℝ)).standardBorel
  (Measure.exists_measurePreserving_from_unitInterval
    (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))).choose_spec.measurable

/-- `romegaSeqMap` preserves measure from `volume` on `unitInterval` to the infinite product
measure on `ℕ → unitInterval`. -/
theorem measurePreserving_romegaSeqMap :
    MeasurePreserving romegaSeqMap volume
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) :=
  have : StandardBorelSpace unitInterval :=
    (measurableSet_Icc : MeasurableSet (unitInterval : Set ℝ)).standardBorel
  (Measure.exists_measurePreserving_from_unitInterval
    (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))).choose_spec

/-- Each coordinate projection `t ↦ romegaSeqMap t n` is measure-preserving on `unitInterval`. -/
theorem measurePreserving_romegaCoord (n : ℕ) :
    MeasurePreserving (fun t : unitInterval ↦ romegaSeqMap t n) volume volume := by
  refine ⟨(measurable_pi_apply n).comp measurable_romegaSeqMap, ?_⟩
  have h1 := Measure.map_map (μ := (volume : Measure unitInterval))
    (g := fun ω : ℕ → unitInterval ↦ ω n) (f := romegaSeqMap)
    (measurable_pi_apply n) measurable_romegaSeqMap
  rw [measurePreserving_romegaSeqMap.map_eq, Measure.infinitePi_map_eval] at h1
  exact h1.symm

/-- The coordinate maps `t ↦ romegaSeqMap t n` (`n : ℕ`) are mutually independent on
`(unitInterval, volume)`. -/
theorem iIndepFun_romegaCoord :
    iIndepFun (fun n (t : unitInterval) ↦ romegaSeqMap t n) volume := by
  have hm : ∀ n, Measurable (fun t : unitInterval ↦ romegaSeqMap t n) :=
    fun n ↦ (measurable_pi_apply n).comp measurable_romegaSeqMap
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  let P := Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval))
  let Y : ℕ → (ℕ → unitInterval) → unitInterval := fun n ω ↦ ω n
  have hY_indep : iIndepFun Y P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ (volume : Measure unitInterval))
      fun _ ↦ measurable_id
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦ measurable_pi_apply n
  have hL : Measure.map (fun t n ↦ romegaSeqMap t n) volume =
      Measure.map (fun ω n ↦ Y n ω) P := by
    have h1 := Measure.map_map (μ := (volume : Measure unitInterval))
      (f := romegaSeqMap) (g := fun ω (n : ℕ) ↦ Y n ω)
      (measurable_pi_iff.mpr hY_meas) measurable_romegaSeqMap
    rw [measurePreserving_romegaSeqMap.map_eq] at h1
    exact h1.symm
  have hR : ∀ n, Measure.map (Y n) P =
      Measure.map (fun t : unitInterval ↦ romegaSeqMap t n) volume := fun n ↦ by
    have h1 := Measure.map_map (μ := (volume : Measure unitInterval))
      (f := romegaSeqMap) (g := Y n) (hY_meas n) measurable_romegaSeqMap
    rw [measurePreserving_romegaSeqMap.map_eq] at h1
    exact h1
  rw [hL, hY_indep.map_fun_eq_infinitePi_map hY_meas]
  exact congrArg Measure.infinitePi (funext hR)

/-- The `n`-th independent copy `h_I^n(t) = h_I(romegaSeqMap t n)` of the Haar function `h_I`. -/
def romegaHaarFun (n : ℕ) (I : DyadicIdx) (t : unitInterval) : ℝ :=
  I.haarFun (romegaSeqMap t n)

/-- Definitional unfolding of `romegaHaarFun`. -/
theorem romegaHaarFun_def (n : ℕ) (I : DyadicIdx) :
    romegaHaarFun n I = fun t ↦ I.haarFun (romegaSeqMap t n) :=
  (rfl)

@[simp]
theorem romegaHaarFun_apply (n : ℕ) (I : DyadicIdx) (t : unitInterval) :
    romegaHaarFun n I t = I.haarFun (romegaSeqMap t n) :=
  (rfl)

/-- `romegaHaarFun n I` is measurable. -/
theorem measurable_romegaHaarFun (n : ℕ) (I : DyadicIdx) : Measurable (romegaHaarFun n I) :=
  (measurable_haarFun _).comp ((measurable_pi_apply n).comp measurable_romegaSeqMap)

/-- `h_I^n(t) ∈ {-1, 0, 1}` everywhere on `[0, 1]`. -/
theorem romegaHaarFun_mem_threeValued (n : ℕ) (I : DyadicIdx) (t : unitInterval) :
    romegaHaarFun n I t ∈ ({-1, 0, 1} : Set ℝ) := by
  rw [romegaHaarFun_apply]
  by_cases hx : romegaSeqMap t n ∈ I.toSet
  · rcases (I.toSet_eq_union).subset hx with hl | hr
    · right; right; exact I.haarFun_eq_one_of_mem_left hl
    · left; exact I.haarFun_eq_neg_one_of_mem_right hr
  · right; left; exact I.haarFun_eq_zero_of_notMem hx

/-- `|h_I^n(t)| ≤ 1` everywhere on `[0, 1]`. -/
theorem abs_romegaHaarFun_le_one (n : ℕ) (I : DyadicIdx) (t : unitInterval) :
    |romegaHaarFun n I t| ≤ 1 := by
  rcases romegaHaarFun_mem_threeValued n I t with h | h | h <;> rw [h] <;> norm_num

/-- `romegaHaarFun n I` is identically distributed with `I.haarFun`. -/
theorem identDistrib_romegaHaarFun (n : ℕ) (I : DyadicIdx) :
    IdentDistrib (romegaHaarFun n I) I.haarFun volume volume :=
  ⟨(measurable_romegaHaarFun n I).aemeasurable, (measurable_haarFun _).aemeasurable, by
    have h1 := Measure.map_map (μ := (volume : Measure unitInterval))
      (f := fun t : unitInterval ↦ romegaSeqMap t n) (g := I.haarFun)
      (measurable_haarFun _) ((measurable_pi_apply n).comp measurable_romegaSeqMap)
    rw [(measurePreserving_romegaCoord n).map_eq] at h1
    exact h1.symm⟩

/-- `romegaHaarFun n I` has mean zero: `∫ t, h_I^n(t) = 0`. -/
theorem integral_romegaHaarFun (n : ℕ) (I : DyadicIdx) : ∫ t, romegaHaarFun n I t = 0 := by
  rw [(identDistrib_romegaHaarFun n I).integral_eq, I.integral_haarFun_eq_zero]

/-- `romegaHaarFun n I` belongs to `L^p(unitInterval)` for every `p : ℝ≥0∞`. -/
theorem memLp_romegaHaarFun (p : ℝ≥0∞) (n : ℕ) (I : DyadicIdx) :
    MemLp (romegaHaarFun n I) p volume :=
  MemLp.of_bound (measurable_romegaHaarFun n I).aestronglyMeasurable 1
    (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs]; exact abs_romegaHaarFun_le_one n I t)

/-- `L^2`-orthogonality within the same level `n`: `∫ h_I^n h_J^n = if I = J then |I| else 0`. -/
theorem integral_romegaHaarFun_mul_same (n : ℕ) (I J : DyadicIdx) :
    ∫ t, romegaHaarFun n I t * romegaHaarFun n J t = if I = J then I.measure else 0 := by
  have hmp := measurePreserving_romegaCoord n
  have hm : AEStronglyMeasurable (fun u : unitInterval ↦ I.haarFun u * J.haarFun u) volume :=
    ((measurable_haarFun _).mul (measurable_haarFun _)).aestronglyMeasurable
  have h1 := integral_map (μ := (volume : Measure unitInterval))
    (φ := fun t : unitInterval ↦ romegaSeqMap t n)
    (f := fun u : unitInterval ↦ I.haarFun u * J.haarFun u)
    hmp.measurable.aemeasurable (by rwa [hmp.map_eq])
  rw [hmp.map_eq] at h1
  exact h1.symm.trans (I.integral_haarFun_mul_haarFun J)

/-- `L^2`-orthogonality across distinct levels `n ≠ m`: `∫ h_I^n h_J^m = 0`. -/
theorem integral_romegaHaarFun_mul_ne {n m : ℕ} (hnm : n ≠ m) (I J : DyadicIdx) :
    ∫ t, romegaHaarFun n I t * romegaHaarFun m J t = 0 := by
  have hind : IndepFun (romegaHaarFun n I) (romegaHaarFun m J) volume :=
    (iIndepFun_romegaCoord.indepFun hnm).comp (measurable_haarFun _) (measurable_haarFun _)
  have hint1 : Integrable (romegaHaarFun n I) volume :=
    (memLp_romegaHaarFun 1 n I).integrable le_rfl
  have hint2 : Integrable (romegaHaarFun m J) volume :=
    (memLp_romegaHaarFun 1 m J).integrable le_rfl
  change ∫ t, (romegaHaarFun n I * romegaHaarFun m J) t = 0
  rw [hind.integral_mul_eq_mul_integral hint1.aestronglyMeasurable hint2.aestronglyMeasurable,
    integral_romegaHaarFun, zero_mul]

/-- The `Lp` element representing `h_I^n` in `Lp ℝ p (volume : Measure unitInterval)`. -/
def romegaHaarLp (p : ℝ≥0∞) (n : ℕ) (I : DyadicIdx) :
    Lp ℝ p (volume : Measure unitInterval) :=
  (memLp_romegaHaarFun p n I).toLp (romegaHaarFun n I)

/-- Definitional unfolding of `romegaHaarLp`. -/
theorem romegaHaarLp_def (p : ℝ≥0∞) (n : ℕ) (I : DyadicIdx) :
    romegaHaarLp p n I = (memLp_romegaHaarFun p n I).toLp (romegaHaarFun n I) :=
  (rfl)

/-- Almost-everywhere representative of `romegaHaarLp p n I`. -/
theorem coeFn_romegaHaarLp (p : ℝ≥0∞) (n : ℕ) (I : DyadicIdx) :
    (romegaHaarLp p n I : unitInterval → ℝ) =ᵐ[volume] romegaHaarFun n I :=
  (memLp_romegaHaarFun p n I).coeFn_toLp

/-- Exact `L^p` norm `‖h_I^n‖_p = |I|^{1/p}` for `1 ≤ p < ∞`. -/
theorem norm_romegaHaarLp {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (n : ℕ) (I : DyadicIdx) :
    ‖romegaHaarLp p n I‖ = I.measure ^ (1 / p.toReal) := by
  have hid : IdentDistrib (romegaHaarLp p n I : unitInterval → ℝ)
      (I.haarLp p : unitInterval → ℝ) volume volume :=
    ((IdentDistrib.of_ae_eq (Lp.aestronglyMeasurable _).aemeasurable
      (coeFn_romegaHaarLp p n I)).trans (identDistrib_romegaHaarFun n I)).trans
      (IdentDistrib.of_ae_eq (measurable_haarFun _).aemeasurable (I.coeFn_haarLp p).symm)
  rw [Lp.norm_def, hid.eLpNorm_eq p, ← Lp.norm_def, I.haarLp_norm hp1 hp]

/-- Exact `L^2` norm `‖h_I^n‖_2 = |I|^{1/2}`. -/
theorem norm_romegaHaarLp_two (n : ℕ) (I : DyadicIdx) :
    ‖romegaHaarLp 2 n I‖ = I.measure ^ (1 / 2 : ℝ) := by
  simpa using norm_romegaHaarLp (p := 2) (by norm_num) (by norm_num) n I

/-- Product identity `‖h_I^n‖_p * ‖h_I^n‖_q = |I|` for Hölder conjugate exponents `1 < p, q < ∞`. -/
theorem norm_romegaHaarLp_mul_conj {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hq1 : 1 ≤ q) (hq : q ≠ ∞) (n : ℕ) (I : DyadicIdx) :
    ‖romegaHaarLp p n I‖ * ‖romegaHaarLp q n I‖ = I.measure := by
  rw [norm_romegaHaarLp hp1 hp n I, norm_romegaHaarLp hq1 hq n I,
    ← Real.rpow_add I.measure_pos]
  have hinv := congrArg ENNReal.toReal (ENNReal.HolderConjugate.inv_add_inv_eq_one p q)
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp1).ne')
    (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq1).ne'), ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_one] at hinv
  have h1 : 1 / p.toReal + 1 / q.toReal = 1 := by
    simpa [one_div] using hinv
  rw [h1, Real.rpow_one]

/-! ### Part 3: The subspaces `R_ω^p`, `R_ω^{p,0}`, `L_p^n`, and `L_p^{n,0}` -/

/-- The mean-zero Bourgain–Rosenthal–Schechtman space `R_ω^{p,0}` in `L^p[0, 1]`
(Notation 4.9 / `\label{Importan notation for the basis of R}`). -/
def romegaZeroSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Lp ℝ p (volume : Measure unitInterval)) :=
  (Submodule.span ℝ
    (Set.range fun x : DOmegaIdx ↦ romegaHaarLp p x.level x.interval)).topologicalClosure

/-- Definitional unfolding of `romegaZeroSubspace`. -/
theorem romegaZeroSubspace_def (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    romegaZeroSubspace p =
      (Submodule.span ℝ
        (Set.range fun x : DOmegaIdx ↦
          romegaHaarLp p x.level x.interval)).topologicalClosure :=
  (rfl)

/-- `romegaZeroSubspace p` is closed in `Lp ℝ p volume`. -/
theorem isClosed_romegaZeroSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (romegaZeroSubspace p : Set (Lp ℝ p (volume : Measure unitInterval))) := by
  rw [romegaZeroSubspace_def]; exact Submodule.isClosed_topologicalClosure _

/-- `romegaZeroSubspace p` is a complete normed space when `[Fact (1 ≤ p)]`. -/
instance instCompleteSpace_romegaZeroSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (romegaZeroSubspace p) :=
  (isClosed_romegaZeroSubspace p).completeSpace_coe

/-- The Bourgain–Rosenthal–Schechtman space `R_ω^p` in `L^p[0, 1]`
(Notation 4.9 / `\label{Importan notation for the basis of R}`). -/
def romegaSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Lp ℝ p (volume : Measure unitInterval)) :=
  (Submodule.span ℝ (insert (haarConstLp p)
    (Set.range fun x : DOmegaIdx ↦ romegaHaarLp p x.level x.interval))).topologicalClosure

/-- Definitional unfolding of `romegaSubspace`. -/
theorem romegaSubspace_def (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    romegaSubspace p =
      (Submodule.span ℝ (insert (haarConstLp p)
        (Set.range fun x : DOmegaIdx ↦
          romegaHaarLp p x.level x.interval))).topologicalClosure :=
  (rfl)

/-- `romegaSubspace p` is closed in `Lp ℝ p volume`. -/
theorem isClosed_romegaSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (romegaSubspace p : Set (Lp ℝ p (volume : Measure unitInterval))) := by
  rw [romegaSubspace_def]; exact Submodule.isClosed_topologicalClosure _

/-- `R_ω^{p,0} ≤ R_ω^p`. -/
theorem romegaZeroSubspace_le_romegaSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    romegaZeroSubspace p ≤ romegaSubspace p := by
  rw [romegaZeroSubspace_def, romegaSubspace_def]
  exact Submodule.topologicalClosure_mono (Submodule.span_mono (Set.subset_insert _ _))

/-- `χ_{[0,1]} ∈ R_ω^p`. -/
theorem haarConstLp_mem_romegaSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    haarConstLp p ∈ romegaSubspace p := by
  rw [romegaSubspace_def]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_insert _ _))

/-- Every `h_I^n` (`(n, I) ∈ 𝒟_ω`) belongs to `R_ω^{p,0}`. -/
theorem romegaHaarLp_mem_romegaZeroSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : DOmegaIdx) :
    romegaHaarLp p x.level x.interval ∈ romegaZeroSubspace p := by
  rw [romegaZeroSubspace_def]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)

/-- The basis element `h_I^n` bundled as an element of `romegaZeroSubspace p`. -/
def romegaHaarZero (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : DOmegaIdx) : romegaZeroSubspace p :=
  ⟨romegaHaarLp p x.level x.interval, romegaHaarLp_mem_romegaZeroSubspace p x⟩

@[simp]
theorem coe_romegaHaarZero (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : DOmegaIdx) :
    (romegaHaarZero p x : Lp ℝ p (volume : Measure unitInterval)) =
      romegaHaarLp p x.level x.interval :=
  (rfl)

/-- `R_ω^{p,0}` is contained in the mean-zero subspace `lpZero p`. -/
theorem romegaZeroSubspace_le_lpZero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    romegaZeroSubspace p ≤ lpZero p := by
  rw [romegaZeroSubspace_def]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (isClosed_lpZero p)
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [SetLike.mem_coe, mem_lpZero, integral_congr_ae (coeFn_romegaHaarLp p x.level x.interval)]
  exact integral_romegaHaarFun x.level x.interval

/-- The independent copy `L_p^{n,0} = span {h_I^n : I ∈ 𝒟_{n-1}}` inside `L^p[0, 1]`
(Notation 6.1, `R_omega_p.tex:1241`). -/
def romegaLevelZeroSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    Submodule ℝ (Lp ℝ p (volume : Measure unitInterval)) :=
  (Submodule.span ℝ
    (Set.range fun I : dyadicUpTo (n - 1) ↦ romegaHaarLp p n I.1)).topologicalClosure

/-- Definitional unfolding of `romegaLevelZeroSubspace`. -/
theorem romegaLevelZeroSubspace_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    romegaLevelZeroSubspace p n =
      (Submodule.span ℝ
        (Set.range fun I : dyadicUpTo (n - 1) ↦
          romegaHaarLp p n I.1)).topologicalClosure :=
  (rfl)

/-- The independent copy `L_p^n = span ({χ_{[0,1]}} ∪ {h_I^n : I ∈ 𝒟_{n-1}})` inside `L^p[0, 1]`
(Notation 6.1, `R_omega_p.tex:1237`). -/
def romegaLevelSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    Submodule ℝ (Lp ℝ p (volume : Measure unitInterval)) :=
  (Submodule.span ℝ (insert (haarConstLp p)
    (Set.range fun I : dyadicUpTo (n - 1) ↦ romegaHaarLp p n I.1))).topologicalClosure

/-- Definitional unfolding of `romegaLevelSubspace`. -/
theorem romegaLevelSubspace_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    romegaLevelSubspace p n =
      (Submodule.span ℝ (insert (haarConstLp p)
        (Set.range fun I : dyadicUpTo (n - 1) ↦
          romegaHaarLp p n I.1))).topologicalClosure :=
  (rfl)

/-- `L_p^{n,0} ≤ R_ω^{p,0}` for `1 ≤ n`. -/
theorem romegaLevelZeroSubspace_le_romegaZeroSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {n : ℕ} (hn : 1 ≤ n) :
    romegaLevelZeroSubspace p n ≤ romegaZeroSubspace p := by
  rw [romegaLevelZeroSubspace_def, romegaZeroSubspace_def]
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro _ ⟨I, rfl⟩
  exact ⟨⟨n, hn, I.1, I.2⟩, rfl⟩

/-! ### Part 4: `L_q × L_p` duality pairing and diagonal operators on `R_ω^{p,0}` -/

/-- The standard `L_q × L_p` duality pairing `⟨g, f⟩ = ∫_0^1 g(t) f(t) dt`
(Section 2, `R_omega_p.tex:259`). -/
def lpDualPairing {p q : ℝ≥0∞} (g : Lp ℝ q (volume : Measure unitInterval))
    (f : Lp ℝ p (volume : Measure unitInterval)) : ℝ :=
  ∫ t, (g : unitInterval → ℝ) t * (f : unitInterval → ℝ) t

/-- Definitional unfolding of `lpDualPairing`. -/
theorem lpDualPairing_def {p q : ℝ≥0∞} (g : Lp ℝ q (volume : Measure unitInterval))
    (f : Lp ℝ p (volume : Measure unitInterval)) :
    lpDualPairing g f = ∫ t, (g : unitInterval → ℝ) t * (f : unitInterval → ℝ) t :=
  (rfl)

/-- Symmetry of `lpDualPairing` upon swapping `p` and `q`. -/
theorem lpDualPairing_comm {p q : ℝ≥0∞} (g : Lp ℝ q (volume : Measure unitInterval))
    (f : Lp ℝ p (volume : Measure unitInterval)) :
    lpDualPairing g f = lpDualPairing f g := by
  simp only [lpDualPairing_def, mul_comm]

/-- Integrability of the pointwise product of `Lp ℝ q` and `Lp ℝ p` elements. -/
theorem integrable_mul_lp {p q : ℝ≥0∞} [p.HolderConjugate q]
    (g : Lp ℝ q (volume : Measure unitInterval)) (f : Lp ℝ p (volume : Measure unitInterval)) :
    Integrable (fun t ↦ (g : unitInterval → ℝ) t * (f : unitInterval → ℝ) t) volume :=
  (Lp.memLp g).integrable_mul (Lp.memLp f)

/-- Hölder inequality `|⟨g, f⟩| ≤ ‖g‖_q * ‖f‖_p` for finite conjugate exponents `1 < p, q < ∞`. -/
theorem abs_lpDualPairing_le {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp : p ≠ ∞) (hq : q ≠ ∞)
    (g : Lp ℝ q (volume : Measure unitInterval)) (f : Lp ℝ p (volume : Measure unitInterval)) :
    |lpDualPairing g f| ≤ ‖g‖ * ‖f‖ := by
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  have hp0 : p ≠ 0 := ENNReal.HolderConjugate.ne_zero p q
  have hq_gt : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hp.lt_top
  have hp_gt : 1 < p := (ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mp hq.lt_top
  have hq1_real : 1 < q.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq).mpr hq_gt
  have hp1_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mpr hp_gt
  have hinv := congrArg ENNReal.toReal (ENNReal.HolderConjugate.inv_add_inv_eq_one q p)
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hq0) (ENNReal.inv_ne_top.mpr hp0),
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at hinv
  have hpq_real : q.toReal.HolderConjugate p.toReal :=
    Real.holderConjugate_iff.mpr ⟨hq1_real, by simpa [one_div] using hinv⟩
  have h1 : Integrable (fun t ↦ ‖(g : unitInterval → ℝ) t‖ * ‖(f : unitInterval → ℝ) t‖) volume :=
    (integrable_mul_lp g f).norm.congr (ae_of_all _ fun t ↦ by simp [norm_mul])
  have hlint : ∫⁻ t, ‖(g : unitInterval → ℝ) t‖ₑ * ‖(f : unitInterval → ℝ) t‖ₑ ∂volume ≤
      (∫⁻ t, ‖(g : unitInterval → ℝ) t‖ₑ ^ q.toReal ∂volume) ^ (1 / q.toReal) *
        (∫⁻ t, ‖(f : unitInterval → ℝ) t‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq_real
      (Lp.aestronglyMeasurable g).eNorm (Lp.aestronglyMeasurable f).eNorm
  have hg_fin : (∫⁻ t, ‖(g : unitInterval → ℝ) t‖ₑ ^ q.toReal ∂volume) ^ (1 / q.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    have hg1 := (Lp.memLp g).norm_rpow (zero_lt_one.trans hq_gt).ne' hq
    rw [memLp_one_iff_integrable] at hg1
    convert hg1.2.ne using 2
    funext t; dsimp only
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
  have hf_fin : (∫⁻ t, ‖(f : unitInterval → ℝ) t‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    have hf1 := (Lp.memLp f).norm_rpow (zero_lt_one.trans hp_gt).ne' hp
    rw [memLp_one_iff_integrable] at hf1
    convert hf1.2.ne using 2
    funext t; dsimp only
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
  have hconv : ∫ t, ‖(g : unitInterval → ℝ) t‖ * ‖(f : unitInterval → ℝ) t‖ =
      (∫⁻ t, ‖(g : unitInterval → ℝ) t‖ₑ * ‖(f : unitInterval → ℝ) t‖ₑ ∂volume).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t ↦ by positivity)
      h1.aestronglyMeasurable]
    congr 1; refine lintegral_congr fun t ↦ ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  calc |lpDualPairing g f|
      ≤ ∫ t, |(g : unitInterval → ℝ) t * (f : unitInterval → ℝ) t| :=
        abs_integral_le_integral_abs
    _ = ∫ t, ‖(g : unitInterval → ℝ) t‖ * ‖(f : unitInterval → ℝ) t‖ := by
        simp only [abs_mul, Real.norm_eq_abs]
    _ ≤ ‖g‖ * ‖f‖ := by
        rw [hconv, Lp.norm_def, Lp.norm_def,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq (Lp.aestronglyMeasurable g),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable f),
          ← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top hg_fin hf_fin) hlint

/-- Additivity of `lpDualPairing` in the left argument. -/
theorem lpDualPairing_add_left {p q : ℝ≥0∞} [p.HolderConjugate q]
    (g₁ g₂ : Lp ℝ q (volume : Measure unitInterval))
    (f : Lp ℝ p (volume : Measure unitInterval)) :
    lpDualPairing (g₁ + g₂) f = lpDualPairing g₁ f + lpDualPairing g₂ f := by
  simp only [lpDualPairing_def]
  have hae : (fun t ↦ ((g₁ + g₂ : Lp ℝ q volume) : unitInterval → ℝ) t *
      (f : unitInterval → ℝ) t) =ᵐ[volume]
      (fun t ↦ (g₁ : unitInterval → ℝ) t * (f : unitInterval → ℝ) t +
        (g₂ : unitInterval → ℝ) t * (f : unitInterval → ℝ) t) := by
    filter_upwards [Lp.coeFn_add g₁ g₂] with t ht
    rw [ht, Pi.add_apply, add_mul]
  rw [integral_congr_ae hae, integral_add (integrable_mul_lp g₁ f) (integrable_mul_lp g₂ f)]

/-- Additivity of `lpDualPairing` in the right argument. -/
theorem lpDualPairing_add_right {p q : ℝ≥0∞} [p.HolderConjugate q]
    (g : Lp ℝ q (volume : Measure unitInterval))
    (f₁ f₂ : Lp ℝ p (volume : Measure unitInterval)) :
    lpDualPairing g (f₁ + f₂) = lpDualPairing g f₁ + lpDualPairing g f₂ := by
  rw [lpDualPairing_comm, lpDualPairing_add_left, lpDualPairing_comm g f₁, lpDualPairing_comm g f₂]

/-- Scalar multiplication in the left argument of `lpDualPairing`. -/
theorem lpDualPairing_smul_left {p q : ℝ≥0∞} (c : ℝ)
    (g : Lp ℝ q (volume : Measure unitInterval)) (f : Lp ℝ p (volume : Measure unitInterval)) :
    lpDualPairing (c • g) f = c * lpDualPairing g f := by
  simp only [lpDualPairing_def]
  have hae : (fun t ↦ ((c • g : Lp ℝ q volume) : unitInterval → ℝ) t *
      (f : unitInterval → ℝ) t) =ᵐ[volume]
      (fun t ↦ c * ((g : unitInterval → ℝ) t * (f : unitInterval → ℝ) t)) := by
    filter_upwards [Lp.coeFn_smul c g] with t ht
    rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_congr_ae hae, integral_const_mul]

/-- Scalar multiplication in the right argument of `lpDualPairing`. -/
theorem lpDualPairing_smul_right {p q : ℝ≥0∞} (c : ℝ)
    (g : Lp ℝ q (volume : Measure unitInterval)) (f : Lp ℝ p (volume : Measure unitInterval)) :
    lpDualPairing g (c • f) = c * lpDualPairing g f := by
  rw [lpDualPairing_comm, lpDualPairing_smul_left, lpDualPairing_comm]

/-- Subtraction in the left argument of `lpDualPairing`. -/
theorem lpDualPairing_sub_left {p q : ℝ≥0∞} [p.HolderConjugate q]
    (g₁ g₂ : Lp ℝ q (volume : Measure unitInterval))
    (f : Lp ℝ p (volume : Measure unitInterval)) :
    lpDualPairing (g₁ - g₂) f = lpDualPairing g₁ f - lpDualPairing g₂ f := by
  rw [sub_eq_add_neg, lpDualPairing_add_left, ← neg_one_smul ℝ g₂, lpDualPairing_smul_left]
  ring

/-- Subtraction in the right argument of `lpDualPairing`. -/
theorem lpDualPairing_sub_right {p q : ℝ≥0∞} [p.HolderConjugate q]
    (g : Lp ℝ q (volume : Measure unitInterval))
    (f₁ f₂ : Lp ℝ p (volume : Measure unitInterval)) :
    lpDualPairing g (f₁ - f₂) = lpDualPairing g f₁ - lpDualPairing g f₂ := by
  rw [lpDualPairing_comm, lpDualPairing_sub_left, lpDualPairing_comm g f₁, lpDualPairing_comm g f₂]

/-- Zero in the left argument of `lpDualPairing`. -/
@[simp]
theorem lpDualPairing_zero_left {p q : ℝ≥0∞} (f : Lp ℝ p (volume : Measure unitInterval)) :
    lpDualPairing (0 : Lp ℝ q (volume : Measure unitInterval)) f = 0 := by
  simpa using lpDualPairing_smul_left (0 : ℝ) (0 : Lp ℝ q volume) f

/-- Zero in the right argument of `lpDualPairing`. -/
@[simp]
theorem lpDualPairing_zero_right {p q : ℝ≥0∞} (g : Lp ℝ q (volume : Measure unitInterval)) :
    lpDualPairing g (0 : Lp ℝ p (volume : Measure unitInterval)) = 0 := by
  simpa using lpDualPairing_smul_right (0 : ℝ) g (0 : Lp ℝ p volume)

/-- Biorthogonality `⟨h_I^n, h_J^m⟩ = if (n, I) = (m, J) then |I| else 0` across `L^q × L^p`. -/
theorem lpDualPairing_romegaHaarLp {p q : ℝ≥0∞} (n m : ℕ) (I J : DyadicIdx) :
    lpDualPairing (romegaHaarLp q n I) (romegaHaarLp p m J) =
      if n = m ∧ I = J then I.measure else 0 := by
  rw [lpDualPairing_def]
  have hae : (fun t ↦ (romegaHaarLp q n I : unitInterval → ℝ) t *
      (romegaHaarLp p m J : unitInterval → ℝ) t) =ᵐ[volume]
      (fun t ↦ romegaHaarFun n I t * romegaHaarFun m J t) := by
    filter_upwards [coeFn_romegaHaarLp q n I, coeFn_romegaHaarLp p m J] with t ht1 ht2
    rw [ht1, ht2]
  rw [integral_congr_ae hae]
  by_cases hnm : n = m
  · subst hnm
    simpa only [true_and] using integral_romegaHaarFun_mul_same n I J
  · simpa only [hnm, false_and, ↓reduceIte] using integral_romegaHaarFun_mul_ne hnm I J

/-- An operator `T : R_ω^{p,0} →L[ℝ] R_ω^{p,0}` is **diagonal** with respect to `(h_I^n)` if each
`h_I^n` is an eigenvector of `T`. -/
def IsRomegaDiagonal {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) : Prop :=
  ∀ x : DOmegaIdx, ∃ c : ℝ, T (romegaHaarZero p x) = c • romegaHaarZero p x

/-- Definitional unfolding of `IsRomegaDiagonal`. -/
theorem isRomegaDiagonal_def {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) :
    IsRomegaDiagonal T =
      ∀ x : DOmegaIdx, ∃ c : ℝ, T (romegaHaarZero p x) = c • romegaHaarZero p x :=
  (rfl)

/-- The `(n, I)`-th diagonal entry `|I|^{-1} ⟨h_I^n, T h_I^n⟩` of `T : R_ω^{p,0} →L[ℝ] R_ω^{p,0}`
(Notation 5.1(b), `R_omega_p.tex:783`). -/
def romegaDiagEntry {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ≥0∞)
    (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) (x : DOmegaIdx) : ℝ :=
  x.interval.measure⁻¹ *
    lpDualPairing (romegaHaarLp q x.level x.interval) (T (romegaHaarZero p x)).1

/-- Definitional unfolding of `romegaDiagEntry`. -/
theorem romegaDiagEntry_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ≥0∞)
    (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) (x : DOmegaIdx) :
    romegaDiagEntry q T x =
      x.interval.measure⁻¹ *
        lpDualPairing (romegaHaarLp q x.level x.interval) (T (romegaHaarZero p x)).1 :=
  (rfl)

/-- If `T` is diagonal, `T(h_I^n) = romegaDiagEntry q T (n, I) • h_I^n`. -/
theorem IsRomegaDiagonal.apply_romegaHaarZero {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ≥0∞)
    {T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p} (hT : IsRomegaDiagonal T)
    (x : DOmegaIdx) :
    T (romegaHaarZero p x) = romegaDiagEntry q T x • romegaHaarZero p x := by
  obtain ⟨c, hc⟩ := hT x
  suffices h : romegaDiagEntry q T x = c by rw [h, hc]
  rw [romegaDiagEntry_def, hc, Submodule.coe_smul, lpDualPairing_smul_right, coe_romegaHaarZero,
    lpDualPairing_romegaHaarLp]
  simp only [true_and, ↓reduceIte]
  rw [mul_left_comm, inv_mul_cancel₀ x.interval.measure_pos.ne', mul_one]

/-- Bound `|romegaDiagEntry q T x| ≤ ‖T‖` for conjugate exponents `1 ≤ p, q < ∞`. -/
theorem abs_romegaDiagEntry_le_opNorm {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) (x : DOmegaIdx) :
    |romegaDiagEntry q T x| ≤ ‖T‖ := by
  rw [romegaDiagEntry_def, abs_mul, abs_of_pos (inv_pos.mpr x.interval.measure_pos)]
  have h1 : |lpDualPairing (romegaHaarLp q x.level x.interval) (T (romegaHaarZero p x)).1| ≤
      ‖romegaHaarLp q x.level x.interval‖ * ‖(T (romegaHaarZero p x)).1‖ :=
    abs_lpDualPairing_le hp hq _ _
  have h2 : ‖(T (romegaHaarZero p x)).1‖ ≤ ‖T‖ * ‖romegaHaarZero p x‖ := T.le_opNorm _
  have h3 : ‖romegaHaarZero p x‖ = ‖romegaHaarLp p x.level x.interval‖ := rfl
  have h4 : ‖romegaHaarLp p x.level x.interval‖ * ‖romegaHaarLp q x.level x.interval‖ =
      x.interval.measure :=
    norm_romegaHaarLp_mul_conj Fact.out hp Fact.out hq x.level x.interval
  calc x.interval.measure⁻¹ *
        |lpDualPairing (romegaHaarLp q x.level x.interval) (T (romegaHaarZero p x)).1|
      ≤ x.interval.measure⁻¹ *
          (‖romegaHaarLp q x.level x.interval‖ * (‖T‖ * ‖romegaHaarLp p x.level x.interval‖)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (inv_nonneg.mpr x.interval.measure_pos.le)
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [← h3]; exact h2
    _ = ‖T‖ * (x.interval.measure⁻¹ *
          (‖romegaHaarLp p x.level x.interval‖ * ‖romegaHaarLp q x.level x.interval‖)) := by ring
    _ = ‖T‖ := by rw [h4, inv_mul_cancel₀ x.interval.measure_pos.ne', mul_one]

/-- The set `𝒟(T) = { |I|^{-1} ⟨h_I^n, T h_I^n⟩ : (n, I) ∈ 𝒟_ω }` of diagonal entries of `T`
(Notation 5.1(b), `R_omega_p.tex:783`). -/
def romegaDiagSet {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ≥0∞)
    (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) : Set ℝ :=
  Set.range (romegaDiagEntry q T)

/-- Definitional unfolding of `romegaDiagSet`. -/
theorem romegaDiagSet_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ≥0∞)
    (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) :
    romegaDiagSet q T = Set.range (romegaDiagEntry q T) :=
  (rfl)

/-- The set `𝒜(𝒟(T))` of averages of nonempty finite subsets of `𝒟(T)`
(Notation 5.1(b), `R_omega_p.tex:785`). -/
def romegaDiagAvgSet {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ≥0∞)
    (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) : Set ℝ :=
  { r : ℝ | ∃ s : Finset DOmegaIdx, s.Nonempty ∧
    r = (s.card : ℝ)⁻¹ * ∑ x ∈ s, romegaDiagEntry q T x }

/-- Definitional unfolding of `romegaDiagAvgSet`. -/
theorem romegaDiagAvgSet_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ≥0∞)
    (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) :
    romegaDiagAvgSet q T =
      { r : ℝ | ∃ s : Finset DOmegaIdx, s.Nonempty ∧
        r = (s.card : ℝ)⁻¹ * ∑ x ∈ s, romegaDiagEntry q T x } :=
  (rfl)

/-- Every finite average in `𝒜(𝒟(T))` lies in the convex hull of `𝒟(T)`. -/
theorem romegaDiagAvgSet_subset_convexHull {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ≥0∞)
    (T : romegaZeroSubspace p →L[ℝ] romegaZeroSubspace p) :
    romegaDiagAvgSet q T ⊆ convexHull ℝ (romegaDiagSet q T) := by
  rw [romegaDiagAvgSet_def, romegaDiagSet_def]
  rintro r ⟨s, hsne, hr⟩
  rw [hr, show (s.card : ℝ)⁻¹ * ∑ x ∈ s, romegaDiagEntry q T x =
      s.centerMass (fun _ ↦ (1 : ℝ)) (romegaDiagEntry q T) by simp [Finset.centerMass]]
  exact Finset.centerMass_mem_convexHull s (fun _ _ ↦ zero_le_one)
    (by simp [hsne.card_pos]) fun x _ ↦ ⟨x, rfl⟩

end Papers.arxiv_2401_09583.BRS
