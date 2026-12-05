module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: el Houcein el Abdalaoui, Michael Lin, "Mean
   ergodic theorems in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$", arXiv:2401.00567,
   https://arxiv.org/abs/2401.00567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00567.LrMajorTower

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Order.IntermediateValue
import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Buczolich–Major $L^r$ Divergence Example (`arXiv:2401.00567`, §2)

Proves `Proposition \ref{major}` and its accompanying Remark from el Abdalaoui and Lin
(`arXiv:2401.00567`): for the alternating Liouville rotations $(\alpha, \beta)$ and the
Rokhlin-tower series $F = \sum_{j=0}^\infty (f_{2j} - f_{2j+1})$ constructed in
`Papers.arxiv_2401_00567.LrMajorTower`, we have $F \in L^r(\mathbb{T})$ for all $0 < r < 1/3$,
while $M_n(T_\alpha)F \to \mathbf{1}$ and $M_n(T_\beta)F \to \mathbf{0}$ both in $L^r(\mathbb{T})$
and almost everywhere.

## Main declarations
- `majorF`: the alternating Rokhlin-tower function $\sum_{j=0}^\infty (f_{2j} - f_{2j+1})$.
- `exists_irrational_rotations_tendstoLr_one_zero`: `Proposition \ref{major}` and Remark for
  real-valued functions on `UnitAddCircle`.
- `exists_irrational_rotations_tendstoLr_one_zero_complex`: complex-valued counterpart.

## Source correspondence
Section 2 (`Proposition \ref{major}` and Remark) of `main.tex`
(lines 210–349).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2401_00567

section GridAvoidance

private lemma norm_coe_unitAddCircle_le_abs (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ |t| := by
  rw [UnitAddCircle.norm_eq]
  simpa only [Int.cast_zero, sub_zero] using round_le t 0

private lemma nsmul_coe_ne_zero_of_dvd {a b : ℕ} (hab : a ∣ b) {x : UnitAddCircle}
    (hx : b • x ≠ 0) : a • x ≠ 0 := by
  intro ha; rcases hab with ⟨c, rfl⟩; apply hx; rw [mul_nsmul, ha, smul_zero]

private lemma int_floor_eq_of_avoid {c u δ : ℝ}
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, ((c * (u + s * δ) : ℝ) : UnitAddCircle) ≠ 0) :
    Int.floor (c * u) = Int.floor (c * (u + δ)) := by
  let g : ℝ → ℝ := fun s ↦ c * (u + s * δ)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
  have hg_not_int : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℤ, g s ≠ (z : ℝ) := by
    intro s hs z hgz; apply havoid s hs; change ((g s : ℝ) : UnitAddCircle) = 0
    rw [hgz, ← zsmul_one z, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  let z : ℤ := Int.floor (g 0)
  have hlo : (z : ℝ) ≤ g 1 := by
    by_contra hlt; push Not at hlt
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' zero_le_one hg_cont ⟨hlt.le, Int.floor_le (g 0)⟩
    exact hg_not_int s hs z hgs
  have hhi : g 1 < (z : ℝ) + 1 := by
    by_contra hge; push Not at hge
    have hmem : ((z + 1 : ℤ) : ℝ) ∈ Set.Icc (g 0) (g 1) := by
      push_cast; exact ⟨(Int.lt_floor_add_one (g 0)).le, hge⟩
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc zero_le_one hg_cont hmem
    exact hg_not_int s hs (z + 1) hgs
  simpa [g, z] using (Int.floor_eq_iff.mpr ⟨hlo, hhi⟩).symm

private lemma binIdx_eq_intFloor (k : ℕ) (v : ℝ) :
    (binIdx k (v : UnitAddCircle) : ℤ) =
      Int.floor (((QSeq k * QSeq (k + 1) : ℕ) : ℝ) * v) -
        (QSeq k : ℤ) * Int.floor ((QSeq (k + 1) : ℝ) * v) := by
  rw [binIdx_def]
  have hQ : QSeq (k + 1) • (v : UnitAddCircle) =
      (((QSeq (k + 1) : ℝ) * v : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  rw [hQ, uCoord0_coe_eq_fract]
  have hy_nn : 0 ≤ Int.fract ((QSeq (k + 1) : ℝ) * v) * (QSeq k : ℝ) :=
    mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg _)
  rw [Int.natCast_floor_eq_floor hy_nn, Int.fract]
  have hsplit : ((QSeq (k + 1) : ℝ) * v - (Int.floor ((QSeq (k + 1) : ℝ) * v) : ℝ)) *
        (QSeq k : ℝ) =
      ((QSeq k * QSeq (k + 1) : ℕ) : ℝ) * v -
        (((QSeq k : ℤ) * Int.floor ((QSeq (k + 1) : ℝ) * v) : ℤ) : ℝ) := by
    push_cast; ring
  rw [hsplit, Int.floor_sub_intCast]

private lemma rotMap_iterate_coe (k i : ℕ) (v : ℝ) :
    (rotMap k)^[i] (v : UnitAddCircle) = ((v + (i : ℝ) * rVal k : ℝ) : UnitAddCircle) := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, rotMap_def, ← AddCircle.coe_add]
    congr 1; push_cast; ring

private lemma towerF_eq_of_avoid (m : ℕ) : ∀ n ≤ m + 1, ∀ (u δ : ℝ),
    (∀ s ∈ Set.Icc (0 : ℝ) 1, DSeq (m + 1) • ((u + s * δ : ℝ) : UnitAddCircle) ≠ 0) →
    towerF n (u : UnitAddCircle) = towerF n ((u + δ : ℝ) : UnitAddCircle) := by
  intro n
  induction n with
  | zero => intro _ u δ _; simp [towerF_zero]
  | succ k ih =>
    intro hn u δ havoid
    have hk : k ≤ m := Nat.le_of_succ_le_succ hn
    have hfl1 : Int.floor ((QSeq (k + 1) : ℝ) * u) =
        Int.floor ((QSeq (k + 1) : ℝ) * (u + δ)) := by
      refine int_floor_eq_of_avoid fun s hs ↦ ?_
      rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
      exact nsmul_coe_ne_zero_of_dvd (QSeq_dvd_DSeq (Nat.succ_le_succ hk)) (havoid s hs)
    have hfl2 : Int.floor (((QSeq k * QSeq (k + 1) : ℕ) : ℝ) * u) =
        Int.floor (((QSeq k * QSeq (k + 1) : ℕ) : ℝ) * (u + δ)) := by
      refine int_floor_eq_of_avoid fun s hs ↦ ?_
      rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
      exact nsmul_coe_ne_zero_of_dvd (QSeq_mul_succ_dvd_DSeq hk) (havoid s hs)
    have hbin : binIdx k (u : UnitAddCircle) = binIdx k ((u + δ : ℝ) : UnitAddCircle) :=
      Nat.cast_injective (R := ℤ) (by rw [binIdx_eq_intFloor, binIdx_eq_intFloor, hfl1, hfl2])
    have hcy : cyclePos k (u : UnitAddCircle) = cyclePos k ((u + δ : ℝ) : UnitAddCircle) := by
      rw [cyclePos_def, cyclePos_def, binZMod_def, binZMod_def, hbin]
    have hshift : ∀ i : ℕ, towerF k ((rotMap k)^[i] (u : UnitAddCircle)) =
        towerF k ((rotMap k)^[i] ((u + δ : ℝ) : UnitAddCircle)) := by
      intro i
      rw [rotMap_iterate_coe, rotMap_iterate_coe,
        show u + δ + (i : ℝ) * rVal k = (u + (i : ℝ) * rVal k) + δ by ring]
      refine ih (hk.trans (Nat.le_succ m)) (u + (i : ℝ) * rVal k) δ fun s hs ↦ ?_
      rcases QSeq_dvd_DSeq (hk.trans (Nat.le_succ m)) with ⟨c, hc⟩
      have hQ_ne : (QSeq k : ℝ) ≠ 0 := by exact_mod_cast (QSeq_pos k).ne'
      have hint : (DSeq (m + 1) : ℝ) * ((i : ℝ) * rVal k) = ((c * i * numVal k : ℕ) : ℝ) := by
        have hcR : (DSeq (m + 1) : ℝ) = (QSeq k : ℝ) * (c : ℝ) := by exact_mod_cast hc
        rw [rVal_def, hcR]; push_cast; field_simp [hQ_ne]
      have harg : DSeq (m + 1) • ((u + (i : ℝ) * rVal k + s * δ : ℝ) : UnitAddCircle) =
          DSeq (m + 1) • ((u + s * δ : ℝ) : UnitAddCircle) := by
        have hmul0 : DSeq (m + 1) • (((i : ℝ) * rVal k : ℝ) : UnitAddCircle) = 0 := by
          rw [← AddCircle.coe_nsmul (1 : ℝ) (n := DSeq (m + 1)), nsmul_eq_mul, hint,
            ← nsmul_one (c * i * numVal k), AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero]
        rw [show u + (i : ℝ) * rVal k + s * δ = (u + s * δ) + (i : ℝ) * rVal k by ring,
          AddCircle.coe_add, smul_add, hmul0, add_zero]
      rw [harg]; exact havoid s hs
    have h0 : towerF k (u : UnitAddCircle) = towerF k ((u + δ : ℝ) : UnitAddCircle) := by
      simpa using hshift 0
    rw [towerF_succ, towerF_succ, hcy, h0]
    rw [Finset.sum_congr rfl fun i _ ↦ hshift i]

private lemma towerG_eq_of_avoid (m : ℕ) {u δ : ℝ}
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, DSeq (m + 1) • ((u + s * δ : ℝ) : UnitAddCircle) ≠ 0) :
    towerG m (u : UnitAddCircle) = towerG m ((u + δ : ℝ) : UnitAddCircle) := by
  rw [towerG_def, towerG_def, towerF_eq_of_avoid m (m + 1) le_rfl u δ havoid,
    towerF_eq_of_avoid m m (Nat.le_succ m) u δ havoid]

end GridAvoidance

section DriftAndShifting

private noncomputable def DriftSet (m L : ℕ) : Set UnitAddCircle :=
  {x : UnitAddCircle |
    ‖DSeq (m + 1) • x‖ ≤ (DSeq (m + 1) : ℝ) * (L : ℝ) * |thetaVal m - rVal m|}

private noncomputable def towerDrift (m : ℕ) : Set UnitAddCircle := DriftSet m (L1 m)
private noncomputable def towerDrift' (m : ℕ) : Set UnitAddCircle := DriftSet m (L2 m)

private lemma measurableSet_driftSet (m L : ℕ) : MeasurableSet (DriftSet m L) :=
  measurableSet_le (continuous_norm.measurable.comp (continuous_nsmul _).measurable)
    measurable_const

private lemma measurableSet_towerDrift (m : ℕ) : MeasurableSet (towerDrift m) :=
  measurableSet_driftSet m (L1 m)

private lemma measurableSet_towerDrift' (m : ℕ) : MeasurableSet (towerDrift' m) :=
  measurableSet_driftSet m (L2 m)

private lemma volume_real_driftSet_le (m L : ℕ) :
    (volume : Measure UnitAddCircle).real (DriftSet m L) ≤
      4 * (DSeq (m + 1) : ℝ) * (L : ℝ) / (QSeq (m + 2) : ℝ) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let η : ℝ := (DSeq (m + 1) : ℝ) * (L : ℝ) * |thetaVal m - rVal m|
  have hη0 : 0 ≤ η :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (abs_nonneg _)
  let S : Set UnitAddCircle := {y : UnitAddCircle | ‖y‖ ≤ η}
  have hS_meas : MeasurableSet S := measurableSet_le continuous_norm.measurable measurable_const
  have hpre : (fun x : UnitAddCircle ↦ DSeq (m + 1) • x) ⁻¹' S = DriftSet m L := rfl
  have hvol_eq : (volume : Measure UnitAddCircle) (DriftSet m L) = volume S := by
    rw [← hpre]
    exact (measurePreserving_nsmul_unitAddCircle (DSeq_pos (m + 1)).ne').measure_preimage
      hS_meas.nullMeasurableSet
  let g : ℝ → ℝ≥0∞ := (Set.Iic η).indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Iic
  have hind : (fun y : UnitAddCircle ↦ g ‖y‖) = S.indicator (1 : UnitAddCircle → ℝ≥0∞) := by
    ext y; dsimp only [g]; by_cases hy : ‖y‖ ≤ η
    · have hyS : y ∈ S := hy
      rw [Set.indicator_of_mem hyS, Pi.one_apply, Set.indicator_of_mem (Set.mem_Iic.mpr hy)]
    · have hyS : y ∉ S := hy
      rw [Set.indicator_of_notMem hyS, Set.indicator_of_notMem (mt Set.mem_Iic.mp hy)]
  have hset_eq : Set.Iic η ∩ Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) η := by
    ext t; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  have hvol_le : (volume : Measure UnitAddCircle) S ≤ ENNReal.ofReal (2 * η) := by
    rw [← lintegral_indicator_one hS_meas, ← hind]
    refine (AddCircle.lintegral_comp_norm_le hg_meas).trans ?_
    have hlin : ∫⁻ t in Set.Ioi (0 : ℝ), g t ∂volume = ENNReal.ofReal η := by
      dsimp only [g]
      rw [setLIntegral_indicator measurableSet_Iic, hset_eq,
        setLIntegral_const (Set.Ioc (0 : ℝ) η) (1 : ℝ≥0∞),
        Real.volume_Ioc, sub_zero, one_mul]
    rw [hlin, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
  have hreal : (volume : Measure UnitAddCircle).real (DriftSet m L) ≤ 2 * η := by
    rw [measureReal_def, hvol_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg zero_le_two hη0))
  have herr := abs_thetaVal_sub_rVal_le m
  calc (volume : Measure UnitAddCircle).real (DriftSet m L)
      ≤ 2 * η := hreal
    _ = 2 * ((DSeq (m + 1) : ℝ) * (L : ℝ) * |thetaVal m - rVal m|) := rfl
    _ ≤ 2 * ((DSeq (m + 1) : ℝ) * (L : ℝ) * (2 / (QSeq (m + 2) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herr ?_) zero_le_two
        exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = 4 * (DSeq (m + 1) : ℝ) * (L : ℝ) / (QSeq (m + 2) : ℝ) := by ring

private lemma mul_volume_real_towerDrift_le (m : ℕ) :
    (8 * (SSeq (m + 1) : ℝ) ^ 2 / epsSeq m) *
        (volume : Measure UnitAddCircle).real (towerDrift m) ≤ epsSeq m ^ 2 := by
  have hQ2_ge : 400 * (DSeq (m + 1) : ℝ) * (L1 m : ℝ) * (SSeq (m + 1) : ℝ) ^ 2 *
      (invEps m : ℝ) ^ 5 ≤ (QSeq (m + 2) : ℝ) := by
    have := drift_QSeq_ge m; have hL2 := L2_def m
    exact_mod_cast (by
      nlinarith [show 100 * DSeq (m + 1) * L2 m * SSeq (m + 1) * invEps m ^ 4 =
        400 * DSeq (m + 1) * L1 m * SSeq (m + 1) ^ 2 * invEps m ^ 5 by rw [hL2]; ring])
  have hden_pos : 0 < 400 * (DSeq (m + 1) : ℝ) * (L1 m : ℝ) * (SSeq (m + 1) : ℝ) ^ 2 *
      (invEps m : ℝ) ^ 5 := by
    have := DSeq_pos (m + 1); have := L1_pos m
    have := SSeq_pos (m + 1); have := invEps_pos m; positivity
  have h1 : (8 * (SSeq (m + 1) : ℝ) ^ 2 / epsSeq m) *
      (volume : Measure UnitAddCircle).real (towerDrift m) ≤
      32 * (DSeq (m + 1) : ℝ) * (L1 m : ℝ) * (SSeq (m + 1) : ℝ) ^ 2 * (epsSeq m)⁻¹ /
        (QSeq (m + 2) : ℝ) :=
    (mul_le_mul_of_nonneg_left (volume_real_driftSet_le m (L1 m))
      (div_nonneg (by positivity) (epsSeq_pos m).le)).trans_eq (by ring)
  have hinv := epsSeq_inv_le_invEps m
  have h2a : 32 * (DSeq (m + 1) : ℝ) * (L1 m : ℝ) * (SSeq (m + 1) : ℝ) ^ 2 * (epsSeq m)⁻¹ /
      (QSeq (m + 2) : ℝ) ≤
      32 * (DSeq (m + 1) : ℝ) * (L1 m : ℝ) * (SSeq (m + 1) : ℝ) ^ 2 * (invEps m : ℝ) /
        (400 * (DSeq (m + 1) : ℝ) * (L1 m : ℝ) * (SSeq (m + 1) : ℝ) ^ 2 *
          (invEps m : ℝ) ^ 5) :=
    div_le_div₀ (by positivity) (by gcongr) hden_pos hQ2_ge
  have h2b : 32 * (DSeq (m + 1) : ℝ) * (L1 m : ℝ) * (SSeq (m + 1) : ℝ) ^ 2 * (invEps m : ℝ) /
      (400 * (DSeq (m + 1) : ℝ) * (L1 m : ℝ) * (SSeq (m + 1) : ℝ) ^ 2 *
        (invEps m : ℝ) ^ 5) = (32 / 400 : ℝ) * ((invEps m : ℝ)⁻¹) ^ 4 := by
    have hD : (DSeq (m + 1) : ℝ) ≠ 0 := by exact_mod_cast (DSeq_pos (m + 1)).ne'
    have hL : (L1 m : ℝ) ≠ 0 := by exact_mod_cast (L1_pos m).ne'
    have hS : (SSeq (m + 1) : ℝ) ≠ 0 := by exact_mod_cast (SSeq_pos (m + 1)).ne'
    have hi : (invEps m : ℝ) ≠ 0 := by exact_mod_cast (invEps_pos m).ne'
    field_simp [hD, hL, hS, hi]
  have h3 : (32 / 400 : ℝ) * ((invEps m : ℝ)⁻¹) ^ 4 ≤ epsSeq m ^ 2 := by
    have h4 : (32 / 400 : ℝ) * ((invEps m : ℝ)⁻¹) ^ 4 ≤ 1 * epsSeq m ^ 4 := by
      gcongr
      · norm_num
      · exact inv_invEps_le_epsSeq m
    exact h4.trans (by
      simpa using pow_le_pow_of_le_one (epsSeq_pos m).le (epsSeq_le_one m) (by decide : 2 ≤ 4))
  exact h1.trans ((h2a.trans_eq h2b).trans h3)

private lemma mul_volume_real_towerDrift'_le (m : ℕ) :
    2 * (SSeq (m + 1) : ℝ) * (volume : Measure UnitAddCircle).real (towerDrift' m) ≤
      epsSeq m ^ 2 := by
  have hQ2_ge : 100 * (DSeq (m + 1) : ℝ) * (L2 m : ℝ) * (SSeq (m + 1) : ℝ) *
      (invEps m : ℝ) ^ 4 ≤ (QSeq (m + 2) : ℝ) := by
    have := drift_QSeq_ge m; exact_mod_cast (by omega :
      100 * DSeq (m + 1) * L2 m * SSeq (m + 1) * invEps m ^ 4 ≤ QSeq (m + 2))
  have hden_pos : 0 < 100 * (DSeq (m + 1) : ℝ) * (L2 m : ℝ) * (SSeq (m + 1) : ℝ) *
      (invEps m : ℝ) ^ 4 := by
    have := DSeq_pos (m + 1); have := L2_pos m
    have := SSeq_pos (m + 1); have := invEps_pos m; positivity
  have h1 : 2 * (SSeq (m + 1) : ℝ) * (volume : Measure UnitAddCircle).real (towerDrift' m) ≤
      (8 * (DSeq (m + 1) : ℝ) * (L2 m : ℝ) * (SSeq (m + 1) : ℝ)) / (QSeq (m + 2) : ℝ) :=
    (mul_le_mul_of_nonneg_left (volume_real_driftSet_le m (L2 m))
      (by positivity)).trans_eq (by ring)
  have h2 : (8 * (DSeq (m + 1) : ℝ) * (L2 m : ℝ) * (SSeq (m + 1) : ℝ)) / (QSeq (m + 2) : ℝ) ≤
      (8 / 100 : ℝ) * ((invEps m : ℝ)⁻¹) ^ 4 := by
    refine (div_le_div_of_nonneg_left (by positivity) hden_pos hQ2_ge).trans_eq ?_
    have hD : (DSeq (m + 1) : ℝ) ≠ 0 := by exact_mod_cast (DSeq_pos (m + 1)).ne'
    have hL : (L2 m : ℝ) ≠ 0 := by exact_mod_cast (L2_pos m).ne'
    have hS : (SSeq (m + 1) : ℝ) ≠ 0 := by exact_mod_cast (SSeq_pos (m + 1)).ne'
    have hi : (invEps m : ℝ) ≠ 0 := by exact_mod_cast (invEps_pos m).ne'
    field_simp [hD, hL, hS, hi]
  have h3 : (8 / 100 : ℝ) * ((invEps m : ℝ)⁻¹) ^ 4 ≤ epsSeq m ^ 2 := by
    have h4 : (8 / 100 : ℝ) * ((invEps m : ℝ)⁻¹) ^ 4 ≤ 1 * epsSeq m ^ 4 := by
      gcongr
      · norm_num
      · exact inv_invEps_le_epsSeq m
    exact h4.trans (by
      simpa using pow_le_pow_of_le_one (epsSeq_pos m).le (epsSeq_le_one m) (by decide : 2 ≤ 4))
  exact h1.trans (h2.trans h3)

private lemma volume_real_towerDrift'_le (m : ℕ) :
    (volume : Measure UnitAddCircle).real (towerDrift' m) ≤ epsSeq m ^ 2 := by
  have hS : (1 : ℝ) ≤ 2 * (SSeq (m + 1) : ℝ) := by
    have : (1 : ℝ) ≤ SSeq (m + 1) := by exact_mod_cast SSeq_pos (m + 1)
    linarith
  exact (le_mul_of_one_le_left measureReal_nonneg hS).trans (mul_volume_real_towerDrift'_le m)

private lemma thetaMap_iterate_coe (m k : ℕ) (v : ℝ) :
    (thetaMap m)^[k] (v : UnitAddCircle) =
      ((v + (k : ℝ) * thetaVal m : ℝ) : UnitAddCircle) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, thetaMap_def, ← AddCircle.coe_add]
    congr 1; push_cast; ring

private lemma towerG_thetaMap_iterate_eq_rotMap (m L k : ℕ) (hk : k ≤ L) {x : UnitAddCircle}
    (hx : x ∉ DriftSet m L) :
    towerG m ((thetaMap m)^[k] x) = towerG m ((rotMap m)^[k] x) := by
  let u : ℝ := uCoord0 x + (k : ℝ) * rVal m
  let δ : ℝ := (k : ℝ) * (thetaVal m - rVal m)
  have hrot : (u : UnitAddCircle) = (rotMap m)^[k] x := by
    rw [show x = (uCoord0 x : UnitAddCircle) from (coe_uCoord0 x).symm, rotMap_iterate_coe]
  have htheta : ((u + δ : ℝ) : UnitAddCircle) = (thetaMap m)^[k] x := by
    rw [show x = (uCoord0 x : UnitAddCircle) from (coe_uCoord0 x).symm, thetaMap_iterate_coe]
    congr 1; dsimp [u, δ]; ring
  rw [← hrot, ← htheta]
  refine (towerG_eq_of_avoid m fun s hs h0 ↦ hx ?_).symm
  rcases QSeq_dvd_DSeq (Nat.le_succ m) with ⟨c, hc⟩
  have hQ_ne : (QSeq m : ℝ) ≠ 0 := by exact_mod_cast (QSeq_pos m).ne'
  have hint : (DSeq (m + 1) : ℝ) * ((k : ℝ) * rVal m) = ((c * k * numVal m : ℕ) : ℝ) := by
    have hcR : (DSeq (m + 1) : ℝ) = (QSeq m : ℝ) * (c : ℝ) := by exact_mod_cast hc
    rw [rVal_def, hcR]; push_cast; field_simp [hQ_ne]
  have hsum : DSeq (m + 1) • ((u + s * δ : ℝ) : UnitAddCircle) =
      DSeq (m + 1) • x + (((DSeq (m + 1) : ℝ) * (s * δ) : ℝ) : UnitAddCircle) := by
    rw [show u + s * δ = uCoord0 x + (k : ℝ) * rVal m + s * δ from rfl, AddCircle.coe_add,
      AddCircle.coe_add, smul_add, smul_add, coe_uCoord0,
      ← AddCircle.coe_nsmul (1 : ℝ) (n := DSeq (m + 1)), nsmul_eq_mul, hint,
      ← nsmul_one (c * k * numVal m), AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero,
      add_zero, ← AddCircle.coe_nsmul (1 : ℝ) (n := DSeq (m + 1)), nsmul_eq_mul]
  rw [hsum, add_eq_zero_iff_eq_neg] at h0
  rw [DriftSet, mem_ofPred_eq, h0, norm_neg]
  have hkL : (k : ℝ) ≤ L := by exact_mod_cast hk
  calc ‖(((DSeq (m + 1) : ℝ) * (s * δ) : ℝ) : UnitAddCircle)‖
      ≤ |(DSeq (m + 1) : ℝ) * (s * δ)| := norm_coe_unitAddCircle_le_abs _
    _ = (DSeq (m + 1) : ℝ) * s * (k : ℝ) * |thetaVal m - rVal m| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ _),
          abs_of_nonneg hs.1, abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)]; ring
    _ ≤ (DSeq (m + 1) : ℝ) * 1 * (L : ℝ) * |thetaVal m - rVal m| := by
        have h1 : (DSeq (m + 1) : ℝ) * s ≤ (DSeq (m + 1) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg _)
        have h2 : (DSeq (m + 1) : ℝ) * s * (k : ℝ) ≤ (DSeq (m + 1) : ℝ) * 1 * (L : ℝ) :=
          mul_le_mul h1 hkL (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
        exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    _ = (DSeq (m + 1) : ℝ) * (L : ℝ) * |thetaVal m - rVal m| := by ring

private lemma cesaroAvg_thetaMap_eq_rotMap_of_notMem_driftSet (m L N : ℕ) (hN : N ≤ L + 1)
    {x : UnitAddCircle} (hx : x ∉ DriftSet m L) :
    cesaroAvg (thetaMap m) N (towerG m) x = cesaroAvg (rotMap m) N (towerG m) x := by
  simp only [cesaroAvg_apply, koopman_iterate_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦
    towerG_thetaMap_iterate_eq_rotMap m L k
      (Nat.lt_succ_iff.mp ((Finset.mem_range.mp hk).trans_le hN)) hx

private lemma abs_cesaroAvg_thetaMap_L1_le_epsSeq (m : ℕ) {x : UnitAddCircle}
    (hx : x ∉ towerDrift m) : |cesaroAvg (thetaMap m) (L1 m) (towerG m) x| ≤ epsSeq m := by
  rw [cesaroAvg_thetaMap_eq_rotMap_of_notMem_driftSet m (L1 m) (L1 m) (Nat.le_succ _) hx]
  refine (abs_cesaroAvg_rotMap_towerG_le m (L1 m) (L1_pos m) x).trans ?_
  have hS : (SSeq (m + 1) : ℝ) ≠ 0 := by exact_mod_cast (SSeq_pos (m + 1)).ne'
  have hi_pos : (0 : ℝ) < invEps m := by exact_mod_cast invEps_pos m
  have hL1 : (L1 m : ℝ) = 2 * (SSeq (m + 1) : ℝ) * (invEps m : ℝ) := by
    rw [L1_def, SSeq_succ]; push_cast; ring
  rw [hL1, show (SSeq (m + 1) : ℝ) / (2 * (SSeq (m + 1) : ℝ) * (invEps m : ℝ)) =
      (2 * (invEps m : ℝ))⁻¹ by field_simp [hS, hi_pos.ne']]
  exact (inv_anti₀ hi_pos (by linarith)).trans (inv_invEps_le_epsSeq m)

private noncomputable def badSet (m : ℕ) : Set UnitAddCircle :=
  {x : UnitAddCircle | ∃ n : ℕ, 1 ≤ n ∧
    epsSeq m / (4 * (SSeq (m + 1) : ℝ)) <
      |birkhoffAverage ℝ (thetaMap m) ((towerDrift m).indicator (fun _ ↦ (1 : ℝ))) n x|}

private lemma measurable_thetaMap (m : ℕ) : Measurable (thetaMap m) :=
  (continuous_id.add continuous_const).measurable

private lemma measurableSet_badSet (m : ℕ) : MeasurableSet (badSet m) := by
  have hind_m : Measurable ((towerDrift m).indicator (fun _ : UnitAddCircle ↦ (1 : ℝ))) :=
    measurable_const.indicator (measurableSet_towerDrift m)
  have hset : badSet m = ⋃ n : ℕ, ⋃ (_ : 1 ≤ n),
      {x : UnitAddCircle | epsSeq m / (4 * (SSeq (m + 1) : ℝ)) <
        |birkhoffAverage ℝ (thetaMap m) ((towerDrift m).indicator (fun _ ↦ (1 : ℝ))) n x|} := by
    ext x; simp [badSet]
  rw [hset]
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ ?_
  have hb_meas : Measurable (fun x : UnitAddCircle ↦
      birkhoffAverage ℝ (thetaMap m) ((towerDrift m).indicator (fun _ ↦ (1 : ℝ))) n x) := by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    exact (Finset.measurable_sum _ fun k _ ↦
      hind_m.comp ((measurable_thetaMap m).iterate k)).const_mul _
  exact measurableSet_lt measurable_const (continuous_abs.measurable.comp hb_meas)

private lemma mul_volume_real_badSet_le (m : ℕ) :
    2 * (SSeq (m + 1) : ℝ) * (volume : Measure UnitAddCircle).real (badSet m) ≤ epsSeq m ^ 2 := by
  classical
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  let f : UnitAddCircle → ℝ := (towerDrift m).indicator (1 : UnitAddCircle → ℝ)
  have hf_meas : Measurable f := measurable_const.indicator (measurableSet_towerDrift m)
  have hf_int : Integrable f (volume : Measure UnitAddCircle) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; by_cases hx : x ∈ towerDrift m <;> simp [f, hx])
  let c : ℝ := epsSeq m / (4 * (SSeq (m + 1) : ℝ))
  have hc_pos : 0 < c := by have := SSeq_pos (m + 1); exact div_pos (epsSeq_pos m) (by positivity)
  have hmax := (measurePreserving_thetaMap m).mul_measureReal_abs_birkhoffAverage_gt_le_integral_abs
    hf_int hc_pos.le
  change c * (volume : Measure UnitAddCircle).real (badSet m) ≤ _ at hmax
  have hf_abs : (fun x ↦ |f x|) = f := by
    ext x; by_cases hx : x ∈ towerDrift m <;> simp [f, hx]
  rw [hf_abs] at hmax
  dsimp [f] at hmax
  rw [integral_indicator_one (measurableSet_towerDrift m)] at hmax
  have hmul := mul_le_mul_of_nonneg_left hmax
    (div_nonneg (by positivity) (epsSeq_pos m).le : 0 ≤ 8 * (SSeq (m + 1) : ℝ) ^ 2 / epsSeq m)
  have heq : (8 * (SSeq (m + 1) : ℝ) ^ 2 / epsSeq m) *
      (c * (volume : Measure UnitAddCircle).real (badSet m)) =
      2 * (SSeq (m + 1) : ℝ) * (volume : Measure UnitAddCircle).real (badSet m) := by
    have hS : (SSeq (m + 1) : ℝ) ≠ 0 := by exact_mod_cast (SSeq_pos (m + 1)).ne'
    have he : epsSeq m ≠ 0 := (epsSeq_pos m).ne'
    dsimp [c]; field_simp [hS, he]; ring
  rw [heq] at hmul
  exact hmul.trans (mul_volume_real_towerDrift_le m)

private lemma volume_real_badSet_le (m : ℕ) :
    (volume : Measure UnitAddCircle).real (badSet m) ≤ epsSeq m ^ 2 := by
  have hS : (1 : ℝ) ≤ 2 * (SSeq (m + 1) : ℝ) := by
    have : (1 : ℝ) ≤ SSeq (m + 1) := by exact_mod_cast SSeq_pos (m + 1)
    linarith
  exact (le_mul_of_one_le_left measureReal_nonneg hS).trans (mul_volume_real_badSet_le m)

private lemma abs_cesaroAvg_le_SSeq (θ : UnitAddCircle → UnitAddCircle) (m N : ℕ)
    (x : UnitAddCircle) :
    |cesaroAvg θ N (towerG m) x| ≤ (SSeq (m + 1) : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [cesaroAvg_apply, Nat.cast_nonneg]
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr hN0)
    rw [cesaroAvg_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hN_pos]
    simp_rw [koopman_iterate_apply]
    calc (N : ℝ)⁻¹ * |∑ k ∈ Finset.range N, towerG m (θ^[k] x)|
        ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, |towerG m (θ^[k] x)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _ ∈ Finset.range N, (SSeq (m + 1) : ℝ) := by
          gcongr with k _; exact abs_towerG_le_SSeq m _
      _ = (SSeq (m + 1) : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hN_pos.ne', one_mul]

private lemma cesaroAvg_sub_block_avg_le (m N : ℕ) (hN : L2 m < N) (x : UnitAddCircle) :
    |cesaroAvg (thetaMap m) N (towerG m) x -
        (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
          cesaroAvg (thetaMap m) (L1 m) (towerG m) ((thetaMap m)^[j] x)| ≤
      epsSeq m := by
  let L := L1 m
  let a : ℕ → ℝ := fun t ↦ towerG m ((thetaMap m)^[t] x)
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast L1_pos m
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (lt_trans (L2_pos m) hN)
  have hblock : ∀ j, cesaroAvg (thetaMap m) (L1 m) (towerG m) ((thetaMap m)^[j] x) =
      (L : ℝ)⁻¹ * ∑ k ∈ Finset.range L, a (j + k) := fun j ↦ by
    simp only [cesaroAvg_apply, koopman_iterate_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [a]; rw [← Function.iterate_add_apply, add_comm j k]
  simp_rw [hblock]
  have hmain : cesaroAvg (thetaMap m) N (towerG m) x = (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, a t := by
    simp [cesaroAvg_apply, koopman_iterate_apply, a]
  rw [hmain]
  have hid : (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, a t -
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (L : ℝ)⁻¹ * ∑ k ∈ Finset.range L, a (j + k) =
      (N : ℝ)⁻¹ * (L : ℝ)⁻¹ * ∑ k ∈ Finset.range L,
        ((∑ t ∈ Finset.range k, a t) - (∑ j ∈ Finset.range k, a (N + j))) := by
    have hL_sum : (∑ t ∈ Finset.range N, a t) =
        (L : ℝ)⁻¹ * ∑ k ∈ Finset.range L, ∑ t ∈ Finset.range N, a t := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hL_pos.ne', one_mul]
    have hdiff_k : ∀ k : ℕ, ∑ t ∈ Finset.range N, a t - ∑ j ∈ Finset.range N, a (j + k) =
        ∑ t ∈ Finset.range k, a t - ∑ j ∈ Finset.range k, a (N + j) := fun k ↦ by
      have h1 := Finset.sum_range_add a N k
      have h2 := Finset.sum_range_add a k N
      rw [add_comm N k] at h1
      have hs : ∑ j ∈ Finset.range N, a (k + j) = ∑ j ∈ Finset.range N, a (j + k) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]
      linarith
    calc (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, a t -
          (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (L : ℝ)⁻¹ * ∑ k ∈ Finset.range L, a (j + k)
        = (N : ℝ)⁻¹ * (L : ℝ)⁻¹ *
            ((∑ k ∈ Finset.range L, ∑ t ∈ Finset.range N, a t) -
              ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range L, a (j + k)) := by
          rw [← Finset.mul_sum]; conv_lhs => lhs; rw [hL_sum]
          ring
      _ = (N : ℝ)⁻¹ * (L : ℝ)⁻¹ * ∑ k ∈ Finset.range L,
            (∑ t ∈ Finset.range N, a t - ∑ j ∈ Finset.range N, a (j + k)) := by
          congr 1; rw [Finset.sum_comm (s := Finset.range N), ← Finset.sum_sub_distrib]
      _ = _ := by congr 1; exact Finset.sum_congr rfl fun k _ ↦ hdiff_k k
  rw [hid, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hN_pos), abs_of_pos (inv_pos.mpr hL_pos)]
  have hsum_bd : ∀ (k : ℕ) (f : ℕ → ℝ), (∀ i, |f i| ≤ (SSeq (m + 1) : ℝ)) → k < L →
      |∑ i ∈ Finset.range k, f i| ≤ (L : ℝ) * (SSeq (m + 1) : ℝ) := fun k f hf hk ↦ by
    have hk_le : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk.le
    calc |∑ i ∈ Finset.range k, f i|
        ≤ ∑ i ∈ Finset.range k, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range k, (SSeq (m + 1) : ℝ) := Finset.sum_le_sum fun i _ ↦ hf i
      _ ≤ (L : ℝ) * (SSeq (m + 1) : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hk_le (Nat.cast_nonneg _)
  have ha_bd : ∀ t, |a t| ≤ (SSeq (m + 1) : ℝ) := fun t ↦ abs_towerG_le_SSeq m _
  have hdiff_bd : ∀ k ∈ Finset.range L,
      |(∑ t ∈ Finset.range k, a t) - (∑ j ∈ Finset.range k, a (N + j))| ≤
        2 * (L : ℝ) * (SSeq (m + 1) : ℝ) := fun k hk ↦ by
    have h1 := hsum_bd k a ha_bd (Finset.mem_range.mp hk)
    have h2 := hsum_bd k (fun j ↦ a (N + j)) (fun j ↦ ha_bd (N + j)) (Finset.mem_range.mp hk)
    calc |(∑ t ∈ Finset.range k, a t) - (∑ j ∈ Finset.range k, a (N + j))|
        ≤ |∑ t ∈ Finset.range k, a t| + |∑ j ∈ Finset.range k, a (N + j)| := abs_sub _ _
      _ ≤ (L : ℝ) * (SSeq (m + 1) : ℝ) + (L : ℝ) * (SSeq (m + 1) : ℝ) := add_le_add h1 h2
      _ = 2 * (L : ℝ) * (SSeq (m + 1) : ℝ) := by ring
  calc (N : ℝ)⁻¹ * (L : ℝ)⁻¹ *
        |∑ k ∈ Finset.range L, ((∑ t ∈ Finset.range k, a t) - ∑ j ∈ Finset.range k, a (N + j))|
      ≤ (N : ℝ)⁻¹ * (L : ℝ)⁻¹ * ∑ k ∈ Finset.range L,
          |(∑ t ∈ Finset.range k, a t) - ∑ j ∈ Finset.range k, a (N + j)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * (L : ℝ)⁻¹ * ∑ _ ∈ Finset.range L, (2 * (L : ℝ) * (SSeq (m + 1) : ℝ)) := by
        gcongr with k hk; exact hdiff_bd k hk
    _ = 2 * (L : ℝ) * (SSeq (m + 1) : ℝ) / (N : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hL_pos.ne', hN_pos.ne']
    _ ≤ 4 * (L1 m : ℝ) * (SSeq (m + 1) : ℝ) / (N : ℝ) := by gcongr; norm_num
    _ ≤ epsSeq m := four_mul_L1_mul_SSeq_div_le_epsSeq hN

private lemma abs_cesaroAvg_thetaMap_gt_L2_le (m N : ℕ) (hN : L2 m < N) {x : UnitAddCircle}
    (hx : x ∉ badSet m) : |cesaroAvg (thetaMap m) N (towerG m) x| ≤ 3 * epsSeq m := by
  classical
  have hN1 : 1 ≤ N := lt_of_le_of_lt (Nat.zero_le _) hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let ind : UnitAddCircle → ℝ := (towerDrift m).indicator (fun _ ↦ (1 : ℝ))
  have hbad : |birkhoffAverage ℝ (thetaMap m) ind N x| ≤
      epsSeq m / (4 * (SSeq (m + 1) : ℝ)) := by
    by_contra hlt; push Not at hlt; exact hx ⟨N, hN1, hlt⟩
  have hfreq_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ind ((thetaMap m)^[j] x) :=
    mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun _ _ ↦ by
      dsimp [ind]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
  have hfreq : (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ind ((thetaMap m)^[j] x) ≤
      epsSeq m / (4 * (SSeq (m + 1) : ℝ)) := by
    have hbeq : birkhoffAverage ℝ (thetaMap m) ind N x =
        (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ind ((thetaMap m)^[j] x) := by
      simp [birkhoffAverage, birkhoffSum, smul_eq_mul]
    rw [hbeq, abs_of_nonneg hfreq_nn] at hbad; exact hbad
  have hterm : ∀ j ∈ Finset.range N,
      |cesaroAvg (thetaMap m) (L1 m) (towerG m) ((thetaMap m)^[j] x)| ≤
        epsSeq m + (SSeq (m + 1) : ℝ) * ind ((thetaMap m)^[j] x) := fun j _ ↦ by
    dsimp [ind]
    by_cases hj : (thetaMap m)^[j] x ∈ towerDrift m
    · rw [Set.indicator_of_mem hj, mul_one]
      exact (abs_cesaroAvg_le_SSeq (thetaMap m) m (L1 m) _).trans
        (le_add_of_nonneg_of_le (epsSeq_pos m).le le_rfl)
    · rw [Set.indicator_of_notMem hj, mul_zero, add_zero]
      exact abs_cesaroAvg_thetaMap_L1_le_epsSeq m hj
  have hS : (SSeq (m + 1) : ℝ) ≠ 0 := by exact_mod_cast (SSeq_pos (m + 1)).ne'
  have hblock : |(N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
      cesaroAvg (thetaMap m) (L1 m) (towerG m) ((thetaMap m)^[j] x)| ≤ 2 * epsSeq m := by
    calc |(N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
            cesaroAvg (thetaMap m) (L1 m) (towerG m) ((thetaMap m)^[j] x)|
        = (N : ℝ)⁻¹ * |∑ j ∈ Finset.range N,
            cesaroAvg (thetaMap m) (L1 m) (towerG m) ((thetaMap m)^[j] x)| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
      _ ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
            |cesaroAvg (thetaMap m) (L1 m) (towerG m) ((thetaMap m)^[j] x)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
            (epsSeq m + (SSeq (m + 1) : ℝ) * ind ((thetaMap m)^[j] x)) := by
          gcongr with j hj; exact hterm j hj
      _ = epsSeq m + (SSeq (m + 1) : ℝ) * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
            ind ((thetaMap m)^[j] x)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum, mul_add, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]; ring
      _ ≤ epsSeq m + (SSeq (m + 1) : ℝ) * (epsSeq m / (4 * (SSeq (m + 1) : ℝ))) := by gcongr
      _ = 5 / 4 * epsSeq m := by field_simp [hS]; ring
      _ ≤ 2 * epsSeq m := by linarith [epsSeq_pos m]
  have hsub := cesaroAvg_sub_block_avg_le m N hN x
  have htri : |cesaroAvg (thetaMap m) N (towerG m) x| ≤
      |cesaroAvg (thetaMap m) N (towerG m) x -
          (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
            cesaroAvg (thetaMap m) (L1 m) (towerG m) ((thetaMap m)^[j] x)| +
        |(N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
            cesaroAvg (thetaMap m) (L1 m) (towerG m) ((thetaMap m)^[j] x)| := by
    simpa only [sub_zero] using abs_sub_le (cesaroAvg (thetaMap m) N (towerG m) x)
      ((N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
        cesaroAvg (thetaMap m) (L1 m) (towerG m) ((thetaMap m)^[j] x)) 0
  linarith

end DriftAndShifting

section LrEstimatesAndMajorF

private lemma measurable_cesaroAvg {θ : UnitAddCircle → UnitAddCircle} (hθ : Measurable θ)
    {f : UnitAddCircle → ℝ} (hf : Measurable f) (N : ℕ) :
    Measurable (cesaroAvg θ N f) := by
  have heq : cesaroAvg θ N f =
      fun x ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (θ^[k] x) := by
    ext x; simp [cesaroAvg_apply, koopman_iterate_apply]
  rw [heq]
  exact (Finset.measurable_sum _ fun k _ ↦ hf.comp (hθ.iterate k)).const_mul _

private lemma integrable_abs_cesaroAvg_rpow {θ : UnitAddCircle → UnitAddCircle} (hθ : Measurable θ)
    (m N : ℕ) {r : ℝ} (hr0 : 0 < r) :
    Integrable (fun x : UnitAddCircle ↦ |cesaroAvg θ N (towerG m) x| ^ r) volume := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hm : Measurable (fun x : UnitAddCircle ↦ |cesaroAvg θ N (towerG m) x| ^ r) :=
    (continuous_abs.measurable.comp (measurable_cesaroAvg hθ (measurable_towerG m) N)).pow_const r
  refine Integrable.of_bound hm.aestronglyMeasurable ((SSeq (m + 1) : ℝ) ^ r)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
  exact Real.rpow_le_rpow (abs_nonneg _) (abs_cesaroAvg_le_SSeq θ m N x) hr0.le

private lemma integral_cesaroAvg_rotMap_rpow_le (m N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ x : UnitAddCircle, |cesaroAvg (rotMap m) N (towerG m) x| ^ r ∂volume ≤
      2 * epsSeq m ^ (1 - r) := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  let u : UnitAddCircle → ℝ := fun x ↦ |cesaroAvg (rotMap m) N (towerG m) x|
  have hrot_m : Measurable (rotMap m) := (continuous_id.add continuous_const).measurable
  have hu_meas : Measurable u :=
    continuous_abs.measurable.comp (measurable_cesaroAvg hrot_m (measurable_towerG m) N)
  have hu_int : Integrable u volume :=
    Integrable.of_bound hu_meas.aestronglyMeasurable (SSeq (m + 1) : ℝ) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_cesaroAvg_le_SSeq (rotMap m) m N x)
  have hur_int : Integrable (fun x ↦ u x ^ r) volume :=
    integrable_abs_cesaroAvg_rpow hrot_m m N hr0
  have hind_int : Integrable ((towerE m).indicator (1 : UnitAddCircle → ℝ)) volume :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_towerE m)
  have hdom_int : Integrable (fun x ↦ r * epsSeq m ^ (1 - r) * u x +
      (1 - r) * epsSeq m ^ (-r) * (towerE m).indicator (1 : UnitAddCircle → ℝ) x) volume :=
    (hu_int.const_mul _).add (hind_int.const_mul _)
  have hpt : ∀ x, u x ^ r ≤ r * epsSeq m ^ (1 - r) * u x +
      (1 - r) * epsSeq m ^ (-r) * (towerE m).indicator (1 : UnitAddCircle → ℝ) x := fun x ↦ by
    by_cases hx : x ∈ towerE m
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      have hgm := Real.geom_mean_le_arith_mean2_weighted (p₁ := u x * epsSeq m) (p₂ := 1)
        hr0.le (sub_nonneg.mpr hr1.le) (mul_nonneg (abs_nonneg _) (epsSeq_pos m).le) zero_le_one
        (add_sub_cancel r 1)
      rw [Real.one_rpow, mul_one, mul_one,
        Real.mul_rpow (abs_nonneg _) (epsSeq_pos m).le] at hgm
      have hmul := mul_le_mul_of_nonneg_right hgm (Real.rpow_nonneg (epsSeq_pos m).le (-r))
      have h1 : epsSeq m ^ r * epsSeq m ^ (-r) = 1 := by
        rw [← Real.rpow_add (epsSeq_pos m), add_neg_cancel, Real.rpow_zero]
      have h2 : epsSeq m * epsSeq m ^ (-r) = epsSeq m ^ (1 - r) := by
        calc epsSeq m * epsSeq m ^ (-r)
            = epsSeq m ^ (1 : ℝ) * epsSeq m ^ (-r) := by rw [Real.rpow_one]
          _ = epsSeq m ^ (1 - r) := by rw [← Real.rpow_add (epsSeq_pos m), sub_eq_add_neg]
      calc u x ^ r = u x ^ r * (epsSeq m ^ r * epsSeq m ^ (-r)) := by rw [h1, mul_one]
        _ = (u x ^ r * epsSeq m ^ r) * epsSeq m ^ (-r) := by ring
        _ ≤ (r * (u x * epsSeq m) + (1 - r)) * epsSeq m ^ (-r) := hmul
        _ = r * (epsSeq m * epsSeq m ^ (-r)) * u x + (1 - r) * epsSeq m ^ (-r) := by ring
        _ = r * epsSeq m ^ (1 - r) * u x + (1 - r) * epsSeq m ^ (-r) := by rw [h2]
    · have hu0 : u x = 0 := by
        change |cesaroAvg (rotMap m) N (towerG m) x| = 0
        rw [cesaroAvg_rotMap_towerG_eq_zero_of_notMem_towerE m N hx, abs_zero]
      rw [hu0, Real.zero_rpow hr0.ne', Set.indicator_of_notMem hx, mul_zero, mul_zero, add_zero]
  have hmono := integral_mono hur_int hdom_int hpt
  have heval : ∫ x, (r * epsSeq m ^ (1 - r) * u x +
        (1 - r) * epsSeq m ^ (-r) * (towerE m).indicator (1 : UnitAddCircle → ℝ) x) ∂volume =
      r * epsSeq m ^ (1 - r) * (∫ x, u x ∂volume) +
        (1 - r) * epsSeq m ^ (-r) * (volume : Measure UnitAddCircle).real (towerE m) := by
    rw [integral_add (hu_int.const_mul _) (hind_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_indicator_one (measurableSet_towerE m)]
  have h2_eq : epsSeq m ^ (-r) * (2 * epsSeq m) = 2 * epsSeq m ^ (1 - r) := by
    calc epsSeq m ^ (-r) * (2 * epsSeq m)
        = 2 * (epsSeq m ^ (1 : ℝ) * epsSeq m ^ (-r)) := by rw [Real.rpow_one]; ring
      _ = 2 * epsSeq m ^ (1 - r) := by rw [← Real.rpow_add (epsSeq_pos m), sub_eq_add_neg]
  have hA : r * epsSeq m ^ (1 - r) * (∫ x, u x ∂volume) ≤ r * epsSeq m ^ (1 - r) * 2 :=
    mul_le_mul_of_nonneg_left (integral_abs_cesaroAvg_rotMap_towerG_le m N)
      (mul_nonneg hr0.le (Real.rpow_nonneg (epsSeq_pos m).le _))
  have hB : (1 - r) * epsSeq m ^ (-r) * (volume : Measure UnitAddCircle).real (towerE m) ≤
      (1 - r) * epsSeq m ^ (-r) * (2 * epsSeq m) :=
    mul_le_mul_of_nonneg_left (volume_towerE_le m)
      (mul_nonneg (sub_nonneg.mpr hr1.le) (Real.rpow_nonneg (epsSeq_pos m).le _))
  calc ∫ x, u x ^ r ∂volume
      ≤ r * epsSeq m ^ (1 - r) * (∫ x, u x ∂volume) +
          (1 - r) * epsSeq m ^ (-r) * (volume : Measure UnitAddCircle).real (towerE m) :=
        hmono.trans_eq heval
    _ ≤ r * epsSeq m ^ (1 - r) * 2 + (1 - r) * epsSeq m ^ (-r) * (2 * epsSeq m) :=
        add_le_add hA hB
    _ = 2 * r * epsSeq m ^ (1 - r) + (1 - r) * (epsSeq m ^ (-r) * (2 * epsSeq m)) := by ring
    _ = 2 * r * epsSeq m ^ (1 - r) + (1 - r) * (2 * epsSeq m ^ (1 - r)) := by rw [h2_eq]
    _ = 2 * epsSeq m ^ (1 - r) := by ring

private lemma integral_cesaroAvg_thetaMap_rpow_le (m N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ x : UnitAddCircle, |cesaroAvg (thetaMap m) N (towerG m) x| ^ r ∂volume ≤
      2 * epsSeq m ^ (1 - r) + 3 * epsSeq m ^ r + epsSeq m ^ 2 := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hth_int := integrable_abs_cesaroAvg_rpow (measurable_thetaMap m) m N hr0
  have hSr_le : (SSeq (m + 1) : ℝ) ^ r ≤ (SSeq (m + 1) : ℝ) := by
    have hS1 : (1 : ℝ) ≤ (SSeq (m + 1) : ℝ) := by exact_mod_cast SSeq_pos (m + 1)
    simpa using Real.rpow_le_rpow_of_exponent_le hS1 hr1.le
  by_cases hN : N ≤ L2 m
  · have hrot_m : Measurable (rotMap m) := (continuous_id.add continuous_const).measurable
    have hrot_int := integrable_abs_cesaroAvg_rpow hrot_m m N hr0
    have hind_int : Integrable ((towerDrift' m).indicator (1 : UnitAddCircle → ℝ)) volume :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_towerDrift' m)
    have hdom_int : Integrable (fun x ↦ |cesaroAvg (rotMap m) N (towerG m) x| ^ r +
        (SSeq (m + 1) : ℝ) ^ r * (towerDrift' m).indicator (1 : UnitAddCircle → ℝ) x) volume :=
      hrot_int.add (hind_int.const_mul _)
    have hpt : ∀ x, |cesaroAvg (thetaMap m) N (towerG m) x| ^ r ≤
        |cesaroAvg (rotMap m) N (towerG m) x| ^ r +
          (SSeq (m + 1) : ℝ) ^ r *
            (towerDrift' m).indicator (1 : UnitAddCircle → ℝ) x := fun x ↦ by
      by_cases hx : x ∈ towerDrift' m
      · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
        have hbd := Real.rpow_le_rpow (abs_nonneg _)
          (abs_cesaroAvg_le_SSeq (thetaMap m) m N x) hr0.le
        exact le_add_of_nonneg_of_le (Real.rpow_nonneg (abs_nonneg _) _) hbd
      · rw [Set.indicator_of_notMem hx, mul_zero, add_zero,
          cesaroAvg_thetaMap_eq_rotMap_of_notMem_driftSet m (L2 m) N (Nat.le_succ_of_le hN) hx]
    have hmono := integral_mono hth_int hdom_int hpt
    rw [integral_add hrot_int (hind_int.const_mul _), integral_const_mul,
      integral_indicator_one (measurableSet_towerDrift' m)] at hmono
    have h1 := integral_cesaroAvg_rotMap_rpow_le m N hr0 hr1
    have h2 : (SSeq (m + 1) : ℝ) ^ r * (volume : Measure UnitAddCircle).real (towerDrift' m) ≤
        epsSeq m ^ 2 := by
      have hm := mul_volume_real_towerDrift'_le m
      calc (SSeq (m + 1) : ℝ) ^ r * (volume : Measure UnitAddCircle).real (towerDrift' m)
          ≤ (SSeq (m + 1) : ℝ) * (volume : Measure UnitAddCircle).real (towerDrift' m) :=
            mul_le_mul_of_nonneg_right hSr_le measureReal_nonneg
        _ ≤ 2 * (SSeq (m + 1) : ℝ) * (volume : Measure UnitAddCircle).real (towerDrift' m) := by
            rw [mul_assoc]
            exact le_mul_of_one_le_left
              (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (by norm_num)
        _ ≤ epsSeq m ^ 2 := hm
    have h3 : 0 ≤ 3 * epsSeq m ^ r :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (epsSeq_pos m).le _)
    linarith
  · push Not at hN
    have hind_int : Integrable ((badSet m).indicator (1 : UnitAddCircle → ℝ)) volume :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_badSet m)
    have hdom_int : Integrable (fun x ↦ 3 * epsSeq m ^ r +
        (SSeq (m + 1) : ℝ) ^ r * (badSet m).indicator (1 : UnitAddCircle → ℝ) x) volume :=
      (integrable_const _).add (hind_int.const_mul _)
    have hpt : ∀ x, |cesaroAvg (thetaMap m) N (towerG m) x| ^ r ≤
        3 * epsSeq m ^ r +
          (SSeq (m + 1) : ℝ) ^ r * (badSet m).indicator (1 : UnitAddCircle → ℝ) x := fun x ↦ by
      by_cases hx : x ∈ badSet m
      · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
        have hbd := Real.rpow_le_rpow (abs_nonneg _)
          (abs_cesaroAvg_le_SSeq (thetaMap m) m N x) hr0.le
        exact le_add_of_nonneg_of_le (mul_nonneg (by norm_num)
          (Real.rpow_nonneg (epsSeq_pos m).le _)) hbd
      · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
        have hbd := Real.rpow_le_rpow (abs_nonneg _)
          (abs_cesaroAvg_thetaMap_gt_L2_le m N hN hx) hr0.le
        rw [Real.mul_rpow (by norm_num) (epsSeq_pos m).le] at hbd
        have h3r : (3 : ℝ) ^ r ≤ 3 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hr1.le
        exact hbd.trans (mul_le_mul_of_nonneg_right h3r (Real.rpow_nonneg (epsSeq_pos m).le r))
    have hmono := integral_mono hth_int hdom_int hpt
    rw [integral_add (integrable_const _) (hind_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_indicator_one (measurableSet_badSet m)] at hmono
    have h2 : (SSeq (m + 1) : ℝ) ^ r * (volume : Measure UnitAddCircle).real (badSet m) ≤
        epsSeq m ^ 2 := by
      have hm := mul_volume_real_badSet_le m
      calc (SSeq (m + 1) : ℝ) ^ r * (volume : Measure UnitAddCircle).real (badSet m)
          ≤ (SSeq (m + 1) : ℝ) * (volume : Measure UnitAddCircle).real (badSet m) :=
            mul_le_mul_of_nonneg_right hSr_le measureReal_nonneg
        _ ≤ 2 * (SSeq (m + 1) : ℝ) * (volume : Measure UnitAddCircle).real (badSet m) := by
            rw [mul_assoc]
            exact le_mul_of_one_le_left
              (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (by norm_num)
        _ ≤ epsSeq m ^ 2 := hm
    have h1 : 0 ≤ 2 * epsSeq m ^ (1 - r) :=
      mul_nonneg zero_le_two (Real.rpow_nonneg (epsSeq_pos m).le _)
    linarith

/-- The alternating Rokhlin-tower series $F(x) = \sum_{j=0}^\infty (f_{2j}(x) - f_{2j+1}(x))$. -/
@[expose] noncomputable def majorF (x : UnitAddCircle) : ℝ :=
  ∑' j : ℕ, (towerF (2 * j) x - towerF (2 * j + 1) x)

lemma majorF_def (x : UnitAddCircle) :
    majorF x = ∑' j : ℕ, (towerF (2 * j) x - towerF (2 * j + 1) x) := rfl

private lemma ae_eventually_notMem_towerE :
    ∀ᵐ x : UnitAddCircle ∂volume, ∀ᶠ m in atTop, x ∉ towerE m := by
  refine ae_eventually_notMem ?_
  have hle : ∀ m : ℕ, (volume : Measure UnitAddCircle) (towerE m) ≤
      ENNReal.ofReal (2 * epsSeq m) := fun m ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top volume (towerE m))]
    exact ENNReal.ofReal_le_ofReal (volume_towerE_le m)
  have hsum : Summable (fun m : ℕ ↦ 2 * epsSeq m) := summable_epsSeq.mul_left 2
  exact (calc ∑' m : ℕ, (volume : Measure UnitAddCircle) (towerE m)
      ≤ ∑' m : ℕ, ENNReal.ofReal (2 * epsSeq m) := tsum_le_tsum hle
    _ = ENNReal.ofReal (∑' m : ℕ, 2 * epsSeq m) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg zero_le_two (epsSeq_pos m).le) hsum).symm
    _ < ∞ := ENNReal.ofReal_lt_top).ne

private lemma ofReal_abs_tsum_rpow_le {u : ℕ → ℝ} {M : ℕ} (hu : ∀ j, M ≤ j → u j = 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (|∑' j : ℕ, u j| ^ r) ≤ ∑' j : ℕ, ENNReal.ofReal (|u j| ^ r) := by
  have hfin : ∑' j : ℕ, u j = ∑ j ∈ Finset.range M, u j :=
    tsum_eq_sum fun j hj ↦ hu j (by simpa [Finset.mem_range, not_lt] using hj)
  have htr : ∀ n : ℕ, |∑ j ∈ Finset.range n, u j| ^ r ≤ ∑ j ∈ Finset.range n, |u j| ^ r := by
    intro n
    induction n with
    | zero => simp [Real.zero_rpow hr0.ne']
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hadd : |∑ j ∈ Finset.range n, u j + u n| ^ r ≤
          |∑ j ∈ Finset.range n, u j| ^ r + |u n| ^ r := by
        simpa only [Real.norm_eq_abs] using
          norm_add_rpow_le (u := ∑ j ∈ Finset.range n, u j) (v := u n) hr0 hr1
      linarith
  have hsum_eq : ∑' j : ℕ, ENNReal.ofReal (|u j| ^ r) =
      ∑ j ∈ Finset.range M, ENNReal.ofReal (|u j| ^ r) :=
    tsum_eq_sum fun j hj ↦ by
      rw [hu j (by simpa [Finset.mem_range, not_lt] using hj), abs_zero,
        Real.zero_rpow hr0.ne', ENNReal.ofReal_zero]
  rw [hfin, hsum_eq, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r]
  exact ENNReal.ofReal_le_ofReal (htr M)

private lemma integrable_and_integral_le_of_lintegral_tsum
    {h : UnitAddCircle → ℝ} (hh_meas : AEStronglyMeasurable h volume) (hh_nn : ∀ x, 0 ≤ h x)
    {g : ℕ → UnitAddCircle → ℝ} (hg_meas : ∀ j, AEStronglyMeasurable (g j) volume)
    (hg_nn : ∀ j x, 0 ≤ g j x) (hg_int : ∀ j, Integrable (g j) volume)
    (hle : ∀ᵐ x : UnitAddCircle ∂volume,
      ENNReal.ofReal (h x) ≤ ∑' j : ℕ, ENNReal.ofReal (g j x))
    {b : ℕ → ℝ} (hb_nn : ∀ j, 0 ≤ b j) (hb_sum : Summable b)
    (hgb : ∀ j, ∫ x, g j x ∂volume ≤ b j) :
    Integrable h volume ∧ ∫ x, h x ∂volume ≤ ∑' j : ℕ, b j := by
  have hlin : ∫⁻ x, ENNReal.ofReal (h x) ∂volume ≤ ENNReal.ofReal (∑' j : ℕ, b j) := by
    calc ∫⁻ x, ENNReal.ofReal (h x) ∂volume
        ≤ ∫⁻ x, ∑' j : ℕ, ENNReal.ofReal (g j x) ∂volume := lintegral_mono_ae hle
      _ = ∑' j : ℕ, ∫⁻ x, ENNReal.ofReal (g j x) ∂volume :=
          lintegral_tsum fun j ↦ (hg_meas j).aemeasurable.ennreal_ofReal
      _ = ∑' j : ℕ, ENNReal.ofReal (∫ x, g j x ∂volume) := by
          congr 1; ext j
          exact (ofReal_integral_eq_lintegral_ofReal (hg_int j) (ae_of_all _ (hg_nn j))).symm
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (b j) :=
          tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal (hgb j)
      _ = ENNReal.ofReal (∑' j : ℕ, b j) := (ENNReal.ofReal_tsum_of_nonneg hb_nn hb_sum).symm
  have hh_int : Integrable h volume :=
    ⟨hh_meas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hh_nn)).mpr
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hh_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh_nn)] at hlin
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  rwa [ENNReal.toReal_ofReal (integral_nonneg hh_nn),
    ENNReal.toReal_ofReal (tsum_nonneg hb_nn)] at htr

private lemma memLr_majorF {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 3) : MemLr volume r majorF := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hr1_le : r ≤ 1 := by linarith
  have hsm : AEStronglyMeasurable majorF volume := by
    let S : ℕ → UnitAddCircle → ℝ :=
      fun J x ↦ ∑ j ∈ Finset.range J, (towerF (2 * j) x - towerF (2 * j + 1) x)
    have hS_meas : ∀ J, AEStronglyMeasurable (S J) volume := fun J ↦
      (Finset.measurable_sum _ fun j _ ↦
        (measurable_towerF (2 * j)).sub (measurable_towerF (2 * j + 1))).aestronglyMeasurable
    refine aestronglyMeasurable_of_tendsto_ae atTop hS_meas ?_
    filter_upwards [ae_eventually_notMem_towerE] with x hx
    obtain ⟨M, hM⟩ := eventually_atTop.mp hx
    have hzero : ∀ j, M ≤ j → towerF (2 * j) x - towerF (2 * j + 1) x = 0 := fun j hj ↦ by
      rw [towerF_eq_zero_of_notMem_towerE (hM (2 * j) (by omega)),
        towerF_eq_zero_of_notMem_towerE (hM (2 * j + 1) (by omega)), sub_self]
    have hlim : majorF x = ∑ j ∈ Finset.range M, (towerF (2 * j) x - towerF (2 * j + 1) x) :=
      tsum_eq_sum fun j hj ↦ hzero j (by simpa [Finset.mem_range, not_lt] using hj)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M] with J hJ
    rw [hlim]; dsimp [S]
    exact Finset.sum_subset (Finset.range_mono hJ) fun j _ hj ↦
      hzero j (by simpa [Finset.mem_range, not_lt] using hj)
  have hF_meas : AEStronglyMeasurable (fun x : UnitAddCircle ↦ ‖majorF x‖ ^ r) volume :=
    (Real.continuous_rpow_const hr0.le).comp_aestronglyMeasurable hsm.norm
  have hterm_meas : ∀ j : ℕ, AEStronglyMeasurable
      (fun x : UnitAddCircle ↦ |towerF (2 * j) x| ^ r + |towerF (2 * j + 1) x| ^ r) volume :=
    fun j ↦ (((continuous_abs.measurable.comp (measurable_towerF (2 * j))).pow_const r).add
      ((continuous_abs.measurable.comp
        (measurable_towerF (2 * j + 1))).pow_const r)).aestronglyMeasurable
  have hf_int : ∀ m : ℕ, Integrable (fun x : UnitAddCircle ↦ |towerF m x| ^ r) volume :=
    fun m ↦ Integrable.of_bound
      ((continuous_abs.measurable.comp (measurable_towerF m)).pow_const r).aestronglyMeasurable
      ((SSeq m : ℝ) ^ r) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
        exact Real.rpow_le_rpow (abs_nonneg _) (by
          rw [abs_of_nonneg (towerF_nonneg m x)]; exact towerF_le_SSeq m x) hr0.le)
  have hf_bound : ∀ m : ℕ,
      ∫ x : UnitAddCircle, |towerF m x| ^ r ∂volume ≤ 2 * epsSeq m ^ (1 - 3 * r) := fun m ↦ by
    have hind_int : Integrable ((towerE m).indicator (1 : UnitAddCircle → ℝ)) volume :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_towerE m)
    have hpt : ∀ x, |towerF m x| ^ r ≤
        (SSeq m : ℝ) ^ r * (towerE m).indicator (1 : UnitAddCircle → ℝ) x := fun x ↦ by
      by_cases hx : x ∈ towerE m
      · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, abs_of_nonneg (towerF_nonneg m x)]
        exact Real.rpow_le_rpow (towerF_nonneg m x) (towerF_le_SSeq m x) hr0.le
      · rw [Set.indicator_of_notMem hx, mul_zero, towerF_eq_zero_of_notMem_towerE hx,
          abs_zero, Real.zero_rpow hr0.ne']
    have hmono := integral_mono (hf_int m) (hind_int.const_mul _) hpt
    rw [integral_const_mul, integral_indicator_one (measurableSet_towerE m)] at hmono
    have hSe : (SSeq m : ℝ) ^ r * epsSeq m ≤ epsSeq m ^ (1 - 3 * r) := by
      have h1 : (SSeq m : ℝ) * epsSeq m ^ 3 ≤ 1 := (SSeq_mul_epsSeq_cube_lt_one m).le
      have hr_prod : (SSeq m : ℝ) ^ r * (epsSeq m ^ 3) ^ r ≤ 1 := by
        rw [← Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg (epsSeq_pos m).le 3)]
        exact (Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (epsSeq_pos m).le 3))
          h1 hr0.le).trans_eq (Real.one_rpow r)
      have hpow3 : (epsSeq m ^ 3) ^ r = epsSeq m ^ (3 * r) := by
        rw [← Real.rpow_natCast (epsSeq m), ← Real.rpow_mul (epsSeq_pos m).le]; norm_num
      have hsplit : epsSeq m = epsSeq m ^ (3 * r) * epsSeq m ^ (1 - 3 * r) := by
        calc epsSeq m = epsSeq m ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ = epsSeq m ^ (3 * r + (1 - 3 * r)) := by congr 1; ring
          _ = epsSeq m ^ (3 * r) * epsSeq m ^ (1 - 3 * r) := Real.rpow_add (epsSeq_pos m) _ _
      calc (SSeq m : ℝ) ^ r * epsSeq m
          = (SSeq m : ℝ) ^ r * (epsSeq m ^ (3 * r) * epsSeq m ^ (1 - 3 * r)) := by
            rw [← hsplit]
        _ = ((SSeq m : ℝ) ^ r * (epsSeq m ^ 3) ^ r) * epsSeq m ^ (1 - 3 * r) := by
            rw [← hpow3]; ring
        _ ≤ 1 * epsSeq m ^ (1 - 3 * r) :=
            mul_le_mul_of_nonneg_right hr_prod (Real.rpow_nonneg (epsSeq_pos m).le _)
        _ = epsSeq m ^ (1 - 3 * r) := one_mul _
    calc ∫ x, |towerF m x| ^ r ∂volume
        ≤ (SSeq m : ℝ) ^ r * (volume : Measure UnitAddCircle).real (towerE m) := hmono
      _ ≤ (SSeq m : ℝ) ^ r * (2 * epsSeq m) := by gcongr; exact volume_towerE_le m
      _ = 2 * ((SSeq m : ℝ) ^ r * epsSeq m) := by ring
      _ ≤ 2 * epsSeq m ^ (1 - 3 * r) := by gcongr
  have hle_ae : ∀ᵐ x : UnitAddCircle ∂volume,
      ENNReal.ofReal (‖majorF x‖ ^ r) ≤
        ∑' j : ℕ, ENNReal.ofReal (|towerF (2 * j) x| ^ r + |towerF (2 * j + 1) x| ^ r) := by
    filter_upwards [ae_eventually_notMem_towerE] with x hx
    obtain ⟨M, hM⟩ := eventually_atTop.mp hx
    have hzero : ∀ j, M ≤ j → towerF (2 * j) x - towerF (2 * j + 1) x = 0 := fun j hj ↦ by
      rw [towerF_eq_zero_of_notMem_towerE (hM (2 * j) (by omega)),
        towerF_eq_zero_of_notMem_towerE (hM (2 * j + 1) (by omega)), sub_self]
    refine (ofReal_abs_tsum_rpow_le hzero hr0 hr1_le).trans (tsum_le_tsum fun j ↦ ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    simpa only [Real.norm_eq_abs, sub_zero, zero_sub, abs_neg] using
      norm_sub_rpow_le (u := towerF (2 * j) x) (v := (0 : ℝ)) (w := towerF (2 * j + 1) x)
        hr0 hr1_le
  have hb_sum : Summable (fun j : ℕ ↦
      2 * epsSeq (2 * j) ^ (1 - 3 * r) + 2 * epsSeq (2 * j + 1) ^ (1 - 3 * r)) := by
    have hs := summable_epsSeq_rpow hr1
    exact (hs.comp_injective (fun a b h ↦ by omega) |>.mul_left 2).add
      (hs.comp_injective (fun a b h ↦ by omega) |>.mul_left 2)
  refine ⟨hsm, (integrable_and_integral_le_of_lintegral_tsum hF_meas
    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r) hterm_meas
    (fun j x ↦ add_nonneg (Real.rpow_nonneg (abs_nonneg _) r) (Real.rpow_nonneg (abs_nonneg _) r))
    (fun j ↦ (hf_int (2 * j)).add (hf_int (2 * j + 1))) hle_ae
    (fun _ ↦ add_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (epsSeq_pos _).le _))
      (mul_nonneg zero_le_two (Real.rpow_nonneg (epsSeq_pos _).le _))) hb_sum fun j ↦ ?_).1⟩
  rw [integral_add (hf_int (2 * j)) (hf_int (2 * j + 1))]
  exact add_le_add (hf_bound (2 * j)) (hf_bound (2 * j + 1))

end LrEstimatesAndMajorF

section ConvergenceAndMain

private lemma memLr_cesaroAvg_unitAddCircle {θ : UnitAddCircle → UnitAddCircle}
    (hθ : MeasurePreserving θ volume volume) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {f : UnitAddCircle → ℝ} (hf : MemLr volume r f) (N : ℕ) :
    MemLr volume r (cesaroAvg θ N f) := by
  have hsum : MemLr volume r (fun x ↦ ∑ k ∈ Finset.range N, (koopman θ)^[k] f x) := by
    induction N with
    | zero => exact memLr_zero (E := ℝ) volume hr0
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add hr0 hr1 (memLr_koopman_iterate hθ hf N)
  exact hsum.smul ((N : ℝ)⁻¹)

private lemma tower_sum_telescope (x : UnitAddCircle) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), (towerF (2 * j) x - towerF (2 * j + 1) x) =
      towerF 0 x + (∑ j ∈ Finset.range J, towerG (2 * j + 1) x) - towerF (2 * J + 1) x := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h1 : 2 * (J + 1) = 2 * J + 1 + 1 := by omega
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := fun j ↦ towerG (2 * j + 1) x),
      towerG_def, h1]
    abel

private lemma summable_majorBound {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun m : ℕ ↦ 2 * epsSeq m ^ (1 - r) + 3 * epsSeq m ^ r + epsSeq m ^ 2) := by
  have h2 : Summable (fun m : ℕ ↦ epsSeq m ^ 2) := by
    simpa only [Real.rpow_two] using summable_epsSeq_rpow_of_pos (by norm_num : (0 : ℝ) < 2)
  exact ((summable_epsSeq_rpow_of_pos (by linarith : 0 < 1 - r)).mul_left 2).add
    ((summable_epsSeq_rpow_of_pos hr0).mul_left 3) |>.add h2

private noncomputable def prefixP (idx : ℕ → ℕ) (sgn c : ℝ) (K : ℕ) (x : UnitAddCircle) : ℝ :=
  c + sgn * ∑ j ∈ Finset.range K, towerG (idx j) x

private lemma measurable_prefixP (idx : ℕ → ℕ) (sgn c : ℝ) (K : ℕ) :
    Measurable (prefixP idx sgn c K) :=
  measurable_const.add ((Finset.measurable_sum _ fun j _ ↦ measurable_towerG (idx j)).const_mul _)

private lemma abs_prefixP_le (idx : ℕ → ℕ) (sgn c : ℝ) (K : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : UnitAddCircle, |prefixP idx sgn c K x| ≤ B := by
  refine ⟨|c| + |sgn| * ∑ j ∈ Finset.range K, (SSeq (idx j + 1) : ℝ),
    add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      Nat.cast_nonneg _)), fun x ↦ ?_⟩
  calc |prefixP idx sgn c K x|
      ≤ |c| + |sgn * ∑ j ∈ Finset.range K, towerG (idx j) x| := abs_add_le _ _
    _ = |c| + |sgn| * |∑ j ∈ Finset.range K, towerG (idx j) x| := by rw [abs_mul]
    _ ≤ |c| + |sgn| * ∑ j ∈ Finset.range K, |towerG (idx j) x| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ |c| + |sgn| * ∑ j ∈ Finset.range K, (SSeq (idx j + 1) : ℝ) := by
        gcongr with j _; exact abs_towerG_le_SSeq (idx j) x

private lemma integrable_sum_towerG (idx : ℕ → ℕ) (K : ℕ) :
    Integrable (fun x : UnitAddCircle ↦ ∑ j ∈ Finset.range K, towerG (idx j) x) volume := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  induction K with
  | zero => simp
  | succ K ih =>
    have hK : Integrable (towerG (idx K)) volume := Integrable.of_bound
      (measurable_towerG (idx K)).aestronglyMeasurable (SSeq (idx K + 1) : ℝ)
      (ae_of_all _ fun x ↦ abs_towerG_le_SSeq (idx K) x)
    exact (ih.add hK).congr (ae_of_all _ fun x ↦ (Finset.sum_range_succ _ K).symm)

private lemma integral_sum_towerG (idx : ℕ → ℕ) (K : ℕ) :
    ∫ x : UnitAddCircle, ∑ j ∈ Finset.range K, towerG (idx j) x ∂volume = 0 := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  induction K with
  | zero => simp
  | succ K ih =>
    have hK : Integrable (towerG (idx K)) volume := Integrable.of_bound
      (measurable_towerG (idx K)).aestronglyMeasurable (SSeq (idx K + 1) : ℝ)
      (ae_of_all _ fun x ↦ abs_towerG_le_SSeq (idx K) x)
    have hadd : (fun x : UnitAddCircle ↦ ∑ j ∈ Finset.range (K + 1), towerG (idx j) x) =
        fun x ↦ (∑ j ∈ Finset.range K, towerG (idx j) x) + towerG (idx K) x := by
      ext x; exact Finset.sum_range_succ _ K
    rw [hadd, integral_add (integrable_sum_towerG idx K) hK, ih, integral_towerG, add_zero]

private lemma integrable_prefixP (idx : ℕ → ℕ) (sgn c : ℝ) (K : ℕ) :
    Integrable (prefixP idx sgn c K) volume := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  obtain ⟨B, _, hB⟩ := abs_prefixP_le idx sgn c K
  exact Integrable.of_bound (measurable_prefixP idx sgn c K).aestronglyMeasurable B (ae_of_all _ hB)

private lemma integral_prefixP (idx : ℕ → ℕ) (sgn c : ℝ) (K : ℕ) :
    ∫ x : UnitAddCircle, prefixP idx sgn c K x ∂volume = c := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  rw [show prefixP idx sgn c K = fun x ↦ c + sgn * ∑ j ∈ Finset.range K, towerG (idx j) x from rfl,
    integral_add (integrable_const c) ((integrable_sum_towerG idx K).const_mul sgn),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_sum_towerG,
    mul_zero, add_zero]

private lemma abs_cesaroAvg_prefixP_le {θ : UnitAddCircle → UnitAddCircle}
    (idx : ℕ → ℕ) (sgn c : ℝ) (K N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : UnitAddCircle, |cesaroAvg θ N (prefixP idx sgn c K) y| ≤ B := by
  obtain ⟨B, hB0, hB⟩ := abs_prefixP_le idx sgn c K
  refine ⟨B, hB0, fun y ↦ ?_⟩
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [cesaroAvg_apply, hB0]
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr hN0)
    rw [cesaroAvg_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hN_pos]
    simp_rw [koopman_iterate_apply]
    calc (N : ℝ)⁻¹ * |∑ k ∈ Finset.range N, prefixP idx sgn c K (θ^[k] y)|
        ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, |prefixP idx sgn c K (θ^[k] y)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _ ∈ Finset.range N, B := by gcongr with k _; exact hB _
      _ = B := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hN_pos.ne', one_mul]

private lemma memLr_cesaroAvg_prefixP {θ : UnitAddCircle → UnitAddCircle} (hθ : Measurable θ)
    (idx : ℕ → ℕ) (sgn c : ℝ) (K N : ℕ) {r : ℝ} (hr0 : 0 < r) :
    MemLr volume r (cesaroAvg θ N (prefixP idx sgn c K)) := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  obtain ⟨B, hB0, hB⟩ := abs_cesaroAvg_prefixP_le (θ := θ) idx sgn c K N
  refine ⟨(measurable_cesaroAvg hθ (measurable_prefixP idx sgn c K) N).aestronglyMeasurable, ?_⟩
  refine Integrable.of_bound ((continuous_abs.measurable.comp
    (measurable_cesaroAvg hθ (measurable_prefixP idx sgn c K) N)).pow_const r).aestronglyMeasurable
    (B ^ r) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
  exact Real.rpow_le_rpow (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hB x) hr0.le

private lemma ae_goodOrbit {θ : UnitAddCircle → UnitAddCircle}
    (hθ : MeasurePreserving θ volume volume) :
    ∀ᵐ x : UnitAddCircle ∂volume, ∀ k : ℕ, ∀ᶠ m in atTop, θ^[k] x ∉ towerE m :=
  ae_all_iff.mpr fun k ↦ (hθ.iterate k).quasiMeasurePreserving.ae
    (p := fun y ↦ ∀ᶠ m in atTop, y ∉ towerE m) ae_eventually_notMem_towerE

private lemma cesaroAvg_majorF_sub_prefixP {θ : UnitAddCircle → UnitAddCircle}
    (idx : ℕ → ℕ) (hidx_mono : StrictMono idx) (sgn c : ℝ)
    (hdecomp : ∀ (K : ℕ) (x : UnitAddCircle), (∀ᶠ m in atTop, x ∉ towerE m) →
      majorF x = prefixP idx sgn c K x + ∑' j : ℕ, sgn * towerG (idx (K + j)) x)
    (K N : ℕ) {x : UnitAddCircle} (hx : ∀ k : ℕ, ∀ᶠ m in atTop, θ^[k] x ∉ towerE m) :
    ∃ M : ℕ,
      (∀ j, M ≤ j → cesaroAvg θ N (towerG (idx (K + j))) x = 0) ∧
      cesaroAvg θ N majorF x - cesaroAvg θ N (prefixP idx sgn c K) x =
        ∑' j : ℕ, sgn * cesaroAvg θ N (towerG (idx (K + j))) x := by
  have hall : ∀ᶠ m in atTop, ∀ k ∈ Finset.range N, θ^[k] x ∉ towerE m :=
    (Filter.eventually_all_finset (Finset.range N)).mpr fun k _ ↦ hx k
  obtain ⟨M, hM⟩ := eventually_atTop.mp hall
  have hG0 : ∀ k ∈ Finset.range N, ∀ j, M ≤ j → towerG (idx (K + j)) (θ^[k] x) = 0 :=
    fun k hk j hj ↦ towerG_eq_zero_of_notMem_towerE (hM (idx (K + j)) (le_trans hj
      (le_trans (Nat.le_add_left j K) (hidx_mono.id_le (K + j)))) k hk)
  have hces0 : ∀ j, M ≤ j → cesaroAvg θ N (towerG (idx (K + j))) x = 0 := fun j hj ↦ by
    simp only [cesaroAvg_apply, koopman_iterate_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun k hk ↦ hG0 k hk j hj, mul_zero]
  refine ⟨M, hces0, ?_⟩
  have hterm : ∀ k ∈ Finset.range N,
      majorF (θ^[k] x) - prefixP idx sgn c K (θ^[k] x) =
        ∑ j ∈ Finset.range M, sgn * towerG (idx (K + j)) (θ^[k] x) := fun k hk ↦ by
    have hdec := hdecomp K (θ^[k] x) (hx k)
    have hts : ∑' j : ℕ, sgn * towerG (idx (K + j)) (θ^[k] x) =
        ∑ j ∈ Finset.range M, sgn * towerG (idx (K + j)) (θ^[k] x) :=
      tsum_eq_sum fun j hj ↦ by
        rw [hG0 k hk j (by simpa [Finset.mem_range, not_lt] using hj), mul_zero]
    linarith
  have hts_ces : ∑' j : ℕ, sgn * cesaroAvg θ N (towerG (idx (K + j))) x =
      ∑ j ∈ Finset.range M, sgn * cesaroAvg θ N (towerG (idx (K + j))) x :=
    tsum_eq_sum fun j hj ↦ by
      rw [hces0 j (by simpa [Finset.mem_range, not_lt] using hj), mul_zero]
  rw [hts_ces]
  simp only [cesaroAvg_apply, koopman_iterate_apply, smul_eq_mul, ← mul_sub,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun k hk ↦ hterm k hk, Finset.sum_comm (s := Finset.range N),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]; ring

private lemma tendstoLr_of_tower_decomp
    {θ : UnitAddCircle → UnitAddCircle} (hθ : Ergodic θ volume)
    (idx : ℕ → ℕ) (hidx_mono : StrictMono idx) (hidx_map : ∀ j, thetaMap (idx j) = θ)
    (sgn c : ℝ) (hsgn : |sgn| = 1)
    (hdecomp : ∀ (K : ℕ) (x : UnitAddCircle), (∀ᶠ m in atTop, x ∉ towerE m) →
      majorF x = prefixP idx sgn c K x + ∑' j : ℕ, sgn * towerG (idx (K + j)) x)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 3) :
    TendstoLr volume r (cesaroAvg θ · majorF) (fun _ ↦ c) := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hr1_lt : r < 1 := by linarith
  have hr1_le : r ≤ 1 := hr1_lt.le
  have hces : ∀ N : ℕ, MemLr volume r (cesaroAvg θ N majorF) := fun N ↦
    memLr_cesaroAvg_unitAddCircle hθ.toMeasurePreserving hr0 hr1_le (memLr_majorF hr0 hr1) N
  refine tendstoLr_iff.mpr ⟨memLr_const volume r c, Eventually.of_forall hces,
    Eventually.of_forall fun N ↦ ((hces N).sub hr0 hr1_le (memLr_const volume r c)).2, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℕ → ℝ := fun m ↦ 2 * epsSeq m ^ (1 - r) + 3 * epsSeq m ^ r + epsSeq m ^ 2
  have hB_sum : Summable B := summable_majorBound hr0 hr1_lt
  have hB_idx : Summable (fun j ↦ B (idx j)) := hB_sum.comp_injective hidx_mono.injective
  have htend_tail : Tendsto (fun K ↦ ∑' j : ℕ, B (idx (K + j))) atTop (nhds 0) := by
    have hrew : (fun K ↦ ∑' j : ℕ, B (idx (K + j))) =
        fun K ↦ (∑' j : ℕ, B (idx j)) - ∑ j ∈ Finset.range K, B (idx j) := by
      ext K
      have hts : ∑' j : ℕ, B (idx (K + j)) = ∑' j : ℕ, B (idx (j + K)) :=
        tsum_congr fun j ↦ by rw [add_comm]
      rw [hts]
      exact eq_sub_of_add_eq' (hB_idx.sum_add_tsum_nat_add K)
    rw [hrew]
    simpa using (tendsto_const_nhds (x := ∑' j : ℕ, B (idx j))).sub
      hB_idx.tendsto_sum_tsum_nat
  obtain ⟨K, hK⟩ := (htend_tail.eventually (gt_mem_nhds (half_pos hε))).exists
  have htail_dist : ∀ N : ℕ,
      lrDist volume r (cesaroAvg θ N majorF) (cesaroAvg θ N (prefixP idx sgn c K)) < ε / 2 := by
    intro N
    have hf_mem := memLr_cesaroAvg_unitAddCircle hθ.toMeasurePreserving hr0 hr1_le
      (memLr_majorF hr0 hr1) N
    have hp_mem := memLr_cesaroAvg_prefixP hθ.measurable idx sgn c K N hr0
    have hdiff_meas : AEStronglyMeasurable
        (fun x ↦ ‖cesaroAvg θ N majorF x - cesaroAvg θ N (prefixP idx sgn c K) x‖ ^ r) volume :=
      (hf_mem.sub hr0 hr1_le hp_mem).2.aestronglyMeasurable
    have hg_meas : ∀ j : ℕ, AEStronglyMeasurable
        (fun x ↦ |cesaroAvg θ N (towerG (idx (K + j))) x| ^ r) volume := fun j ↦
      (integrable_abs_cesaroAvg_rpow hθ.measurable (idx (K + j)) N hr0).aestronglyMeasurable
    have hle_ae : ∀ᵐ x : UnitAddCircle ∂volume,
        ENNReal.ofReal
            (‖cesaroAvg θ N majorF x - cesaroAvg θ N (prefixP idx sgn c K) x‖ ^ r) ≤
          ∑' j : ℕ, ENNReal.ofReal (|cesaroAvg θ N (towerG (idx (K + j))) x| ^ r) := by
      filter_upwards [ae_goodOrbit hθ.toMeasurePreserving] with x hx
      obtain ⟨M, hces0, hsplit⟩ :=
        cesaroAvg_majorF_sub_prefixP idx hidx_mono sgn c hdecomp K N hx
      rw [Real.norm_eq_abs, hsplit]
      have hu0 : ∀ j, M ≤ j → sgn * cesaroAvg θ N (towerG (idx (K + j))) x = 0 := fun j hj ↦ by
        rw [hces0 j hj, mul_zero]
      refine (ofReal_abs_tsum_rpow_le hu0 hr0 hr1_le).trans (tsum_le_tsum fun j ↦ ?_)
      rw [abs_mul, hsgn, one_mul]
    have hgb : ∀ j : ℕ,
        ∫ x : UnitAddCircle, |cesaroAvg θ N (towerG (idx (K + j))) x| ^ r ∂volume ≤
          B (idx (K + j)) := fun j ↦ by
      rw [← hidx_map (K + j)]
      exact integral_cesaroAvg_thetaMap_rpow_le (idx (K + j)) N hr0 hr1_lt
    have hint := (integrable_and_integral_le_of_lintegral_tsum hdiff_meas
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r) hg_meas
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
      (fun j ↦ integrable_abs_cesaroAvg_rpow hθ.measurable (idx (K + j)) N hr0)
      hle_ae (fun _ ↦ add_nonneg (add_nonneg (mul_nonneg zero_le_two
        (Real.rpow_nonneg (epsSeq_pos _).le _))
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (epsSeq_pos _).le _))) (sq_nonneg _))
      (hB_idx.comp_injective (fun a b h ↦ by omega)) hgb).2
    exact hint.trans_lt hK
  have hP_ae : ∀ᵐ x : UnitAddCircle ∂volume,
      Tendsto (fun n ↦ cesaroAvg θ n (prefixP idx sgn c K) x) atTop (nhds c) := by
    filter_upwards [hθ.ae_tendsto_birkhoffAverage_integral (integrable_prefixP idx sgn c K)]
      with x hx
    rw [integral_prefixP] at hx
    simpa only [birkhoffAverage, birkhoffSum, cesaroAvg_apply, koopman_iterate_apply] using hx
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := abs_prefixP_le idx sgn c K
  let C : ℝ := (M₀ + |c|) ^ r
  have hP_tend : Tendsto
      (fun N ↦ lrDist volume r (cesaroAvg θ N (prefixP idx sgn c K)) (fun _ ↦ c))
      atTop (nhds 0) := by
    have hzero : ∫ _ : UnitAddCircle, (0 : ℝ) ∂volume = 0 := integral_zero _ _
    rw [← hzero]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun N ↦ ((Real.continuous_rpow_const hr0.le).comp_aestronglyMeasurable
        ((measurable_cesaroAvg hθ.measurable (measurable_prefixP idx sgn c K) N).sub
          measurable_const).aestronglyMeasurable.norm))
      (integrable_const C) (fun N ↦ ae_of_all _ fun x ↦ ?_) ?_
    · have hbd : |cesaroAvg θ N (prefixP idx sgn c K) x| ≤ M₀ := by
        rcases eq_or_ne N 0 with rfl | hN0
        · simpa [cesaroAvg_apply] using hM₀_nn
        · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr hN0)
          rw [cesaroAvg_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hN_pos]
          simp_rw [koopman_iterate_apply]
          calc (N : ℝ)⁻¹ * |∑ k ∈ Finset.range N, prefixP idx sgn c K (θ^[k] x)|
              ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, |prefixP idx sgn c K (θ^[k] x)| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                  (inv_nonneg.mpr hN_pos.le)
            _ ≤ (N : ℝ)⁻¹ * ∑ _ ∈ Finset.range N, M₀ := by gcongr with k _; exact hM₀ _
            _ = M₀ := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
                  inv_mul_cancel₀ hN_pos.ne', one_mul]
      have hnorm : ‖cesaroAvg θ N (prefixP idx sgn c K) x - c‖ ≤ M₀ + |c| :=
        calc ‖cesaroAvg θ N (prefixP idx sgn c K) x - c‖
            = |cesaroAvg θ N (prefixP idx sgn c K) x - c| := Real.norm_eq_abs _
          _ ≤ |cesaroAvg θ N (prefixP idx sgn c K) x| + |c| := abs_sub _ _
          _ ≤ M₀ + |c| := add_le_add hbd le_rfl
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
      exact Real.rpow_le_rpow (norm_nonneg _) hnorm hr0.le
    · filter_upwards [hP_ae] with x hx
      have hsub : Tendsto (fun N ↦ ‖cesaroAvg θ N (prefixP idx sgn c K) x - c‖ ^ r)
          atTop (nhds (‖c - c‖ ^ r)) :=
        ((hx.sub tendsto_const_nhds).norm).rpow_const (Or.inr hr0.le)
      simpa [Real.zero_rpow hr0.ne'] using hsub
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hP_tend (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN₀' := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (lrDist_nonneg _ _ _ _)] at hN₀'
  have hf_mem := memLr_cesaroAvg_unitAddCircle hθ.toMeasurePreserving hr0 hr1_le
    (memLr_majorF hr0 hr1) N
  have hp_mem := memLr_cesaroAvg_prefixP hθ.measurable idx sgn c K N hr0
  have htri := lrDist_triangle hr0 hr1_le (hf_mem.sub hr0 hr1_le hp_mem).2
    (hp_mem.sub hr0 hr1_le (memLr_const volume r c)).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (lrDist_nonneg _ _ _ _)]
  linarith [htail_dist N]

private lemma ae_tendsto_of_tower_decomp
    {θ : UnitAddCircle → UnitAddCircle} (hθ : Ergodic θ volume)
    (idx : ℕ → ℕ) (hidx_mono : StrictMono idx) (hidx_map : ∀ j, thetaMap (idx j) = θ)
    (sgn c : ℝ) (hsgn : |sgn| = 1)
    (hdecomp : ∀ (K : ℕ) (x : UnitAddCircle), (∀ᶠ m in atTop, x ∉ towerE m) →
      majorF x = prefixP idx sgn c K x + ∑' j : ℕ, sgn * towerG (idx (K + j)) x) :
    ∀ᵐ x : UnitAddCircle ∂volume,
      Tendsto (fun n ↦ cesaroAvg θ n majorF x) atTop (nhds c) := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hsum_sq : Summable (fun m : ℕ ↦ epsSeq m ^ 2) := by
    simpa only [Real.rpow_two] using summable_epsSeq_rpow_of_pos (by norm_num : (0 : ℝ) < 2)
  have hAE_drift' : ∀ᵐ x : UnitAddCircle ∂volume, ∀ᶠ m in atTop, x ∉ towerDrift' m := by
    refine ae_eventually_notMem ?_
    have hle : ∀ m : ℕ, (volume : Measure UnitAddCircle) (towerDrift' m) ≤
        ENNReal.ofReal (epsSeq m ^ 2) := fun m ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top volume (towerDrift' m))]
      exact ENNReal.ofReal_le_ofReal (volume_real_towerDrift'_le m)
    exact (calc ∑' m : ℕ, (volume : Measure UnitAddCircle) (towerDrift' m)
        ≤ ∑' m : ℕ, ENNReal.ofReal (epsSeq m ^ 2) := tsum_le_tsum hle
      _ = ENNReal.ofReal (∑' m : ℕ, epsSeq m ^ 2) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_sq).symm
      _ < ∞ := ENNReal.ofReal_lt_top).ne
  have hAE_bad : ∀ᵐ x : UnitAddCircle ∂volume, ∀ᶠ m in atTop, x ∉ badSet m := by
    refine ae_eventually_notMem ?_
    have hle : ∀ m : ℕ, (volume : Measure UnitAddCircle) (badSet m) ≤
        ENNReal.ofReal (epsSeq m ^ 2) := fun m ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top volume (badSet m))]
      exact ENNReal.ofReal_le_ofReal (volume_real_badSet_le m)
    exact (calc ∑' m : ℕ, (volume : Measure UnitAddCircle) (badSet m)
        ≤ ∑' m : ℕ, ENNReal.ofReal (epsSeq m ^ 2) := tsum_le_tsum hle
      _ = ENNReal.ofReal (∑' m : ℕ, epsSeq m ^ 2) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_sq).symm
      _ < ∞ := ENNReal.ofReal_lt_top).ne
  have hP_all : ∀ᵐ x : UnitAddCircle ∂volume,
      ∀ K : ℕ, Tendsto (fun n ↦ cesaroAvg θ n (prefixP idx sgn c K) x) atTop (nhds c) := by
    rw [ae_all_iff]
    intro K
    filter_upwards [hθ.ae_tendsto_birkhoffAverage_integral (integrable_prefixP idx sgn c K)]
      with x hx
    rw [integral_prefixP] at hx
    simpa only [birkhoffAverage, birkhoffSum, cesaroAvg_apply, koopman_iterate_apply] using hx
  filter_upwards [ae_eventually_notMem_towerE, hAE_drift', hAE_bad,
    ae_goodOrbit hθ.toMeasurePreserving, hP_all] with x hxE hxD hxB hxOrb hxP
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hxE.and (hxD.and hxB))
  have hsum3 : Summable (fun j ↦ 3 * epsSeq (idx j)) :=
    (summable_epsSeq.comp_injective hidx_mono.injective).mul_left 3
  have htend3 : Tendsto (fun K ↦ ∑' j : ℕ, 3 * epsSeq (idx (K + j))) atTop (nhds 0) := by
    have hrew : (fun K ↦ ∑' j : ℕ, 3 * epsSeq (idx (K + j))) =
        fun K ↦ (∑' j : ℕ, 3 * epsSeq (idx j)) - ∑ j ∈ Finset.range K, 3 * epsSeq (idx j) := by
      ext K
      have hts : ∑' j : ℕ, 3 * epsSeq (idx (K + j)) = ∑' j : ℕ, 3 * epsSeq (idx (j + K)) :=
        tsum_congr fun j ↦ by rw [add_comm]
      rw [hts]
      exact eq_sub_of_add_eq' (hsum3.sum_add_tsum_nat_add K)
    rw [hrew]
    simpa using (tendsto_const_nhds (x := ∑' j : ℕ, 3 * epsSeq (idx j))).sub
      hsum3.tendsto_sum_tsum_nat
  obtain ⟨K₀, hK₀⟩ := (htend3.eventually (gt_mem_nhds (half_pos hε))).exists
  let K := max K₀ M₀
  have htail_lt : ∑' j : ℕ, 3 * epsSeq (idx (K + j)) < ε / 2 := by
    have hmono : ∑' j : ℕ, 3 * epsSeq (idx (K + j)) ≤
        ∑' j : ℕ, 3 * epsSeq (idx (K₀ + j)) := by
      have hdiff_le : ∑ j ∈ Finset.range K₀, 3 * epsSeq (idx j) ≤
          ∑ j ∈ Finset.range K, 3 * epsSeq (idx j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left K₀ M₀))
          fun _ _ _ ↦ mul_nonneg (by norm_num) (epsSeq_pos _).le
      have heq1 : ∑ i ∈ Finset.range K, 3 * epsSeq (idx i) +
          ∑' j : ℕ, 3 * epsSeq (idx (K + j)) = ∑' i : ℕ, 3 * epsSeq (idx i) := by
        simpa [add_comm] using hsum3.sum_add_tsum_nat_add K
      have heq0 : ∑ i ∈ Finset.range K₀, 3 * epsSeq (idx i) +
          ∑' j : ℕ, 3 * epsSeq (idx (K₀ + j)) = ∑' i : ℕ, 3 * epsSeq (idx i) := by
        simpa [add_comm] using hsum3.sum_add_tsum_nat_add K₀
      linarith
    exact hmono.trans_lt hK₀
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hxP K) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨M, hces0, hsplit⟩ := cesaroAvg_majorF_sub_prefixP idx hidx_mono sgn c hdecomp K N hxOrb
  have hpt_bd : ∀ j : ℕ, |sgn * cesaroAvg θ N (towerG (idx (K + j))) x| ≤
      3 * epsSeq (idx (K + j)) := fun j ↦ by
    rw [abs_mul, hsgn, one_mul, ← hidx_map (K + j)]
    have hm_ge : M₀ ≤ idx (K + j) :=
      le_trans (le_max_right K₀ M₀) (le_trans (Nat.le_add_right K j) (hidx_mono.id_le (K + j)))
    obtain ⟨hxE', hxD', hxB'⟩ := hM₀ (idx (K + j)) hm_ge
    by_cases hNL : N ≤ L2 (idx (K + j))
    · rw [cesaroAvg_thetaMap_eq_rotMap_of_notMem_driftSet (idx (K + j)) (L2 (idx (K + j))) N
        (Nat.le_succ_of_le hNL) hxD',
        cesaroAvg_rotMap_towerG_eq_zero_of_notMem_towerE (idx (K + j)) N hxE', abs_zero]
      exact mul_nonneg (by norm_num) (epsSeq_pos _).le
    · push Not at hNL; exact abs_cesaroAvg_thetaMap_gt_L2_le (idx (K + j)) N hNL hxB'
  have htail_bd : |cesaroAvg θ N majorF x - cesaroAvg θ N (prefixP idx sgn c K) x| < ε / 2 := by
    rw [hsplit, tsum_eq_sum (s := Finset.range M) fun j hj ↦ by
      rw [hces0 j (by simpa [Finset.mem_range, not_lt] using hj), mul_zero]]
    have hle1 : |∑ j ∈ Finset.range M, sgn * cesaroAvg θ N (towerG (idx (K + j))) x| ≤
        ∑ j ∈ Finset.range M, 3 * epsSeq (idx (K + j)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hpt_bd j)
    have hle2 : ∑ j ∈ Finset.range M, 3 * epsSeq (idx (K + j)) ≤
        ∑' j : ℕ, 3 * epsSeq (idx (K + j)) :=
      (hsum3.comp_injective (fun a b h ↦ by omega)).sum_le_tsum (Finset.range M)
        fun _ _ ↦ mul_nonneg (by norm_num) (epsSeq_pos _).le
    exact (hle1.trans hle2).trans_lt htail_lt
  have hP_lt := hN₀ N hN
  rw [Real.dist_eq] at hP_lt ⊢
  linarith [abs_sub_le (cesaroAvg θ N majorF x) (cesaroAvg θ N (prefixP idx sgn c K) x) c]

/-- **Buczolich–Major $L^r$ Divergence Example** (`Proposition \ref{major}` and Remark of
`arXiv:2401.00567`): there exist two irrational (hence ergodic measure-preserving) circle rotations
$T_\alpha, T_\beta$ and a single measurable function $F : \mathbb{T} \to \mathbb{R}$ belonging to
$L^r(\mathbb{T})$ for every $0 < r < 1/3$, such that $M_n(T_\alpha)F \to \mathbf{1}$ and
$M_n(T_\beta)F \to \mathbf{0}$ both in the $L^r(\mathbb{T})$ metric (for all $0 < r < 1/3$) and
almost everywhere. -/
theorem exists_irrational_rotations_tendstoLr_one_zero :
    ∃ (α β : ℝ) (F : UnitAddCircle → ℝ),
      Irrational α ∧ Irrational β ∧
      Ergodic (· + (α : UnitAddCircle)) (volume : Measure UnitAddCircle) ∧
      Ergodic (· + (β : UnitAddCircle)) (volume : Measure UnitAddCircle) ∧
      (∀ {r : ℝ}, 0 < r → r < 1 / 3 → MemLr volume r F) ∧
      (∀ {r : ℝ}, 0 < r → r < 1 / 3 →
        TendstoLr volume r (cesaroAvg (· + (α : UnitAddCircle)) · F) (fun _ ↦ (1 : ℝ))) ∧
      (∀ {r : ℝ}, 0 < r → r < 1 / 3 →
        TendstoLr volume r (cesaroAvg (· + (β : UnitAddCircle)) · F) (fun _ ↦ (0 : ℝ))) ∧
      (∀ᵐ x : UnitAddCircle ∂volume,
        Tendsto (fun n ↦ cesaroAvg (· + (α : UnitAddCircle)) n F x) atTop (nhds (1 : ℝ))) ∧
      (∀ᵐ x : UnitAddCircle ∂volume,
        Tendsto (fun n ↦ cesaroAvg (· + (β : UnitAddCircle)) n F x) atTop (nhds (0 : ℝ))) := by
  have hdec_α : ∀ (K : ℕ) (x : UnitAddCircle), (∀ᶠ m in atTop, x ∉ towerE m) →
      majorF x = prefixP (fun j ↦ 2 * j + 1) 1 1 K x +
        ∑' j : ℕ, 1 * towerG (2 * (K + j) + 1) x := fun K x hx ↦ by
    obtain ⟨M, hM⟩ := eventually_atTop.mp hx
    let J := max K M
    have hzero_F : ∀ j, J + 1 ≤ j → towerF (2 * j) x - towerF (2 * j + 1) x = 0 := fun j hj ↦ by
      rw [towerF_eq_zero_of_notMem_towerE (hM (2 * j) (by omega)),
        towerF_eq_zero_of_notMem_towerE (hM (2 * j + 1) (by omega)), sub_self]
    have hzero_G : ∀ j, J ≤ K + j → 1 * towerG (2 * (K + j) + 1) x = 0 := fun j hj ↦ by
      rw [one_mul, towerG_eq_zero_of_notMem_towerE (hM (2 * (K + j) + 1) (by omega))]
    have hF_sum : majorF x =
        ∑ j ∈ Finset.range (J + 1), (towerF (2 * j) x - towerF (2 * j + 1) x) :=
      tsum_eq_sum fun j hj ↦ hzero_F j (by simpa [Finset.mem_range, not_lt] using hj)
    have hG_sum : ∑' j : ℕ, 1 * towerG (2 * (K + j) + 1) x =
        ∑ j ∈ Finset.range (J - K), towerG (2 * (K + j) + 1) x := by
      rw [tsum_eq_sum (s := Finset.range (J - K)) fun j hj ↦
        hzero_G j (by simp only [Finset.mem_range, not_lt] at hj; omega)]
      exact Finset.sum_congr rfl fun j _ ↦ one_mul _
    have hsplit_sum : ∑ j ∈ Finset.range J, towerG (2 * j + 1) x =
        ∑ j ∈ Finset.range K, towerG (2 * j + 1) x +
          ∑ j ∈ Finset.range (J - K), towerG (2 * (K + j) + 1) x := by
      have hJK : J = K + (J - K) := by omega
      conv_lhs => rw [hJK, Finset.sum_range_add]
    rw [prefixP, hF_sum, hG_sum, tower_sum_telescope, towerF_zero,
      towerF_eq_zero_of_notMem_towerE (hM (2 * J + 1) (by omega)), sub_zero, hsplit_sum]
    simp only [one_mul]; ring
  have hdec_β : ∀ (K : ℕ) (x : UnitAddCircle), (∀ᶠ m in atTop, x ∉ towerE m) →
      majorF x = prefixP (fun j ↦ 2 * j) (-1) 0 K x +
        ∑' j : ℕ, (-1 : ℝ) * towerG (2 * (K + j)) x := fun K x hx ↦ by
    obtain ⟨M, hM⟩ := eventually_atTop.mp hx
    let J := max K M
    have hzero_F : ∀ j, J ≤ j → towerF (2 * j) x - towerF (2 * j + 1) x = 0 := fun j hj ↦ by
      rw [towerF_eq_zero_of_notMem_towerE (hM (2 * j) (by omega)),
        towerF_eq_zero_of_notMem_towerE (hM (2 * j + 1) (by omega)), sub_self]
    have hzero_G : ∀ j, J ≤ K + j → (-1 : ℝ) * towerG (2 * (K + j)) x = 0 := fun j hj ↦ by
      rw [towerG_eq_zero_of_notMem_towerE (hM (2 * (K + j)) (by omega)), mul_zero]
    have hF_sum : majorF x =
        ∑ j ∈ Finset.range J, (towerF (2 * j) x - towerF (2 * j + 1) x) :=
      tsum_eq_sum fun j hj ↦ hzero_F j (by simpa [Finset.mem_range, not_lt] using hj)
    have hG_sum : ∑' j : ℕ, (-1 : ℝ) * towerG (2 * (K + j)) x =
        ∑ j ∈ Finset.range (J - K), (-1 : ℝ) * towerG (2 * (K + j)) x :=
      tsum_eq_sum fun j hj ↦
        hzero_G j (by simp only [Finset.mem_range, not_lt] at hj; omega)
    have hneg_eq : ∀ j : ℕ, (-1 : ℝ) * towerG (2 * j) x =
        towerF (2 * j) x - towerF (2 * j + 1) x := fun j ↦ by rw [towerG_def]; ring
    have hJK : J = K + (J - K) := by omega
    rw [prefixP, zero_add, Finset.mul_sum, hF_sum, hG_sum]
    conv_lhs => rw [hJK, Finset.sum_range_add]
    simp_rw [hneg_eq]
  exact ⟨liouvilleAlpha, liouvilleBeta, majorF, irrational_liouvilleAlpha, irrational_liouvilleBeta,
    ergodic_liouvilleAlpha, ergodic_liouvilleBeta, fun hr0 hr1 ↦ memLr_majorF hr0 hr1,
    fun hr0 hr1 ↦ tendstoLr_of_tower_decomp ergodic_liouvilleAlpha (fun j ↦ 2 * j + 1)
      (strictMono_nat_of_lt_succ fun j ↦ by omega) (fun j ↦ thetaMap_odd j) 1 1 (by norm_num)
      hdec_α hr0 hr1,
    fun hr0 hr1 ↦ tendstoLr_of_tower_decomp ergodic_liouvilleBeta (fun j ↦ 2 * j)
      (strictMono_nat_of_lt_succ fun j ↦ by omega) (fun j ↦ thetaMap_even j) (-1) 0 (by norm_num)
      hdec_β hr0 hr1,
    ae_tendsto_of_tower_decomp ergodic_liouvilleAlpha (fun j ↦ 2 * j + 1)
      (strictMono_nat_of_lt_succ fun j ↦ by omega) (fun j ↦ thetaMap_odd j) 1 1 (by norm_num)
      hdec_α,
    ae_tendsto_of_tower_decomp ergodic_liouvilleBeta (fun j ↦ 2 * j)
      (strictMono_nat_of_lt_succ fun j ↦ by omega) (fun j ↦ thetaMap_even j) (-1) 0 (by norm_num)
      hdec_β⟩

/-- Complex-valued counterpart of `exists_irrational_rotations_tendstoLr_one_zero`
(`Proposition \ref{major}` and Remark of `arXiv:2401.00567`). -/
theorem exists_irrational_rotations_tendstoLr_one_zero_complex :
    ∃ (α β : ℝ) (F : UnitAddCircle → ℂ),
      Irrational α ∧ Irrational β ∧
      Ergodic (· + (α : UnitAddCircle)) (volume : Measure UnitAddCircle) ∧
      Ergodic (· + (β : UnitAddCircle)) (volume : Measure UnitAddCircle) ∧
      (∀ {r : ℝ}, 0 < r → r < 1 / 3 → MemLr volume r F) ∧
      (∀ {r : ℝ}, 0 < r → r < 1 / 3 →
        TendstoLr volume r (cesaroAvg (· + (α : UnitAddCircle)) · F) (fun _ ↦ (1 : ℂ))) ∧
      (∀ {r : ℝ}, 0 < r → r < 1 / 3 →
        TendstoLr volume r (cesaroAvg (· + (β : UnitAddCircle)) · F) (fun _ ↦ (0 : ℂ))) ∧
      (∀ᵐ x : UnitAddCircle ∂volume,
        Tendsto (fun n ↦ cesaroAvg (· + (α : UnitAddCircle)) n F x) atTop (nhds (1 : ℂ))) ∧
      (∀ᵐ x : UnitAddCircle ∂volume,
        Tendsto (fun n ↦ cesaroAvg (· + (β : UnitAddCircle)) n F x) atTop (nhds (0 : ℂ))) := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  obtain ⟨α, β, F, hα, hβ, heα, heβ, hmem, htα, htβ, haeα, haeβ⟩ :=
    exists_irrational_rotations_tendstoLr_one_zero
  let Fc : UnitAddCircle → ℂ := fun x ↦ (F x : ℂ)
  have hces_eq : ∀ (θ : UnitAddCircle → UnitAddCircle) (n : ℕ) (x : UnitAddCircle),
      cesaroAvg θ n Fc x = ((cesaroAvg θ n F x : ℝ) : ℂ) := fun θ n x ↦ by
    simp only [cesaroAvg_apply, koopman_iterate_apply, Fc, Complex.real_smul, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, smul_eq_mul]
  have hdist_eq : ∀ (θ : UnitAddCircle → UnitAddCircle) (r c : ℝ) (n : ℕ),
      lrDist volume r (cesaroAvg θ n Fc) (fun _ ↦ (c : ℂ)) =
        lrDist volume r (cesaroAvg θ n F) (fun _ ↦ c) := fun θ r c n ↦ by
    simp only [lrDist_apply, hces_eq, ← Complex.ofReal_sub, Complex.norm_real]
  have hmem_ofReal : ∀ {r : ℝ} {g : UnitAddCircle → ℝ},
      MemLr volume r g → MemLr volume r (fun x ↦ (g x : ℂ)) := fun hg ↦
    ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hg.1, by
      simpa only [Complex.norm_real] using hg.2⟩
  have htend_ofReal : ∀ {θ : UnitAddCircle → UnitAddCircle} {r c : ℝ},
      TendstoLr volume r (cesaroAvg θ · F) (fun _ ↦ c) →
        TendstoLr volume r (cesaroAvg θ · Fc) (fun _ ↦ (c : ℂ)) := fun {θ r c} ht ↦ by
    refine tendstoLr_iff.mpr ⟨memLr_const volume r _, ?_, ?_, ?_⟩
    · filter_upwards [ht.eventually_memLr] with n hn
      rw [show cesaroAvg θ n Fc = fun x ↦ ((cesaroAvg θ n F x : ℝ) : ℂ) from
        funext (hces_eq θ n)]
      exact hmem_ofReal hn
    · filter_upwards [ht.eventually_integrable] with n hn
      simpa only [hces_eq, ← Complex.ofReal_sub, Complex.norm_real] using hn
    · simp_rw [hdist_eq]; exact ht.tendsto_lrDist
  refine ⟨α, β, Fc, hα, hβ, heα, heβ, fun hr0 hr1 ↦ hmem_ofReal (hmem hr0 hr1),
    fun hr0 hr1 ↦ ?_, fun hr0 hr1 ↦ ?_, ?_, ?_⟩
  · rw [← Complex.ofReal_one]; exact htend_ofReal (htα hr0 hr1)
  · rw [← Complex.ofReal_zero]; exact htend_ofReal (htβ hr0 hr1)
  · filter_upwards [haeα] with x hx
    simpa only [Function.comp_def, Complex.ofReal_one, ← hces_eq] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hx
  · filter_upwards [haeβ] with x hx
    simpa only [Function.comp_def, Complex.ofReal_zero, ← hces_eq] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hx

end ConvergenceAndMain

end Papers.arxiv_2401_00567
