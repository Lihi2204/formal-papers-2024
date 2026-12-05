module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier and Nicolas Gast,
"Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems",
arXiv:2405.08623 (v1), https://arxiv.org/abs/2405.08623v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_08623/README.md.
-/

public import Papers.arxiv_2405_08623.DyadicPartition
public import Papers.arxiv_2405_08623.PiecewiseLipschitz

import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Piecewise Lipschitz Schur Multipliers on `L²((0, 1])`

Boundedness of pointwise products `r(u, v) * D(u, v)` in the `L²((0, 1])` integral operator norm
when `r` is globally or piecewise Lipschitz on `(0, 1]²`.

## Main declarations

- `kernelL2OpNorm_mul_le_of_lipschitz`, `kernelL2OpNorm_mul_le_of_isPiecewiseLipschitzOn`.

## Source correspondence

- `arXiv:2405.08623v1`, Appendix A.3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_08623

open Finset Function MeasureTheory Set
open scoped ENNReal NNReal Topology

private lemma continuousOn_of_lipschitz_prod {r : ℝ → ℝ → ℝ} {s t : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ u ∈ s, ∀ u' ∈ s, ∀ v ∈ t, ∀ v' ∈ t,
      |r u v - r u' v'| ≤ L * (|u - u'| + |v - v'|)) :
    ContinuousOn (Function.uncurry r) (s ×ˢ t) := by
  rw [Metric.continuousOn_iff]
  intro ⟨u, v⟩ ⟨hu, hv⟩ ε hε
  refine ⟨ε / (2 * (L + 1)), by positivity, fun ⟨u', v'⟩ ⟨hu', hv'⟩ hdist ↦ ?_⟩
  have hu_d : |u' - u| ≤ dist (u', v') (u, v) := by rw [← Real.dist_eq]; exact le_max_left _ _
  have hv_d : |v' - v| ≤ dist (u', v') (u, v) := by rw [← Real.dist_eq]; exact le_max_right _ _
  have h2L : 2 * L * dist (u', v') (u, v) < ε := by
    have h2L1 : (0 : ℝ) < 2 * (L + 1) := by linarith
    have hnonneg : 0 ≤ dist (u', v') (u, v) := dist_nonneg
    calc 2 * L * dist (u', v') (u, v)
        ≤ 2 * (L + 1) * dist (u', v') (u, v) := by gcongr; linarith
      _ < 2 * (L + 1) * (ε / (2 * (L + 1))) := mul_lt_mul_of_pos_left hdist h2L1
      _ = ε := by field_simp [h2L1.ne']
  calc dist (r u' v') (r u v) = |r u' v' - r u v| := Real.dist_eq _ _
    _ ≤ L * (|u' - u| + |v' - v|) := hlip u' hu' u hu v' hv' v hv
    _ ≤ L * (dist (u', v') (u, v) + dist (u', v') (u, v)) := by gcongr
    _ = 2 * L * dist (u', v') (u, v) := by ring
    _ < ε := h2L


private lemma kernelL2OpNorm_blockIndicator_mul_le {r D : ℝ → ℝ → ℝ}
    (hD : IsBoundedKernelOnIoc D) {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (ha₁ : 0 ≤ a₁) (hb₁ : b₁ ≤ 1) (ha₂ : 0 ≤ a₂) (hb₂ : b₂ ≤ 1)
    {C_r L_r : ℝ} (hCr : 0 ≤ C_r) (hLr : 0 ≤ L_r)
    (hbdd : ∀ u ∈ Set.Ioc a₁ b₁, ∀ v ∈ Set.Ioc a₂ b₂, |r u v| ≤ C_r)
    (hlip : ∀ u ∈ Set.Ioc a₁ b₁, ∀ u' ∈ Set.Ioc a₁ b₁,
      ∀ v ∈ Set.Ioc a₂ b₂, ∀ v' ∈ Set.Ioc a₂ b₂, |r u v - r u' v'| ≤ L_r * (|u - u'| + |v - v'|)) :
    let rBlock : ℝ → ℝ → ℝ := fun u v ↦
      (Set.Ioc a₁ b₁).indicator (fun _ ↦ (Set.Ioc a₂ b₂).indicator (fun _ ↦ r u v) v) u
    IsBoundedKernelOnIoc (fun u v ↦ rBlock u v * D u v) ∧
      kernelL2OpNorm (fun u v ↦ rBlock u v * D u v) ≤ (C_r + 12 * L_r) * kernelL2OpNorm D := by
  intro rBlock
  let S : ℕ → ℝ → ℝ → ℝ := dyadicBlockApprox r a₁ b₁ a₂ b₂
  have hrBlock_meas : AEStronglyMeasurable (Function.uncurry rBlock)
      (unitIocMeasure.prod unitIocMeasure) := by
    have hm : MeasurableSet (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂) :=
      measurableSet_Ioc.prod measurableSet_Ioc
    have hind : Function.uncurry rBlock =
        (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂).indicator (Function.uncurry r) := by
      ext ⟨u, v⟩; by_cases hu : u ∈ Set.Ioc a₁ b₁ <;> by_cases hv : v ∈ Set.Ioc a₂ b₂ <;>
        simp [rBlock, hu, hv]
    rw [hind]
    exact (aestronglyMeasurable_indicator_iff hm).mpr
      ((continuousOn_of_lipschitz_prod hLr hlip).aestronglyMeasurable hm)
  have hrBlock_D : IsBoundedKernelOnIoc (fun u v ↦ rBlock u v * D u v) := by
    rcases hD with ⟨hDm, CD, hCD, hDbdd⟩
    refine ⟨hrBlock_meas.mul hDm, C_r * CD, mul_nonneg hCr hCD, fun u hu v hv ↦ ?_⟩
    rw [abs_mul]
    have hrb : |rBlock u v| ≤ C_r := by
      by_cases hu' : u ∈ Set.Ioc a₁ b₁ <;> by_cases hv' : v ∈ Set.Ioc a₂ b₂
      · simp [rBlock, hu', hv', hbdd u hu' v hv']
      · simp [rBlock, hu', hv', hCr]
      · simp [rBlock, hu', hCr]
      · simp [rBlock, hu', hCr]
    exact mul_le_mul hrb (hDbdd u hu v hv) (abs_nonneg _) hCr
  refine ⟨hrBlock_D, kernelL2OpNorm_le_of_bound hrBlock_D
    (mul_nonneg (add_nonneg hCr (mul_nonneg (by norm_num) hLr)) (kernelL2OpNorm_nonneg D))
    fun f ↦ ?_⟩
  have hS0 : IsBoundedKernelOnIoc (fun u v ↦ S 0 u v * D u v) ∧
      kernelL2OpNorm (fun u v ↦ S 0 u v * D u v) ≤ C_r * kernelL2OpNorm D := by
    let c0 : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ r ((a₁ + b₁) / 2) ((a₂ + b₂) / 2)
    have hstep := kernelL2OpNorm_blockStep_mul_le hD
      (A := fun _ : Fin 1 ↦ Set.Ioc a₁ b₁) (B := fun _ : Fin 1 ↦ Set.Ioc a₂ b₂)
      (fun _ ↦ measurableSet_Ioc) (fun _ ↦ measurableSet_Ioc)
      (fun {p p'} h ↦ absurd (Subsingleton.elim p p') h)
      (fun {q q'} h ↦ absurd (Subsingleton.elim q q') h)
      c0 hCr (fun _ _ ↦ hbdd _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩)
    have hS0_eq : (fun u v ↦ S 0 u v * D u v) = fun u v ↦
        (∑ p : Fin 1, ∑ q : Fin 1, (Set.Ioc a₁ b₁).indicator
          (fun _ ↦ (Set.Ioc a₂ b₂).indicator (fun _ ↦ c0 p q) v) u) * D u v := by
      ext u v; congr 1
      by_cases huv : u ∈ Set.Ioc a₁ b₁ ∧ v ∈ Set.Ioc a₂ b₂
      · rw [show S 0 u v = dyadicBlockApprox r a₁ b₁ a₂ b₂ 0 u v from rfl,
          dyadicBlockApprox_zero_eval r huv.1 huv.2]; simp [c0, huv.1, huv.2]
      · rw [show S 0 u v = dyadicBlockApprox r a₁ b₁ a₂ b₂ 0 u v from rfl,
          dyadicBlockApprox_eq_zero_of_notMem h₁ h₂ 0 huv]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        by_cases hu : u ∈ Set.Ioc a₁ b₁ <;> by_cases hv : v ∈ Set.Ioc a₂ b₂ <;> simp_all
    rw [hS0_eq]; simpa only [Nat.cast_one, Real.sqrt_one, one_mul] using hstep
  have hS_step (m : ℕ) : IsBoundedKernelOnIoc (fun u v ↦ (S (m + 1) u v - S m u v) * D u v) ∧
      kernelL2OpNorm (fun u v ↦ (S (m + 1) u v - S m u v) * D u v) ≤
        Real.sqrt (((2 ^ (m + 1) : ℕ) : ℝ)) * (2 * L_r * ((2 : ℝ) ^ (m + 2))⁻¹) *
          kernelL2OpNorm D := by
    let c_m : Fin (2 ^ (m + 1)) → Fin (2 ^ (m + 1)) → ℝ := fun p q ↦
      S (m + 1) (dyadicMid a₁ b₁ (m + 1) p) (dyadicMid a₂ b₂ (m + 1) q) -
        S m (dyadicMid a₁ b₁ (m + 1) p) (dyadicMid a₂ b₂ (m + 1) q)
    have hstep := kernelL2OpNorm_blockStep_mul_le hD
      (A := dyadicSubCell a₁ b₁ (m + 1)) (B := dyadicSubCell a₂ b₂ (m + 1))
      (fun p ↦ measurableSet_dyadicSubCell a₁ b₁ (m + 1) p)
      (fun q ↦ measurableSet_dyadicSubCell a₂ b₂ (m + 1) q)
      (fun h ↦ disjoint_dyadicSubCell h₁ (m + 1) h)
      (fun h ↦ disjoint_dyadicSubCell h₂ (m + 1) h)
      c_m (by positivity)
      (fun _ _ ↦ abs_dyadicBlockApprox_succ_sub_le h₁ h₂ ha₁ hb₁ ha₂ hb₂ hLr hlip m _ _)
    have hEq : (fun u v ↦ (S (m + 1) u v - S m u v) * D u v) = fun u v ↦
        (∑ p : Fin (2 ^ (m + 1)), ∑ q : Fin (2 ^ (m + 1)),
          (dyadicSubCell a₁ b₁ (m + 1) p).indicator
            (fun _ ↦ (dyadicSubCell a₂ b₂ (m + 1) q).indicator (fun _ ↦ c_m p q) v) u) * D u v := by
      ext u v; congr 1
      by_cases huv : u ∈ Set.Ioc a₁ b₁ ∧ v ∈ Set.Ioc a₂ b₂
      · have hu_ex := huv.1; have hv_ex := huv.2
        rw [← iUnion_dyadicSubCell h₁ (m + 1), Set.mem_iUnion] at hu_ex
        rw [← iUnion_dyadicSubCell h₂ (m + 1), Set.mem_iUnion] at hv_ex
        rcases hu_ex with ⟨p, hp⟩; rcases hv_ex with ⟨q, hq⟩
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single q]
          · simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hq, c_m]
            have hS_m1 : S (m + 1) u v =
                S (m + 1) (dyadicMid a₁ b₁ (m + 1) p) (dyadicMid a₂ b₂ (m + 1) q) := by
              change dyadicBlockApprox r a₁ b₁ a₂ b₂ (m + 1) u v =
                dyadicBlockApprox r a₁ b₁ a₂ b₂ (m + 1)
                  (dyadicMid a₁ b₁ (m + 1) p) (dyadicMid a₂ b₂ (m + 1) q)
              rw [dyadicBlockApprox_apply_of_mem r h₁ h₂ (m + 1) hp hq,
                dyadicBlockApprox_apply_of_mem r h₁ h₂ (m + 1)
                  (dyadicMid_mem_dyadicSubCell h₁ (m + 1) p)
                  (dyadicMid_mem_dyadicSubCell h₂ (m + 1) q)]
            have hS_m : S m u v =
                S m (dyadicMid a₁ b₁ (m + 1) p) (dyadicMid a₂ b₂ (m + 1) q) := by
              let p0 : Fin (2 ^ m) := ⟨p.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
              let q0 : Fin (2 ^ m) := ⟨q.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
              have hp_sub : dyadicSubCell a₁ b₁ (m + 1) p ⊆ dyadicSubCell a₁ b₁ m p0 := by
                rcases Nat.even_or_odd p.1 with ⟨k, hk⟩ | ⟨k, hk⟩
                · rw [show p = ⟨2 * p0.1, by omega⟩ from Fin.ext (by dsimp only [p0]; omega)]
                  exact dyadicSubCell_succ_subset_left h₁ m p0
                · rw [show p = ⟨2 * p0.1 + 1, by omega⟩ from Fin.ext (by dsimp only [p0]; omega)]
                  exact dyadicSubCell_succ_subset_right h₁ m p0
              have hq_sub : dyadicSubCell a₂ b₂ (m + 1) q ⊆ dyadicSubCell a₂ b₂ m q0 := by
                rcases Nat.even_or_odd q.1 with ⟨k, hk⟩ | ⟨k, hk⟩
                · rw [show q = ⟨2 * q0.1, by omega⟩ from Fin.ext (by dsimp only [q0]; omega)]
                  exact dyadicSubCell_succ_subset_left h₂ m q0
                · rw [show q = ⟨2 * q0.1 + 1, by omega⟩ from Fin.ext (by dsimp only [q0]; omega)]
                  exact dyadicSubCell_succ_subset_right h₂ m q0
              change dyadicBlockApprox r a₁ b₁ a₂ b₂ m u v =
                dyadicBlockApprox r a₁ b₁ a₂ b₂ m
                  (dyadicMid a₁ b₁ (m + 1) p) (dyadicMid a₂ b₂ (m + 1) q)
              rw [dyadicBlockApprox_apply_of_mem r h₁ h₂ m (hp_sub hp) (hq_sub hq),
                dyadicBlockApprox_apply_of_mem r h₁ h₂ m
                  (hp_sub (dyadicMid_mem_dyadicSubCell h₁ (m + 1) p))
                  (hq_sub (dyadicMid_mem_dyadicSubCell h₂ (m + 1) q))]
            rw [hS_m1, hS_m]
          · intro q' _ hq'; simp [hp, show v ∉ dyadicSubCell a₂ b₂ (m + 1) q' from
              fun h ↦ Set.disjoint_left.mp (disjoint_dyadicSubCell h₂ (m + 1) hq') h hq]
          · intro hq_mem; exact absurd (Finset.mem_univ q) hq_mem
        · intro p' _ hp'; simp [show u ∉ dyadicSubCell a₁ b₁ (m + 1) p' from
            fun h ↦ Set.disjoint_left.mp (disjoint_dyadicSubCell h₁ (m + 1) hp') h hp]
        · intro hp_mem; exact absurd (Finset.mem_univ p) hp_mem
      · change dyadicBlockApprox r a₁ b₁ a₂ b₂ (m + 1) u v -
            dyadicBlockApprox r a₁ b₁ a₂ b₂ m u v = _
        rw [dyadicBlockApprox_eq_zero_of_notMem h₁ h₂ (m + 1) huv,
          dyadicBlockApprox_eq_zero_of_notMem h₁ h₂ m huv, sub_zero]
        symm; refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        by_cases hp : u ∈ dyadicSubCell a₁ b₁ (m + 1) p
        · by_cases hq : v ∈ dyadicSubCell a₂ b₂ (m + 1) q
          · exact absurd ⟨dyadicSubCell_subset h₁ (m + 1) p hp,
              dyadicSubCell_subset h₂ (m + 1) q hq⟩ huv
          · simp [hp, hq]
        · simp [hp]
    rw [hEq]; exact hstep
  have hS_bound (n : ℕ) : IsBoundedKernelOnIoc (fun u v ↦ S n u v * D u v) ∧
      kernelL2OpNorm (fun u v ↦ S n u v * D u v) ≤ (C_r + 12 * L_r) * kernelL2OpNorm D := by
    have hS_is (m : ℕ) : IsBoundedKernelOnIoc (fun u v ↦ S m u v * D u v) := by
      rcases hD with ⟨hDm, CD, hCD, hDbdd⟩
      refine ⟨(measurable_uncurry_dyadicBlockApprox r a₁ b₁ a₂ b₂ m).aestronglyMeasurable.mul hDm,
        C_r * CD, mul_nonneg hCr hCD, fun u hu v hv ↦ ?_⟩
      rw [abs_mul]
      have hS_le : |S m u v| ≤ C_r := by
        change |dyadicBlockApprox r a₁ b₁ a₂ b₂ m u v| ≤ C_r
        by_cases huv : u ∈ Set.Ioc a₁ b₁ ∧ v ∈ Set.Ioc a₂ b₂
        · have hu_m := huv.1; have hv_m := huv.2
          rw [← iUnion_dyadicSubCell h₁ m, Set.mem_iUnion] at hu_m
          rw [← iUnion_dyadicSubCell h₂ m, Set.mem_iUnion] at hv_m
          rcases hu_m with ⟨p, hp⟩; rcases hv_m with ⟨q, hq⟩
          rw [dyadicBlockApprox_apply_of_mem r h₁ h₂ m hp hq]
          exact hbdd _ (dyadicSubCell_subset h₁ m p (dyadicMid_mem_dyadicSubCell h₁ m p)) _
            (dyadicSubCell_subset h₂ m q (dyadicMid_mem_dyadicSubCell h₂ m q))
        · rw [dyadicBlockApprox_eq_zero_of_notMem h₁ h₂ m huv, abs_zero]; exact hCr
      exact mul_le_mul hS_le (hDbdd u hu v hv) (abs_nonneg _) hCr
    refine ⟨hS_is n, ?_⟩
    have hgeom_sum (m : ℕ) :
        Real.sqrt (((2 ^ (m + 1) : ℕ) : ℝ)) * (2 * L_r * ((2 : ℝ) ^ (m + 2))⁻¹) ≤
          L_r * (1 / Real.sqrt 2) ^ m := by
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsqrt_pow : Real.sqrt (((2 ^ (m + 1) : ℕ) : ℝ)) = Real.sqrt 2 * (Real.sqrt 2) ^ m := by
        have hcast : ((2 ^ (m + 1) : ℕ) : ℝ) = (2 : ℝ) * (2 : ℝ) ^ m := by
          push_cast; rw [pow_succ']
        have hsq_m : (2 : ℝ) ^ m = ((Real.sqrt 2) ^ m) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
        rw [hcast, Real.sqrt_mul (by norm_num), hsq_m, Real.sqrt_sq (pow_nonneg hsq2_pos.le m)]
      have h2m2 : ((2 : ℝ) ^ (m + 2)) = 4 * (Real.sqrt 2) ^ (2 * m) := by
        calc (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m := by ring
          _ = 4 * ((Real.sqrt 2) ^ 2) ^ m := by rw [Real.sq_sqrt (by norm_num)]
          _ = 4 * (Real.sqrt 2) ^ (2 * m) := by rw [← pow_mul]
      have hpow2m : (Real.sqrt 2) ^ (2 * m) = (Real.sqrt 2) ^ m * (Real.sqrt 2) ^ m := by
        rw [two_mul, pow_add]
      have hid : (Real.sqrt 2 * (Real.sqrt 2) ^ m) *
          (2 * L_r * (4 * ((Real.sqrt 2) ^ m * (Real.sqrt 2) ^ m))⁻¹) =
          (Real.sqrt 2 / 2) * L_r * (1 / Real.sqrt 2) ^ m := by
        have hne : (Real.sqrt 2) ^ m ≠ 0 := pow_ne_zero _ hsq2_pos.ne'
        rw [one_div, inv_pow]; field_simp [hne, hsq2_pos.ne']; ring
      have hle1 : Real.sqrt 2 / 2 ≤ 1 := by
        have hlt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      calc Real.sqrt (((2 ^ (m + 1) : ℕ) : ℝ)) * (2 * L_r * ((2 : ℝ) ^ (m + 2))⁻¹)
          = (Real.sqrt 2 / 2) * L_r * (1 / Real.sqrt 2) ^ m := by
              rw [hsqrt_pow, h2m2, hpow2m, hid]
        _ ≤ 1 * L_r * (1 / Real.sqrt 2) ^ m := by
              have hnonneg : 0 ≤ L_r * (1 / Real.sqrt 2) ^ m := by positivity
              nlinarith
        _ = L_r * (1 / Real.sqrt 2) ^ m := by ring
    have hgeom_partial : ∑ m ∈ Finset.range n, (1 / Real.sqrt 2) ^ m ≤ 4 := by
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hlt1 : 1 / Real.sqrt 2 < 1 := (div_lt_one hsq2_pos).mpr Real.one_lt_sqrt_two
      have hle_tsum := (summable_geometric_of_lt_one (by positivity) hlt1).sum_le_tsum
        (Finset.range n) fun _ _ ↦ by positivity
      have hgt_43 : (4 / 3 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hinv_lt : 1 / Real.sqrt 2 < 3 / 4 := by
        rw [div_lt_div_iff₀ hsq2_pos (by norm_num)]; linarith
      have hmul_pos : 0 < 1 - 1 / Real.sqrt 2 := by linarith
      have hmul_ge : 1 ≤ 4 * (1 - 1 / Real.sqrt 2) := by linarith
      have hbound4 : (1 - 1 / Real.sqrt 2)⁻¹ ≤ 4 :=
        (inv_le_iff_one_le_mul₀ hmul_pos).mpr hmul_ge
      exact hle_tsum.trans ((tsum_geometric_of_lt_one (by positivity) hlt1).symm ▸ hbound4)
    have htele : kernelL2OpNorm (fun u v ↦ S n u v * D u v) ≤
        kernelL2OpNorm (fun u v ↦ S 0 u v * D u v) +
          ∑ m ∈ Finset.range n, kernelL2OpNorm (fun u v ↦ (S (m + 1) u v - S m u v) * D u v) := by
      clear hS0 hgeom_sum hgeom_partial
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← add_assoc]
        have hsplit : (fun u v ↦ S (n + 1) u v * D u v) =
            fun u v ↦ S n u v * D u v + (S (n + 1) u v - S n u v) * D u v := by ext u v; ring
        have htri := kernelL2OpNorm_add_le (hS_is n) (hS_step n).1
        rw [← hsplit] at htri
        exact htri.trans (add_le_add ih le_rfl)
    have hle_step : kernelL2OpNorm (fun u v ↦ S n u v * D u v) ≤
        (C_r + L_r * ∑ m ∈ Finset.range n, (1 / Real.sqrt 2) ^ m) * kernelL2OpNorm D :=
      calc kernelL2OpNorm (fun u v ↦ S n u v * D u v)
          ≤ kernelL2OpNorm (fun u v ↦ S 0 u v * D u v) +
              ∑ m ∈ Finset.range n, kernelL2OpNorm (fun u v ↦ (S (m + 1) u v - S m u v) * D u v) :=
            htele
        _ ≤ C_r * kernelL2OpNorm D +
              ∑ m ∈ Finset.range n, (L_r * (1 / Real.sqrt 2) ^ m) * kernelL2OpNorm D :=
            add_le_add hS0.2 (Finset.sum_le_sum fun m _ ↦
              (hS_step m).2.trans
                (mul_le_mul_of_nonneg_right (hgeom_sum m) (kernelL2OpNorm_nonneg D)))
        _ = (C_r + L_r * ∑ m ∈ Finset.range n, (1 / Real.sqrt 2) ^ m) * kernelL2OpNorm D := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, ← add_mul]
    have h12 : C_r + L_r * ∑ m ∈ Finset.range n, (1 / Real.sqrt 2) ^ m ≤ C_r + 12 * L_r := by
      have hmul := mul_le_mul_of_nonneg_left (hgeom_partial.trans (by norm_num : (4 : ℝ) ≤ 12)) hLr
      linarith
    exact hle_step.trans (mul_le_mul_of_nonneg_right h12 (kernelL2OpNorm_nonneg D))
  have hS_pt_bound (n : ℕ) {u v : ℝ} : |rBlock u v - S n u v| ≤ 2 * L_r * ((2 : ℝ) ^ n)⁻¹ := by
    change |rBlock u v - dyadicBlockApprox r a₁ b₁ a₂ b₂ n u v| ≤ 2 * L_r * ((2 : ℝ) ^ n)⁻¹
    by_cases huv : u ∈ Set.Ioc a₁ b₁ ∧ v ∈ Set.Ioc a₂ b₂
    · have hu_m := huv.1; have hv_m := huv.2
      rw [← iUnion_dyadicSubCell h₁ n, Set.mem_iUnion] at hu_m
      rw [← iUnion_dyadicSubCell h₂ n, Set.mem_iUnion] at hv_m
      rcases hu_m with ⟨p, hp⟩; rcases hv_m with ⟨q, hq⟩
      rw [show rBlock u v = r u v by simp [rBlock, huv.1, huv.2],
        dyadicBlockApprox_apply_of_mem r h₁ h₂ n hp hq]
      have hdu := abs_sub_dyadicMid_le n p hp; have hdv := abs_sub_dyadicMid_le n q hq
      have hw1 : b₁ - a₁ ≤ 1 := by linarith
      have hw2 : b₂ - a₂ ≤ 1 := by linarith
      calc |r u v - r (dyadicMid a₁ b₁ n p) (dyadicMid a₂ b₂ n q)|
          ≤ L_r * (|u - dyadicMid a₁ b₁ n p| + |v - dyadicMid a₂ b₂ n q|) :=
            hlip u huv.1 _ (dyadicSubCell_subset h₁ n p (dyadicMid_mem_dyadicSubCell h₁ n p))
              v huv.2 _ (dyadicSubCell_subset h₂ n q (dyadicMid_mem_dyadicSubCell h₂ n q))
        _ ≤ L_r * ((b₁ - a₁) / (2 * ((2 ^ n : ℕ) : ℝ)) + (b₂ - a₂) / (2 * ((2 ^ n : ℕ) : ℝ))) := by
            gcongr
        _ ≤ L_r * (1 / (2 * ((2 ^ n : ℕ) : ℝ)) + 1 / (2 * ((2 ^ n : ℕ) : ℝ))) := by gcongr
        _ ≤ 2 * L_r * ((2 : ℝ) ^ n)⁻¹ := by
            push_cast
            rw [show L_r * (1 / (2 * (2 : ℝ) ^ n) + 1 / (2 * (2 : ℝ) ^ n)) =
              L_r * ((2 : ℝ) ^ n)⁻¹ by ring]
            linarith [show 0 ≤ L_r * ((2 : ℝ) ^ n)⁻¹ by positivity]
    · have hrb : rBlock u v = 0 := by
        by_cases hu : u ∈ Set.Ioc a₁ b₁ <;> by_cases hv : v ∈ Set.Ioc a₂ b₂ <;> simp_all [rBlock]
      rw [hrb, dyadicBlockApprox_eq_zero_of_notMem h₁ h₂ n huv, sub_self, abs_zero]; positivity
  have hdiff_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ ‖kernelIntegralCLM (fun u v ↦ rBlock u v * D u v) hrBlock_D f -
        kernelIntegralCLM (fun u v ↦ S n u v * D u v) (hS_bound n).1 f‖)
      Filter.atTop (𝓝 0) := by
    rcases hD with ⟨_, CD, hCD, hDbdd⟩
    have hnorm_diff (n : ℕ) :
        ‖kernelIntegralCLM (fun u v ↦ rBlock u v * D u v) hrBlock_D f -
          kernelIntegralCLM (fun u v ↦ S n u v * D u v) (hS_bound n).1 f‖ ≤
          (2 * L_r * ((2 : ℝ) ^ n)⁻¹ * CD) * ‖f‖ := by
      have hsub : kernelIntegralCLM (fun u v ↦ rBlock u v * D u v) hrBlock_D -
          kernelIntegralCLM (fun u v ↦ S n u v * D u v) (hS_bound n).1 =
          kernelIntegralCLM (fun u v ↦ rBlock u v * D u v - S n u v * D u v)
            (hrBlock_D.sub (hS_bound n).1) := (kernelIntegralCLM_sub hrBlock_D (hS_bound n).1).symm
      rw [← sub_apply, hsub]
      have hhs := kernelL2OpNorm_le_sqrt_integral_sq (hrBlock_D.sub (hS_bound n).1)
      have hker := norm_kernelIntegralCLM_apply_le (hrBlock_D.sub (hS_bound n).1) f
      have hint_prod := integrable_sq_prod_of_isBoundedKernelOnIoc (hrBlock_D.sub (hS_bound n).1)
      have hprod_mem : ∀ᵐ z ∂(unitIocMeasure.prod unitIocMeasure),
          z.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ z.2 ∈ Set.Ioc (0 : ℝ) 1 :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
          (ae_mem_Ioc_unitIocMeasure.mono fun u hu ↦
            ae_mem_Ioc_unitIocMeasure.mono fun v hv ↦ ⟨hu, hv⟩)
      have hsq_le : ∫ u, ∫ v, (rBlock u v * D u v - S n u v * D u v) ^ 2
          ∂unitIocMeasure ∂unitIocMeasure ≤ (2 * L_r * ((2 : ℝ) ^ n)⁻¹ * CD) ^ 2 := by
        calc ∫ u, ∫ v, (rBlock u v * D u v - S n u v * D u v) ^ 2 ∂unitIocMeasure ∂unitIocMeasure
            = ∫ z, (rBlock z.1 z.2 * D z.1 z.2 - S n z.1 z.2 * D z.1 z.2) ^ 2
                ∂(unitIocMeasure.prod unitIocMeasure) := (integral_prod _ hint_prod).symm
          _ ≤ ∫ _, (2 * L_r * ((2 : ℝ) ^ n)⁻¹ * CD) ^ 2
                ∂(unitIocMeasure.prod unitIocMeasure) :=
              integral_mono_ae hint_prod (integrable_const _)
                (hprod_mem.mono fun ⟨u, v⟩ ⟨hu, hv⟩ ↦ by
                  have hdiff_abs : |rBlock u v * D u v - S n u v * D u v| ≤
                      2 * L_r * ((2 : ℝ) ^ n)⁻¹ * CD := by
                    rw [← sub_mul, abs_mul]
                    exact mul_le_mul (hS_pt_bound n) (hDbdd u hu v hv)
                      (abs_nonneg _) (by positivity)
                  exact sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg (by positivity) hCD)]))
          _ = (2 * L_r * ((2 : ℝ) ^ n)⁻¹ * CD) ^ 2 := by simp
      have hsqrt_le : Real.sqrt (∫ u, ∫ v, (rBlock u v * D u v - S n u v * D u v) ^ 2
          ∂unitIocMeasure ∂unitIocMeasure) ≤ 2 * L_r * ((2 : ℝ) ^ n)⁻¹ * CD := by
        have hgoal := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq (by positivity)] at hgoal
      exact hker.trans (mul_le_mul_of_nonneg_right (hhs.trans hsqrt_le) (norm_nonneg f))
    have h_rhs_tendsto : Filter.Tendsto
        (fun n : ℕ ↦ (2 * L_r * ((2 : ℝ) ^ n)⁻¹ * CD) * ‖f‖) Filter.atTop (𝓝 0) := by
      have hpow :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      simpa only [inv_pow, mul_zero, zero_mul] using
        ((tendsto_const_nhds.mul hpow).mul tendsto_const_nhds).mul tendsto_const_nhds
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_diff h_rhs_tendsto
  have h_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ ‖kernelIntegralCLM (fun u v ↦ S n u v * D u v) (hS_bound n).1 f‖)
      Filter.atTop (𝓝 ‖kernelIntegralCLM (fun u v ↦ rBlock u v * D u v) hrBlock_D f‖) :=
    (tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [norm_sub_rev] using hdiff_tendsto)).norm
  exact le_of_tendsto h_tendsto (Filter.Eventually.of_forall fun n ↦
    (norm_kernelIntegralCLM_apply_le (hS_bound n).1 f).trans
      (mul_le_mul_of_nonneg_right (hS_bound n).2 (norm_nonneg f)))

/-- **Lipschitz Schur multiplier theorem**: if `r : ℝ → ℝ → ℝ` is bounded by `C_r` and globally
Lipschitz with constant `L_r` on `(0, 1]²`, and `D` is a bounded measurable kernel on `(0, 1]²`,
then `kernelL2OpNorm (fun u v ↦ r u v * D u v) ≤ (C_r + 12 * L_r) * kernelL2OpNorm D`. -/
theorem kernelL2OpNorm_mul_le_of_lipschitz {r D : ℝ → ℝ → ℝ} (hD : IsBoundedKernelOnIoc D)
    {C_r L_r : ℝ} (hCr : 0 ≤ C_r) (hLr : 0 ≤ L_r)
    (hbdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |r u v| ≤ C_r)
    (hlip : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ u' ∈ Set.Ioc (0 : ℝ) 1,
      ∀ v ∈ Set.Ioc (0 : ℝ) 1, ∀ v' ∈ Set.Ioc (0 : ℝ) 1,
        |r u v - r u' v'| ≤ L_r * (|u - u'| + |v - v'|)) :
    kernelL2OpNorm (fun u v ↦ r u v * D u v) ≤ (C_r + 12 * L_r) * kernelL2OpNorm D := by
  have hblock := kernelL2OpNorm_blockIndicator_mul_le hD zero_lt_one zero_lt_one le_rfl le_rfl
    le_rfl le_rfl hCr hLr hbdd hlip
  have hmem_r : IsBoundedKernelOnIoc (fun u v ↦ r u v * D u v) := by
    have hr_pl : IsPiecewiseLipschitzOn trivialIocPartition L_r r :=
      ⟨hLr, fun i j u hu u' hu' v hv v' hv' ↦ by
        fin_cases i; fin_cases j; exact hlip u hu u' hu' v hv v' hv'⟩
    rcases hr_pl.isBoundedKernelOnIoc hCr hbdd with ⟨hrm, _, _, _⟩
    rcases hD with ⟨hDm, CD, hCD, hDbdd⟩
    exact ⟨hrm.mul hDm, C_r * CD, mul_nonneg hCr hCD, fun u hu v hv ↦ by
      rw [abs_mul]; exact mul_le_mul (hbdd u hu v hv) (hDbdd u hu v hv) (abs_nonneg _) hCr⟩
  have hclm_eq : kernelIntegralCLM (fun u v ↦ r u v * D u v) hmem_r =
      kernelIntegralCLM (fun u v ↦
        (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ r u v) v) u *
          D u v) hblock.1 := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    rw [kernelIntegralCLM_eq_iff]
    filter_upwards [ae_mem_Ioc_unitIocMeasure,
      coeFn_kernelIntegralCLM (fun u v ↦
        (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ r u v) v) u *
          D u v) hblock.1 f] with u hu h2
    rw [h2]
    exact integral_congr_ae (ae_unitIocMeasure_of_forall_mem_Ioc fun v hv ↦ by simp [hu, hv])
  rw [kernelL2OpNorm_eq_opNorm hmem_r, hclm_eq, ← kernelL2OpNorm_eq_opNorm hblock.1]
  exact hblock.2

/-- **Piecewise Lipschitz Schur multiplier theorem**: if `r : ℝ → ℝ → ℝ` is bounded by `C_r` and
piecewise Lipschitz with constant `L_r` on `P : IocPartition K_r`, and `D` is a bounded measurable
kernel on `(0, 1]²`, then `kernelL2OpNorm (fun u v ↦ r u v * D u v) ≤ ((K_r + 1 : ℝ) ^ 2 *
(C_r + 12 * L_r)) * kernelL2OpNorm D`. -/
theorem kernelL2OpNorm_mul_le_of_isPiecewiseLipschitzOn {K_r : ℕ} {P : IocPartition K_r}
    {r D : ℝ → ℝ → ℝ} (hD : IsBoundedKernelOnIoc D) {C_r L_r : ℝ} (hCr : 0 ≤ C_r)
    (hr : IsPiecewiseLipschitzOn P L_r r)
    (hbdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |r u v| ≤ C_r) :
    kernelL2OpNorm (fun u v ↦ r u v * D u v) ≤
      ((K_r + 1 : ℝ) ^ 2 * (C_r + 12 * L_r)) * kernelL2OpNorm D := by
  have hmem_r : IsBoundedKernelOnIoc (fun u v ↦ r u v * D u v) := by
    rcases hr.isBoundedKernelOnIoc hCr hbdd with ⟨hrm, _, _, _⟩
    rcases hD with ⟨hDm, CD, hCD, hDbdd⟩
    exact ⟨hrm.mul hDm, C_r * CD, mul_nonneg hCr hCD, fun u hu v hv ↦ by
      rw [abs_mul]; exact mul_le_mul (hbdd u hu v hv) (hDbdd u hu v hv) (abs_nonneg _) hCr⟩
  let blockKer (p : Fin (K_r + 1) × Fin (K_r + 1)) (u v : ℝ) : ℝ :=
    (P.cell p.1).indicator (fun _ ↦ (P.cell p.2).indicator (fun _ ↦ r u v) v) u * D u v
  have hblock (p : Fin (K_r + 1) × Fin (K_r + 1)) :
      IsBoundedKernelOnIoc (blockKer p) ∧
        kernelL2OpNorm (blockKer p) ≤ (C_r + 12 * L_r) * kernelL2OpNorm D :=
    kernelL2OpNorm_blockIndicator_mul_le hD (P.strictMono p.1.castSucc_lt_succ)
      (P.strictMono p.2.castSucc_lt_succ) (P.a_nonneg _) (P.a_le_one _) (P.a_nonneg _)
      (P.a_le_one _) hCr hr.1
      (fun u hu v hv ↦ hbdd u (P.cell_subset_Ioc p.1 hu) v (P.cell_subset_Ioc p.2 hv))
      (fun u hu u' hu' v hv v' hv' ↦ hr.2 p.1 p.2 u hu u' hu' v hv v' hv')
  have hsum_clm : kernelIntegralCLM (fun u v ↦ r u v * D u v) hmem_r =
      ∑ p : Fin (K_r + 1) × Fin (K_r + 1), kernelIntegralCLM (blockKer p) (hblock p).1 := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    rw [kernelIntegralCLM_eq_iff, FunLike.coe_sum, Finset.sum_apply]
    have h_lp_sum : (⇑(∑ p : Fin (K_r + 1) × Fin (K_r + 1),
        kernelIntegralCLM (blockKer p) (hblock p).1 f)) =ᵐ[unitIocMeasure]
        fun u ↦ ∑ p : Fin (K_r + 1) × Fin (K_r + 1),
          (kernelIntegralCLM (blockKer p) (hblock p).1 f : ℝ → ℝ) u := by
      induction (Finset.univ : Finset (Fin (K_r + 1) × Fin (K_r + 1)))
          using Finset.induction with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 unitIocMeasure] with u h0
        change (0 : UnitIocL2) u =
          ∑ p ∈ ∅, (kernelIntegralCLM (blockKer p) (hblock p).1 f : ℝ → ℝ) u
        rw [Finset.sum_empty]
        exact h0
      | @insert p s hps ih =>
        rw [Finset.sum_insert hps]
        filter_upwards [Lp.coeFn_add (kernelIntegralCLM (blockKer p) (hblock p).1 f)
          (∑ q ∈ s, kernelIntegralCLM (blockKer q) (hblock q).1 f), ih] with u hu ihu
        rw [hu, Pi.add_apply, ihu, Finset.sum_insert hps]
    have hsum_coe : (⇑(∑ p : Fin (K_r + 1) × Fin (K_r + 1),
          kernelIntegralCLM (blockKer p) (hblock p).1 f)) =ᵐ[unitIocMeasure]
        fun u ↦ ∑ p : Fin (K_r + 1) × Fin (K_r + 1),
          ∫ v, blockKer p u v * f v ∂unitIocMeasure := by
      filter_upwards [h_lp_sum, ae_all_iff.mpr fun p ↦
        coeFn_kernelIntegralCLM (blockKer p) (hblock p).1 f] with u hu hpu
      rw [hu]; exact Finset.sum_congr rfl fun p _ ↦ hpu p
    have h_int_all := ae_all_iff.mpr fun p ↦ ae_integrable_kernel_mul (blockKer p) (hblock p).1 f
    filter_upwards [ae_mem_Ioc_unitIocMeasure, hsum_coe, h_int_all] with u hu hcoe hint
    rw [hcoe, ← integral_finsetSum Finset.univ fun p _ ↦ hint p]
    refine integral_congr_ae (ae_unitIocMeasure_of_forall_mem_Ioc fun v hv ↦ ?_)
    have hu' := hu; have hv' := hv
    rw [← P.iUnion_cell, Set.mem_iUnion] at hu' hv'
    rcases hu' with ⟨i, hi⟩; rcases hv' with ⟨j, hj⟩
    dsimp only; rw [Finset.sum_eq_single (i, j)]
    · simp [blockKer, hi, hj]
    · intro ⟨i', j'⟩ _ hpq
      have hnot : ¬ (u ∈ P.cell i' ∧ v ∈ P.cell j') := fun ⟨hi', hj'⟩ ↦ hpq <|
        Prod.ext (by by_contra h; exact Set.disjoint_left.mp (P.disjoint_cell h) hi' hi)
          (by by_contra h; exact Set.disjoint_left.mp (P.disjoint_cell h) hj' hj)
      by_cases hi' : u ∈ P.cell i'
      · simp [blockKer, hi', show v ∉ P.cell j' from fun h ↦ hnot ⟨hi', h⟩]
      · simp [blockKer, hi']
    · intro hij; exact absurd (Finset.mem_univ (i, j)) hij
  have hnorm_sum : kernelL2OpNorm (fun u v ↦ r u v * D u v) ≤
      ∑ p : Fin (K_r + 1) × Fin (K_r + 1), kernelL2OpNorm (blockKer p) := by
    rw [kernelL2OpNorm_eq_opNorm hmem_r, hsum_clm]
    calc ‖∑ p : Fin (K_r + 1) × Fin (K_r + 1), kernelIntegralCLM (blockKer p) (hblock p).1‖
        ≤ ∑ p : Fin (K_r + 1) × Fin (K_r + 1),
            ‖kernelIntegralCLM (blockKer p) (hblock p).1‖ := norm_sum_le _ _
      _ = ∑ p : Fin (K_r + 1) × Fin (K_r + 1), kernelL2OpNorm (blockKer p) :=
          Finset.sum_congr rfl fun p _ ↦ (kernelL2OpNorm_eq_opNorm (hblock p).1).symm
  calc kernelL2OpNorm (fun u v ↦ r u v * D u v)
      ≤ ∑ p : Fin (K_r + 1) × Fin (K_r + 1), kernelL2OpNorm (blockKer p) := hnorm_sum
    _ ≤ ∑ _p : Fin (K_r + 1) × Fin (K_r + 1), (C_r + 12 * L_r) * kernelL2OpNorm D :=
        Finset.sum_le_sum fun p _ ↦ (hblock p).2
    _ = ((K_r + 1 : ℝ) ^ 2 * (C_r + 12 * L_r)) * kernelL2OpNorm D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring


end Papers.arxiv_2405_08623
