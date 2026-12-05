module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Bonerath, Martin Nöllenburg, Soeren
   Terziadis, Markus Wallinger, Jules Wulms, "Boundary Labeling in a Circular Orbit",
   arXiv:2403.19052, https://arxiv.org/abs/2403.19052. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19052.LockedOrderArcs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1 Formalization Notes: Admissible Arc Disconnectedness & Open Infimum

Concrete 3-feature witnesses clarifying two geometric subtleties in Section 4.1 (`paper.md:134`) of
*Boundary Labeling in a Circular Orbit* (`arXiv:2403.19052`):
1. The intersection of pairwise admissible ranges `⋂ I_{i,j}` need not be a single connected
   circular arc on `S¹` (`section_4_1_disconnected_admissible_counterexample`).
2. Under strict Euclidean disjointness, the nonempty open feasible set need not attain its infimum
   (`section_4_1_open_infimum_counterexample`).

## Main definitions

* `Papers.arxiv_2403_19052.disconnectedAdmissibleInstance`: 3-feature instance whose admissible
  set of innermost ports consists of two disconnected open circular arcs.
* `Papers.arxiv_2403_19052.openInfimumInstance`: 3-feature instance whose strictly crossing-free
  feasible set is nonempty yet has no minimum-length labeling.

## Main results

* `Papers.arxiv_2403_19052.section_4_1_disconnected_admissible_counterexample`: proves two
  admissible ports are separated in both directions on `S¹` by inadmissible ports.
* `Papers.arxiv_2403_19052.section_4_1_open_infimum_counterexample`: proves valid crossing-free
  labelings exist while `¬ ∃ L, IsOptimalLabeling openInfimumInstance L`.
-/

public section

namespace Papers.arxiv_2403_19052

/-- A 3-feature `C^free O^locked S_≡ A_≡^locked` instance (`C = 3`, `k = 0`) whose strictly
crossing-free admissible range for `ψ₀` consists of two disconnected arcs on `S¹`. -/
noncomputable def disconnectedAdmissibleInstance : OrbitalInstance 3 where
  disk := ⟨0, 3, by norm_num⟩
  features := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨1 / 10, 0, 1, by norm_num, by
        rw [Disk.radius_eq, show twoPi = 2 * Real.pi from rfl, le_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_four], by norm_num⟩
    | ⟨1, _⟩ => ⟨2 / 10, twoPi / 3, 1, by norm_num, by
        rw [Disk.radius_eq, show twoPi = 2 * Real.pi from rfl, le_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_four], by norm_num⟩
    | ⟨2, _⟩ => ⟨3 / 10, 0, 1, by norm_num, by
        rw [Disk.radius_eq, show twoPi = 2 * Real.pi from rfl, le_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_four], by norm_num⟩
  sum_labelLen := by norm_num [Fin.sum_univ_three]
  candMode := .free
  orderMode := .locked (Equiv.refl _)
  sizeMode := .uniform
  size_compat := fun _ i => by fin_cases i <;> rfl
  anchorMode := .uniformLocked 0 le_rfl zero_le_one

/-- **Formalization Note counterexample for Section 4.1 (`paper.md:134`, connectedness)**:
In `disconnectedAdmissibleInstance`, `ψ₀ = twoPi / 6` and `ψ₀ = twoPi / 2` are both admissible
(produce strictly crossing-free labelings), whereas `ψ₀ = twoPi / 3` (between them going CCW)
and `ψ₀ = 5 * twoPi / 6` (between them going CW) are BOTH inadmissible! Thus the intersection of
all pairwise admissible ranges is NOT a single connected circular arc. -/
theorem section_4_1_disconnected_admissible_counterexample :
    DistinctRadii disconnectedAdmissibleInstance ∧
    IsLockedAdmissible disconnectedAdmissibleInstance (Equiv.refl _) (fun _ => 0) 0 (twoPi / 6) ∧
    IsLockedAdmissible disconnectedAdmissibleInstance (Equiv.refl _) (fun _ => 0) 0 (twoPi / 2) ∧
    ¬ IsLockedAdmissible disconnectedAdmissibleInstance (Equiv.refl _) (fun _ => 0) 0 (twoPi / 3) ∧
    ¬ IsLockedAdmissible disconnectedAdmissibleInstance (Equiv.refl _) (fun _ => 0) 0
      (5 * twoPi / 6) := by
  let inst := disconnectedAdmissibleInstance
  have hdr : DistinctRadii inst := by
    rw [distinctRadii_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp [inst, disconnectedAdmissibleInstance] at hij ⊢ <;>
      norm_num at hij
  have hΔ : ∀ j : Fin 3, lockedPortOffset inst (Equiv.refl _) (fun _ => 0) 0 j =
      (j.val : ℝ) * (twoPi / 3) := by
    intro j
    rw [lockedPortOffset_eq]
    have hspan : ∀ k : Fin 3, inst.labelAngleSpan k = twoPi / 3 := by
      intro k; rw [OrbitalInstance.labelAngleSpan_eq]
      fin_cases k <;> simp [inst, disconnectedAdmissibleInstance]
    have hpref0 : inst.prefixAngle (Equiv.refl _) 0 = 0 := by
      rw [OrbitalInstance.prefixAngle_eq]; simp
    have hpref1 : inst.prefixAngle (Equiv.refl _) 1 = twoPi / 3 := by
      rw [OrbitalInstance.prefixAngle_eq]
      have hf : (Finset.univ.filter fun m : Fin 3 => m.val < (1 : Fin 3).val) = {0} := by decide
      rw [hf, Finset.sum_singleton]; exact hspan 0
    have hpref2 : inst.prefixAngle (Equiv.refl _) 2 = 2 * (twoPi / 3) := by
      rw [OrbitalInstance.prefixAngle_eq]
      have hf : (Finset.univ.filter fun m : Fin 3 => m.val < (2 : Fin 3).val) = {0, 1} := by decide
      rw [hf, Finset.sum_pair (by decide), Equiv.refl_apply, Equiv.refl_apply, hspan 0, hspan 1]
      ring
    fin_cases j
    · simp [hpref0]
    · dsimp only
      rw [Equiv.refl_symm, Equiv.refl_apply]
      change wrapAngle (inst.prefixAngle (Equiv.refl _) 1 + 0 * inst.labelAngleSpan 1 -
          (inst.prefixAngle (Equiv.refl _) 0 + 0 * inst.labelAngleSpan 0)) =
        ((1 : ℕ) : ℝ) * (twoPi / 3)
      rw [hpref1, hpref0, zero_mul, add_zero, zero_mul, add_zero, sub_zero, Nat.cast_one, one_mul]
      exact wrapAngle_eq_self (by linarith [twoPi_pos]) (by linarith [twoPi_pos])
    · dsimp only
      rw [Equiv.refl_symm, Equiv.refl_apply]
      change wrapAngle (inst.prefixAngle (Equiv.refl _) 2 + 0 * inst.labelAngleSpan 2 -
          (inst.prefixAngle (Equiv.refl _) 0 + 0 * inst.labelAngleSpan 0)) =
        ((2 : ℕ) : ℝ) * (twoPi / 3)
      rw [hpref2, hpref0, zero_mul, add_zero, zero_mul, add_zero, sub_zero, Nat.cast_ofNat]
      exact wrapAngle_eq_self (by linarith [twoPi_pos]) (by linarith [twoPi_pos])
  have hinj : Function.Injective (lockedPortOffset inst (Equiv.refl _) (fun _ => 0) 0) := by
    intro a b hab
    rw [hΔ a, hΔ b] at hab
    have hpos : (0 : ℝ) < twoPi / 3 := div_pos twoPi_pos (by norm_num)
    have hval : (a.val : ℝ) = (b.val : ℝ) := mul_right_cancel₀ hpos.ne' hab
    exact Fin.ext (by exact_mod_cast hval)
  have hcheck : ∀ ψ : ℝ, IsLockedAdmissible inst (Equiv.refl _) (fun _ => 0) 0 ψ ↔
      (0 < ccwDist ψ (twoPi / 3) ∧ ccwDist ψ (twoPi / 3) < twoPi) ∧
      (twoPi / 3 < ccwDist ψ 0 ∧ ccwDist ψ 0 < twoPi) := by
    intro ψ
    rw [isLockedAdmissible_iff, and_iff_right hinj]
    constructor
    · intro h
      have h1 := h 1 (by decide)
      have h2 := h 2 (by decide)
      rw [lockedAdmissibleLow_lt_iff, lt_lockedAdmissibleHigh_iff] at h1 h2
      have h1_lt : (inst.features 1).radius < (inst.features 2).radius := by
        simp [inst, disconnectedAdmissibleInstance]; norm_num
      have hΔ12 : lockedPortOffset inst (Equiv.refl _) (fun _ => 0) 0 1 <
          lockedPortOffset inst (Equiv.refl _) (fun _ => 0) 0 2 := by
        rw [hΔ 1, hΔ 2]; simp; linarith [twoPi_pos]
      have hlow := h2.1.2 1 (by decide) h1_lt hΔ12
      rw [hΔ 1] at hlow
      change (0 < ccwDist ψ (twoPi / 3) ∧ ccwDist ψ (twoPi / 3) < twoPi) ∧
        (twoPi / 3 < ccwDist ψ 0 ∧ ccwDist ψ 0 < twoPi)
      have h1a : 0 < ccwDist ψ (twoPi / 3) := h1.1.1
      have h1b : ccwDist ψ (twoPi / 3) < twoPi := h1.2.1
      have h2b : ccwDist ψ 0 < twoPi := h2.2.1
      have h2a : twoPi / 3 < ccwDist ψ 0 := by
        simp only [Fin.val_one, Nat.cast_one, one_mul] at hlow
        exact hlow
      exact ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ j hj
      rw [lockedAdmissibleLow_lt_iff, lt_lockedAdmissibleHigh_iff]
      fin_cases j
      · exact absurd rfl hj
      · refine ⟨⟨h1a, fun i hi hri _ => ?_⟩, ⟨h1b, fun i hi hri _ => ?_⟩⟩
        all_goals
          fin_cases i
          · exact absurd rfl hi
          · exact absurd hri (lt_irrefl _)
          · simp [inst, disconnectedAdmissibleInstance] at hri; norm_num at hri
      · refine ⟨⟨by change 0 < ccwDist ψ 0; linarith [twoPi_pos], fun i hi hri _ => ?_⟩,
          ⟨h2b, fun i hi hri hΔ2i => ?_⟩⟩
        · fin_cases i
          · exact absurd rfl hi
          · change lockedPortOffset inst (Equiv.refl _) (fun _ => 0) 0 1 < ccwDist ψ 0
            rw [hΔ 1]; simp only [Fin.val_one, Nat.cast_one, one_mul]; exact h2a
          · exact absurd hri (lt_irrefl _)
        · fin_cases i
          · exact absurd rfl hi
          · change lockedPortOffset inst (Equiv.refl _) (fun _ => 0) 0 2 <
              lockedPortOffset inst (Equiv.refl _) (fun _ => 0) 0 1 at hΔ2i
            rw [hΔ 1, hΔ 2] at hΔ2i
            simp only [Fin.val_one, Fin.val_two, Nat.cast_one, Nat.cast_ofNat, one_mul] at hΔ2i
            linarith [twoPi_pos]
          · exact absurd hri (lt_irrefl _)
  refine ⟨hdr, ?_, ?_, ?_, ?_⟩
  · rw [hcheck]
    have h1 : ccwDist (twoPi / 6) (twoPi / 3) = twoPi / 6 := by
      rw [ccwDist_eq_wrapAngle, show twoPi / 3 - twoPi / 6 = twoPi / 6 by ring,
        wrapAngle_eq_self (by positivity) (by linarith [twoPi_pos])]
    have h2 : ccwDist (twoPi / 6) 0 = 5 * twoPi / 6 := by
      rw [ccwDist_eq_wrapAngle, show (0 : ℝ) - twoPi / 6 = 5 * twoPi / 6 - twoPi by ring,
        wrapAngle_sub_twoPi, wrapAngle_eq_self (by positivity) (by linarith [twoPi_pos])]
    rw [h1, h2]; exact ⟨⟨by linarith [twoPi_pos], by linarith [twoPi_pos]⟩,
      ⟨by linarith [twoPi_pos], by linarith [twoPi_pos]⟩⟩
  · rw [hcheck]
    have h1 : ccwDist (twoPi / 2) (twoPi / 3) = 5 * twoPi / 6 := by
      rw [ccwDist_eq_wrapAngle, show twoPi / 3 - twoPi / 2 = 5 * twoPi / 6 - twoPi by ring,
        wrapAngle_sub_twoPi, wrapAngle_eq_self (by positivity) (by linarith [twoPi_pos])]
    have h2 : ccwDist (twoPi / 2) 0 = twoPi / 2 := by
      rw [ccwDist_eq_wrapAngle, show (0 : ℝ) - twoPi / 2 = twoPi / 2 - twoPi by ring,
        wrapAngle_sub_twoPi, wrapAngle_eq_self (by positivity) (by linarith [twoPi_pos])]
    rw [h1, h2]; exact ⟨⟨by linarith [twoPi_pos], by linarith [twoPi_pos]⟩,
      ⟨by linarith [twoPi_pos], by linarith [twoPi_pos]⟩⟩
  · rw [hcheck]
    intro h
    have h1 : ccwDist (twoPi / 3) (twoPi / 3) = 0 := ccwDist_self _
    linarith [h.1.1]
  · rw [hcheck]
    intro h
    have h2 : ccwDist (5 * twoPi / 6) 0 = twoPi / 6 := by
      rw [ccwDist_eq_wrapAngle, show (0 : ℝ) - 5 * twoPi / 6 = twoPi / 6 - twoPi by ring,
        wrapAngle_sub_twoPi, wrapAngle_eq_self (by positivity) (by linarith [twoPi_pos])]
    linarith [h.2.1]

/-- A 3-feature `C^free O^locked S_≡ A_≡^locked` instance (`r = 19/100, 20/100, 21/100`,
`φ = 2/3·2π + 2π/30, 2π/30, 0`) where the strictly crossing-free feasible set is nonempty yet
has no minimum-length labeling (its infimum is approached at the boundary `ψ₀ ↑ 2/3·2π`). -/
noncomputable def openInfimumInstance : OrbitalInstance 3 where
  disk := ⟨0, 3, by norm_num⟩
  features := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨19 / 100, 2 * twoPi / 3 + twoPi / 30, 1, by norm_num, by
        rw [Disk.radius_eq, show twoPi = 2 * Real.pi from rfl, le_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_four], by norm_num⟩
    | ⟨1, _⟩ => ⟨20 / 100, twoPi / 30, 1, by norm_num, by
        rw [Disk.radius_eq, show twoPi = 2 * Real.pi from rfl, le_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_four], by norm_num⟩
    | ⟨2, _⟩ => ⟨21 / 100, 0, 1, by norm_num, by
        rw [Disk.radius_eq, show twoPi = 2 * Real.pi from rfl, le_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_four], by norm_num⟩
  sum_labelLen := by norm_num [Fin.sum_univ_three]
  candMode := .free
  orderMode := .locked (Equiv.refl _)
  sizeMode := .uniform
  size_compat := fun _ i => by fin_cases i <;> rfl
  anchorMode := .uniformLocked 0 le_rfl zero_le_one

/-- **Formalization Note counterexample for Section 4.1 (`paper.md:134`, openness of strict
disjointness)**:
In `openInfimumInstance`, strictly crossing-free valid labelings exist, yet NO strictly
crossing-free valid labeling is optimal (`¬ ∃ L, IsOptimalLabeling openInfimumInstance L`),
because approaching `ψ₀ = 2/3 · 2π` strictly decreases the total leader length down to the
boundary touching configuration where leader `1`'s radial segment passes through feature `2`. -/
theorem section_4_1_open_infimum_counterexample :
    DistinctRadii openInfimumInstance ∧
    (∃ L : RawLabeling openInfimumInstance, IsValidLabeling openInfimumInstance L) ∧
    ¬ ∃ L : RawLabeling openInfimumInstance, IsOptimalLabeling openInfimumInstance L := by
  let inst := openInfimumInstance
  have hdr : DistinctRadii inst := by
    rw [distinctRadii_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp [inst, openInfimumInstance] at hij ⊢
  have hinn : IsInnermost inst 0 := by
    rw [isInnermost_iff]; intro j hj
    fin_cases j
    · exact absurd rfl hj
    · simp [inst, openInfimumInstance]; norm_num
    · simp [inst, openInfimumInstance]; norm_num
  have hΔ : ∀ j : Fin 3, lockedPortOffset inst (Equiv.refl _) (fun _ => 0) 0 j =
      (j.val : ℝ) * (twoPi / 3) := by
    intro j
    rw [lockedPortOffset_eq]
    have hspan : ∀ k : Fin 3, inst.labelAngleSpan k = twoPi / 3 := by
      intro k; rw [OrbitalInstance.labelAngleSpan_eq]
      fin_cases k <;> simp [inst, openInfimumInstance]
    have hpref0 : inst.prefixAngle (Equiv.refl _) 0 = 0 := by
      rw [OrbitalInstance.prefixAngle_eq]; simp
    have hpref1 : inst.prefixAngle (Equiv.refl _) 1 = twoPi / 3 := by
      rw [OrbitalInstance.prefixAngle_eq]
      have hf : (Finset.univ.filter fun m : Fin 3 => m.val < (1 : Fin 3).val) = {0} := by decide
      rw [hf, Finset.sum_singleton]; exact hspan 0
    have hpref2 : inst.prefixAngle (Equiv.refl _) 2 = 2 * (twoPi / 3) := by
      rw [OrbitalInstance.prefixAngle_eq]
      have hf : (Finset.univ.filter fun m : Fin 3 => m.val < (2 : Fin 3).val) = {0, 1} := by decide
      rw [hf, Finset.sum_pair (by decide), Equiv.refl_apply, Equiv.refl_apply, hspan 0, hspan 1]
      ring
    fin_cases j
    · simp [hpref0]
    · dsimp only
      rw [Equiv.refl_symm, Equiv.refl_apply]
      change wrapAngle (inst.prefixAngle (Equiv.refl _) 1 + 0 * inst.labelAngleSpan 1 -
          (inst.prefixAngle (Equiv.refl _) 0 + 0 * inst.labelAngleSpan 0)) =
        ((1 : ℕ) : ℝ) * (twoPi / 3)
      rw [hpref1, hpref0, zero_mul, add_zero, zero_mul, add_zero, sub_zero, Nat.cast_one, one_mul]
      exact wrapAngle_eq_self (by linarith [twoPi_pos]) (by linarith [twoPi_pos])
    · dsimp only
      rw [Equiv.refl_symm, Equiv.refl_apply]
      change wrapAngle (inst.prefixAngle (Equiv.refl _) 2 + 0 * inst.labelAngleSpan 2 -
          (inst.prefixAngle (Equiv.refl _) 0 + 0 * inst.labelAngleSpan 0)) =
        ((2 : ℕ) : ℝ) * (twoPi / 3)
      rw [hpref2, hpref0, zero_mul, add_zero, zero_mul, add_zero, sub_zero, Nat.cast_ofNat]
      exact wrapAngle_eq_self (by linarith [twoPi_pos]) (by linarith [twoPi_pos])
  have hinj : Function.Injective (lockedPortOffset inst (Equiv.refl _) (fun _ => 0) 0) := by
    intro a b hab
    rw [hΔ a, hΔ b] at hab
    have hpos : (0 : ℝ) < twoPi / 3 := div_pos twoPi_pos (by norm_num)
    exact Fin.ext (by exact_mod_cast mul_right_cancel₀ hpos.ne' hab)
  have hadm_char := admissible_iff_in_open_arcs (inst := inst) (ord := Equiv.refl _)
    rfl rfl (ratios := fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)
    (Or.inr ⟨0, le_rfl, zero_le_one, rfl, fun _ => rfl⟩) hdr hinn
  have hadm_iff : ∀ ψ : ℝ, IsLockedAdmissible inst (Equiv.refl _) (fun _ => 0) 0 ψ ↔
      (0 < ccwDist ψ (twoPi / 30) ∧ ccwDist ψ (twoPi / 30) < twoPi) ∧
      (twoPi / 3 < ccwDist ψ 0 ∧ ccwDist ψ 0 < twoPi) := by
    intro ψ
    rw [isLockedAdmissible_iff, and_iff_right hinj]
    constructor
    · intro h
      have h1 := h 1 (by decide)
      have h2 := h 2 (by decide)
      rw [lockedAdmissibleLow_lt_iff, lt_lockedAdmissibleHigh_iff] at h1 h2
      have h1_lt : (inst.features 1).radius < (inst.features 2).radius := by
        simp [inst, openInfimumInstance]; norm_num
      have hΔ12 : lockedPortOffset inst (Equiv.refl _) (fun _ => 0) 0 1 <
          lockedPortOffset inst (Equiv.refl _) (fun _ => 0) 0 2 := by
        rw [hΔ 1, hΔ 2]; simp; linarith [twoPi_pos]
      have hlow := h2.1.2 1 (by decide) h1_lt hΔ12
      rw [hΔ 1] at hlow
      have h1a : 0 < ccwDist ψ (twoPi / 30) := h1.1.1
      have h1b : ccwDist ψ (twoPi / 30) < twoPi := h1.2.1
      have h2b : ccwDist ψ 0 < twoPi := h2.2.1
      have h2a : twoPi / 3 < ccwDist ψ 0 := by
        simp only [Fin.val_one, Nat.cast_one, one_mul] at hlow
        exact hlow
      exact ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ j hj
      rw [lockedAdmissibleLow_lt_iff, lt_lockedAdmissibleHigh_iff]
      fin_cases j
      · exact absurd rfl hj
      · refine ⟨⟨h1a, fun i hi hri _ => ?_⟩, ⟨h1b, fun i hi hri _ => ?_⟩⟩
        all_goals
          fin_cases i
          · exact absurd rfl hi
          · exact absurd hri (lt_irrefl _)
          · simp [inst, openInfimumInstance] at hri; norm_num at hri
      · refine ⟨⟨by change 0 < ccwDist ψ 0; linarith [twoPi_pos], fun i hi hri _ => ?_⟩,
          ⟨h2b, fun i hi hri hΔ2i => ?_⟩⟩
        · fin_cases i
          · exact absurd rfl hi
          · change lockedPortOffset inst (Equiv.refl _) (fun _ => 0) 0 1 < ccwDist ψ 0
            rw [hΔ 1]; simp only [Fin.val_one, Nat.cast_one, one_mul]; exact h2a
          · exact absurd hri (lt_irrefl _)
        · fin_cases i
          · exact absurd rfl hi
          · change lockedPortOffset inst (Equiv.refl _) (fun _ => 0) 0 2 <
              lockedPortOffset inst (Equiv.refl _) (fun _ => 0) 0 1 at hΔ2i
            rw [hΔ 1, hΔ 2] at hΔ2i
            simp only [Fin.val_one, Fin.val_two, Nat.cast_one, Nat.cast_ofNat, one_mul] at hΔ2i
            linarith [twoPi_pos]
          · exact absurd hri (lt_irrefl _)
  set baseR := 3 * inst.disk.radius - 60 / 100
  set limVal := baseR + (21 / 100) * (twoPi / 3) + (39 / 100) * (twoPi / 30)
  have hlen_formula : ∀ ψ : ℝ, lockedTotalLengthAt inst (Equiv.refl _) (fun _ => 0) 0 ψ =
      (inst.disk.radius - 19 / 100 + 19 / 100 * arcDist (2 * twoPi / 3 + twoPi / 30) ψ) +
      ((inst.disk.radius - 20 / 100 + 20 / 100 * |twoPi / 3 - ccwDist ψ (twoPi / 30)|) +
       (inst.disk.radius - 21 / 100 + 21 / 100 * |2 * (twoPi / 3) - ccwDist ψ 0|)) := by
    intro ψ
    rw [lockedTotalLengthAt_eq]
    have herase : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    rw [herase, Finset.sum_pair (by decide), leaderLengthFn_eq, leaderLengthFn_eq,
      leaderLengthFn_eq, hΔ 1, hΔ 2]
    simp only [Fin.val_one, Fin.val_two, Nat.cast_one, Nat.cast_ofNat, one_mul]
    rfl
  have hnear_lim : ∀ δ : ℝ, 0 < δ → δ < twoPi / 6 →
      let ψ := 2 * twoPi / 3 - δ
      IsLockedAdmissible inst (Equiv.refl _) (fun _ => 0) 0 ψ ∧
      lockedTotalLengthAt inst (Equiv.refl _) (fun _ => 0) 0 ψ = limVal + (18 / 100) * δ := by
    intro δ hδ0 hδ1 ψ
    have hu1 : ccwDist ψ (twoPi / 30) = twoPi / 3 + twoPi / 30 + δ := by
      rw [ccwDist_eq_wrapAngle, show twoPi / 30 - ψ = (twoPi / 3 + twoPi / 30 + δ) - twoPi by
        dsimp only [ψ]; ring, wrapAngle_sub_twoPi,
        wrapAngle_eq_self (by linarith [twoPi_pos]) (by linarith [twoPi_pos])]
    have hu2 : ccwDist ψ 0 = twoPi / 3 + δ := by
      rw [ccwDist_eq_wrapAngle, show (0 : ℝ) - ψ = (twoPi / 3 + δ) - twoPi by
        dsimp only [ψ]; ring, wrapAngle_sub_twoPi,
        wrapAngle_eq_self (by linarith [twoPi_pos]) (by linarith [twoPi_pos])]
    have harc0 : arcDist (2 * twoPi / 3 + twoPi / 30) ψ = twoPi / 30 + δ := by
      have hcw : cwDist (2 * twoPi / 3 + twoPi / 30) ψ = twoPi / 30 + δ := by
        rw [cwDist_eq_wrapAngle, show 2 * twoPi / 3 + twoPi / 30 - ψ = twoPi / 30 + δ by
          dsimp only [ψ]; ring,
          wrapAngle_eq_self (by linarith [twoPi_pos]) (by linarith [twoPi_pos])]
      have hne : wrapAngle (2 * twoPi / 3 + twoPi / 30) ≠ wrapAngle ψ := by
        intro h; have h0' := (cwDist_eq_zero_iff _ _).mpr h; linarith [twoPi_pos]
      have hccw : ccwDist (2 * twoPi / 3 + twoPi / 30) ψ = twoPi - (twoPi / 30 + δ) := by
        linarith [ccwDist_add_cwDist hne]
      rw [arcDist_eq_min, hccw, hcw, min_eq_right (by linarith [twoPi_pos])]
    refine ⟨(hadm_iff ψ).mpr ⟨⟨by linarith [twoPi_pos], by linarith [twoPi_pos]⟩,
      ⟨by linarith [twoPi_pos], by linarith [twoPi_pos]⟩⟩, ?_⟩
    rw [hlen_formula ψ, harc0, hu1, hu2,
      abs_of_neg (by linarith [twoPi_pos]), abs_of_pos (by linarith [twoPi_pos])]
    dsimp only [limVal, baseR]
    ring
  have hstrict_gt : ∀ ψ : ℝ, IsLockedAdmissible inst (Equiv.refl _) (fun _ => 0) 0 ψ →
      limVal < lockedTotalLengthAt inst (Equiv.refl _) (fun _ => 0) 0 ψ := by
    intro ψ hadm
    have hcond := (hadm_iff ψ).mp hadm
    set w := wrapAngle ψ
    have hw_eq : ccwDist ψ 0 = twoPi - w := by
      have hw0 : 0 < w := by
        by_contra hle; push Not at hle
        have hwz : w = 0 := le_antisymm hle (wrapAngle_nonneg ψ)
        have h0' : ccwDist ψ 0 = 0 :=
          (ccwDist_eq_zero_iff ψ 0).mpr (by rw [wrapAngle_zero]; exact hwz)
        linarith [hcond.2.1, twoPi_pos]
      have hne : wrapAngle ψ ≠ wrapAngle 0 := by rw [wrapAngle_zero]; exact hw0.ne'
      have hcw : cwDist ψ 0 = w := by rw [cwDist_eq_wrapAngle, sub_zero]
      linarith [ccwDist_add_cwDist hne]
    have hw0 : 0 < w := by linarith [hcond.2.2, wrapAngle_lt_twoPi ψ]
    have hw_lt : w < 2 * twoPi / 3 := by linarith [hcond.2.1]
    have hu2_val : |(2 : ℝ) * (twoPi / 3) - ccwDist ψ 0| = |w - twoPi / 3| := by
      rw [hw_eq, show (2 : ℝ) * (twoPi / 3) - (twoPi - w) = w - twoPi / 3 by ring]
    have h0_ge : ∀ (t : ℝ), t = 2 * twoPi / 3 - w →
        0 < t ∧
        ((w ≤ twoPi / 30 → twoPi / 3 - w - twoPi / 30 ≤ |twoPi / 3 - ccwDist ψ (twoPi / 30)|) ∧
         (twoPi / 30 < w →
            2 * twoPi / 3 - w + twoPi / 30 = |twoPi / 3 - ccwDist ψ (twoPi / 30)|)) := by
      intro t ht
      refine ⟨by linarith, ?_, ?_⟩
      · intro hwle
        have hu1 : ccwDist ψ (twoPi / 30) = twoPi / 30 - w := by
          rw [ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_right]
          exact wrapAngle_eq_self (by linarith) (by linarith [twoPi_pos])
        rw [hu1, abs_of_pos (by linarith [twoPi_pos])]
        linarith
      · intro hwgt
        have hu1 : ccwDist ψ (twoPi / 30) = twoPi + twoPi / 30 - w := by
          rw [ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_right,
            show twoPi / 30 - w = (twoPi + twoPi / 30 - w) - twoPi by ring, wrapAngle_sub_twoPi]
          exact wrapAngle_eq_self (by linarith [twoPi_pos]) (by linarith [twoPi_pos])
        rw [hu1, abs_of_neg (by linarith [twoPi_pos])]
        ring
    have harc0_ge : twoPi / 30 + (2 * twoPi / 3 - w) ≤
        arcDist (2 * twoPi / 3 + twoPi / 30) ψ ∨
        (w ≤ twoPi / 5 ∧ twoPi / 3 - twoPi / 30 ≤ arcDist (2 * twoPi / 3 + twoPi / 30) ψ) := by
      have hcw_eq : cwDist (2 * twoPi / 3 + twoPi / 30) ψ = 2 * twoPi / 3 + twoPi / 30 - w := by
        rw [cwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_right]
        exact wrapAngle_eq_self (by linarith [twoPi_pos]) (by linarith [twoPi_pos])
      have hne : wrapAngle (2 * twoPi / 3 + twoPi / 30) ≠ wrapAngle ψ := by
        intro h; have h0' := (cwDist_eq_zero_iff _ _).mpr h; linarith [twoPi_pos]
      have hccw_eq :
          ccwDist (2 * twoPi / 3 + twoPi / 30) ψ = twoPi - (2 * twoPi / 3 + twoPi / 30 - w) := by
        linarith [ccwDist_add_cwDist hne]
      rw [arcDist_eq_min, hccw_eq, hcw_eq]
      by_cases hbig : twoPi / 5 < w
      · left; exact le_min (by linarith [twoPi_pos]) (by linarith)
      · push Not at hbig
        right; exact ⟨hbig, le_min (by linarith [twoPi_pos]) (by linarith [twoPi_pos])⟩
    rw [hlen_formula ψ, hu2_val]
    have hcase := h0_ge (2 * twoPi / 3 - w) rfl
    have habs_ge1 : twoPi / 3 - w ≤ |w - twoPi / 3| := by
      have := neg_le_abs (w - twoPi / 3); linarith
    have habs_ge2 : w - twoPi / 3 ≤ |w - twoPi / 3| := le_abs_self _
    dsimp only [limVal, baseR]
    by_cases hw30 : w ≤ twoPi / 30
    · have hu1_ge := hcase.2.1 hw30
      rcases harc0_ge with h0a | ⟨_, h0b⟩ <;> linarith [twoPi_pos]
    · push Not at hw30
      have hu1_eq := hcase.2.2 hw30
      rcases harc0_ge with h0a | ⟨hw5, h0b⟩
      · linarith [twoPi_pos]
      · linarith [twoPi_pos]
  refine ⟨hdr, ?_, ?_⟩
  · have h1 := (hnear_lim (twoPi / 12) (by positivity) (by linarith [twoPi_pos])).1
    exact ⟨lockedLabelingAt inst (Equiv.refl _) (fun _ => 0) (fun _ => le_rfl)
      (fun _ => zero_le_one) 0 (2 * twoPi / 3 - twoPi / 12), (hadm_char.1 _).mpr h1⟩
  · rintro ⟨L, hopt⟩
    rw [isOptimalLabeling_iff] at hopt
    obtain ⟨hadm_L, hF_le⟩ := hadm_char.2.2 L hopt.1
    have hgt := hstrict_gt (L.portAngle 0) hadm_L
    set gap := lockedTotalLengthAt inst (Equiv.refl _) (fun _ => 0) 0 (L.portAngle 0) - limVal
    have hgap : 0 < gap := by linarith
    set δ := min (twoPi / 12) gap
    have hδ0 : 0 < δ := lt_min (by positivity) hgap
    have hδ1 : δ < twoPi / 6 := lt_of_le_of_lt (min_le_left _ _) (by linarith [twoPi_pos])
    have hnear := hnear_lim δ hδ0 hδ1
    let L' := lockedLabelingAt inst (Equiv.refl _) (fun _ => 0) (fun _ => le_rfl)
      (fun _ => zero_le_one) 0 (2 * twoPi / 3 - δ)
    have hval' : IsValidLabeling inst L' := (hadm_char.1 _).mpr hnear.1
    have hlen' : L'.totalLength = limVal + (18 / 100) * δ := by
      rw [hadm_char.2.1 _ hnear.1, hnear.2]
    have hopt_le := hopt.2 L' hval'
    have hδ_le : δ ≤ gap := min_le_right _ _
    linarith

end Papers.arxiv_2403_19052
