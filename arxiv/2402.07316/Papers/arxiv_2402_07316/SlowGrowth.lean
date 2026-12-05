module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Zbarsky, "Bounds on Growth and
   Impossibility of Collapse for Point Vortex Systems", arXiv:2402.07316,
   https://arxiv.org/abs/2402.07316. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07316.SlowGrowthLemma
public import Papers.arxiv_2402_07316.MovementBound

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Max

/-!
# Global Existence, No Collisions, and Sub-$\sqrt{t}$ Slow Growth

Formalization of Section 6 Theorem 11 (`\label{thm:nocollisionsandslowgrowth}`, L448–450 and
L582–586), Section 7 Condition 14 (`\label{morecomplexcondition}`, L592–594), and Theorem 3(4)
(L197) from `arXiv:2402.07316` (*Bounds on Growth and Impossibility of Collapse for Point Vortex
Systems*) under standard Lean axioms:

* **Singleton subcluster scale separation**: `singletonSubclusterPartition`,
  `clusterCenter_singleton`, `clusterDist_singleton`, `shiftedLogDist_singleton`, and
  `isScaleSeparatedAt_singleton`.
* **Global existence and uniqueness**: `exists_global_forward_of_orderMass` (combining
  `movement_bound`, `lemma12_orderMass_of_le`, and `exists_global_or_maximal_collision`),
  two-sided `exists_global_of_orderMass` via time reversal `IsPointVortexSolOn.reverse` and
  `OrderMassCondition.neg`, and `exists_global_of_simpleMass` under `SimpleMassCondition`.
* **No collisions and exact L584 growth bounds**: `thm_nocollisions_and_slow_growth_orderMass` and
  `thm_nocollisions_and_slow_growth` (`SimpleMassCondition`), proving collision-free global
  existence, the exact late-time pairwise distance bounds
  `c * t ^ (-slowGrowthAlpha n n / 2) ≤ ‖x t i - x t j‖ ≤ C * t ^ (1 / 2 - 1 / (2 * α(n)))`,
  global position growth `‖x t i‖ ≤ C_pos * (1 + |t|) ^ (1 / 2 - 1 / (2 * α(n)))` via
  conservation of `centerOfMass`, and `‖x t i‖ / √t → 0` as `t → ∞`.
* **Non-vacuity**: `exists_simpleMassCondition_witness` on `Fin 4` with mixed signs (`h = 2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07316

open Filter Function Real Set
open scoped Topology

/-! ### Singleton Subcluster API and Compact Trajectory Extrema -/

section SingletonSubclusters

/-- Partition of `Finset.univ : Finset (Fin n)` into singleton subclusters `i ↦ {i}`. -/
theorem singletonSubclusterPartition (n : ℕ) :
    IsSubclusterPartition (Finset.univ : Finset (Fin n)) (fun i ↦ ({i} : Finset (Fin n))) := by
  refine isSubclusterPartition_iff.mpr ⟨Finset.singleton_nonempty,
    fun _ _ hij ↦ Finset.disjoint_singleton.mpr hij, ?_⟩
  ext a
  simp

/-- Center of mass of a singleton `{i}` with nonzero mass `m i ≠ 0` equals `x i`. -/
theorem clusterCenter_singleton {ι : Type*} {m : ι → ℝ} (hm : ∀ i, m i ≠ 0)
    (x : ι → ℂ) (i : ι) :
    clusterCenter m x {i} = x i := by
  rw [clusterCenter_apply, subsetMass_apply, Finset.sum_singleton, Finset.sum_singleton,
    smul_smul, inv_mul_cancel₀ (hm i), one_smul]

/-- Distance between singleton clusters `{i}` and `{j}` equals `‖x i - x j‖`. -/
theorem clusterDist_singleton {ι : Type*} {m : ι → ℝ} (hm : ∀ i, m i ≠ 0)
    (x : ι → ℂ) (i j : ι) :
    clusterDist m x {i} {j} = ‖x i - x j‖ := by
  rw [clusterDist_apply, clusterCenter_singleton hm, clusterCenter_singleton hm]

/-- Shifted logarithmic distance between singleton clusters `{i}` and `{j}`. -/
theorem shiftedLogDist_singleton {ι : Type*} {T : ℝ} {m : ι → ℝ} (hm : ∀ i, m i ≠ 0)
    (x : ι → ℂ) (i j : ι) :
    shiftedLogDist T m x {i} {j} = 1 / 2 - Real.log ‖x i - x j‖ / Real.log T := by
  rw [shiftedLogDist_apply, clusterDist_singleton hm]

/-- Any collision-free configuration with pairwise separation `b > 0` satisfying
`clusterScaleConst m * b ≤ Real.sqrt T` is scale-separated for the singleton partition. -/
theorem isScaleSeparatedAt_singleton {n : ℕ} {m : Fin n → ℝ} {T b : ℝ} {x : Fin n → ℂ}
    (hb_pos : 0 < b) (hT : 0 < T) (hscale : clusterScaleConst m * b ≤ Real.sqrt T)
    (hsep : ∀ i j : Fin n, i ≠ j → b ≤ ‖x i - x j‖) (f : ℝ) :
    IsScaleSeparatedAt m T (clusterScaleConst m) x Finset.univ (fun i ↦ {i}) (fun _ ↦ b) f := by
  refine isScaleSeparatedAt_iff.mpr ⟨fun i ↦ ⟨hb_pos, ?_, ?_⟩, Or.inl rfl⟩
  · have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
    calc clusterScaleConst m * (b ^ 2 / Real.sqrt T)
        = (clusterScaleConst m * b / Real.sqrt T) * b := by ring
      _ ≤ (Real.sqrt T / Real.sqrt T) * b := by gcongr
      _ = b := by rw [div_self hsqrt_pos.ne', one_mul]
  · refine isIsolatedClusterAt_iff.mpr ⟨(isClusterAt_singleton x i).mono (by positivity), ?_⟩
    intro a ha j hj
    rw [Finset.mem_singleton] at ha hj
    subst ha
    exact hsep a j (Ne.symm hj)

private lemma exists_min_pairwise_dist_subset {n : ℕ} {x : ℝ → Fin n → ℂ} {t₁ t₂ : ℝ}
    (ht₁₂ : t₁ ≤ t₂) (hcont : ∀ i : Fin n, ContinuousOn (fun s ↦ x s i) (Icc t₁ t₂))
    (hne : ∀ τ ∈ Icc t₁ t₂, ∀ i j : Fin n, i ≠ j → x τ i ≠ x τ j)
    (A : Finset (Fin n × Fin n)) (hA : ∀ p ∈ A, p.1 ≠ p.2) :
    ∃ δ > (0 : ℝ), ∀ p ∈ A, ∀ τ ∈ Icc t₁ t₂, δ ≤ ‖x τ p.1 - x τ p.2‖ := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨1, zero_lt_one, fun _ hp ↦ False.elim (Finset.notMem_empty _ hp)⟩
  | @insert p B hp ih =>
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ih fun q hq ↦ hA q (Finset.mem_insert_of_mem hq)
    have hp_ne : p.1 ≠ p.2 := hA p (Finset.mem_insert_self p B)
    have hcont_p : ContinuousOn (fun τ ↦ ‖x τ p.1 - x τ p.2‖) (Icc t₁ t₂) :=
      ((hcont p.1).sub (hcont p.2)).norm
    obtain ⟨τ₀, hτ₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht₁₂) hcont_p
    have hδ₂_pos : 0 < ‖x τ₀ p.1 - x τ₀ p.2‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hne τ₀ hτ₀ p.1 p.2 hp_ne))
    refine ⟨min δ₁ ‖x τ₀ p.1 - x τ₀ p.2‖, lt_min hδ₁_pos hδ₂_pos, fun q hq τ hτ ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqB
    · exact (min_le_right _ _).trans (hmin hτ)
    · exact (min_le_left _ _).trans (hδ₁ q hqB τ hτ)

private lemma exists_min_pairwise_dist_Icc {n : ℕ} {x : ℝ → Fin n → ℂ} {t₁ t₂ : ℝ}
    (ht₁₂ : t₁ ≤ t₂) (hcont : ∀ i : Fin n, ContinuousOn (fun s ↦ x s i) (Icc t₁ t₂))
    (hne : ∀ τ ∈ Icc t₁ t₂, ∀ i j : Fin n, i ≠ j → x τ i ≠ x τ j) :
    ∃ δ > (0 : ℝ), ∀ τ ∈ Icc t₁ t₂, ∀ i j : Fin n, i ≠ j → δ ≤ ‖x τ i - x τ j‖ := by
  let Pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_min_pairwise_dist_subset ht₁₂ hcont hne Pairs
    fun p hp ↦ (Finset.mem_filter.mp hp).2
  exact ⟨δ, hδ_pos, fun τ hτ i j hij ↦
    hδ (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩) τ hτ⟩

private lemma singleton_scaleSeparated_on_Icc {n : ℕ} {m : Fin n → ℝ} {T t₁ t₂ : ℝ}
    {x : ℝ → Fin n → ℂ} (hT : 0 < T) (hC0 : clusterScaleConst m ≤ Real.sqrt T)
    (ht₁₂ : t₁ ≤ t₂) (hx : IsPointVortexSolOn m (Icc t₁ t₂) x) :
    ∃ b₀ > (0 : ℝ), ∀ τ ∈ Icc t₁ t₂, IsScaleSeparatedAt m T (clusterScaleConst m) (x τ)
      Finset.univ (fun k ↦ {k}) (fun _ ↦ b₀) 1 := by
  obtain ⟨δ_min, hδ_pos, hδ⟩ := exists_min_pairwise_dist_Icc ht₁₂
    (fun k ↦ hx.continuousOn k) (fun τ hτ a b hab ↦ hx.pairwise_ne hτ hab)
  let b₀ : ℝ := min 1 δ_min
  have hb₀_pos : 0 < b₀ := lt_min zero_lt_one hδ_pos
  have hscale : clusterScaleConst m * b₀ ≤ Real.sqrt T :=
    (mul_le_of_le_one_right (clusterScaleConst_pos m).le (min_le_left _ _)).trans hC0
  exact ⟨b₀, hb₀_pos, fun τ hτ ↦ isScaleSeparatedAt_singleton hb₀_pos hT hscale
    (fun a b hab ↦ (min_le_right 1 δ_min).trans (hδ τ hτ a b hab)) 1⟩

private lemma exists_max_norm_Icc_subset {n : ℕ} {x : ℝ → Fin n → ℂ} {t₁ t₂ : ℝ}
    (ht₁₂ : t₁ ≤ t₂) (hcont : ∀ i : Fin n, ContinuousOn (fun s ↦ x s i) (Icc t₁ t₂))
    (A : Finset (Fin n)) :
    ∃ B > (0 : ℝ), ∀ τ ∈ Icc t₁ t₂, ∀ i ∈ A, ‖x τ i‖ ≤ B := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨1, zero_lt_one, fun _ _ _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  | @insert i S hi ih =>
    obtain ⟨B₁, hB₁_pos, hB₁⟩ := ih
    obtain ⟨τ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₁₂) (hcont i).norm
    refine ⟨max B₁ (‖x τ₀ i‖ + 1), lt_of_lt_of_le hB₁_pos (le_max_left _ _), fun τ hτ j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hjS
    · exact (hmax hτ).trans (by linarith [le_max_right B₁ (‖x τ₀ j‖ + 1)])
    · exact (hB₁ τ hτ j hjS).trans (le_max_left _ _)

private lemma exists_max_norm_Icc {n : ℕ} {x : ℝ → Fin n → ℂ} {t₁ t₂ : ℝ}
    (ht₁₂ : t₁ ≤ t₂) (hcont : ∀ i : Fin n, ContinuousOn (fun s ↦ x s i) (Icc t₁ t₂)) :
    ∃ B > (0 : ℝ), ∀ τ ∈ Icc t₁ t₂, ∀ i : Fin n, ‖x τ i‖ ≤ B := by
  obtain ⟨B, hB_pos, hB⟩ := exists_max_norm_Icc_subset ht₁₂ hcont Finset.univ
  exact ⟨B, hB_pos, fun τ hτ i ↦ hB τ hτ i (Finset.mem_univ i)⟩

end SingletonSubclusters

/-! ### Global Existence and Uniqueness under `OrderMassCondition` -/

section GlobalExistence

private lemma isPointVortexSolOn_const_of_card_lt_two {n : ℕ} (hn : n < 2) (m : Fin n → ℝ)
    {x₀ : Fin n → ℂ} (hx₀ : x₀ ∈ vortexConfigSpace (Fin n)) :
    IsPointVortexSolOn m univ (fun _ ↦ x₀) := by
  refine isPointVortexSolOn_iff.mpr ⟨fun _ _ ↦ mem_vortexConfigSpace_iff.mp hx₀, fun t _ j ↦ ?_⟩
  have hvel : vortexVelocity m x₀ j = 0 := by
    rw [vortexVelocity_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hkj : k = j := Fin.ext (by omega)
    rw [hkj, sub_self, vortexKernel_zero, smul_zero]
  rw [hvel]
  exact hasDerivWithinAt_const t univ (x₀ j)

private lemma glue_zero_sol {ι : Type*} [Fintype ι] {m : ι → ℝ} {x_pos x_neg : ℝ → ι → ℂ}
    (hpos : IsPointVortexSolOn m (Ici 0) x_pos) (hneg : IsPointVortexSolOn m (Iic 0) x_neg)
    (h0 : x_pos 0 = x_neg 0) :
    IsPointVortexSolOn m univ (fun t ↦ if 0 ≤ t then x_pos t else x_neg t) := by
  let x : ℝ → ι → ℂ := fun t ↦ if 0 ≤ t then x_pos t else x_neg t
  have hx_Ici : EqOn x x_pos (Ici 0) := fun t (ht : 0 ≤ t) ↦ by simp [x, ht]
  have hx_Iic : EqOn x x_neg (Iic 0) := fun t (ht : t ≤ 0) ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [x, h0]
    · simp [x, not_le.mpr hlt]
  refine isPointVortexSolOn_iff.mpr ⟨fun t _ ↦ ?_, fun t _ j ↦ ?_⟩
  · change Pairwise fun j k ↦ x t j ≠ x t k
    by_cases ht : 0 ≤ t
    · rw [hx_Ici ht]; exact hpos.pairwise_ne ht
    · have ht' : t ≤ 0 := le_of_not_ge ht
      rw [hx_Iic ht']; exact hneg.pairwise_ne ht'
  · rcases lt_trichotomy 0 t with hgt | rfl | hlt
    · have hnhds : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds hgt
      have hd := (hpos.hasDerivWithinAt hgt.le j).congr (fun s hs ↦ congr_fun (hx_Ici hs) j)
        (congr_fun (hx_Ici hgt.le) j)
      rw [← hx_Ici hgt.le] at hd
      exact (hd.hasDerivAt hnhds).hasDerivWithinAt
    · have hd_pos : HasDerivWithinAt (fun s ↦ x s j) (vortexVelocity m (x 0) j) (Ici 0) 0 := by
        have hd := (hpos.hasDerivWithinAt le_rfl j).congr (fun s hs ↦ congr_fun (hx_Ici hs) j)
          (congr_fun (hx_Ici le_rfl) j)
        rwa [← hx_Ici le_rfl] at hd
      have hd_neg : HasDerivWithinAt (fun s ↦ x s j) (vortexVelocity m (x 0) j) (Iic 0) 0 := by
        have hd := (hneg.hasDerivWithinAt le_rfl j).congr (fun s hs ↦ congr_fun (hx_Iic hs) j)
          (congr_fun (hx_Iic le_rfl) j)
        rwa [← hx_Iic le_rfl] at hd
      have hunion : Iic (0 : ℝ) ∪ Ici 0 = univ := Iic_union_Ici
      simpa only [hunion] using hd_neg.union hd_pos
    · have hnhds : Iic (0 : ℝ) ∈ 𝓝 t := Iic_mem_nhds hlt
      have hd := (hneg.hasDerivWithinAt hlt.le j).congr (fun s hs ↦ congr_fun (hx_Iic hs) j)
        (congr_fun (hx_Iic hlt.le) j)
      rw [← hx_Iic hlt.le] at hd
      exact (hd.hasDerivAt hnhds).hasDerivWithinAt

/-- Global forward existence and uniqueness on `[0, ∞)` under `OrderMassCondition κ m`
(`slowGrowthKappa n ≤ κ`). -/
theorem exists_global_forward_of_orderMass {n : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    (hκ : slowGrowthKappa n ≤ κ) (hm : OrderMassCondition κ m)
    {x₀ : Fin n → ℂ} (hx₀ : x₀ ∈ vortexConfigSpace (Fin n)) :
    ∃ x : ℝ → Fin n → ℂ, x 0 = x₀ ∧ IsPointVortexSolOn m (Ici 0) x ∧
      ∀ y : ℝ → Fin n → ℂ, y 0 = x₀ → IsPointVortexSolOn m (Ici 0) y → EqOn y x (Ici 0) := by
  by_cases hn2 : n < 2
  · have hsol : IsPointVortexSolOn m (Ici 0) (fun _ ↦ x₀) :=
      (isPointVortexSolOn_const_of_card_lt_two hn2 m hx₀).mono (subset_univ _)
    exact ⟨fun _ ↦ x₀, rfl, hsol, fun y hy0 hy ↦ hy.eqOn_Ici hsol hy0⟩
  have hn : 2 ≤ n := Nat.le_of_not_lt hn2
  rcases exists_global_or_maximal_collision m hx₀ with
    hglob | ⟨T_max, hT_max, x, _, hx0, hx, _, _, hcoll⟩
  · exact hglob
  · exfalso
    have hm_ne : ∀ i : Fin n, m i ≠ 0 := (orderMassCondition_iff.mp hm).1
    have hm_notrans : NoTranslationCondition m :=
      hm.noTranslation ((cast_lt_slowGrowthKappa n).trans_le hκ)
    obtain ⟨C_move, hCm_pos, hmove⟩ := movement_bound hm_notrans
    have hmove_0 : ∀ t ∈ Ico 0 T_max, ∀ i : Fin n,
        ‖x t i - x₀ i‖ < C_move * Real.sqrt T_max := fun t ht i ↦ by
      have hx' : IsPointVortexSolOn m (Ico 0 (0 + T_max)) x := by rwa [zero_add]
      have ht' : t ∈ Ico 0 (0 + T_max) := by rwa [zero_add]
      simpa [hx0] using hmove hT_max hx' t ht' i
    let z₀ : Fin n := ⟨0, by omega⟩
    let M₀ : ℝ := 1 + Finset.univ.sup' ⟨(z₀, z₀), Finset.mem_univ _⟩
      fun p : Fin n × Fin n ↦ ‖x₀ p.1 - x₀ p.2‖
    have hM₀_ge1 : 1 ≤ M₀ := by
      have hnn : 0 ≤ Finset.univ.sup' ⟨(z₀, z₀), Finset.mem_univ _⟩
          fun p : Fin n × Fin n ↦ ‖x₀ p.1 - x₀ p.2‖ := by
        simpa using Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖x₀ p.1 - x₀ p.2‖)
          (Finset.mem_univ (z₀, z₀))
      dsimp only [M₀]
      linarith
    have hx₀_lt_M₀ : ∀ a b : Fin n, ‖x₀ a - x₀ b‖ < M₀ := fun a b ↦ by
      have hle := Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖x₀ p.1 - x₀ p.2‖)
        (Finset.mem_univ (a, b))
      dsimp only [M₀]
      linarith
    let D_max : ℝ := M₀ + 2 * C_move * Real.sqrt T_max
    have hD_pos : 0 < D_max := by positivity
    have hdist_D : ∀ t ∈ Ico 0 T_max, ∀ a b : Fin n, ‖x t a - x t b‖ < D_max := fun t ht a b ↦ by
      have ha := hmove_0 t ht a
      have hb := hmove_0 t ht b
      have h0 := hx₀_lt_M₀ a b
      have htri : ‖x t a - x t b‖ ≤ ‖x t a - x₀ a‖ + ‖x₀ a - x₀ b‖ + ‖x t b - x₀ b‖ := by
        calc ‖x t a - x t b‖
            = ‖(x t a - x₀ a) + (x₀ a - x₀ b) + (x₀ b - x t b)‖ := by congr 1; ring
          _ ≤ ‖(x t a - x₀ a) + (x₀ a - x₀ b)‖ + ‖x₀ b - x t b‖ := norm_add_le _ _
          _ ≤ ‖x t a - x₀ a‖ + ‖x₀ a - x₀ b‖ + ‖x t b - x₀ b‖ := by
              rw [norm_sub_rev (x₀ b) (x t b)]; gcongr; exact norm_add_le _ _
      dsimp only [D_max]
      linarith
    let Pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2
    have hPairs_ne : Pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ by simp [Fin.ext_iff] at h⟩⟩
    let d_min : ℝ := Pairs.inf' hPairs_ne fun p ↦ ‖x₀ p.1 - x₀ p.2‖
    have hd_min_pos : 0 < d_min := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      exact norm_pos_iff.mpr (sub_ne_zero.mpr
        (mem_vortexConfigSpace_iff.mp hx₀ (Finset.mem_filter.mp hp).2))
    let m₀ : ℝ := min 1 d_min
    have hm₀_pos : 0 < m₀ := lt_min zero_lt_one hd_min_pos
    have hm₀_le : ∀ i j : Fin n, i ≠ j → m₀ ≤ ‖x₀ i - x₀ j‖ := fun i j hij ↦
      (min_le_right 1 d_min).trans
        (Finset.inf'_le (f := fun p : Fin n × Fin n ↦ ‖x₀ p.1 - x₀ p.2‖)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩))
    let ε : ℝ := (1 / 4 : ℝ)
    let T : ℝ := max (lemma12Threshold m ε)
      (max T_max (max (D_max ^ 4 + 1) (max (clusterScaleConst m ^ 2) (m₀⁻¹ ^ 2))))
    have hT_thresh : lemma12Threshold m ε ≤ T := le_max_left _ _
    have hT_gt1 : 1 < T := (one_lt_lemma12Threshold m ε).trans_le hT_thresh
    have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
    have hlogT_pos : 0 < Real.log T := Real.log_pos hT_gt1
    have hT_max_le : T_max ≤ T := (le_max_left _ _).trans (le_max_right _ _)
    have hD4_lt : D_max ^ 4 < T :=
      lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    have hD_lt_T : D_max < T ^ (1 / 2 - ε) := by
      have heq1 : (D_max ^ 4) ^ (1 / 4 : ℝ) = D_max := by
        rw [← Real.rpow_natCast D_max 4, ← Real.rpow_mul hD_pos.le]
        norm_num
      have hpow := Real.rpow_lt_rpow (by positivity) hD4_lt (by norm_num : (0 : ℝ) < 1 / 4)
      rw [heq1] at hpow
      simpa only [ε, show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] using hpow
    have hC0_le_sqrt : clusterScaleConst m ≤ Real.sqrt T :=
      Real.le_sqrt_of_sq_le ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    have hm0_inv_le_sqrt : m₀⁻¹ ≤ Real.sqrt T :=
      Real.le_sqrt_of_sq_le ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    have hT_neg_half : T ^ (-(1 / 2 : ℝ)) ≤ m₀ := by
      rw [Real.rpow_neg hT_pos.le, ← Real.sqrt_eq_rpow]
      exact (inv_le_inv₀ (Real.sqrt_pos.mpr hT_pos) (inv_pos.mpr hm₀_pos)).mpr
        hm0_inv_le_sqrt |>.trans_eq (inv_inv m₀)
    have h0_pos_log : ∀ i j : Fin n, i ≠ j →
        0 < shiftedLogDist T m (x 0) {i} {j} ∧ shiftedLogDist T m (x 0) {i} {j} ≤ 1 := by
      intro i j hij
      have hdn_pos : 0 < ‖x₀ i - x₀ j‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (mem_vortexConfigSpace_iff.mp hx₀ hij))
      have hdn_lt : ‖x₀ i - x₀ j‖ < T ^ (1 / 4 : ℝ) :=
        (hx₀_lt_M₀ i j).trans (by
          have : M₀ ≤ D_max := by
            dsimp only [D_max]
            have : 0 ≤ 2 * C_move * Real.sqrt T_max := by positivity
            linarith
          exact this.trans_lt (by simpa only [ε, show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num]
            using hD_lt_T))
      have hlog_up : Real.log ‖x₀ i - x₀ j‖ < (1 / 4 : ℝ) * Real.log T := by
        have := Real.log_lt_log hdn_pos hdn_lt
        rwa [Real.log_rpow hT_pos] at this
      have hlog_lo : -(1 / 2 : ℝ) * Real.log T ≤ Real.log ‖x₀ i - x₀ j‖ := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hT_pos _)
          (hT_neg_half.trans (hm₀_le i j hij))
        rwa [Real.log_rpow hT_pos] at h1
      rw [shiftedLogDist_singleton hm_ne, hx0]
      constructor
      · rw [lt_sub_iff_add_lt, zero_add, div_lt_iff₀ hlogT_pos]
        linarith
      · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hlogT_pos]
        linarith
    have hfloor : ∀ t ∈ Ico 0 T_max, ∀ i j : Fin n, i ≠ j →
        T ^ (1 / 2 - slowGrowthAlpha n n) ≤ ‖x t i - x t j‖ := by
      intro t ht i j hij
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · have hexp_le : 1 / 2 - slowGrowthAlpha n n ≤ -(1 / 2 : ℝ) := by
          linarith [two_le_slowGrowthAlpha n n]
        exact ((Real.rpow_le_rpow_of_exponent_le hT_gt1.le hexp_le).trans hT_neg_half).trans
          (by simpa [hx0] using hm₀_le i j hij)
      · have hIcc_sub : Icc 0 t ⊆ Ico 0 T_max := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
        have hx_sub : IsPointVortexSolOn m (Icc 0 t) x := hx.mono hIcc_sub
        obtain ⟨b₀, _, hsep⟩ :=
          singleton_scaleSeparated_on_Icc hT_pos hC0_le_sqrt ht_pos.le hx_sub
        have hlem := lemma12_orderMass_of_le hκ hm (by norm_num : (0 : ℝ) < ε) hT_thresh hn
          (singletonSubclusterPartition n) ht_pos.le (by linarith [ht.2]) hx_sub
          (fun τ hτ a b ↦ (hdist_D τ (hIcc_sub hτ) a b).trans hD_lt_T) hsep
          (s₁ := t) ⟨ht_pos.le, le_rfl⟩ (s₂ := 0) ⟨le_rfl, ht_pos.le⟩ hij
        obtain ⟨hp0_pos, hp0_le1⟩ := h0_pos_log i j hij
        have hpt_lt : shiftedLogDist T m (x t) {i} {j} < slowGrowthAlpha n n := by
          have hmul := (div_lt_iff₀ hp0_pos).mp hlem
          exact hmul.trans_le (mul_le_of_le_one_right (slowGrowthAlpha_pos n n).le hp0_le1)
        rw [shiftedLogDist_singleton hm_ne] at hpt_lt
        have hlog_gt : (1 / 2 - slowGrowthAlpha n n) * Real.log T < Real.log ‖x t i - x t j‖ := by
          have h1 : 1 / 2 - slowGrowthAlpha n n < Real.log ‖x t i - x t j‖ / Real.log T := by
            linarith
          exact (lt_div_iff₀ hlogT_pos).mp h1
        have hdn_pos : 0 < ‖x t i - x t j‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (hx.pairwise_ne ht hij))
        have hexp := Real.exp_lt_exp.mpr hlog_gt
        rw [mul_comm (1 / 2 - slowGrowthAlpha n n) (Real.log T),
          ← Real.rpow_def_of_pos hT_pos, Real.exp_log hdn_pos] at hexp
        exact hexp.le
    obtain ⟨t, ht, i, j, hij, hlt⟩ := hcoll (T ^ (1 / 2 - slowGrowthAlpha n n))
      (Real.rpow_pos_of_pos hT_pos _) 0 hT_max
    exact not_lt_of_ge (hfloor t ht i j hij) hlt

/-- Two-sided global existence and uniqueness on `ℝ` (`Set.univ`) under `OrderMassCondition κ m`
(`slowGrowthKappa n ≤ κ`). -/
theorem exists_global_of_orderMass {n : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    (hκ : slowGrowthKappa n ≤ κ) (hm : OrderMassCondition κ m)
    {x₀ : Fin n → ℂ} (hx₀ : x₀ ∈ vortexConfigSpace (Fin n)) :
    ∃ x : ℝ → Fin n → ℂ, IsPointVortexSolOn m univ x ∧ x 0 = x₀ ∧
      ∀ y : ℝ → Fin n → ℂ, IsPointVortexSolOn m univ y → y 0 = x₀ → y = x := by
  obtain ⟨x_pos, hpos0, hpos, _⟩ := exists_global_forward_of_orderMass hκ hm hx₀
  obtain ⟨x_back, hback0, hback, _⟩ := exists_global_forward_of_orderMass hκ hm.neg hx₀
  let x_neg : ℝ → Fin n → ℂ := fun t ↦ x_back (-t)
  have hneg : IsPointVortexSolOn m (Iic 0) x_neg := by
    have hrev := hback.reverse 0
    have hpre : (fun t : ℝ ↦ 0 - t) ⁻¹' Ici 0 = Iic 0 := by
      ext t
      simp
    rw [neg_neg, hpre] at hrev
    simpa only [x_neg, zero_sub] using hrev
  have hneg0 : x_neg 0 = x₀ := by simp [x_neg, hback0]
  let x : ℝ → Fin n → ℂ := fun t ↦ if 0 ≤ t then x_pos t else x_neg t
  have hx : IsPointVortexSolOn m univ x := glue_zero_sol hpos hneg (hpos0.trans hneg0.symm)
  have hx0 : x 0 = x₀ := by simp [x, hpos0]
  refine ⟨x, hx, hx0, fun y hy hy0 ↦ ?_⟩
  ext t j
  exact congr_fun
    (hy.eqOn_of_convex convex_univ hx (mem_univ 0) (hy0.trans hx0.symm) (mem_univ t)) j

/-- Two-sided global existence and uniqueness on `ℝ` (`Set.univ`) under
`SimpleMassCondition κ h m` (`slowGrowthKappa n ≤ κ`). -/
theorem exists_global_of_simpleMass {n h : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    (hκ : slowGrowthKappa n ≤ κ) (hm : SimpleMassCondition κ h m)
    {x₀ : Fin n → ℂ} (hx₀ : x₀ ∈ vortexConfigSpace (Fin n)) :
    ∃ x : ℝ → Fin n → ℂ, IsPointVortexSolOn m univ x ∧ x 0 = x₀ ∧
      ∀ y : ℝ → Fin n → ℂ, IsPointVortexSolOn m univ y → y 0 = x₀ → y = x :=
  exists_global_of_orderMass hκ (simpleMassCondition_to_orderMassCondition hm) hx₀

end GlobalExistence

/-! ### No Collisions, Exact L584 Bounds, and Sub-$\sqrt{t}$ Slow Growth -/

section SlowGrowthBounds

private lemma forward_slow_growth_of_orderMass {n : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    (hn : 2 ≤ n) (hκ : slowGrowthKappa n ≤ κ) (hm : OrderMassCondition κ m)
    {x : ℝ → Fin n → ℂ} (hx : IsPointVortexSolOn m (Ici 0) x) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ T₁ ≥ (1 : ℝ),
      ∀ t : ℝ, T₁ ≤ t → ∀ i j : Fin n, i ≠ j →
        c * t ^ (-slowGrowthAlpha n n / 2) ≤ ‖x t i - x t j‖ ∧
          ‖x t i - x t j‖ ≤ C * t ^ (1 / 2 - 1 / (2 * slowGrowthAlpha n n)) := by
  have hm_ne : ∀ i : Fin n, m i ≠ 0 := (orderMassCondition_iff.mp hm).1
  let α : ℝ := slowGrowthAlpha n n
  have hα_ge2 : 2 ≤ α := two_le_slowGrowthAlpha n n
  have hα_pos : 0 < α := slowGrowthAlpha_pos n n
  let ε : ℝ := 1 / (4 * α)
  have hε_pos : 0 < ε := by positivity
  let z₀ : Fin n := ⟨0, by omega⟩
  let M₀ : ℝ := 1 + Finset.univ.sup' ⟨(z₀, z₀), Finset.mem_univ _⟩
    fun p : Fin n × Fin n ↦ ‖x 0 p.1 - x 0 p.2‖
  have hM₀_ge1 : 1 ≤ M₀ := by
    have hnn : 0 ≤ Finset.univ.sup' ⟨(z₀, z₀), Finset.mem_univ _⟩
        fun p : Fin n × Fin n ↦ ‖x 0 p.1 - x 0 p.2‖ := by
      simpa using Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖x 0 p.1 - x 0 p.2‖)
        (Finset.mem_univ (z₀, z₀))
    dsimp only [M₀]
    linarith
  have hx0_lt_M₀ : ∀ a b : Fin n, ‖x 0 a - x 0 b‖ < M₀ := fun a b ↦ by
    have hle := Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖x 0 p.1 - x 0 p.2‖)
      (Finset.mem_univ (a, b))
    dsimp only [M₀]
    linarith
  let C : ℝ := M₀ + 1
  have hC_ge2 : 2 ≤ C := by dsimp only [C]; linarith
  have hC_pos : 0 < C := by linarith
  let Pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2
  have hPairs_ne : Pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ by simp [Fin.ext_iff] at h⟩⟩
  let d_min : ℝ := Pairs.inf' hPairs_ne fun p ↦ ‖x 0 p.1 - x 0 p.2‖
  have hd_min_pos : 0 < d_min := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    exact norm_pos_iff.mpr (sub_ne_zero.mpr
      (hx.pairwise_ne (le_rfl : (0 : ℝ) ∈ Ici 0) (Finset.mem_filter.mp hp).2))
  let m₀ : ℝ := min 1 d_min
  have hm₀_pos : 0 < m₀ := lt_min zero_lt_one hd_min_pos
  have hm₀_le : ∀ i j : Fin n, i ≠ j → m₀ ≤ ‖x 0 i - x 0 j‖ := fun i j hij ↦
    (min_le_right 1 d_min).trans
      (Finset.inf'_le (f := fun p : Fin n × Fin n ↦ ‖x 0 p.1 - x 0 p.2‖)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩))
  let c : ℝ := m₀ ^ α
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hm₀_pos α
  let T₁ : ℝ := max (lemma12Threshold m ε)
    (max (C ^ (4 * α) + 1) (max (clusterScaleConst m ^ 2) (M₀ ^ 2 + 1)))
  have hT₁_ge1 : 1 ≤ T₁ :=
    ((one_lt_lemma12Threshold m ε).trans_le (le_max_left _ _)).le
  refine ⟨c, hc_pos, C, hC_pos, T₁, hT₁_ge1, fun T hT ↦ ?_⟩
  have hT_thresh : lemma12Threshold m ε ≤ T := (le_max_left _ _).trans hT
  have hT_gt1 : 1 < T := (one_lt_lemma12Threshold m ε).trans_le hT_thresh
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT_gt1
  have hC4_lt : C ^ (4 * α) < T :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans ((le_max_right _ _).trans hT))
  have hC0_le_sqrt : clusterScaleConst m ≤ Real.sqrt T :=
    Real.le_sqrt_of_sq_le ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hT)))
  have hM0_sq_lt : M₀ ^ 2 < T :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hT)))
  let R : ℝ := C * T ^ (1 / 2 - 1 / (2 * α))
  have hR_pos : 0 < R := mul_pos hC_pos (Real.rpow_pos_of_pos hT_pos _)
  have hq_pos : 0 < 1 / 2 - 1 / (2 * α) := by
    have : 1 / (2 * α) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have hR_ge_C : C ≤ R :=
    le_mul_of_one_le_right hC_pos.le (Real.one_le_rpow hT_gt1.le hq_pos.le)
  have hR_lt_Teps : R < T ^ (1 / 2 - ε) := by
    have h4α_pos : 0 < 4 * α := by positivity
    have hC_lt : C < T ^ (1 / (4 * α)) := by
      have h1 : (C ^ (4 * α)) ^ (1 / (4 * α)) = C := by
        rw [← Real.rpow_mul hC_pos.le, mul_one_div_cancel h4α_pos.ne', Real.rpow_one]
      have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hC_pos.le _) hC4_lt (one_div_pos.mpr h4α_pos)
      rwa [h1] at h2
    have hmul := mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hT_pos (1 / 2 - 1 / (2 * α)))
    have hexp : 1 / (4 * α) + (1 / 2 - 1 / (2 * α)) = 1 / 2 - ε := by
      dsimp only [ε]; ring
    rwa [← Real.rpow_add hT_pos, hexp] at hmul
  have hTeps_lt_half : T ^ (1 / 2 - ε) < T ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hT_gt1 (by linarith)
  have hupper_all : ∀ s ∈ Icc 0 T, ∀ a b : Fin n, ‖x s a - x s b‖ < R := by
    by_contra hno
    push Not at hno
    obtain ⟨s₀, hs₀, a₀, b₀, hle₀⟩ := hno
    let Bad : Set ℝ := {s ∈ Icc 0 T | ∃ a b : Fin n, R ≤ ‖x s a - x s b‖}
    have hBad_eq : Bad = ⋃ p : Fin n × Fin n, {s ∈ Icc 0 T | R ≤ ‖x s p.1 - x s p.2‖} := by
      ext s
      simp only [Bad, mem_sep_iff, mem_iUnion, Prod.exists]
      exact ⟨fun ⟨hs, a, b, h⟩ ↦ ⟨a, b, hs, h⟩, fun ⟨a, b, hs, h⟩ ↦ ⟨hs, a, b, h⟩⟩
    have hBad_closed : IsClosed Bad := by
      rw [hBad_eq]
      refine isClosed_iUnion_of_finite fun p ↦ ?_
      have hcont : ContinuousOn (fun s ↦ ‖x s p.1 - x s p.2‖) (Icc 0 T) :=
        (((hx.continuousOn p.1).sub (hx.continuousOn p.2)).norm).mono Icc_subset_Ici_self
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hBad_bdd : BddBelow Bad := ⟨0, fun _ hs ↦ hs.1.1⟩
    let t_star : ℝ := sInf Bad
    have ht_mem : t_star ∈ Bad := hBad_closed.csInf_mem ⟨s₀, hs₀, a₀, b₀, hle₀⟩ hBad_bdd
    obtain ⟨ht_Icc, i₀, j₀, hR_le_ij⟩ := ht_mem
    have hij₀ : i₀ ≠ j₀ := by
      intro heq
      rw [heq, sub_self, norm_zero] at hR_le_ij
      linarith
    have ht_pos : 0 < t_star := by
      refine lt_of_le_of_ne ht_Icc.1 fun h0 ↦ ?_
      rw [← h0] at hR_le_ij
      have h0_lt := hx0_lt_M₀ i₀ j₀
      dsimp only [C] at hR_ge_C
      linarith
    have hbefore : ∀ τ ∈ Ico 0 t_star, ∀ a b : Fin n, ‖x τ a - x τ b‖ < R := by
      intro τ hτ a b
      by_contra hnot
      push Not at hnot
      have hτ_Bad : τ ∈ Bad := ⟨⟨hτ.1, hτ.2.le.trans ht_Icc.2⟩, a, b, hnot⟩
      exact (csInf_le hBad_bdd hτ_Bad).not_gt hτ.2
    have hle_star : ∀ a b : Fin n, ‖x t_star a - x t_star b‖ ≤ R := fun a b ↦ by
      have hne_bot : (𝓝[Ico 0 t_star] t_star).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht_pos.ne]
        exact ⟨ht_pos.le, le_rfl⟩
      have hIco_sub : Ico 0 t_star ⊆ Ici 0 := fun _ h ↦ h.1
      have hcont : ContinuousWithinAt (fun τ ↦ ‖x τ a - x τ b‖) (Ico 0 t_star) t_star :=
        ((((hx.continuousOn a).sub (hx.continuousOn b)).norm.continuousWithinAt ht_Icc.1).mono
          hIco_sub)
      exact le_of_tendsto hcont (eventually_mem_nhdsWithin.mono fun τ hτ ↦ (hbefore τ hτ a b).le)
    have hdist_star_lt :
        ∀ τ ∈ Icc 0 t_star, ∀ a b : Fin n, ‖x τ a - x τ b‖ < T ^ (1 / 2 - ε) := by
      intro τ hτ a b
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · exact (hle_star a b).trans_lt hR_lt_Teps
      · exact (hbefore τ ⟨hτ.1, hlt⟩ a b).trans hR_lt_Teps
    have hIcc_star_sub : Icc 0 t_star ⊆ Ici 0 := fun _ h ↦ h.1
    have hx_star : IsPointVortexSolOn m (Icc 0 t_star) x := hx.mono hIcc_star_sub
    obtain ⟨b₀, _, hsep⟩ :=
      singleton_scaleSeparated_on_Icc hT_pos hC0_le_sqrt ht_pos.le hx_star
    have hlem := lemma12_orderMass_of_le hκ hm hε_pos hT_thresh hn
      (singletonSubclusterPartition n) ht_pos.le (by linarith [ht_Icc.2]) hx_star
      hdist_star_lt hsep (s₁ := 0) ⟨le_rfl, ht_pos.le⟩ (s₂ := t_star) ⟨ht_pos.le, le_rfl⟩ hij₀
    have hij_star_eq : ‖x t_star i₀ - x t_star j₀‖ = R := le_antisymm (hle_star i₀ j₀) hR_le_ij
    have hp_star_eq : shiftedLogDist T m (x t_star) {i₀} {j₀} =
        1 / (2 * α) - Real.log C / Real.log T := by
      rw [shiftedLogDist_singleton hm_ne, hij_star_eq]
      dsimp only [R]
      rw [Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos hT_pos _).ne', Real.log_rpow hT_pos]
      have hlogT_ne : Real.log T ≠ 0 := hlogT_pos.ne'
      field_simp
      ring
    have hp_star_pos : 0 < shiftedLogDist T m (x t_star) {i₀} {j₀} := by
      rw [shiftedLogDist_singleton hm_ne, hij_star_eq]
      have hlogR : Real.log R < (1 / 2 : ℝ) * Real.log T := by
        have h1 := Real.log_lt_log hR_pos (hR_lt_Teps.trans hTeps_lt_half)
        rwa [Real.log_rpow hT_pos] at h1
      rw [lt_sub_iff_add_lt, zero_add, div_lt_iff₀ hlogT_pos]
      exact hlogR
    have h0_dn_pos : 0 < ‖x 0 i₀ - x 0 j₀‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hx.pairwise_ne (le_rfl : (0 : ℝ) ∈ Ici 0) hij₀))
    have hp0_ge : 1 / 2 - Real.log M₀ / Real.log T ≤ shiftedLogDist T m (x 0) {i₀} {j₀} := by
      rw [shiftedLogDist_singleton hm_ne]
      have hlog0 : Real.log ‖x 0 i₀ - x 0 j₀‖ ≤ Real.log M₀ :=
        Real.log_le_log h0_dn_pos (hx0_lt_M₀ i₀ j₀).le
      linarith [div_le_div_of_nonneg_right hlog0 hlogT_pos.le]
    have hmul_lt := (div_lt_iff₀ hp_star_pos).mp hlem
    rw [hp_star_eq] at hmul_lt
    have hα_mul : α * (1 / (2 * α) - Real.log C / Real.log T) =
        1 / 2 - α * Real.log C / Real.log T := by
      have hα_ne : α ≠ 0 := hα_pos.ne'
      field_simp
    rw [hα_mul] at hmul_lt
    have hdiv_lt : α * Real.log C / Real.log T < Real.log M₀ / Real.log T := by linarith
    have hlog_lt : α * Real.log C < Real.log M₀ := by
      rw [div_lt_div_iff_of_pos_right hlogT_pos] at hdiv_lt
      exact hdiv_lt
    have hlogM_lt_C : Real.log M₀ < Real.log C :=
      Real.log_lt_log (zero_lt_one.trans_le hM₀_ge1) (by dsimp only [C]; linarith)
    have hlogC_pos : 0 < Real.log C := Real.log_pos (by linarith)
    nlinarith
  have hIcc_T_sub : Icc 0 T ⊆ Ici 0 := fun _ h ↦ h.1
  have hx_T : IsPointVortexSolOn m (Icc 0 T) x := hx.mono hIcc_T_sub
  obtain ⟨b₀, _, hsep⟩ := singleton_scaleSeparated_on_Icc hT_pos hC0_le_sqrt hT_pos.le hx_T
  intro i j hij
  refine ⟨?_, (hupper_all T ⟨hT_pos.le, le_rfl⟩ i j).le⟩
  have hlem := lemma12_orderMass_of_le hκ hm hε_pos hT_thresh hn
    (singletonSubclusterPartition n) hT_pos.le (by linarith) hx_T
    (fun τ hτ a b ↦ (hupper_all τ hτ a b).trans hR_lt_Teps) hsep
    (s₁ := T) ⟨hT_pos.le, le_rfl⟩ (s₂ := 0) ⟨le_rfl, hT_pos.le⟩ hij
  have h0_dn_pos : 0 < ‖x 0 i - x 0 j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hx.pairwise_ne (le_rfl : (0 : ℝ) ∈ Ici 0) hij))
  have hM0_lt_sqrt : M₀ < T ^ (1 / 2 : ℝ) := by
    have h1 : (M₀ ^ 2) ^ (1 / 2 : ℝ) = M₀ := by
      rw [← Real.rpow_natCast M₀ 2, ← Real.rpow_mul (by linarith), Nat.cast_ofNat,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    have h2 := Real.rpow_lt_rpow (sq_nonneg M₀) hM0_sq_lt (by norm_num : (0 : ℝ) < 1 / 2)
    rwa [h1] at h2
  have hp0_pos : 0 < shiftedLogDist T m (x 0) {i} {j} := by
    rw [shiftedLogDist_singleton hm_ne]
    have hlog0 : Real.log ‖x 0 i - x 0 j‖ < (1 / 2 : ℝ) * Real.log T := by
      have h1 := Real.log_lt_log h0_dn_pos ((hx0_lt_M₀ i j).trans hM0_lt_sqrt)
      rwa [Real.log_rpow hT_pos] at h1
    rw [lt_sub_iff_add_lt, zero_add, div_lt_iff₀ hlogT_pos]
    exact hlog0
  have hp0_le : shiftedLogDist T m (x 0) {i} {j} ≤ 1 / 2 - Real.log m₀ / Real.log T := by
    rw [shiftedLogDist_singleton hm_ne]
    have hlog0 := Real.log_le_log hm₀_pos (hm₀_le i j hij)
    linarith [div_le_div_of_nonneg_right hlog0 hlogT_pos.le]
  have hpT_lt : shiftedLogDist T m (x T) {i} {j} < α * (1 / 2 - Real.log m₀ / Real.log T) :=
    ((div_lt_iff₀ hp0_pos).mp hlem).trans_le
      (mul_le_mul_of_nonneg_left hp0_le hα_pos.le)
  rw [shiftedLogDist_singleton hm_ne] at hpT_lt
  have hlogT_mul : (1 / 2 : ℝ) * Real.log T - Real.log ‖x T i - x T j‖ <
      (α / 2) * Real.log T - α * Real.log m₀ := by
    have h1 := mul_lt_mul_of_pos_right hpT_lt hlogT_pos
    have hlogT_ne : Real.log T ≠ 0 := hlogT_pos.ne'
    have hlhs : (1 / 2 - Real.log ‖x T i - x T j‖ / Real.log T) * Real.log T =
        (1 / 2 : ℝ) * Real.log T - Real.log ‖x T i - x T j‖ := by field_simp
    have hrhs : α * (1 / 2 - Real.log m₀ / Real.log T) * Real.log T =
        (α / 2) * Real.log T - α * Real.log m₀ := by field_simp
    rwa [hlhs, hrhs] at h1
  have hlog_ge : α * Real.log m₀ + (-α / 2) * Real.log T < Real.log ‖x T i - x T j‖ := by
    nlinarith
  have hT_dn_pos : 0 < ‖x T i - x T j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hx.pairwise_ne hT_pos.le hij))
  have hexp := Real.exp_lt_exp.mpr hlog_ge
  rw [Real.exp_add, Real.exp_log hT_dn_pos, mul_comm α (Real.log m₀),
    ← Real.rpow_def_of_pos hm₀_pos, mul_comm (-α / 2) (Real.log T),
    ← Real.rpow_def_of_pos hT_pos] at hexp
  exact hexp.le

/-- **Section 6 Theorem 11** generalized to
`OrderMassCondition κ m` (**Condition 14**): global existence and
uniqueness on `ℝ`, absence of collisions for all time, exact late-time pairwise distance bounds
`c * t ^ (-slowGrowthAlpha n n / 2) ≤ ‖x t i - x t j‖ ≤ C * t ^ (1 / 2 - 1 / (2 * α(n)))`,
global position growth `‖x t i‖ ≤ C_pos * (1 + |t|) ^ (1 / 2 - 1 / (2 * α(n)))`, and
`‖x t i‖ / √t → 0` as `t → ∞`. -/
theorem thm_nocollisions_and_slow_growth_orderMass {n : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    (hκ : slowGrowthKappa n ≤ κ) (hm : OrderMassCondition κ m)
    {x₀ : Fin n → ℂ} (hx₀ : x₀ ∈ vortexConfigSpace (Fin n)) :
    ∃ x : ℝ → Fin n → ℂ,
      IsPointVortexSolOn m univ x ∧
      x 0 = x₀ ∧
      (∀ y : ℝ → Fin n → ℂ, IsPointVortexSolOn m univ y → y 0 = x₀ → y = x) ∧
      (∀ t : ℝ, ∀ i j : Fin n, i ≠ j → 0 < ‖x t i - x t j‖) ∧
      (∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ C_pos > (0 : ℝ), ∃ T₁ ≥ (1 : ℝ),
        (∀ t : ℝ, T₁ ≤ t → ∀ i j : Fin n, i ≠ j →
          c * t ^ (-slowGrowthAlpha n n / 2) ≤ ‖x t i - x t j‖ ∧
            ‖x t i - x t j‖ ≤ C * t ^ (1 / 2 - 1 / (2 * slowGrowthAlpha n n))) ∧
        (∀ t : ℝ, ∀ i : Fin n,
          ‖x t i‖ ≤ C_pos * (1 + |t|) ^ (1 / 2 - 1 / (2 * slowGrowthAlpha n n))) ∧
        (∀ i : Fin n, Tendsto (fun t ↦ ‖x t i‖ / Real.sqrt t) atTop (𝓝 0))) := by
  let α : ℝ := slowGrowthAlpha n n
  have hα_ge2 : 2 ≤ α := two_le_slowGrowthAlpha n n
  have hα_pos : 0 < α := slowGrowthAlpha_pos n n
  let γ : ℝ := 1 / (2 * α)
  let q : ℝ := 1 / 2 - γ
  have hγ_pos : 0 < γ := by positivity
  have hq_nn : 0 ≤ q := by
    have : γ ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    dsimp only [q]; linarith
  have tendsto_of_global_bound : ∀ {x : ℝ → Fin n → ℂ} {C_pos : ℝ}, 0 < C_pos →
      (∀ t : ℝ, ∀ i : Fin n, ‖x t i‖ ≤ C_pos * (1 + |t|) ^ q) →
      ∀ i : Fin n, Tendsto (fun t ↦ ‖x t i‖ / Real.sqrt t) atTop (𝓝 0) := by
    intro x C_pos hC_pos hbd i
    have hlim : Tendsto (fun t : ℝ ↦ (C_pos * (2 : ℝ) ^ q) * t ^ (-γ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop hγ_pos).const_mul (C_pos * (2 : ℝ) ^ q)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun t ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have h1t : 1 + |t| ≤ 2 * t := by
      rw [abs_of_nonneg (zero_le_one.trans ht)]
      linarith
    have hpow : (1 + |t|) ^ q ≤ (2 * t) ^ q :=
      Real.rpow_le_rpow (by positivity) h1t hq_nn
    have hmul : ‖x t i‖ / Real.sqrt t ≤ C_pos * (2 * t) ^ q / Real.sqrt t :=
      div_le_div_of_nonneg_right ((hbd t i).trans (mul_le_mul_of_nonneg_left hpow hC_pos.le))
        (Real.sqrt_nonneg _)
    refine hmul.trans_eq ?_
    calc C_pos * (2 * t) ^ q / Real.sqrt t
        = C_pos * (2 ^ q * t ^ q) / t ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) ht_pos.le, Real.sqrt_eq_rpow]
      _ = C_pos * 2 ^ q * (t ^ q / t ^ (1 / 2 : ℝ)) := by ring
      _ = C_pos * 2 ^ q * t ^ (-γ) := by
          rw [← Real.rpow_sub ht_pos, show q - 1 / 2 = -γ by dsimp only [q]; ring]
  by_cases hn2 : n < 2
  · have hx_sol : IsPointVortexSolOn m univ (fun _ ↦ x₀) :=
      isPointVortexSolOn_const_of_card_lt_two hn2 m hx₀
    have huniq : ∀ y : ℝ → Fin n → ℂ, IsPointVortexSolOn m univ y → y 0 = x₀ →
        y = fun _ ↦ x₀ := fun y hy hy0 ↦ by
      ext t j
      exact congr_fun (hy.eqOn_of_convex convex_univ hx_sol (mem_univ 0) hy0 (mem_univ t)) j
    obtain ⟨B, hB_pos, hB⟩ := exists_max_norm_Icc (le_refl (0 : ℝ))
      (fun i ↦ (hx_sol.continuousOn i).mono (fun _ h ↦ mem_univ _))
    refine ⟨fun _ ↦ x₀, hx_sol, rfl, huniq,
      fun _ i j hij ↦ absurd (Fin.ext (by omega)) hij,
      1, zero_lt_one, 1, zero_lt_one, B, hB_pos, 1, le_rfl,
      fun _ _ i j hij ↦ absurd (Fin.ext (by omega)) hij,
      fun t i ↦ ?_, tendsto_of_global_bound hB_pos (fun t i ↦ ?_)⟩
    · have h1 : (1 : ℝ) ≤ (1 + |t|) ^ q :=
        Real.one_le_rpow (by linarith [abs_nonneg t]) hq_nn
      exact (hB 0 ⟨le_rfl, le_rfl⟩ i).trans (le_mul_of_one_le_right hB_pos.le h1)
    · have h1 : (1 : ℝ) ≤ (1 + |t|) ^ q :=
        Real.one_le_rpow (by linarith [abs_nonneg t]) hq_nn
      exact (hB 0 ⟨le_rfl, le_rfl⟩ i).trans (le_mul_of_one_le_right hB_pos.le h1)
  · have hn : 2 ≤ n := Nat.le_of_not_lt hn2
    obtain ⟨x, hx, hx0, huniq⟩ := exists_global_of_orderMass hκ hm hx₀
    have hx_fwd : IsPointVortexSolOn m (Ici 0) x := hx.mono (subset_univ _)
    let x_rev : ℝ → Fin n → ℂ := fun τ ↦ x (-τ)
    have hx_bwd : IsPointVortexSolOn (-m) (Ici 0) x_rev := by
      have hrev := (hx.reverse 0).mono (subset_univ (Ici 0))
      simpa only [x_rev, zero_sub] using hrev
    obtain ⟨c₁, hc₁_pos, C₁, hC₁_pos, T₁_f, hT₁f_ge1, hfwd⟩ :=
      forward_slow_growth_of_orderMass hn hκ hm hx_fwd
    obtain ⟨c₂, hc₂_pos, C₂, hC₂_pos, T₁_b, hT₁b_ge1, hbwd⟩ :=
      forward_slow_growth_of_orderMass hn hκ hm.neg hx_bwd
    let C : ℝ := max C₁ C₂
    have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
    let T₁ : ℝ := max T₁_f T₁_b
    have hT₁_ge1 : 1 ≤ T₁ := hT₁f_ge1.trans (le_max_left _ _)
    have hdist_abs : ∀ t : ℝ, T₁ ≤ |t| → ∀ i j : Fin n,
        ‖x t i - x t j‖ ≤ C * (1 + |t|) ^ q := by
      intro t ht i j
      by_cases hij : i = j
      · subst hij; simp only [sub_self, norm_zero]; positivity
      · have h1p : |t| ^ q ≤ (1 + |t|) ^ q :=
          Real.rpow_le_rpow (abs_nonneg t) (by linarith) hq_nn
        rcases le_total 0 t with ht0 | ht0
        · have ht_f : T₁_f ≤ t := (le_max_left _ _).trans (ht.trans_eq (abs_of_nonneg ht0))
          have hle := (hfwd t ht_f i j hij).2
          have hC_le : C₁ * t ^ q ≤ C * (1 + |t|) ^ q :=
            mul_le_mul (le_max_left _ _) (by simpa only [abs_of_nonneg ht0] using h1p)
              (Real.rpow_nonneg ht0 _) hC_pos.le
          exact hle.trans hC_le
        · have ht_b : T₁_b ≤ -t := (le_max_right _ _).trans (ht.trans_eq (abs_of_nonpos ht0))
          have hle := (hbwd (-t) ht_b i j hij).2
          have hC_le : C₂ * (-t) ^ q ≤ C * (1 + |t|) ^ q :=
            mul_le_mul (le_max_right _ _) (by simpa only [abs_of_nonpos ht0] using h1p)
              (Real.rpow_nonneg (neg_nonneg.mpr ht0) _) hC_pos.le
          simpa only [x_rev, neg_neg] using hle.trans hC_le
    have hm_notrans : NoTranslationCondition m :=
      hm.noTranslation ((cast_lt_slowGrowthKappa n).trans_le hκ)
    have htot_ne : subsetMass m Finset.univ ≠ 0 := by
      rw [subsetMass_apply]
      exact (noTranslationCondition_iff.mp hm_notrans) Finset.univ
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have htot_pos : 0 < |subsetMass m Finset.univ| := abs_pos.mpr htot_ne
    let K_cm : ℝ := (∑ k : Fin n, |m k|) / |subsetMass m Finset.univ|
    have hK_cm_nn : 0 ≤ K_cm :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) htot_pos.le
    obtain ⟨B_init, hB_pos, hB⟩ := exists_max_norm_Icc (by linarith : -T₁ ≤ T₁)
      (fun i ↦ (hx.continuousOn i).mono (fun _ _ ↦ mem_univ _))
    let C_pos : ℝ := max B_init (‖centerOfMass m x₀‖ + K_cm * C) + 1
    have hC_pos_pos : 0 < C_pos := by positivity
    have hpos_bound : ∀ t : ℝ, ∀ i : Fin n, ‖x t i‖ ≤ C_pos * (1 + |t|) ^ q := by
      intro t i
      have h1pow : (1 : ℝ) ≤ (1 + |t|) ^ q :=
        Real.one_le_rpow (by linarith [abs_nonneg t]) hq_nn
      by_cases ht : |t| ≤ T₁
      · have ht_Icc : t ∈ Icc (-T₁) T₁ := abs_le.mp ht
        have hle1 : ‖x t i‖ ≤ B_init := hB t ht_Icc i
        have hle2 : B_init ≤ C_pos := (le_max_left _ _).trans (by linarith)
        exact hle1.trans (hle2.trans (le_mul_of_one_le_right hC_pos_pos.le h1pow))
      · have ht_ge : T₁ ≤ |t| := le_of_not_ge ht
        have hcm_eq : subsetCenter m (x t) Finset.univ = centerOfMass m x₀ := by
          have h1 : subsetCenter m (x t) Finset.univ = centerOfMass m (x t) := by
            simp [subsetCenter_apply, centerOfMass_apply, subsetMass_apply, linearImpulse_apply]
          rw [h1, hx.centerOfMass_eq convex_univ (mem_univ t) (mem_univ 0), hx0]
        have hid := subsetMass_smul_sub_subsetCenter (x := x t) htot_ne i
        rw [hcm_eq] at hid
        have hnorm_id : |subsetMass m Finset.univ| * ‖x t i - centerOfMass m x₀‖ ≤
            (∑ k : Fin n, |m k|) * (C * (1 + |t|) ^ q) := by
          calc |subsetMass m Finset.univ| * ‖x t i - centerOfMass m x₀‖
              = ‖subsetMass m Finset.univ • (x t i - centerOfMass m x₀)‖ := by
                rw [norm_smul, Real.norm_eq_abs]
            _ = ‖∑ k : Fin n, m k • (x t i - x t k)‖ := by rw [hid]
            _ ≤ ∑ k : Fin n, ‖m k • (x t i - x t k)‖ := norm_sum_le _ _
            _ = ∑ k : Fin n, |m k| * ‖x t i - x t k‖ := Finset.sum_congr rfl fun k _ ↦ by
                rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ∑ k : Fin n, |m k| * (C * (1 + |t|) ^ q) := Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left (hdist_abs t ht_ge i k) (abs_nonneg _)
            _ = (∑ k : Fin n, |m k|) * (C * (1 + |t|) ^ q) := by rw [← Finset.sum_mul]
        have hsub_cm : ‖x t i - centerOfMass m x₀‖ ≤ K_cm * C * (1 + |t|) ^ q := by
          have hdiv : K_cm * C * (1 + |t|) ^ q =
              (∑ k : Fin n, |m k|) * (C * (1 + |t|) ^ q) / |subsetMass m Finset.univ| := by
            dsimp only [K_cm]; ring
          rw [hdiv, le_div_iff₀ htot_pos]
          linarith
        have htri : ‖x t i‖ ≤ ‖centerOfMass m x₀‖ + ‖x t i - centerOfMass m x₀‖ := by
          simpa only [add_sub_cancel] using
            norm_add_le (centerOfMass m x₀) (x t i - centerOfMass m x₀)
        have hcm_scale : ‖centerOfMass m x₀‖ ≤ ‖centerOfMass m x₀‖ * (1 + |t|) ^ q :=
          le_mul_of_one_le_right (norm_nonneg _) h1pow
        have hC_ge : ‖centerOfMass m x₀‖ + K_cm * C ≤ C_pos :=
          (le_max_right _ _).trans (by linarith)
        calc ‖x t i‖ ≤ (‖centerOfMass m x₀‖ + K_cm * C) * (1 + |t|) ^ q := by linarith
          _ ≤ C_pos * (1 + |t|) ^ q :=
              mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg (by positivity) _)
    refine ⟨x, hx, hx0, huniq, fun t i j hij ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr (hx.pairwise_ne (mem_univ t) hij)),
      c₁, hc₁_pos, C₁, hC₁_pos, C_pos, hC_pos_pos, T₁_f, hT₁f_ge1, hfwd, hpos_bound,
      tendsto_of_global_bound hC_pos_pos hpos_bound⟩

/-- **Theorem 11** and **Theorem 3(4)** under
`SimpleMassCondition κ h m` (**Condition 10**, `slowGrowthKappa n ≤ κ`): global existence and
uniqueness on `ℝ`, no collisions for all time, exact L584 late-time pairwise distance bounds,
global `O((1 + |t|)^{1/2 - 1/(2 α(n))})` growth, and `‖x t i‖ / √t → 0` as `t → ∞`. -/
theorem thm_nocollisions_and_slow_growth {n h : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    (hκ : slowGrowthKappa n ≤ κ) (hm : SimpleMassCondition κ h m)
    {x₀ : Fin n → ℂ} (hx₀ : x₀ ∈ vortexConfigSpace (Fin n)) :
    ∃ x : ℝ → Fin n → ℂ,
      IsPointVortexSolOn m univ x ∧
      x 0 = x₀ ∧
      (∀ y : ℝ → Fin n → ℂ, IsPointVortexSolOn m univ y → y 0 = x₀ → y = x) ∧
      (∀ t : ℝ, ∀ i j : Fin n, i ≠ j → 0 < ‖x t i - x t j‖) ∧
      (∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ C_pos > (0 : ℝ), ∃ T₁ ≥ (1 : ℝ),
        (∀ t : ℝ, T₁ ≤ t → ∀ i j : Fin n, i ≠ j →
          c * t ^ (-slowGrowthAlpha n n / 2) ≤ ‖x t i - x t j‖ ∧
            ‖x t i - x t j‖ ≤ C * t ^ (1 / 2 - 1 / (2 * slowGrowthAlpha n n))) ∧
        (∀ t : ℝ, ∀ i : Fin n,
          ‖x t i‖ ≤ C_pos * (1 + |t|) ^ (1 / 2 - 1 / (2 * slowGrowthAlpha n n))) ∧
        (∀ i : Fin n, Tendsto (fun t ↦ ‖x t i‖ / Real.sqrt t) atTop (𝓝 0))) :=
  thm_nocollisions_and_slow_growth_orderMass hκ (simpleMassCondition_to_orderMassCondition hm) hx₀

/-- Non-vacuity witness on `Fin 4` with mixed-sign masses (`h = 2`): there exist masses `m`
satisfying `SimpleMassCondition (slowGrowthKappa 4) 2 m` with both negative and positive entries,
together with a collision-free initial configuration `x₀ ∈ vortexConfigSpace (Fin 4)` and its
global collision-free slow-growth solution. -/
theorem exists_simpleMassCondition_witness :
    ∃ (m : Fin 4 → ℝ) (x₀ : Fin 4 → ℂ),
      SimpleMassCondition (slowGrowthKappa 4) 2 m ∧
      (∃ i : Fin 4, m i < 0) ∧ (∃ j : Fin 4, 0 < m j) ∧
      x₀ ∈ vortexConfigSpace (Fin 4) ∧
      ∃ x : ℝ → Fin 4 → ℂ,
        IsPointVortexSolOn m univ x ∧ x 0 = x₀ ∧
        (∀ t : ℝ, ∀ i j : Fin 4, i ≠ j → 0 < ‖x t i - x t j‖) ∧
        ∀ i : Fin 4, Tendsto (fun t ↦ ‖x t i‖ / Real.sqrt t) atTop (𝓝 0) := by
  let κ : ℝ := slowGrowthKappa 4
  have hκ_pos : 0 < κ := (Nat.cast_nonneg 4).trans_lt (cast_lt_slowGrowthKappa 4)
  let m : Fin 4 → ℝ := ![-1, -1, κ + 1, κ + 1]
  let x₀ : Fin 4 → ℂ := fun i ↦ (i.val : ℂ)
  have hm : SimpleMassCondition κ 2 m := by
    refine simpleMassCondition_iff.mpr
      ⟨by omega, fun i hi ↦ ?_, fun j hj ↦ ?_, fun i j hi hj ↦ ?_⟩
    · fin_cases i <;> simp_all [m]
    · fin_cases j <;> simp_all [m] <;> linarith
    · fin_cases i <;> fin_cases j <;> simp_all [m]
  have hx₀ : x₀ ∈ vortexConfigSpace (Fin 4) := by
    rw [mem_vortexConfigSpace_iff]
    intro i j hij heq
    have hre := congrArg Complex.re heq
    simp only [x₀, Complex.natCast_re, Nat.cast_inj] at hre
    exact hij (Fin.ext hre)
  obtain ⟨x, hx, hx0, _, hnocoll, _, _, _, _, _, _, _, _, _, _, htend⟩ :=
    thm_nocollisions_and_slow_growth le_rfl hm hx₀
  exact ⟨m, x₀, hm, ⟨0, by norm_num [m]⟩, ⟨2, by simp [m]; linarith⟩, hx₀,
    x, hx, hx0, hnocoll, htend⟩

end SlowGrowthBounds

end Papers.arxiv_2402_07316

end
