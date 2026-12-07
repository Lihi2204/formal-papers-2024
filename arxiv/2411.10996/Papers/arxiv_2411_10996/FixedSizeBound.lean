module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Mao, Guangxu Yang, Jiapeng Zhang,
   "Gadgetless Lifting Beats Round Elimination: Improved Lower Bounds for Pointer Chasing",
   arXiv:2411.10996 (v1), https://arxiv.org/abs/2411.10996. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10996.DecompositionSampling

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3: Average Fixed Size is Bounded by Communication

Formalization of Lemma 3.6 (`lem:fixed:size`, `Proof.tex:241-247`) and Remark 3.7
(`Proof.tex:248-250`) from Mao, Yang, and Zhang (`arXiv:2411.10996`):

1. **Lemma 3.6 (`lem_fixed_size`, `lem_fixed_size_rounds`, `lem_fixed_size_of_two_mul_rounds_le`)**:
   for every `n ≥ 2`, `γ < 1`, and deterministic protocol `Π`,
   `avgFixedSize γ Π ≤ ((1 + (Real.log 2)⁻¹) * commComplexity Π + roundComplexity Π) /`
   `((1 - γ) * Real.logb 2 n)`,
   giving `((2 + (Real.log 2)⁻¹) * commComplexity Π) / ((1 - γ) * Real.logb 2 n)` in general and
   the literal constant `3` whenever `2 * roundComplexity Π ≤ commComplexity Π` (using
   `binary_partition_logb_le_one`, `isDensityRestoringPartition_greedyDensityPartition`, and
   `sum_mul_logb_inv_tail_le`).
2. **Remark 3.7 (`rem_fixed_size_gammaParam`, `rem_fixed_size_gammaParam_rounds`,
   `rem_fixed_size_gammaParam_of_two_mul_rounds_le`)**: specializing `γ := gammaParam n` yields
   `avgFixedSize (gammaParam n) Π ≤ 10 * (2 + (Real.log 2)⁻¹) * commComplexity Π` and
   `≤ 35 * commComplexity Π` in general (via `2 / 3 < Real.log 2`), and `≤ 30 * commComplexity Π`
   whenever `2 * roundComplexity Π ≤ commComplexity Π`.
3. **Counterexample to Eq. (4) (`not_equ_decrement_2_le_one`)**: refutes Eq. (4) (`Proof.tex`
   lines `288-290`: `∑_{j=1}^m p_j log₂ (1 / ∑_{v ≥ j} p_v) ≤ 1`) on `m = 10` equal weights
   `p_j = 1 / 10` (since `∫_0^1 log₂(1/(1-x)) dx = (ln 2)⁻¹ ≈ 1.4427 > 1`), explaining why
   the density-increment recurrence gives `1 + (Real.log 2)⁻¹` per bit plus `1` per round switch
   (`2 + (Real.log 2)⁻¹` in worst-case 1-bit-per-round protocols rather than `3`).
-/

public section

namespace Papers.arxiv_2411_10996

open Cslib.Communication Finset PaperLib
open scoped BigOperators

/-! ### 1. Weighted Min-Entropy Deficiency Potential and Single-Step Increment -/

/-- Weighted single-side deficiency `#U * (|J| log₂ n - log₂ #U)` (`0` when `U = ∅`). -/
noncomputable def weightedSideDef {n : ℕ} (J : Finset (Fin n)) (U : Finset (Func n)) : ℝ :=
  if U.Nonempty then (#U : ℝ) * ((#J : ℝ) * Real.logb 2 n - Real.logb 2 #U) else 0

private theorem weightedSideDef_empty {n : ℕ} (J : Finset (Fin n)) :
    weightedSideDef J (∅ : Finset (Func n)) = 0 := by
  simp [weightedSideDef]

private theorem weightedSideDef_nonneg {n : ℕ} (J : Finset (Fin n))
    (U : Finset (Func n)) (hfix : ∃ α₀ : Func n, ∀ f ∈ U, ∀ i ∉ J, f i = α₀ i) :
    0 ≤ weightedSideDef J U := by
  dsimp only [weightedSideDef]
  split_ifs with hU
  · obtain ⟨α₀, hα₀⟩ := hfix
    have hUfix : ∀ x ∈ U, ∀ y ∈ U, ∀ i ∉ J, x i = y i := fun x hx y hy i hi ↦ by
      rw [hα₀ x hx i hi, hα₀ y hy i hi]
    rw [← PaperLib.CommunicationComplexity.minEntropyDeficiency_flatProjPMF_of_fixed_compl
      n hU hUfix]
    exact mul_nonneg (Nat.cast_nonneg _)
      (PaperLib.CommunicationComplexity.minEntropyDeficiency_nonneg (Fintype.card_fin n) J _)
  · exact le_rfl

/-- Disjoint binary split increases `weightedSideDef` by at most `#V`. -/
private theorem weightedSideDef_binary_split_le {n : ℕ} (J : Finset (Fin n))
    {V V₀ V₁ : Finset (Func n)} (hcard : #V₀ + #V₁ = #V) :
    weightedSideDef J V₀ + weightedSideDef J V₁ ≤ weightedSideDef J V + (#V : ℝ) := by
  by_cases hV₀ : V₀.Nonempty
  · by_cases hV₁ : V₁.Nonempty
    · have hV : V.Nonempty := Finset.card_pos.mp (by have := Finset.card_pos.mpr hV₀; omega)
      dsimp only [weightedSideDef]
      simp only [hV₀, hV₁, hV, ↓reduceIte]
      have ha : (0 : ℝ) < #V₀ := Nat.cast_pos.mpr (Finset.card_pos.mpr hV₀)
      have hb : (0 : ℝ) < #V₁ := Nat.cast_pos.mpr (Finset.card_pos.mpr hV₁)
      have hs : (#V₀ : ℝ) + #V₁ = #V := by exact_mod_cast hcard
      have hab : (0 : ℝ) < #V₀ + #V₁ := by linarith
      have hbin := PaperLib.CommunicationComplexity.binary_partition_logb_le_one ha.le hb.le hab
      rw [hs] at hbin
      have hV_pos : (0 : ℝ) < #V := by linarith
      have hm := mul_le_mul_of_nonneg_left hbin hV_pos.le
      have hmul_div₀ : (#V : ℝ) * ((#V₀ : ℝ) / #V * Real.logb 2 ((#V : ℝ) / #V₀)) =
          (#V₀ : ℝ) * (Real.logb 2 #V - Real.logb 2 #V₀) := by
        rw [Real.logb_div hV_pos.ne' ha.ne']
        field_simp
      have hmul_div₁ : (#V : ℝ) * ((#V₁ : ℝ) / #V * Real.logb 2 ((#V : ℝ) / #V₁)) =
          (#V₁ : ℝ) * (Real.logb 2 #V - Real.logb 2 #V₁) := by
        rw [Real.logb_div hV_pos.ne' hb.ne']
        field_simp
      rw [mul_add, hmul_div₀, hmul_div₁, mul_one] at hm
      have hring : (#V₀ : ℝ) * ((#J : ℝ) * Real.logb 2 n - Real.logb 2 #V₀) +
          (#V₁ : ℝ) * ((#J : ℝ) * Real.logb 2 n - Real.logb 2 #V₁) =
          ((#V₀ : ℝ) + #V₁) * ((#J : ℝ) * Real.logb 2 n - Real.logb 2 #V) +
            ((#V₀ : ℝ) * (Real.logb 2 #V - Real.logb 2 #V₀) +
              (#V₁ : ℝ) * (Real.logb 2 #V - Real.logb 2 #V₁)) := by
        ring
      rw [hring, hs]
      linarith
    · have hV₁_eq : V₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hV₁
      subst hV₁_eq
      simp only [Finset.card_empty, add_zero] at hcard
      have hV : V.Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hV₀)
      simp only [weightedSideDef, hV₀, hV, ↓reduceIte, Finset.not_nonempty_empty, add_zero, hcard]
      linarith [show (0 : ℝ) ≤ #V from Nat.cast_nonneg _]
  · have hV₀_eq : V₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hV₀
    subst hV₀_eq
    simp only [Finset.card_empty, zero_add] at hcard
    by_cases hV₁ : V₁.Nonempty
    · have hV : V.Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hV₁)
      simp only [weightedSideDef, hV₁, hV, ↓reduceIte, Finset.not_nonempty_empty, zero_add, hcard]
      linarith [show (0 : ℝ) ≤ #V from Nat.cast_nonneg _]
    · have hV₁_eq : V₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hV₁
      subst hV₁_eq
      have hV_eq : V = ∅ := Finset.card_eq_zero.mp hcard.symm
      subst hV_eq
      simp [weightedSideDef]

/-- Density-restoring stage `dsRestoreGroup` increases weighted deficiency + fixed-size credit by at
most `(Real.log 2)⁻¹ * #U`. -/
private theorem dsRestoreGroup_deficiency_le {n : ℕ} [NeZero n] (γ : ℝ) (branch ended : Bool)
    (ptr : Fin n) (J_self J_other : Finset (Fin n)) (U : Finset (Func n))
    (hfix : ∃ α₀ : Func n, ∀ f ∈ U, ∀ i ∉ J_self, f i = α₀ i) :
    (((dsRestoreGroup γ branch ended ptr J_self J_other U).map fun s ↦
        weightedSideDef s.active s.part +
          (#s.part : ℝ) * ((1 - γ) * Real.logb 2 n * ((#J_self - #s.active : ℕ) : ℝ))).sum) ≤
      weightedSideDef J_self U + (Real.log 2)⁻¹ * (#U : ℝ) := by
  by_cases hU : U.Nonempty
  · obtain ⟨α₀, hα₀⟩ := hfix
    have hUfix : ∀ x ∈ U, ∀ y ∈ U, ∀ i ∉ J_self, x i = y i := fun x hx y hy i hi ↦ by
      rw [hα₀ x hx i hi, hα₀ y hy i hi]
    set G := PaperLib.CommunicationComplexity.greedyDensityPartition γ J_self U
    have hp : PaperLib.CommunicationComplexity.IsDensityRestoringPartition n γ J_self U G :=
      PaperLib.CommunicationComplexity.isDensityRestoringPartition_greedyDensityPartition
        γ J_self U hUfix
    have hU_pos : (0 : ℝ) < #U := Nat.cast_pos.mpr (Finset.card_pos.mpr hU)
    rw [map_dsRestoreGroup_active_part γ branch ended ptr J_self J_other U
      (fun act prt ↦ weightedSideDef act prt +
        (#prt : ℝ) * ((1 - γ) * Real.logb 2 n * ((#J_self - #act : ℕ) : ℝ)))]
    change (G.map _).sum ≤ _
    rw [← sum_fin_getElem_eq_map_sum G]
    let p : Fin G.length → ℝ := fun i ↦ (#((G[i]).part) : ℝ) / #U
    have hp_nonneg : ∀ i, 0 ≤ p i := fun i ↦ div_nonneg (Nat.cast_nonneg _) hU_pos.le
    have hp_sum : ∑ i, p i = 1 := by
      dsimp only [p]
      rw [← Finset.sum_div]
      have hsum_nat := PaperLib.CommunicationComplexity.sum_card_part_eq hp
      have hsum_real : (∑ i : Fin G.length, (#((G[i]).part) : ℝ)) = #U := by
        exact_mod_cast hsum_nat
      rw [hsum_real, div_self hU_pos.ne']
    -- Pointwise deficiency inequality on each `i : Fin G.length`:
    have hpt : ∀ i : Fin G.length,
        weightedSideDef (J_self \ (G[i]).coords) (G[i]).part +
            (#((G[i]).part) : ℝ) *
              ((1 - γ) * Real.logb 2 n * ((#J_self - #(J_self \ (G[i]).coords) : ℕ) : ℝ)) ≤
          (#((G[i]).part) : ℝ) *
            (((#J_self : ℝ) * Real.logb 2 n - Real.logb 2 #U) +
              Real.logb 2 (1 / ∑ j : Fin G.length with i ≤ j, p j)) := by
      intro i
      have hne := hp.part_nonempty i
      have hsub := hp.part_subset i
      have hIJ := hp.coords_subset i
      have hcard_diff : #J_self - #(J_self \ (G[i]).coords) = #(G[i]).coords := by
        have hc := Finset.card_sdiff_of_subset hIJ
        have hle := Finset.card_le_card hIJ
        omega
      have hfix_i : ∀ x ∈ (G[i]).part, ∀ y ∈ (G[i]).part,
          ∀ j ∉ J_self \ (G[i]).coords, x j = y j := by
        intro x hx y hy j hj
        by_cases hjJ : j ∈ J_self
        · have hjc : j ∈ (G[i]).coords := by
            by_contra hjc
            exact hj (Finset.mem_sdiff.mpr ⟨hjJ, hjc⟩)
          rw [hp.fixed_on_coords i x hx j hjc, hp.fixed_on_coords i y hy j hjc]
        · exact hUfix x (hsub hx) y (hsub hy) j hjJ
      have hdef := hp.deficiency_le hU i
      rw [PaperLib.CommunicationComplexity.minEntropyDeficiency_flatProjPMF_of_fixed_compl
            n hne hfix_i,
          PaperLib.CommunicationComplexity.minEntropyDeficiency_flatProjPMF_of_fixed_compl
            n hU hUfix] at hdef
      dsimp only [weightedSideDef]
      simp only [hne, ↓reduceIte, hcard_diff]
      have htail_eq : (1 / ∑ j : Fin G.length with i ≤ j, p j) =
          (#U : ℝ) / ∑ j : Fin G.length with i ≤ j, (#((G[j]).part) : ℝ) := by
        dsimp only [p]
        rw [← Finset.sum_div, one_div_div]
      rw [htail_eq]
      push_cast at hdef
      have hm := mul_le_mul_of_nonneg_left hdef (Nat.cast_nonneg #((G[i]).part))
      linarith
    calc (∑ i : Fin G.length,
          (weightedSideDef (J_self \ (G[i]).coords) (G[i]).part +
            (#((G[i]).part) : ℝ) *
              ((1 - γ) * Real.logb 2 n * ((#J_self - #(J_self \ (G[i]).coords) : ℕ) : ℝ))))
        ≤ ∑ i : Fin G.length,
            (#((G[i]).part) : ℝ) *
              (((#J_self : ℝ) * Real.logb 2 n - Real.logb 2 #U) +
                Real.logb 2 (1 / ∑ j : Fin G.length with i ≤ j, p j)) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (#U : ℝ) * ((#J_self : ℝ) * Real.logb 2 n - Real.logb 2 #U) * (∑ i, p i) +
          (#U : ℝ) * (∑ i : Fin G.length,
            p i * Real.logb 2 (1 / ∑ j : Fin G.length with i ≤ j, p j)) := by
          simp only [p, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp
      _ ≤ weightedSideDef J_self U + (Real.log 2)⁻¹ * (#U : ℝ) := by
          rw [hp_sum, mul_one]
          have htail := PaperLib.CommunicationComplexity.sum_mul_logb_inv_tail_le
            p hp_nonneg hp_sum
          dsimp only [weightedSideDef]
          simp only [hU, ↓reduceIte]
          have hm := mul_le_mul_of_nonneg_left htail hU_pos.le
          linarith
  · have hU0 : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    subst hU0
    simp [weightedSideDef]

/-- On a single branch `b`, `dsBranchStep` increases weighted deficiency + fixed-size credit by at
most `((if ended then 1 else 0) + (Real.log 2)⁻¹) * #Wb`. -/
private theorem dsBranchStep_deficiency_le {n : ℕ} [NeZero n] (γ : ℝ) (b ended : Bool)
    (ptr : Fin n) (J_self J_other : Finset (Fin n)) (Wb : Finset (Func n))
    (hfix : ∃ α₀ : Func n, ∀ f ∈ Wb, ∀ i ∉ J_self, f i = α₀ i) :
    (((dsBranchStep γ b ended ptr J_self J_other Wb).map fun s ↦
        weightedSideDef s.active s.part +
          (#s.part : ℝ) * ((1 - γ) * Real.logb 2 n * ((#J_self - #s.active : ℕ) : ℝ))).sum) ≤
      weightedSideDef J_self Wb +
        ((if ended then (1 : ℝ) else 0) + (Real.log 2)⁻¹) * (#Wb : ℝ) := by
  obtain ⟨α₀, hα₀⟩ := hfix
  cases ended
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [dsBranchStep_false]
    exact dsRestoreGroup_deficiency_le γ b false ptr J_self J_other Wb ⟨α₀, hα₀⟩
  · simp only [↓reduceIte]
    rw [dsBranchStep_true, List.map_append, List.sum_append]
    set W₀ := Wb.filter fun f ↦ pointerParity (f ptr) = false
    set W₁ := Wb.filter fun f ↦ pointerParity (f ptr) = true
    have hcard : #W₀ + #W₁ = #Wb := by
      have hc := Finset.card_filter_add_card_filter_not
        (s := Wb) (p := fun f ↦ pointerParity (f ptr) = true)
      simpa [W₀, W₁, Bool.not_eq_true, add_comm] using hc
    have h₀ := dsRestoreGroup_deficiency_le γ b true ptr J_self J_other W₀
      ⟨α₀, fun f hf ↦ hα₀ f (Finset.filter_subset _ _ hf)⟩
    have h₁ := dsRestoreGroup_deficiency_le γ b true ptr J_self J_other W₁
      ⟨α₀, fun f hf ↦ hα₀ f (Finset.filter_subset _ _ hf)⟩
    have hbin := weightedSideDef_binary_split_le J_self hcard
    have hcast : (#W₀ : ℝ) + #W₁ = #Wb := by exact_mod_cast hcard
    have hlin : (Real.log 2)⁻¹ * (#W₀ : ℝ) + (Real.log 2)⁻¹ * (#W₁ : ℝ) =
        (Real.log 2)⁻¹ * (#Wb : ℝ) := by rw [← mul_add, hcast]
    linarith

private theorem dsBranchStep_branch_eq {n : ℕ} [NeZero n] (γ : ℝ) (b ended : Bool)
    (ptr : Fin n) (J_self J_other : Finset (Fin n)) (Wb : Finset (Func n)) :
    ∀ s ∈ dsBranchStep γ b ended ptr J_self J_other Wb, s.branch = b := by
  intro s hs
  cases ended
  · rw [dsBranchStep_false] at hs
    exact ((dsRestoreGroup_partition γ b false ptr J_self J_other Wb).1 s hs).1
  · rw [dsBranchStep_true] at hs
    rcases List.mem_append.mp hs with hs₀ | hs₁
    · exact ((dsRestoreGroup_partition γ b true ptr J_self J_other _).1 s hs₀).1
    · exact ((dsRestoreGroup_partition γ b true ptr J_self J_other _).1 s hs₁).1

private theorem dsBranchStep_sum_card {n : ℕ} [NeZero n] (γ : ℝ) (b ended : Bool)
    (ptr : Fin n) (J_self J_other : Finset (Fin n)) (Wb : Finset (Func n)) :
    ((dsBranchStep γ b ended ptr J_self J_other Wb).map fun s ↦ #s.part).sum = #Wb := by
  cases ended
  · rw [dsBranchStep_false]
    exact (dsRestoreGroup_partition γ b false ptr J_self J_other Wb).2.2.2
  · rw [dsBranchStep_true, List.map_append, List.sum_append]
    rw [(dsRestoreGroup_partition γ b true ptr J_self J_other _).2.2.2,
      (dsRestoreGroup_partition γ b true ptr J_self J_other _).2.2.2]
    have hc := Finset.card_filter_add_card_filter_not
      (s := Wb) (p := fun f ↦ pointerParity (f ptr) = true)
    simpa [Bool.not_eq_true, add_comm] using hc

/-- Full single-step `dsSideStep` bound: increases weighted deficiency + fixed-size credit by at
most `(2 + (Real.log 2)⁻¹) * #W`. -/
theorem dsSideStep_deficiency_le {n : ℕ} [NeZero n] (γ : ℝ) (send : Func n → Bool)
    (roundEnds : Bool → Bool) (ptr : Fin n) (J_self J_other : Finset (Fin n))
    (W : Finset (Func n))
    (hfix : ∃ α₀ : Func n, ∀ f ∈ W, ∀ i ∉ J_self, f i = α₀ i) :
    (((dsSideStep γ send roundEnds ptr J_self J_other W).map fun s ↦
        weightedSideDef s.active s.part +
          (#s.part : ℝ) * ((1 - γ) * Real.logb 2 n * ((#J_self - #s.active : ℕ) : ℝ))).sum) ≤
      weightedSideDef J_self W + (2 + (Real.log 2)⁻¹) * (#W : ℝ) := by
  obtain ⟨α₀, hα₀⟩ := hfix
  set Wf := W.filter fun f ↦ send f = false
  set Wt := W.filter fun f ↦ send f = true
  have hcard : #Wf + #Wt = #W := by
    have hc := Finset.card_filter_add_card_filter_not (s := W) (p := fun f ↦ send f = true)
    simpa [Wf, Wt, Bool.not_eq_true, add_comm] using hc
  have hf := dsBranchStep_deficiency_le γ false (roundEnds false) ptr J_self J_other Wf
    ⟨α₀, fun f hf ↦ hα₀ f (Finset.filter_subset _ _ hf)⟩
  have ht := dsBranchStep_deficiency_le γ true (roundEnds true) ptr J_self J_other Wt
    ⟨α₀, fun f hf ↦ hα₀ f (Finset.filter_subset _ _ hf)⟩
  have hf_le : ((if roundEnds false then (1 : ℝ) else 0) + (Real.log 2)⁻¹) * (#Wf : ℝ) ≤
      (1 + (Real.log 2)⁻¹) * (#Wf : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    split_ifs <;> linarith
  have ht_le : ((if roundEnds true then (1 : ℝ) else 0) + (Real.log 2)⁻¹) * (#Wt : ℝ) ≤
      (1 + (Real.log 2)⁻¹) * (#Wt : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    split_ifs <;> linarith
  have hbin := weightedSideDef_binary_split_le J_self hcard
  have hcast : (#Wf : ℝ) + #Wt = #W := by exact_mod_cast hcard
  rw [map_sum_dsSideStep]
  have hlin : (1 + (Real.log 2)⁻¹) * (#Wf : ℝ) + (1 + (Real.log 2)⁻¹) * (#Wt : ℝ) =
      (1 + (Real.log 2)⁻¹) * (#W : ℝ) := by rw [← mul_add, hcast]
  linarith

/-! ### 2. Structural Induction for Lemma 3.6 and Remark 3.7 -/

/-- Weighted two-player rectangle deficiency
`#Y * weightedSideDef JA X + #X * weightedSideDef JB Y`. -/
noncomputable def weightedRectDef {n : ℕ} (q : DSPiece n) : ℝ :=
  (#q.Y : ℝ) * weightedSideDef q.JA q.X + (#q.X : ℝ) * weightedSideDef q.JB q.Y

/-- Number of speaker rounds in subtree `u` starting from its own root speaker (`0` at leaves). -/
private def activeRounds {X Y Z : Type*} : Protocol X Y Z → ℕ
  | .output _ => 0
  | u@(.alice _ _ _) => PaperLib.CommunicationComplexity.roundsFrom true u
  | u@(.bob _ _ _) => PaperLib.CommunicationComplexity.roundsFrom false u

private theorem activeRounds_le_roundComplexity {X Y Z : Type*} (u : Protocol X Y Z) :
    activeRounds u ≤ roundComplexity u := by
  cases u with
  | output _ => simp [activeRounds]
  | alice _ _ _ => exact le_rfl
  | bob send u₀ u₁ =>
    change PaperLib.CommunicationComplexity.roundsFrom false (.bob send u₀ u₁) ≤
      PaperLib.CommunicationComplexity.roundsFrom true (.bob send u₀ u₁)
    simp only [PaperLib.CommunicationComplexity.roundsFrom]
    omega

private theorem activeRounds_le_depth {X Y Z : Type*} :
    ∀ (u : Protocol X Y Z), activeRounds u ≤ u.depth
  | .output _ => by simp [activeRounds]
  | .alice s u₀ u₁ => by
    have h0 := activeRounds_le_depth u₀
    have h1 := activeRounds_le_depth u₁
    have hrf : ∀ v : Protocol X Y Z,
        PaperLib.CommunicationComplexity.roundsFrom true v ≤ activeRounds v + 1 := by
      intro v
      cases v <;> simp [activeRounds, PaperLib.CommunicationComplexity.roundsFrom]
    have hv0 := hrf u₀
    have hv1 := hrf u₁
    simp only [activeRounds, PaperLib.CommunicationComplexity.roundsFrom, Protocol.depth_alice]
    omega
  | .bob s u₀ u₁ => by
    have h0 := activeRounds_le_depth u₀
    have h1 := activeRounds_le_depth u₁
    have hrf : ∀ v : Protocol X Y Z,
        PaperLib.CommunicationComplexity.roundsFrom false v ≤ activeRounds v + 1 := by
      intro v
      cases v <;> simp [activeRounds, PaperLib.CommunicationComplexity.roundsFrom]
    have hv0 := hrf u₀
    have hv1 := hrf u₁
    simp only [activeRounds, PaperLib.CommunicationComplexity.roundsFrom, Protocol.depth_bob]
    omega

private theorem activeRounds_alice_child_le {X Y Z : Type*} (send : X → Bool)
    (u₀ u₁ : Protocol X Y Z) (b : Bool) :
    activeRounds (cond b u₁ u₀) + (if !isAliceNode (cond b u₁ u₀) then 1 else 0) ≤
      activeRounds (.alice send u₀ u₁) := by
  cases b
  · cases u₀ <;> simp only [cond, isAliceNode_alice, isAliceNode_bob, isAliceNode_output,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      activeRounds, PaperLib.CommunicationComplexity.roundsFrom] <;> omega
  · cases u₁ <;> simp only [cond, isAliceNode_alice, isAliceNode_bob, isAliceNode_output,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      activeRounds, PaperLib.CommunicationComplexity.roundsFrom] <;> omega

private theorem activeRounds_bob_child_le {X Y Z : Type*} (send : Y → Bool)
    (u₀ u₁ : Protocol X Y Z) (b : Bool) :
    activeRounds (cond b u₁ u₀) + (if !isBobNode (cond b u₁ u₀) then 1 else 0) ≤
      activeRounds (.bob send u₀ u₁) := by
  cases b
  · cases u₀ <;> simp only [cond, isBobNode_alice, isBobNode_bob, isBobNode_output,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      activeRounds, PaperLib.CommunicationComplexity.roundsFrom] <;> omega
  · cases u₁ <;> simp only [cond, isBobNode_alice, isBobNode_bob, isBobNode_output,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      activeRounds, PaperLib.CommunicationComplexity.roundsFrom] <;> omega

/-- Round-aware subtree deficiency telescoping bound for any `γ ≤ 1` (`n ≥ 1`) and any subtree
`u`: separates the `(1 + (Real.log 2)⁻¹)` per-bit increment from the `activeRounds u` round-switch
increment. -/
private theorem dsSubtreePieces_deficiency_telescope_rounds {n : ℕ} [NeZero n] {γ : ℝ}
    (hγ : γ ≤ 1) :
    ∀ (u : Protocol (Func n) (Func n) Bool) (q₀ : DSPiece n),
      q₀.X.Nonempty → q₀.Y.Nonempty →
      (∃ αA : Func n, ∀ fA ∈ q₀.X, ∀ i ∉ q₀.JA, fA i = αA i) →
      (∃ αB : Func n, ∀ fB ∈ q₀.Y, ∀ i ∉ q₀.JB, fB i = αB i) →
      let L := dsSubtreePieces γ u q₀
      ((L.map fun q ↦
          weightedRectDef q +
            ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
              (((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(q₀.JBᶜ)) : ℕ) : ℝ))).sum) ≤
        weightedRectDef q₀ +
          ((1 + (Real.log 2)⁻¹) * (u.depth : ℝ) + (activeRounds u : ℝ)) *
            ((#q₀.X * #q₀.Y : ℕ) : ℝ) := by
  intro u
  have h1γ : 0 ≤ (1 - γ) * Real.logb 2 n :=
    mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr (NeZero.pos n)))
  have hconst_pos : 0 ≤ 1 + (Real.log 2)⁻¹ := by
    have := Real.log_pos one_lt_two; positivity
  induction u with
  | output out =>
    intro q₀ _ _ _ _
    simp only [Nat.cast_mul, dsSubtreePieces_output, List.map_cons, tsub_self, CharP.cast_eq_zero,
      mul_zero, add_zero, List.map_nil, List.sum_cons, List.sum_nil, Protocol.depth_output,
      zero_add, le_add_iff_nonneg_right]
    positivity
  | alice send u₀ u₁ ih₀ ih₁ =>
    intro q₀ hX hY hfixA hfixB
    dsimp only
    rw [dsSubtreePieces_alice, map_flatMap_sum, map_dsAliceChildren, map_sum_dsSideStep]
    set roundEnds : Bool → Bool := fun b ↦ !isAliceNode (cond b u₁ u₀)
    set Wf := q₀.X.filter fun f ↦ send f = false
    set Wt := q₀.X.filter fun f ↦ send f = true
    have hbranch_le : ∀ (b : Bool) (Wb : Finset (Func n)),
        Wb = (q₀.X.filter fun f ↦ send f = b) → Wb ⊆ q₀.X →
        (((dsBranchStep γ b (roundEnds b) q₀.ptr q₀.JA q₀.JB Wb).map fun s ↦
            ((if s.branch then dsSubtreePieces γ u₁ (dsAliceStepPiece roundEnds q₀ s)
              else dsSubtreePieces γ u₀ (dsAliceStepPiece roundEnds q₀ s)).map fun q ↦
              weightedRectDef q +
                ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                  (((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(q₀.JBᶜ)) : ℕ) : ℝ))).sum).sum) ≤
          (#q₀.Y : ℝ) * weightedSideDef q₀.JA Wb + (#Wb : ℝ) * weightedSideDef q₀.JB q₀.Y +
            ((1 + (Real.log 2)⁻¹) * ((Protocol.alice send u₀ u₁).depth : ℝ) +
              (activeRounds (Protocol.alice send u₀ u₁) : ℝ) - 1) *
              ((#Wb : ℝ) * (#q₀.Y : ℝ)) := by
      intro b Wb hb_eq hWbX
      set Lb := dsBranchStep γ b (roundEnds b) q₀.ptr q₀.JA q₀.JB Wb
      let childPiece (s : SideStepPiece n) : DSPiece n := dsAliceStepPiece roundEnds q₀ s
      have hS := dsSideStep_isSidePartition γ send roundEnds q₀.ptr q₀.JA q₀.JB q₀.X
      have hmem_S : ∀ s ∈ Lb, s ∈ dsSideStep γ send roundEnds q₀.ptr q₀.JA q₀.JB q₀.X := by
        intro s hs
        dsimp only [Lb] at hs
        rw [hb_eq] at hs
        change s ∈ dsBranchStep γ false (roundEnds false) q₀.ptr q₀.JA q₀.JB
              (q₀.X.filter fun f ↦ send f = false) ++
            dsBranchStep γ true (roundEnds true) q₀.ptr q₀.JA q₀.JB
              (q₀.X.filter fun f ↦ send f = true)
        cases b
        · exact List.mem_append_left _ hs
        · exact List.mem_append_right _ hs
      have hpt : ∀ s ∈ Lb,
          (((if s.branch then dsSubtreePieces γ u₁ (childPiece s)
             else dsSubtreePieces γ u₀ (childPiece s)).map fun q ↦
              weightedRectDef q +
                ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                  (((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(q₀.JBᶜ)) : ℕ) : ℝ))).sum) ≤
            weightedRectDef (childPiece s) +
              (#s.part * #q₀.Y : ℝ) *
                ((1 - γ) * Real.logb 2 n * ((#q₀.JA - #s.active : ℕ) : ℝ)) +
              ((1 + (Real.log 2)⁻¹) * ((max u₀.depth u₁.depth : ℕ) : ℝ) +
                (activeRounds (cond b u₁ u₀) : ℝ)) * (#s.part * #q₀.Y : ℝ) := by
        intro s hs
        have hs_eq_b : s.branch = b := dsBranchStep_branch_eq γ b (roundEnds b) _ _ _ Wb s hs
        have hs_in := hmem_S s hs
        have hsX := hS.part_nonempty s hs_in
        have hs_act := hS.active_subset s hs_in
        have hs_fix := dsSideStep_fixed_preserved γ send roundEnds q₀.ptr q₀.JA q₀.JB q₀.X
          hfixA s hs_in
        let u_child := cond b u₁ u₀
        have hd_le : (u_child.depth : ℝ) ≤ (max u₀.depth u₁.depth : ℕ) := by
          cases b <;> simp [u_child]
        have hih : (((dsSubtreePieces γ u_child (childPiece s)).map fun q ↦
              weightedRectDef q +
                ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                  (((#(q.JAᶜ) + #(q.JBᶜ)) -
                    (#((childPiece s).JAᶜ) + #((childPiece s).JBᶜ)) : ℕ) : ℝ))).sum) ≤
            weightedRectDef (childPiece s) +
              ((1 + (Real.log 2)⁻¹) * (u_child.depth : ℝ) + (activeRounds u_child : ℝ)) *
                ((#(childPiece s).X * #(childPiece s).Y : ℕ) : ℝ) := by
          cases b
          · simpa [u_child] using ih₀ (childPiece s) hsX hY hs_fix hfixB
          · simpa [u_child] using ih₁ (childPiece s) hsX hY hs_fix hfixB
        have hp_sub := dsSubtreePieces_partition γ u_child (childPiece s) hsX hY
        have hsplit_term : ∀ q ∈ dsSubtreePieces γ u_child (childPiece s),
            (((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(q₀.JBᶜ)) : ℕ) : ℝ) =
              (((#(q.JAᶜ) + #(q.JBᶜ)) -
                (#((childPiece s).JAᶜ) + #((childPiece s).JBᶜ)) : ℕ) : ℝ) +
                ((#q₀.JA - #s.active : ℕ) : ℝ) := by
          intro q hq
          have hqJA : q.JA ⊆ s.active := (hp_sub.1 q hq).2.2.2.2.1
          have hqJB : q.JB ⊆ q₀.JB := (hp_sub.1 q hq).2.2.2.2.2.1
          have hc1 := Finset.card_add_card_compl q.JA
          have hc2 := Finset.card_add_card_compl s.active
          have hc3 := Finset.card_add_card_compl q₀.JA
          have hc4 := Finset.card_add_card_compl q.JB
          have hc5 := Finset.card_add_card_compl q₀.JB
          have hle1 := Finset.card_le_card hqJA
          have hle2 := Finset.card_le_card hs_act
          have hle3 := Finset.card_le_card hqJB
          dsimp only [childPiece]
          rw [dsAliceStepPiece_JA, dsAliceStepPiece_JB]
          have hnat : ((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(q₀.JBᶜ))) =
              ((#(q.JAᶜ) + #(q.JBᶜ)) - (#(s.activeᶜ) + #(q₀.JBᶜ))) +
                (#q₀.JA - #s.active) := by omega
          exact_mod_cast hnat
        have hsum_eq : (((dsSubtreePieces γ u_child (childPiece s)).map fun q ↦
              weightedRectDef q +
                ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                  (((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(q₀.JBᶜ)) : ℕ) : ℝ))).sum) =
            (((dsSubtreePieces γ u_child (childPiece s)).map fun q ↦
              weightedRectDef q +
                ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                  (((#(q.JAᶜ) + #(q.JBᶜ)) -
                    (#((childPiece s).JAᶜ) + #((childPiece s).JBᶜ)) : ℕ) : ℝ))).sum) +
            (#s.part * #q₀.Y : ℝ) *
              ((1 - γ) * Real.logb 2 n * ((#q₀.JA - #s.active : ℕ) : ℝ)) := by
          have hcongr : ((dsSubtreePieces γ u_child (childPiece s)).map fun q ↦
                weightedRectDef q +
                  ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                    (((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(q₀.JBᶜ)) : ℕ) : ℝ))) =
              ((dsSubtreePieces γ u_child (childPiece s)).map fun q ↦
                (weightedRectDef q +
                  ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                    (((#(q.JAᶜ) + #(q.JBᶜ)) -
                      (#((childPiece s).JAᶜ) + #((childPiece s).JBᶜ)) : ℕ) : ℝ))) +
                ((#q.X * #q.Y : ℕ) : ℝ) *
                  ((1 - γ) * Real.logb 2 n * ((#q₀.JA - #s.active : ℕ) : ℝ))) := by
            refine List.map_congr_left fun q hq ↦ ?_
            rw [hsplit_term q hq]; ring
          rw [hcongr]
          have hadd_sum : ∀ (M : List (DSPiece n)) (f : DSPiece n → ℝ) (w : DSPiece n → ℕ)
              (C : ℝ), (M.map fun a ↦ f a + (w a : ℝ) * C).sum =
                (M.map f).sum + ((M.map w).sum : ℝ) * C := by
            intro M f w C
            induction M with
            | nil => simp
            | cons a tl ihM => simp [ihM]; ring
          rw [hadd_sum (dsSubtreePieces γ u_child (childPiece s))
            (fun q : DSPiece n ↦ weightedRectDef q +
              ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                (((#(q.JAᶜ) + #(q.JBᶜ)) -
                  (#((childPiece s).JAᶜ) + #((childPiece s).JBᶜ)) : ℕ) : ℝ)))
            (fun q : DSPiece n ↦ #q.X * #q.Y)
            ((1 - γ) * Real.logb 2 n * ((#q₀.JA - #s.active : ℕ) : ℝ)), hp_sub.2.2.2]
          change _ + ((#(childPiece s).X * #(childPiece s).Y : ℕ) : ℝ) * _ = _
          rw [dsAliceStepPiece_X, dsAliceStepPiece_Y]; push_cast; rfl
        have hif_pull : (if s.branch = true then dsSubtreePieces γ u₁ (childPiece s)
            else dsSubtreePieces γ u₀ (childPiece s)) =
            dsSubtreePieces γ u_child (childPiece s) := by
          rw [hs_eq_b]; cases b <;> rfl
        rw [hif_pull, hsum_eq]
        have hd_mul : ((1 + (Real.log 2)⁻¹) * (u_child.depth : ℝ) + (activeRounds u_child : ℝ)) *
              ((#(childPiece s).X * #(childPiece s).Y : ℕ) : ℝ) ≤
            ((1 + (Real.log 2)⁻¹) * ((max u₀.depth u₁.depth : ℕ) : ℝ) +
              (activeRounds u_child : ℝ)) * (#s.part * #q₀.Y : ℝ) := by
          dsimp only [childPiece]
          rw [dsAliceStepPiece_X, dsAliceStepPiece_Y]
          simp only [Nat.cast_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [mul_le_mul_of_nonneg_left hd_le hconst_pos]
        linarith
      have hlist_le : ∀ M : List (SideStepPiece n),
          (∀ s ∈ M,
            (((if s.branch then dsSubtreePieces γ u₁ (childPiece s)
               else dsSubtreePieces γ u₀ (childPiece s)).map fun q ↦
                weightedRectDef q +
                  ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                    (((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(q₀.JBᶜ)) : ℕ) : ℝ))).sum) ≤
              weightedRectDef (childPiece s) +
                (#s.part * #q₀.Y : ℝ) *
                  ((1 - γ) * Real.logb 2 n * ((#q₀.JA - #s.active : ℕ) : ℝ)) +
                ((1 + (Real.log 2)⁻¹) * ((max u₀.depth u₁.depth : ℕ) : ℝ) +
                  (activeRounds (cond b u₁ u₀) : ℝ)) * (#s.part * #q₀.Y : ℝ)) →
          (M.map fun s ↦
              (((if s.branch then dsSubtreePieces γ u₁ (childPiece s)
                 else dsSubtreePieces γ u₀ (childPiece s)).map fun q ↦
                weightedRectDef q +
                  ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                    (((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(q₀.JBᶜ)) : ℕ) : ℝ))).sum)).sum ≤
            (M.map fun s ↦
              weightedRectDef (childPiece s) +
                (#s.part * #q₀.Y : ℝ) *
                  ((1 - γ) * Real.logb 2 n * ((#q₀.JA - #s.active : ℕ) : ℝ)) +
                ((1 + (Real.log 2)⁻¹) * ((max u₀.depth u₁.depth : ℕ) : ℝ) +
                  (activeRounds (cond b u₁ u₀) : ℝ)) * (#s.part * #q₀.Y : ℝ)).sum := by
        intro M hM
        induction M with
        | nil => simp
        | cons a tl ihM =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hM a List.mem_cons_self)
            (ihM fun s hs ↦ hM s (List.mem_cons_of_mem _ hs))
      have hmap_le := hlist_le Lb hpt
      have hsum_ident : (Lb.map fun s ↦
            weightedRectDef (childPiece s) +
              (#s.part * #q₀.Y : ℝ) *
                ((1 - γ) * Real.logb 2 n * ((#q₀.JA - #s.active : ℕ) : ℝ)) +
              ((1 + (Real.log 2)⁻¹) * ((max u₀.depth u₁.depth : ℕ) : ℝ) +
                (activeRounds (cond b u₁ u₀) : ℝ)) * (#s.part * #q₀.Y : ℝ)).sum =
          (#q₀.Y : ℝ) * ((Lb.map fun s ↦
            weightedSideDef s.active s.part +
              (#s.part : ℝ) * ((1 - γ) * Real.logb 2 n * ((#q₀.JA - #s.active : ℕ) : ℝ))).sum) +
          ((Lb.map fun s ↦ #s.part).sum : ℝ) * weightedSideDef q₀.JB q₀.Y +
          ((1 + (Real.log 2)⁻¹) * ((max u₀.depth u₁.depth : ℕ) : ℝ) +
            (activeRounds (cond b u₁ u₀) : ℝ)) *
            (((Lb.map fun s ↦ #s.part).sum : ℝ) * #q₀.Y) := by
        clear * -
        induction Lb with
        | nil => simp
        | cons a tl ihL =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add]
          rw [ihL]
          dsimp only [weightedRectDef, childPiece]
          rw [dsAliceStepPiece_X, dsAliceStepPiece_Y, dsAliceStepPiece_JA, dsAliceStepPiece_JB]
          ring
      have hside := dsBranchStep_deficiency_le γ b (roundEnds b) q₀.ptr q₀.JA q₀.JB Wb
        ⟨hfixA.choose, fun f hf ↦ hfixA.choose_spec f (hWbX hf)⟩
      have hside_Y := mul_le_mul_of_nonneg_left hside (Nat.cast_nonneg #q₀.Y)
      have hcard_Lb := dsBranchStep_sum_card γ b (roundEnds b) q₀.ptr q₀.JA q₀.JB Wb
      rw [hsum_ident, hcard_Lb] at hmap_le
      have hround_nat : activeRounds (cond b u₁ u₀) + (if roundEnds b then 1 else 0) ≤
          activeRounds (.alice send u₀ u₁) :=
        activeRounds_alice_child_le send u₀ u₁ b
      have hround_real : (activeRounds (cond b u₁ u₀) : ℝ) +
          (if roundEnds b then (1 : ℝ) else 0) ≤
          (activeRounds (.alice send u₀ u₁) : ℝ) := by
        have hcast_ite : ((if roundEnds b then (1 : ℕ) else 0 : ℕ) : ℝ) =
            if roundEnds b then (1 : ℝ) else 0 := by
          split_ifs <;> norm_num
        rw [← hcast_ite]
        exact_mod_cast hround_nat
      have hmul_round := mul_le_mul_of_nonneg_right hround_real
        (mul_nonneg (Nat.cast_nonneg #Wb) (Nat.cast_nonneg #q₀.Y))
      have hrhs_ident : (#q₀.Y : ℝ) * (weightedSideDef q₀.JA Wb +
            ((if roundEnds b then (1 : ℝ) else 0) + (Real.log 2)⁻¹) * (#Wb : ℝ)) +
          (#Wb : ℝ) * weightedSideDef q₀.JB q₀.Y +
          ((1 + (Real.log 2)⁻¹) * ((max u₀.depth u₁.depth : ℕ) : ℝ) +
            (activeRounds (cond b u₁ u₀) : ℝ)) * ((#Wb : ℝ) * (#q₀.Y : ℝ)) =
          (#q₀.Y : ℝ) * weightedSideDef q₀.JA Wb + (#Wb : ℝ) * weightedSideDef q₀.JB q₀.Y +
            ((1 + (Real.log 2)⁻¹) * ((Protocol.alice send u₀ u₁).depth : ℝ) +
              ((activeRounds (cond b u₁ u₀) : ℝ) +
                (if roundEnds b then (1 : ℝ) else 0)) - 1) *
              ((#Wb : ℝ) * (#q₀.Y : ℝ)) := by
        simp only [Protocol.depth_alice, Nat.cast_add, Nat.cast_one]
        ring
      linarith [hmap_le, hside_Y, hmul_round, hrhs_ident]
    have hf := hbranch_le false Wf rfl (Finset.filter_subset _ _)
    have ht := hbranch_le true Wt rfl (Finset.filter_subset _ _)
    have hcard : #Wf + #Wt = #q₀.X := by
      have hc := Finset.card_filter_add_card_filter_not (s := q₀.X) (p := fun f ↦ send f = true)
      simpa [Wf, Wt, Bool.not_eq_true, add_comm] using hc
    have hbin := weightedSideDef_binary_split_le q₀.JA hcard
    have hbin_Y := mul_le_mul_of_nonneg_left hbin (Nat.cast_nonneg #q₀.Y)
    have hcast : (#Wf : ℝ) + #Wt = #q₀.X := by exact_mod_cast hcard
    have hfinal : (#q₀.Y : ℝ) * (weightedSideDef q₀.JA Wf + weightedSideDef q₀.JA Wt) +
        ((#Wf : ℝ) + #Wt) * weightedSideDef q₀.JB q₀.Y +
        ((1 + (Real.log 2)⁻¹) * ((Protocol.alice send u₀ u₁).depth : ℝ) +
          (activeRounds (Protocol.alice send u₀ u₁) : ℝ) - 1) *
          (((#Wf : ℝ) + #Wt) * (#q₀.Y : ℝ)) ≤
        weightedRectDef q₀ +
          ((1 + (Real.log 2)⁻¹) * ((Protocol.alice send u₀ u₁).depth : ℝ) +
            (activeRounds (Protocol.alice send u₀ u₁) : ℝ)) *
            ((#q₀.X * #q₀.Y : ℕ) : ℝ) := by
      rw [hcast]
      simp only [weightedRectDef, Nat.cast_mul]
      linarith
    linarith
  | bob send u₀ u₁ ih₀ ih₁ =>
    intro q₀ hX hY hfixA hfixB
    dsimp only
    rw [dsSubtreePieces_bob, map_flatMap_sum, map_dsBobChildren, map_sum_dsSideStep]
    set roundEnds : Bool → Bool := fun b ↦ !isBobNode (cond b u₁ u₀)
    set Wf := q₀.Y.filter fun f ↦ send f = false
    set Wt := q₀.Y.filter fun f ↦ send f = true
    have hbranch_le : ∀ (b : Bool) (Wb : Finset (Func n)),
        Wb = (q₀.Y.filter fun f ↦ send f = b) → Wb ⊆ q₀.Y →
        (((dsBranchStep γ b (roundEnds b) q₀.ptr q₀.JB q₀.JA Wb).map fun s ↦
            ((if s.branch then dsSubtreePieces γ u₁ (dsBobStepPiece roundEnds q₀ s)
              else dsSubtreePieces γ u₀ (dsBobStepPiece roundEnds q₀ s)).map fun q ↦
              weightedRectDef q +
                ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                  (((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(q₀.JBᶜ)) : ℕ) : ℝ))).sum).sum) ≤
          (#Wb : ℝ) * weightedSideDef q₀.JA q₀.X + (#q₀.X : ℝ) * weightedSideDef q₀.JB Wb +
            ((1 + (Real.log 2)⁻¹) * ((Protocol.bob send u₀ u₁).depth : ℝ) +
              (activeRounds (Protocol.bob send u₀ u₁) : ℝ) - 1) *
              ((#q₀.X : ℝ) * (#Wb : ℝ)) := by
      intro b Wb hb_eq hWbY
      set Lb := dsBranchStep γ b (roundEnds b) q₀.ptr q₀.JB q₀.JA Wb
      let childPiece (s : SideStepPiece n) : DSPiece n := dsBobStepPiece roundEnds q₀ s
      have hS := dsSideStep_isSidePartition γ send roundEnds q₀.ptr q₀.JB q₀.JA q₀.Y
      have hmem_S : ∀ s ∈ Lb, s ∈ dsSideStep γ send roundEnds q₀.ptr q₀.JB q₀.JA q₀.Y := by
        intro s hs
        dsimp only [Lb] at hs
        rw [hb_eq] at hs
        change s ∈ dsBranchStep γ false (roundEnds false) q₀.ptr q₀.JB q₀.JA
              (q₀.Y.filter fun f ↦ send f = false) ++
            dsBranchStep γ true (roundEnds true) q₀.ptr q₀.JB q₀.JA
              (q₀.Y.filter fun f ↦ send f = true)
        cases b
        · exact List.mem_append_left _ hs
        · exact List.mem_append_right _ hs
      have hpt : ∀ s ∈ Lb,
          (((if s.branch then dsSubtreePieces γ u₁ (childPiece s)
             else dsSubtreePieces γ u₀ (childPiece s)).map fun q ↦
              weightedRectDef q +
                ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                  (((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(q₀.JBᶜ)) : ℕ) : ℝ))).sum) ≤
            weightedRectDef (childPiece s) +
              (#q₀.X * #s.part : ℝ) *
                ((1 - γ) * Real.logb 2 n * ((#q₀.JB - #s.active : ℕ) : ℝ)) +
              ((1 + (Real.log 2)⁻¹) * ((max u₀.depth u₁.depth : ℕ) : ℝ) +
                (activeRounds (cond b u₁ u₀) : ℝ)) * (#q₀.X * #s.part : ℝ) := by
        intro s hs
        have hs_eq_b : s.branch = b := dsBranchStep_branch_eq γ b (roundEnds b) _ _ _ Wb s hs
        have hs_in := hmem_S s hs
        have hsY := hS.part_nonempty s hs_in
        have hs_act := hS.active_subset s hs_in
        have hs_fix := dsSideStep_fixed_preserved γ send roundEnds q₀.ptr q₀.JB q₀.JA q₀.Y
          hfixB s hs_in
        let u_child := cond b u₁ u₀
        have hd_le : (u_child.depth : ℝ) ≤ (max u₀.depth u₁.depth : ℕ) := by
          cases b <;> simp [u_child]
        have hih : (((dsSubtreePieces γ u_child (childPiece s)).map fun q ↦
              weightedRectDef q +
                ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                  (((#(q.JAᶜ) + #(q.JBᶜ)) -
                    (#((childPiece s).JAᶜ) + #((childPiece s).JBᶜ)) : ℕ) : ℝ))).sum) ≤
            weightedRectDef (childPiece s) +
              ((1 + (Real.log 2)⁻¹) * (u_child.depth : ℝ) + (activeRounds u_child : ℝ)) *
                ((#(childPiece s).X * #(childPiece s).Y : ℕ) : ℝ) := by
          cases b
          · simpa [u_child] using ih₀ (childPiece s) hX hsY hfixA hs_fix
          · simpa [u_child] using ih₁ (childPiece s) hX hsY hfixA hs_fix
        have hp_sub := dsSubtreePieces_partition γ u_child (childPiece s) hX hsY
        have hsplit_term : ∀ q ∈ dsSubtreePieces γ u_child (childPiece s),
            (((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(q₀.JBᶜ)) : ℕ) : ℝ) =
              (((#(q.JAᶜ) + #(q.JBᶜ)) -
                (#((childPiece s).JAᶜ) + #((childPiece s).JBᶜ)) : ℕ) : ℝ) +
                ((#q₀.JB - #s.active : ℕ) : ℝ) := by
          intro q hq
          have hqJA : q.JA ⊆ q₀.JA := (hp_sub.1 q hq).2.2.2.2.1
          have hqJB : q.JB ⊆ s.active := (hp_sub.1 q hq).2.2.2.2.2.1
          have hc1 := Finset.card_add_card_compl q.JA
          have hc2 := Finset.card_add_card_compl q₀.JA
          have hc3 := Finset.card_add_card_compl q.JB
          have hc4 := Finset.card_add_card_compl s.active
          have hc5 := Finset.card_add_card_compl q₀.JB
          have hle1 := Finset.card_le_card hqJA
          have hle2 := Finset.card_le_card hqJB
          have hle3 := Finset.card_le_card hs_act
          dsimp only [childPiece]
          rw [dsBobStepPiece_JA, dsBobStepPiece_JB]
          have hnat : ((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(q₀.JBᶜ))) =
              ((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(s.activeᶜ))) +
                (#q₀.JB - #s.active) := by omega
          exact_mod_cast hnat
        have hsum_eq : (((dsSubtreePieces γ u_child (childPiece s)).map fun q ↦
              weightedRectDef q +
                ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                  (((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(q₀.JBᶜ)) : ℕ) : ℝ))).sum) =
            (((dsSubtreePieces γ u_child (childPiece s)).map fun q ↦
              weightedRectDef q +
                ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                  (((#(q.JAᶜ) + #(q.JBᶜ)) -
                    (#((childPiece s).JAᶜ) + #((childPiece s).JBᶜ)) : ℕ) : ℝ))).sum) +
            (#q₀.X * #s.part : ℝ) *
              ((1 - γ) * Real.logb 2 n * ((#q₀.JB - #s.active : ℕ) : ℝ)) := by
          have hcongr : ((dsSubtreePieces γ u_child (childPiece s)).map fun q ↦
                weightedRectDef q +
                  ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                    (((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(q₀.JBᶜ)) : ℕ) : ℝ))) =
              ((dsSubtreePieces γ u_child (childPiece s)).map fun q ↦
                (weightedRectDef q +
                  ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                    (((#(q.JAᶜ) + #(q.JBᶜ)) -
                      (#((childPiece s).JAᶜ) + #((childPiece s).JBᶜ)) : ℕ) : ℝ))) +
                ((#q.X * #q.Y : ℕ) : ℝ) *
                  ((1 - γ) * Real.logb 2 n * ((#q₀.JB - #s.active : ℕ) : ℝ))) := by
            refine List.map_congr_left fun q hq ↦ ?_
            rw [hsplit_term q hq]; ring
          rw [hcongr]
          have hadd_sum : ∀ (M : List (DSPiece n)) (f : DSPiece n → ℝ) (w : DSPiece n → ℕ)
              (C : ℝ), (M.map fun a ↦ f a + (w a : ℝ) * C).sum =
                (M.map f).sum + ((M.map w).sum : ℝ) * C := by
            intro M f w C
            induction M with
            | nil => simp
            | cons a tl ihM => simp [ihM]; ring
          rw [hadd_sum (dsSubtreePieces γ u_child (childPiece s))
            (fun q : DSPiece n ↦ weightedRectDef q +
              ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                (((#(q.JAᶜ) + #(q.JBᶜ)) -
                  (#((childPiece s).JAᶜ) + #((childPiece s).JBᶜ)) : ℕ) : ℝ)))
            (fun q : DSPiece n ↦ #q.X * #q.Y)
            ((1 - γ) * Real.logb 2 n * ((#q₀.JB - #s.active : ℕ) : ℝ)), hp_sub.2.2.2]
          change _ + ((#(childPiece s).X * #(childPiece s).Y : ℕ) : ℝ) * _ = _
          rw [dsBobStepPiece_X, dsBobStepPiece_Y]; push_cast; rfl
        have hif_pull : (if s.branch = true then dsSubtreePieces γ u₁ (childPiece s)
            else dsSubtreePieces γ u₀ (childPiece s)) =
            dsSubtreePieces γ u_child (childPiece s) := by
          rw [hs_eq_b]; cases b <;> rfl
        rw [hif_pull, hsum_eq]
        have hd_mul : ((1 + (Real.log 2)⁻¹) * (u_child.depth : ℝ) + (activeRounds u_child : ℝ)) *
              ((#(childPiece s).X * #(childPiece s).Y : ℕ) : ℝ) ≤
            ((1 + (Real.log 2)⁻¹) * ((max u₀.depth u₁.depth : ℕ) : ℝ) +
              (activeRounds u_child : ℝ)) * (#q₀.X * #s.part : ℝ) := by
          dsimp only [childPiece]
          rw [dsBobStepPiece_X, dsBobStepPiece_Y]
          simp only [Nat.cast_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [mul_le_mul_of_nonneg_left hd_le hconst_pos]
        linarith
      have hlist_le : ∀ M : List (SideStepPiece n),
          (∀ s ∈ M,
            (((if s.branch then dsSubtreePieces γ u₁ (childPiece s)
               else dsSubtreePieces γ u₀ (childPiece s)).map fun q ↦
                weightedRectDef q +
                  ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                    (((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(q₀.JBᶜ)) : ℕ) : ℝ))).sum) ≤
              weightedRectDef (childPiece s) +
                (#q₀.X * #s.part : ℝ) *
                  ((1 - γ) * Real.logb 2 n * ((#q₀.JB - #s.active : ℕ) : ℝ)) +
                ((1 + (Real.log 2)⁻¹) * ((max u₀.depth u₁.depth : ℕ) : ℝ) +
                  (activeRounds (cond b u₁ u₀) : ℝ)) * (#q₀.X * #s.part : ℝ)) →
          (M.map fun s ↦
              (((if s.branch then dsSubtreePieces γ u₁ (childPiece s)
                 else dsSubtreePieces γ u₀ (childPiece s)).map fun q ↦
                weightedRectDef q +
                  ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
                    (((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(q₀.JBᶜ)) : ℕ) : ℝ))).sum)).sum ≤
            (M.map fun s ↦
              weightedRectDef (childPiece s) +
                (#q₀.X * #s.part : ℝ) *
                  ((1 - γ) * Real.logb 2 n * ((#q₀.JB - #s.active : ℕ) : ℝ)) +
                ((1 + (Real.log 2)⁻¹) * ((max u₀.depth u₁.depth : ℕ) : ℝ) +
                  (activeRounds (cond b u₁ u₀) : ℝ)) * (#q₀.X * #s.part : ℝ)).sum := by
        intro M hM
        induction M with
        | nil => simp
        | cons a tl ihM =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hM a List.mem_cons_self)
            (ihM fun s hs ↦ hM s (List.mem_cons_of_mem _ hs))
      have hmap_le := hlist_le Lb hpt
      have hsum_ident : (Lb.map fun s ↦
            weightedRectDef (childPiece s) +
              (#q₀.X * #s.part : ℝ) *
                ((1 - γ) * Real.logb 2 n * ((#q₀.JB - #s.active : ℕ) : ℝ)) +
              ((1 + (Real.log 2)⁻¹) * ((max u₀.depth u₁.depth : ℕ) : ℝ) +
                (activeRounds (cond b u₁ u₀) : ℝ)) * (#q₀.X * #s.part : ℝ)).sum =
          ((Lb.map fun s ↦ #s.part).sum : ℝ) * weightedSideDef q₀.JA q₀.X +
          (#q₀.X : ℝ) * ((Lb.map fun s ↦
            weightedSideDef s.active s.part +
              (#s.part : ℝ) * ((1 - γ) * Real.logb 2 n * ((#q₀.JB - #s.active : ℕ) : ℝ))).sum) +
          ((1 + (Real.log 2)⁻¹) * ((max u₀.depth u₁.depth : ℕ) : ℝ) +
            (activeRounds (cond b u₁ u₀) : ℝ)) *
            (#q₀.X * ((Lb.map fun s ↦ #s.part).sum : ℝ)) := by
        clear * -
        induction Lb with
        | nil => simp
        | cons a tl ihL =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add]
          rw [ihL]
          dsimp only [weightedRectDef, childPiece]
          rw [dsBobStepPiece_X, dsBobStepPiece_Y, dsBobStepPiece_JA, dsBobStepPiece_JB]
          ring
      have hside := dsBranchStep_deficiency_le γ b (roundEnds b) q₀.ptr q₀.JB q₀.JA Wb
        ⟨hfixB.choose, fun f hf ↦ hfixB.choose_spec f (hWbY hf)⟩
      have hside_X := mul_le_mul_of_nonneg_left hside (Nat.cast_nonneg #q₀.X)
      have hcard_Lb := dsBranchStep_sum_card γ b (roundEnds b) q₀.ptr q₀.JB q₀.JA Wb
      rw [hsum_ident, hcard_Lb] at hmap_le
      have hround_nat : activeRounds (cond b u₁ u₀) + (if roundEnds b then 1 else 0) ≤
          activeRounds (.bob send u₀ u₁) :=
        activeRounds_bob_child_le send u₀ u₁ b
      have hround_real : (activeRounds (cond b u₁ u₀) : ℝ) +
          (if roundEnds b then (1 : ℝ) else 0) ≤
          (activeRounds (.bob send u₀ u₁) : ℝ) := by
        have hcast_ite : ((if roundEnds b then (1 : ℕ) else 0 : ℕ) : ℝ) =
            if roundEnds b then (1 : ℝ) else 0 := by
          split_ifs <;> norm_num
        rw [← hcast_ite]
        exact_mod_cast hround_nat
      have hmul_round := mul_le_mul_of_nonneg_right hround_real
        (mul_nonneg (Nat.cast_nonneg #q₀.X) (Nat.cast_nonneg #Wb))
      have hrhs_ident : (#Wb : ℝ) * weightedSideDef q₀.JA q₀.X +
          (#q₀.X : ℝ) * (weightedSideDef q₀.JB Wb +
            ((if roundEnds b then (1 : ℝ) else 0) + (Real.log 2)⁻¹) * (#Wb : ℝ)) +
          ((1 + (Real.log 2)⁻¹) * ((max u₀.depth u₁.depth : ℕ) : ℝ) +
            (activeRounds (cond b u₁ u₀) : ℝ)) * ((#q₀.X : ℝ) * (#Wb : ℝ)) =
          (#Wb : ℝ) * weightedSideDef q₀.JA q₀.X + (#q₀.X : ℝ) * weightedSideDef q₀.JB Wb +
            ((1 + (Real.log 2)⁻¹) * ((Protocol.bob send u₀ u₁).depth : ℝ) +
              ((activeRounds (cond b u₁ u₀) : ℝ) +
                (if roundEnds b then (1 : ℝ) else 0)) - 1) *
              ((#q₀.X : ℝ) * (#Wb : ℝ)) := by
        simp only [Protocol.depth_bob, Nat.cast_add, Nat.cast_one]
        ring
      linarith [hmap_le, hside_X, hmul_round, hrhs_ident]
    have hf := hbranch_le false Wf rfl (Finset.filter_subset _ _)
    have ht := hbranch_le true Wt rfl (Finset.filter_subset _ _)
    have hcard : #Wf + #Wt = #q₀.Y := by
      have hc := Finset.card_filter_add_card_filter_not (s := q₀.Y) (p := fun f ↦ send f = true)
      simpa [Wf, Wt, Bool.not_eq_true, add_comm] using hc
    have hbin := weightedSideDef_binary_split_le q₀.JB hcard
    have hbin_X := mul_le_mul_of_nonneg_left hbin (Nat.cast_nonneg #q₀.X)
    have hcast : (#Wf : ℝ) + #Wt = #q₀.Y := by exact_mod_cast hcard
    have hfinal : ((#Wf : ℝ) + #Wt) * weightedSideDef q₀.JA q₀.X +
        (#q₀.X : ℝ) * (weightedSideDef q₀.JB Wf + weightedSideDef q₀.JB Wt) +
        ((1 + (Real.log 2)⁻¹) * ((Protocol.bob send u₀ u₁).depth : ℝ) +
          (activeRounds (Protocol.bob send u₀ u₁) : ℝ) - 1) *
          ((#q₀.X : ℝ) * ((#Wf : ℝ) + #Wt)) ≤
        weightedRectDef q₀ +
          ((1 + (Real.log 2)⁻¹) * ((Protocol.bob send u₀ u₁).depth : ℝ) +
            (activeRounds (Protocol.bob send u₀ u₁) : ℝ)) *
            ((#q₀.X * #q₀.Y : ℕ) : ℝ) := by
      rw [hcast]
      simp only [weightedRectDef, Nat.cast_mul]
      linarith
    linarith

/-- Subtree deficiency telescoping bound for any `γ ≤ 1` (`n ≥ 1`) and any subtree `u`. -/
theorem dsSubtreePieces_deficiency_telescope {n : ℕ} [NeZero n] {γ : ℝ} (hγ : γ ≤ 1) :
    ∀ (u : Protocol (Func n) (Func n) Bool) (q₀ : DSPiece n),
      q₀.X.Nonempty → q₀.Y.Nonempty →
      (∃ αA : Func n, ∀ fA ∈ q₀.X, ∀ i ∉ q₀.JA, fA i = αA i) →
      (∃ αB : Func n, ∀ fB ∈ q₀.Y, ∀ i ∉ q₀.JB, fB i = αB i) →
      let L := dsSubtreePieces γ u q₀
      ((L.map fun q ↦
          weightedRectDef q +
            ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
              (((#(q.JAᶜ) + #(q.JBᶜ)) - (#(q₀.JAᶜ) + #(q₀.JBᶜ)) : ℕ) : ℝ))).sum) ≤
        weightedRectDef q₀ +
          (2 + (Real.log 2)⁻¹) * (u.depth : ℝ) * ((#q₀.X * #q₀.Y : ℕ) : ℝ) := by
  intro u q₀ hX hY hA hB
  have htel := dsSubtreePieces_deficiency_telescope_rounds hγ u q₀ hX hY hA hB
  have har : (activeRounds u : ℝ) ≤ (u.depth : ℝ) := by
    exact_mod_cast activeRounds_le_depth u
  have hmul : ((1 + (Real.log 2)⁻¹) * (u.depth : ℝ) + (activeRounds u : ℝ)) *
        ((#q₀.X * #q₀.Y : ℕ) : ℝ) ≤
      (2 + (Real.log 2)⁻¹) * (u.depth : ℝ) * ((#q₀.X * #q₀.Y : ℕ) : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    linarith
  exact htel.trans (by linarith)

/-- Nonnegativity of `weightedRectDef` along `dsSubtreePieces`. -/
private theorem dsSubtreePieces_weightedRectDef_nonneg {n : ℕ} [NeZero n] (γ : ℝ) :
    ∀ (u : Protocol (Func n) (Func n) Bool) (q₀ : DSPiece n),
      (∃ αA : Func n, ∀ fA ∈ q₀.X, ∀ i ∉ q₀.JA, fA i = αA i) →
      (∃ αB : Func n, ∀ fB ∈ q₀.Y, ∀ i ∉ q₀.JB, fB i = αB i) →
      ∀ q ∈ dsSubtreePieces γ u q₀, 0 ≤ weightedRectDef q := by
  intro u
  induction u with
  | output out =>
    intro q₀ hA hB q hq
    simp only [dsSubtreePieces_output, List.mem_singleton] at hq
    rw [hq]
    exact add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (weightedSideDef_nonneg q₀.JA q₀.X hA))
      (mul_nonneg (Nat.cast_nonneg _) (weightedSideDef_nonneg q₀.JB q₀.Y hB))
  | alice send u₀ u₁ ih₀ ih₁ =>
    intro q₀ hA hB q hq
    rw [dsSubtreePieces_alice] at hq
    obtain ⟨bq, hbq, hq_sub⟩ := List.mem_flatMap.mp hq
    rw [mem_dsAliceChildren] at hbq
    obtain ⟨s, hs, rfl⟩ := hbq
    have hs_fix := dsSideStep_fixed_preserved γ send _ q₀.ptr q₀.JA q₀.JB q₀.X hA s hs
    let q₁ : DSPiece n := dsAliceStepPiece (fun b ↦ !isAliceNode (cond b u₁ u₀)) q₀ s
    have hq_mem : q ∈ (if s.branch then dsSubtreePieces γ u₁ q₁
        else dsSubtreePieces γ u₀ q₁) := hq_sub
    cases hb : s.branch
    · rw [hb] at hq_mem
      exact ih₀ q₁ hs_fix hB q hq_mem
    · rw [hb] at hq_mem
      exact ih₁ q₁ hs_fix hB q hq_mem
  | bob send u₀ u₁ ih₀ ih₁ =>
    intro q₀ hA hB q hq
    rw [dsSubtreePieces_bob] at hq
    obtain ⟨bq, hbq, hq_sub⟩ := List.mem_flatMap.mp hq
    rw [mem_dsBobChildren] at hbq
    obtain ⟨s, hs, rfl⟩ := hbq
    have hs_fix := dsSideStep_fixed_preserved γ send _ q₀.ptr q₀.JB q₀.JA q₀.Y hB s hs
    let q₁ : DSPiece n := dsBobStepPiece (fun b ↦ !isBobNode (cond b u₁ u₀)) q₀ s
    have hq_mem : q ∈ (if s.branch then dsSubtreePieces γ u₁ q₁
        else dsSubtreePieces γ u₀ q₁) := hq_sub
    cases hb : s.branch
    · rw [hb] at hq_mem
      exact ih₀ q₁ hA hs_fix q hq_mem
    · rw [hb] at hq_mem
      exact ih₁ q₁ hA hs_fix q hq_mem

/-- **Round-aware Lemma 3.6 (`lem:fixed:size`, `Proof.tex:241-247, 315-324`)**: for every `n ≥ 2`,
`γ < 1`, and deterministic protocol `Π`,
`avgFixedSize γ Π ≤ ((1 + (Real.log 2)⁻¹) * commComplexity Π + roundComplexity Π) /`
`((1 - γ) * Real.logb 2 n)`. -/
theorem lem_fixed_size_rounds {n : ℕ} [NeZero n] (hn : 2 ≤ n) {γ : ℝ} (hγ : γ < 1)
    (prot : Protocol (Func n) (Func n) Bool) :
    avgFixedSize γ prot ≤
      ((1 + (Real.log 2)⁻¹) * (commComplexity prot : ℝ) + (roundComplexity prot : ℝ)) /
        ((1 - γ) * Real.logb 2 n) := by
  have htel := dsSubtreePieces_deficiency_telescope_rounds hγ.le prot (dsInitPiece n)
    Finset.univ_nonempty Finset.univ_nonempty
    ⟨fun _ ↦ 0, fun _ _ _ hi ↦ absurd (Finset.mem_univ _) hi⟩
    ⟨fun _ ↦ 0, fun _ _ _ hi ↦ absurd (Finset.mem_univ _) hi⟩
  have hinit_def : weightedRectDef (dsInitPiece n) = 0 := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hside0 : weightedSideDef (Finset.univ : Finset (Fin n))
        (Finset.univ : Finset (Func n)) = 0 := by
      dsimp only [weightedSideDef]
      simp only [Finset.univ_nonempty, ↓reduceIte, Finset.card_univ, Fintype.card_fin,
        card_func, Nat.cast_pow, ← Real.rpow_natCast,
        Real.logb_rpow_eq_mul_logb_of_pos hn_pos, sub_self, mul_zero]
    simp [weightedRectDef, hside0]
  have hinit_compl : #((dsInitPiece n).JAᶜ) + #((dsInitPiece n).JBᶜ) = 0 := by
    simp
  have hinit_card : ((#(dsInitPiece n).X * #(dsInitPiece n).Y : ℕ) : ℝ) =
      (n : ℝ) ^ (2 * n) := by
    simp [two_mul, pow_add]
  change _ at htel
  rw [hinit_def, zero_add, hinit_compl, hinit_card] at htel
  set L := dsPieces γ prot
  have hnonneg_rect : ∀ q ∈ L, 0 ≤ weightedRectDef q :=
    dsSubtreePieces_weightedRectDef_nonneg γ prot (dsInitPiece n)
      ⟨fun _ ↦ 0, fun _ _ _ hi ↦ absurd (Finset.mem_univ _) hi⟩
      ⟨fun _ ↦ 0, fun _ _ _ hi ↦ absurd (Finset.mem_univ _) hi⟩
  have hsum_drop : ((1 - γ) * Real.logb 2 n) *
      ((L.map fun q ↦ ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum) ≤
      (L.map fun q ↦
        weightedRectDef q +
          ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
            (((#(q.JAᶜ) + #(q.JBᶜ)) - 0 : ℕ) : ℝ))).sum := by
    simp only [Nat.sub_zero]
    have hdrop : ∀ M : List (DSPiece n),
        (∀ q ∈ M, 0 ≤ weightedRectDef q) →
        ((1 - γ) * Real.logb 2 n) *
          ((M.map fun q ↦ ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum) ≤
        (M.map fun q ↦
          weightedRectDef q +
            ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
              ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ))).sum := by
      intro M hM
      induction M with
      | nil => simp
      | cons a tl ihM =>
        simp only [List.map_cons, List.sum_cons]
        rw [mul_add]
        have ha := hM a List.mem_cons_self
        have htl := ihM fun q hq ↦ hM q (List.mem_cons_of_mem _ hq)
        have hcomm : ((1 - γ) * Real.logb 2 n) *
            (((#a.X * #a.Y : ℕ) : ℝ) * ((#(a.JAᶜ) + #(a.JBᶜ) : ℕ) : ℝ)) =
            ((#a.X * #a.Y : ℕ) : ℝ) *
              ((1 - γ) * Real.logb 2 n * ((#(a.JAᶜ) + #(a.JBᶜ) : ℕ) : ℝ)) := by ring
        linarith
    exact hdrop L hnonneg_rect
  have hact_le : (activeRounds prot : ℝ) ≤ (roundComplexity prot : ℝ) := by
    exact_mod_cast activeRounds_le_roundComplexity prot
  have hcomb : ((1 - γ) * Real.logb 2 n) *
      ((L.map fun q ↦ ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum) ≤
      ((1 + (Real.log 2)⁻¹) * (commComplexity prot : ℝ) + (roundComplexity prot : ℝ)) *
        ((n : ℝ) ^ (2 * n)) := by
    refine hsum_drop.trans (htel.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    dsimp only [commComplexity]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ (2 * n) := by positivity
  have hdenom_pos : 0 < (1 - γ) * Real.logb 2 n :=
    mul_pos (by linarith) (logb_two_pos_of_two_le hn)
  rw [avgFixedSize_eq_sum, le_div_iff₀ hdenom_pos, mul_comm, ← mul_div_assoc,
    div_le_iff₀ hn_pos]
  exact hcomb

/-- **Lemma 3.6 (`lem:fixed:size`, `Proof.tex:241-247`)**: for every `n ≥ 2`, `γ < 1`, and
deterministic protocol `Π`,
`avgFixedSize γ Π ≤ ((2 + (Real.log 2)⁻¹) * commComplexity Π) / ((1 - γ) * Real.logb 2 n)`. -/
theorem lem_fixed_size {n : ℕ} [NeZero n] (hn : 2 ≤ n) {γ : ℝ} (hγ : γ < 1)
    (prot : Protocol (Func n) (Func n) Bool) :
    avgFixedSize γ prot ≤
      ((2 + (Real.log 2)⁻¹) * (commComplexity prot : ℝ)) / ((1 - γ) * Real.logb 2 n) := by
  have htel := dsSubtreePieces_deficiency_telescope hγ.le prot (dsInitPiece n)
    Finset.univ_nonempty Finset.univ_nonempty
    ⟨fun _ ↦ 0, fun _ _ _ hi ↦ absurd (Finset.mem_univ _) hi⟩
    ⟨fun _ ↦ 0, fun _ _ _ hi ↦ absurd (Finset.mem_univ _) hi⟩
  have hinit_def : weightedRectDef (dsInitPiece n) = 0 := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hside0 : weightedSideDef (Finset.univ : Finset (Fin n))
        (Finset.univ : Finset (Func n)) = 0 := by
      dsimp only [weightedSideDef]
      simp only [Finset.univ_nonempty, ↓reduceIte, Finset.card_univ, Fintype.card_fin,
        card_func, Nat.cast_pow, ← Real.rpow_natCast,
        Real.logb_rpow_eq_mul_logb_of_pos hn_pos, sub_self, mul_zero]
    simp [weightedRectDef, hside0]
  have hinit_compl : #((dsInitPiece n).JAᶜ) + #((dsInitPiece n).JBᶜ) = 0 := by
    simp
  have hinit_card : ((#(dsInitPiece n).X * #(dsInitPiece n).Y : ℕ) : ℝ) =
      (n : ℝ) ^ (2 * n) := by
    simp [two_mul, pow_add]
  change _ at htel
  rw [hinit_def, zero_add, hinit_compl, hinit_card] at htel
  set L := dsPieces γ prot
  have hnonneg_rect : ∀ q ∈ L, 0 ≤ weightedRectDef q :=
    dsSubtreePieces_weightedRectDef_nonneg γ prot (dsInitPiece n)
      ⟨fun _ ↦ 0, fun _ _ _ hi ↦ absurd (Finset.mem_univ _) hi⟩
      ⟨fun _ ↦ 0, fun _ _ _ hi ↦ absurd (Finset.mem_univ _) hi⟩
  have hsum_drop : ((1 - γ) * Real.logb 2 n) *
      ((L.map fun q ↦ ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum) ≤
      (L.map fun q ↦
        weightedRectDef q +
          ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
            (((#(q.JAᶜ) + #(q.JBᶜ)) - 0 : ℕ) : ℝ))).sum := by
    simp only [Nat.sub_zero]
    have hdrop : ∀ M : List (DSPiece n),
        (∀ q ∈ M, 0 ≤ weightedRectDef q) →
        ((1 - γ) * Real.logb 2 n) *
          ((M.map fun q ↦ ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum) ≤
        (M.map fun q ↦
          weightedRectDef q +
            ((#q.X * #q.Y : ℕ) : ℝ) * ((1 - γ) * Real.logb 2 n *
              ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ))).sum := by
      intro M hM
      induction M with
      | nil => simp
      | cons a tl ihM =>
        simp only [List.map_cons, List.sum_cons]
        rw [mul_add]
        have ha := hM a List.mem_cons_self
        have htl := ihM fun q hq ↦ hM q (List.mem_cons_of_mem _ hq)
        have hcomm : ((1 - γ) * Real.logb 2 n) *
            (((#a.X * #a.Y : ℕ) : ℝ) * ((#(a.JAᶜ) + #(a.JBᶜ) : ℕ) : ℝ)) =
            ((#a.X * #a.Y : ℕ) : ℝ) *
              ((1 - γ) * Real.logb 2 n * ((#(a.JAᶜ) + #(a.JBᶜ) : ℕ) : ℝ)) := by ring
        linarith
    exact hdrop L hnonneg_rect
  have hcomb := hsum_drop.trans htel
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ (2 * n) := by positivity
  have hdenom_pos : 0 < (1 - γ) * Real.logb 2 n :=
    mul_pos (by linarith) (logb_two_pos_of_two_le hn)
  rw [avgFixedSize_eq_sum, le_div_iff₀ hdenom_pos, mul_comm, ← mul_div_assoc,
    div_le_iff₀ hn_pos]
  exact hcomb

/-- Elementary rational bound `2 / 3 < Real.log 2` (so `(Real.log 2)⁻¹ < 3 / 2`), proved from
`1 - 1 / 15 < exp(-1 / 15)` raised to the `10`-th power (`15 ^ 10 < 2 * 14 ^ 10`). -/
theorem two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have hstep : (14 / 15 : ℝ) < Real.exp (-1 / 15) := by
    have h := Real.add_one_lt_exp (x := (-1 / 15 : ℝ)) (by norm_num)
    linarith
  have hpow : (14 / 15 : ℝ) ^ (10 : ℕ) < (Real.exp (-1 / 15)) ^ (10 : ℕ) :=
    pow_lt_pow_left₀ hstep (by norm_num) (by decide)
  rw [← Real.exp_nat_mul] at hpow
  have hexp_eq : (10 : ℕ) * (-1 / 15 : ℝ) = -(2 / 3 : ℝ) := by norm_num
  rw [hexp_eq, Real.exp_neg] at hpow
  have hnum : (1 / 2 : ℝ) < (14 / 15 : ℝ) ^ (10 : ℕ) := by norm_num
  have hlt : (1 / 2 : ℝ) < (Real.exp (2 / 3))⁻¹ := hnum.trans hpow
  have hexp_lt : Real.exp (2 / 3) < 2 := by
    have hexp_pos : 0 < Real.exp (2 / 3) := Real.exp_pos _
    rw [lt_inv_comm₀ (by norm_num) hexp_pos] at hlt
    norm_num at hlt
    exact hlt
  rw [← Real.log_exp (2 / 3 : ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) hexp_lt

/-- **Literal Lemma 3.6 (`Proof.tex:245`) when `2 * roundComplexity Π ≤ commComplexity Π`**:
at least two bits per round on average suffices to absorb the `(ln 2)⁻¹ - 1` base-`2` slack and
recover the paper's exact constant `3`. -/
theorem lem_fixed_size_of_two_mul_rounds_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {γ : ℝ} (hγ : γ < 1)
    {prot : Protocol (Func n) (Func n) Bool} (hr : 2 * roundComplexity prot ≤ commComplexity prot) :
    avgFixedSize γ prot ≤ (3 * (commComplexity prot : ℝ)) / ((1 - γ) * Real.logb 2 n) := by
  have h1 := lem_fixed_size_rounds hn hγ prot
  have hinv_lt : (Real.log 2)⁻¹ < 3 / 2 := by
    have hlog := two_thirds_lt_log_two
    rw [inv_lt_comm₀ (Real.log_pos one_lt_two) (by norm_num)]
    linarith
  have hr_real : (roundComplexity prot : ℝ) ≤ (commComplexity prot : ℝ) / 2 := by
    have hcast : (2 * roundComplexity prot : ℝ) ≤ (commComplexity prot : ℝ) := by
      exact_mod_cast hr
    linarith
  have hnum : (1 + (Real.log 2)⁻¹) * (commComplexity prot : ℝ) + (roundComplexity prot : ℝ) ≤
      3 * (commComplexity prot : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ commComplexity prot from Nat.cast_nonneg _]
  have hdenom_pos : 0 < (1 - γ) * Real.logb 2 n :=
    mul_pos (by linarith) (logb_two_pos_of_two_le hn)
  exact h1.trans ((div_le_div_iff_of_pos_right hdenom_pos).mpr hnum)

/-- **Round-aware Remark 3.7 (`Proof.tex:248-250`)**: at `γ = gammaParam n` (`n ≥ 2`),
`avgFixedSize (gammaParam n) Π ≤ 10 * ((1 + (Real.log 2)⁻¹) * commComplexity Π + roundComplexity Π)`
and `avgFixedSize (gammaParam n) Π ≤ 25 * commComplexity Π + 10 * roundComplexity Π`. -/
theorem rem_fixed_size_gammaParam_rounds {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (prot : Protocol (Func n) (Func n) Bool) :
    avgFixedSize (gammaParam n) prot ≤
        10 * ((1 + (Real.log 2)⁻¹) * (commComplexity prot : ℝ) + (roundComplexity prot : ℝ)) ∧
      avgFixedSize (gammaParam n) prot ≤
        25 * (commComplexity prot : ℝ) + 10 * (roundComplexity prot : ℝ) := by
  have h1 := lem_fixed_size_rounds hn (gammaParam_lt_one hn) prot
  rw [one_sub_gammaParam_mul_logb hn] at h1
  have hsharp : avgFixedSize (gammaParam n) prot ≤
      10 * ((1 + (Real.log 2)⁻¹) * (commComplexity prot : ℝ) + (roundComplexity prot : ℝ)) := by
    linarith
  have hinv_lt : (Real.log 2)⁻¹ < 3 / 2 := by
    have hlog := two_thirds_lt_log_two
    rw [inv_lt_comm₀ (Real.log_pos one_lt_two) (by norm_num)]
    linarith
  have hrat : 10 * ((1 + (Real.log 2)⁻¹) * (commComplexity prot : ℝ) + (roundComplexity prot : ℝ)) ≤
      25 * (commComplexity prot : ℝ) + 10 * (roundComplexity prot : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ commComplexity prot from Nat.cast_nonneg _]
  exact ⟨hsharp, hsharp.trans hrat⟩

/-- **Literal Remark 3.7 (`Proof.tex:249`) when `2 * roundComplexity Π ≤ commComplexity Π`**:
`avgFixedSize (gammaParam n) Π ≤ 30 * commComplexity Π`. -/
theorem rem_fixed_size_gammaParam_of_two_mul_rounds_le {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {prot : Protocol (Func n) (Func n) Bool} (hr : 2 * roundComplexity prot ≤ commComplexity prot) :
    avgFixedSize (gammaParam n) prot ≤ 30 * (commComplexity prot : ℝ) := by
  have h := (rem_fixed_size_gammaParam_rounds hn prot).2
  have hr_real : (roundComplexity prot : ℝ) ≤ (commComplexity prot : ℝ) / 2 := by
    have hcast : (2 * roundComplexity prot : ℝ) ≤ (commComplexity prot : ℝ) := by
      exact_mod_cast hr
    linarith
  linarith

/-- **Remark 3.7 (`Proof.tex:248-250`)**: at `γ = gammaParam n` (`n ≥ 2`),
`avgFixedSize (gammaParam n) Π ≤ 10 * (2 + (Real.log 2)⁻¹) * commComplexity Π ≤
  35 * commComplexity Π`. -/
theorem rem_fixed_size_gammaParam {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (prot : Protocol (Func n) (Func n) Bool) :
    avgFixedSize (gammaParam n) prot ≤ 10 * (2 + (Real.log 2)⁻¹) * (commComplexity prot : ℝ) ∧
      avgFixedSize (gammaParam n) prot ≤ 35 * (commComplexity prot : ℝ) := by
  have h1 := lem_fixed_size hn (gammaParam_lt_one hn) prot
  rw [one_sub_gammaParam_mul_logb hn] at h1
  have hsharp : avgFixedSize (gammaParam n) prot ≤
      10 * (2 + (Real.log 2)⁻¹) * (commComplexity prot : ℝ) := by
    linarith
  have hinv_lt : (Real.log 2)⁻¹ < 3 / 2 := by
    have hlog := two_thirds_lt_log_two
    rw [inv_lt_comm₀ (Real.log_pos one_lt_two) (by norm_num)]
    linarith
  have h35 : 10 * (2 + (Real.log 2)⁻¹) * (commComplexity prot : ℝ) ≤
      35 * (commComplexity prot : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    linarith
  exact ⟨hsharp, hsharp.trans h35⟩

/-! ### 3. Counterexample to Eq. (4) (`Proof.tex:288-290`) -/

/-- **Counterexample to Eq. (4) (`Proof.tex:288-290`)**: on `m = 10` equal weights
`p_j = 1 / 10`, the base-`2` tail sum `∑_{j=0}^9 p_j log₂ (1 / ∑_{v ≥ j} p_v)` strictly exceeds
`1` (because `10 ^ 10 = 10,000,000,000 > 3,715,891,200 = 2 ^ 10 * 10!`), witnessing why the sharp
constant in Eq. (4) is `(Real.log 2)⁻¹ ≈ 1.4427` (`sum_mul_logb_inv_tail_le`) rather than `1`. -/
theorem not_equ_decrement_2_le_one :
    let p : Fin 10 → ℝ := fun _ ↦ 1 / 10
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      1 < ∑ i : Fin 10, p i * Real.logb 2 (1 / ∑ j : Fin 10 with i ≤ j, p j) := by
  intro p
  refine ⟨fun _ ↦ by norm_num [p], by norm_num [p, Finset.sum_const], ?_⟩
  have hcard : ∀ i : Fin 10, #(Finset.univ.filter fun j : Fin 10 ↦ i ≤ j) = 10 - i.val := by
    decide
  have htail : ∀ i : Fin 10,
      (1 / ∑ j : Fin 10 with i ≤ j, p j) = 10 / ((10 - i.val : ℕ) : ℝ) := by
    intro i
    have hpos : (0 : ℝ) < ((10 - i.val : ℕ) : ℝ) := by
      have : 0 < 10 - i.val := by omega
      exact_mod_cast this
    dsimp only [p]
    rw [Finset.sum_const, hcard i, nsmul_eq_mul]
    field_simp
  simp only [htail]
  have hmul10 : 10 * (∑ i : Fin 10, p i * Real.logb 2 (10 / ((10 - i.val : ℕ) : ℝ))) =
      ∑ i : Fin 10, Real.logb 2 (10 / ((10 - i.val : ℕ) : ℝ)) := by
    dsimp only [p]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hprod_logb : (∑ i : Fin 10, Real.logb 2 (10 / ((10 - i.val : ℕ) : ℝ))) =
      Real.logb 2 (∏ i : Fin 10, (10 / ((10 - i.val : ℕ) : ℝ))) := by
    have hpos : ∀ i : Fin 10, (0 : ℝ) < 10 / ((10 - i.val : ℕ) : ℝ) := by
      intro i
      have : 0 < 10 - i.val := by omega
      positivity
    have hfinset : ∀ s : Finset (Fin 10),
        (∑ i ∈ s, Real.logb 2 (10 / ((10 - i.val : ℕ) : ℝ))) =
          Real.logb 2 (∏ i ∈ s, (10 / ((10 - i.val : ℕ) : ℝ))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have hs_pos : 0 < ∏ i ∈ s, (10 / ((10 - i.val : ℕ) : ℝ)) :=
          Finset.prod_pos fun i _ ↦ hpos i
        rw [Real.logb_mul (hpos a).ne' hs_pos.ne', ih]
    exact hfinset Finset.univ
  have hprod_val : (∏ i : Fin 10, (10 / ((10 - i.val : ℕ) : ℝ))) =
      10000000000 / 3628800 := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ]
    norm_num
  have hgt10 : (10 : ℝ) < Real.logb 2 (10000000000 / 3628800) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num),
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [← hprod_val, ← hprod_logb, ← hmul10] at hgt10
  linarith

end Papers.arxiv_2411_10996
