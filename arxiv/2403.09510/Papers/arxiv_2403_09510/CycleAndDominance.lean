module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zainab Alalawi, Paolo Bova, Theodor
   Cimpeanu, Alessandro Di Stefano, Manh Hong Duong, Elias Fernandez Domingos, The Anh Han,
   Marcus Krellner, Bianca Ogbo, Simon T. Powers, Filippo Zimmaro, "Trust AI Regulation?
   Discerning users are vital to build trust and effective AI regulation", arXiv:2403.09510
   (v1), https://arxiv.org/abs/2403.09510. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09510.Games
public import Papers.arxiv_2403_09510.StochasticDynamics
public import Papers.arxiv_2403_09510.ExtendedReplicator
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Boundary Cycle Dynamics, First Integral, and Finite-Population Edge Dominance

This module formalizes the boundary limit-cycle analysis on the full-trust face `x = 1` of the
extended regulator-reward replicator dynamics and the finite-population edge fixation-dominance
comparisons for both the regulator-reward and conditional-trust models from Alalawi et al.
(`arXiv:2403.09510v1`):

1. **Invariant `x = 1` face and cyclic flow**: invariance of `x = 1` under `extendedField`, the
   face-interior equilibrium `faceInteriorEquil`, strict positivity/negativity along the four
   boundary edges `TDD → TDC → TCC → TCD → TDD`, and the exact conserved Hamiltonian
   `faceCycleHamiltonian` along differentiable interior trajectories in `(0, 1)²`.
2. **Finite-population fixation comparisons**: neutral-drift evaluation `fixationProb_zero_diff`
   at arbitrary selection strength `β`, strict comparison against `1 / Z` for strictly positive
   or negative fitness differences, and reversal dominance `fixationProb_lt_reverse_of_pos`.
3. **Edge dominance and breaking the cycle**: exact multilinear fitness differences and strict
   fixation-probability inequalities along the edges of the `x = 1` cycle in `rewardPayoff` and
   `conditionalTrustPayoff`, including reversal of `TCC ↔ TCD` when `cR < bR`, restoration of
   `TCD` dominance under high regulation cost `bR < cR`, and neutral `NDD ↔ TDD` / `NCD ↔ TCD`
   transitions under conditional trust.

All definitions and proofs are carried out under standard Lean axioms.
-/

namespace Papers.arxiv_2403_09510

open GameTheory

public section

private theorem fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private theorem vec3_two (a b c : ℝ) : ![a, b, c] 2 = c := rfl

/-! ## Invariant `x = 1` Face, Cyclic Velocity Signs, and Conserved Hamiltonian -/

/-- The `x = 1` boundary face is invariant under `extendedField`: the user component vanishes,
while the creator and regulator components reduce to `y * (1 - y) * (-cP + u * z)` and
`z * (1 - z) * (-cR + (1 - y) * (bfo - v))`. -/
theorem extendedField_x_one_invariant (bU ε cP u cR v bfo y z : ℝ) :
    extendedField bU ε cP u cR v bfo ![1, y, z] 0 = 0 ∧
      extendedField bU ε cP u cR v bfo ![1, y, z] 1 = y * (1 - y) * (-cP + u * z) ∧
      extendedField bU ε cP u cR v bfo ![1, y, z] 2 =
        z * (1 - z) * (-cR + (1 - y) * (bfo - v)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [extendedField_zero]
  · simp [extendedField_one, vec3_two]
  · simp [extendedField_two, vec3_two]

/-- Interior equilibrium `(1, 1 - cR / (bfo - v), cP / u)` on the invariant `x = 1` face of the
extended regulator-reward replicator dynamics. -/
noncomputable def faceInteriorEquil (cP u cR v bfo : ℝ) : Fin 3 → ℝ :=
  ![1, 1 - cR / (bfo - v), cP / u]

/-- Definitional equation for `faceInteriorEquil`. -/
theorem faceInteriorEquil_def (cP u cR v bfo : ℝ) :
    faceInteriorEquil cP u cR v bfo = ![1, 1 - cR / (bfo - v), cP / u] := by
  unfold faceInteriorEquil
  rfl

/-- First coordinate of `faceInteriorEquil`. -/
@[simp]
theorem faceInteriorEquil_zero (cP u cR v bfo : ℝ) :
    faceInteriorEquil cP u cR v bfo 0 = 1 := by
  rw [faceInteriorEquil_def]
  rfl

/-- Second coordinate of `faceInteriorEquil`. -/
@[simp]
theorem faceInteriorEquil_one (cP u cR v bfo : ℝ) :
    faceInteriorEquil cP u cR v bfo 1 = 1 - cR / (bfo - v) := by
  rw [faceInteriorEquil_def]
  rfl

/-- Third coordinate of `faceInteriorEquil`. -/
@[simp]
theorem faceInteriorEquil_two (cP u cR v bfo : ℝ) :
    faceInteriorEquil cP u cR v bfo 2 = cP / u := by
  rw [faceInteriorEquil_def]
  rfl

/-- Whenever `bfo ≠ v` and `u ≠ 0`, `faceInteriorEquil` is an equilibrium of `extendedField`. -/
theorem extendedField_faceInteriorEquil_eq_zero (bU ε cP u cR v bfo : ℝ)
    (hbv : bfo ≠ v) (hu : u ≠ 0) :
    extendedField bU ε cP u cR v bfo (faceInteriorEquil cP u cR v bfo) = 0 := by
  have hbv' : bfo - v ≠ 0 := sub_ne_zero.mpr hbv
  ext i
  rcases fin3_eq i with rfl | rfl | rfl
  · simp [extendedField_zero]
  · simp only [extendedField_one, faceInteriorEquil_zero, faceInteriorEquil_two, Pi.zero_apply]
    field_simp
    ring
  · simp only [extendedField_two, faceInteriorEquil_zero, faceInteriorEquil_one, Pi.zero_apply]
    field_simp
    ring

/-- Under `0 < cR < bfo - v` and `0 < cP < u`, the creator and regulator coordinates of
`faceInteriorEquil` lie strictly in `(0, 1)`. -/
theorem faceInteriorEquil_mem_Ioo {cP u cR v bfo : ℝ}
    (hcR : 0 < cR) (hcbv : cR < bfo - v) (hcP : 0 < cP) (hcu : cP < u) :
    faceInteriorEquil cP u cR v bfo 1 ∈ Set.Ioo 0 1 ∧
      faceInteriorEquil cP u cR v bfo 2 ∈ Set.Ioo 0 1 := by
  have hbv : 0 < bfo - v := lt_trans hcR hcbv
  have hu : 0 < u := lt_trans hcP hcu
  simp only [faceInteriorEquil_one, faceInteriorEquil_two, Set.mem_Ioo]
  refine ⟨⟨sub_pos.mpr ((div_lt_one hbv).mpr hcbv), ?_⟩,
    ⟨div_pos hcP hu, (div_lt_one hu).mpr hcu⟩⟩
  linarith [div_pos hcR hbv]

/-- Along the `TDD ↔ TDC` edge (`x = 1`, `y = 0`, `0 < z < 1`), the regulator velocity is strictly
positive whenever `cR < bfo - v`. -/
theorem cycle_TDD_to_TDC_pos (bU ε cP u cR v bfo : ℝ) (hcbv : cR < bfo - v)
    {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    0 < extendedField bU ε cP u cR v bfo ![1, 0, z] 2 := by
  rw [(extendedField_x_one_invariant bU ε cP u cR v bfo 0 z).2.2]
  have hz0 : 0 < z := hz.1
  have hz1 : 0 < 1 - z := sub_pos.mpr hz.2
  have hcoeff : 0 < -cR + (1 - 0) * (bfo - v) := by linarith
  exact mul_pos (mul_pos hz0 hz1) hcoeff

/-- Along the `TDC ↔ TCC` edge (`x = 1`, `z = 1`, `0 < y < 1`), the creator velocity is strictly
positive whenever `cP < u`. -/
theorem cycle_TDC_to_TCC_pos (bU ε cP u cR v bfo : ℝ) (hcu : cP < u)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    0 < extendedField bU ε cP u cR v bfo ![1, y, 1] 1 := by
  rw [(extendedField_x_one_invariant bU ε cP u cR v bfo y 1).2.1]
  have hy0 : 0 < y := hy.1
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have hcoeff : 0 < -cP + u * 1 := by linarith
  exact mul_pos (mul_pos hy0 hy1) hcoeff

/-- Along the `TCC ↔ TCD` edge (`x = 1`, `y = 1`, `0 < z < 1`), the regulator velocity is strictly
negative whenever `0 < cR`. -/
theorem cycle_TCC_to_TCD_neg (bU ε cP u cR v bfo : ℝ) (hcR : 0 < cR)
    {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    extendedField bU ε cP u cR v bfo ![1, 1, z] 2 < 0 := by
  rw [(extendedField_x_one_invariant bU ε cP u cR v bfo 1 z).2.2]
  have hz0 : 0 < z := hz.1
  have hz1 : 0 < 1 - z := sub_pos.mpr hz.2
  have hcoeff : -cR + (1 - 1) * (bfo - v) < 0 := by linarith
  exact mul_neg_of_pos_of_neg (mul_pos hz0 hz1) hcoeff

/-- Along the `TCD ↔ TDD` edge (`x = 1`, `z = 0`, `0 < y < 1`), the creator velocity is strictly
negative whenever `0 < cP`. -/
theorem cycle_TCD_to_TDD_neg (bU ε cP u cR v bfo : ℝ) (hcP : 0 < cP)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    extendedField bU ε cP u cR v bfo ![1, y, 0] 1 < 0 := by
  rw [(extendedField_x_one_invariant bU ε cP u cR v bfo y 0).2.1]
  have hy0 : 0 < y := hy.1
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have hcoeff : -cP + u * 0 < 0 := by linarith
  exact mul_neg_of_pos_of_neg (mul_pos hy0 hy1) hcoeff

/-- Exact conserved Hamiltonian (first integral) for the restricted replicator dynamics on the
open square `(0, 1)²` inside the invariant face `x = 1`. -/
noncomputable def faceCycleHamiltonian (cP u cR v bfo y z : ℝ) : ℝ :=
  (bfo - v - cR) * Real.log y + cR * Real.log (1 - y) +
    cP * Real.log z + (u - cP) * Real.log (1 - z)

/-- Definitional equation for `faceCycleHamiltonian`. -/
theorem faceCycleHamiltonian_def (cP u cR v bfo y z : ℝ) :
    faceCycleHamiltonian cP u cR v bfo y z =
      (bfo - v - cR) * Real.log y + cR * Real.log (1 - y) +
        cP * Real.log z + (u - cP) * Real.log (1 - z) := by
  unfold faceCycleHamiltonian
  rfl

/-- Any differentiable trajectory `(y, z)` in `(0, 1)²` solving the `x = 1` replicator system
annihilates the time derivative of `faceCycleHamiltonian`. -/
theorem hasDerivAt_faceCycleHamiltonian_eq_zero (cP u cR v bfo : ℝ) (y z : ℝ → ℝ) {t : ℝ}
    (hy_mem : y t ∈ Set.Ioo 0 1) (hz_mem : z t ∈ Set.Ioo 0 1)
    (hy_deriv : HasDerivAt y (y t * (1 - y t) * (-cP + u * z t)) t)
    (hz_deriv : HasDerivAt z (z t * (1 - z t) * (-cR + (1 - y t) * (bfo - v))) t) :
    HasDerivAt (fun s ↦ faceCycleHamiltonian cP u cR v bfo (y s) (z s)) 0 t := by
  have hfun :
      (fun s ↦ faceCycleHamiltonian cP u cR v bfo (y s) (z s)) =
        fun s ↦
          (bfo - v - cR) * Real.log (y s) + cR * Real.log (1 - y s) +
            cP * Real.log (z s) + (u - cP) * Real.log (1 - z s) := by
    ext s
    exact faceCycleHamiltonian_def cP u cR v bfo (y s) (z s)
  rw [hfun]
  have hy0 : y t ≠ 0 := hy_mem.1.ne'
  have hy1 : 1 - y t ≠ 0 := (sub_pos.mpr hy_mem.2).ne'
  have hz0 : z t ≠ 0 := hz_mem.1.ne'
  have hz1 : 1 - z t ≠ 0 := (sub_pos.mpr hz_mem.2).ne'
  have h1my : HasDerivAt (fun s ↦ 1 - y s) (-(y t * (1 - y t) * (-cP + u * z t))) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hy_deriv |>.congr_deriv (by ring)
  have h1mz : HasDerivAt (fun s ↦ 1 - z s)
      (-(z t * (1 - z t) * (-cR + (1 - y t) * (bfo - v)))) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hz_deriv |>.congr_deriv (by ring)
  have hlog_y := (hy_deriv.log hy0).const_mul (bfo - v - cR)
  have hlog_1y := (h1my.log hy1).const_mul cR
  have hlog_z := (hz_deriv.log hz0).const_mul cP
  have hlog_1z := (h1mz.log hz1).const_mul (u - cP)
  refine (((hlog_y.add hlog_1y).add hlog_z).add hlog_1z).congr_deriv ?_
  field_simp
  ring

/-- Along any differentiable trajectory `(y, z)` remaining in `(0, 1)²` on `[a, b]` (`a ≤ b`)
and satisfying the `x = 1` replicator equations, `faceCycleHamiltonian` is constant. -/
theorem faceCycleHamiltonian_const_on_Icc (cP u cR v bfo : ℝ) (y z : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b)
    (hmem : ∀ t ∈ Set.Icc a b, y t ∈ Set.Ioo 0 1 ∧ z t ∈ Set.Ioo 0 1)
    (hy_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt y (y t * (1 - y t) * (-cP + u * z t)) t)
    (hz_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt z (z t * (1 - z t) * (-cR + (1 - y t) * (bfo - v))) t) :
    faceCycleHamiltonian cP u cR v bfo (y b) (z b) =
      faceCycleHamiltonian cP u cR v bfo (y a) (z a) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rfl
  · let H : ℝ → ℝ := fun s ↦ faceCycleHamiltonian cP u cR v bfo (y s) (z s)
    have hH_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt H 0 t := fun t ht ↦
      hasDerivAt_faceCycleHamiltonian_eq_zero cP u cR v bfo y z (hmem t ht).1 (hmem t ht).2
        (hy_deriv t ht) (hz_deriv t ht)
    have hcont : ContinuousOn H (Set.Icc a b) := fun t ht ↦
      (hH_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ (0 : ℝ)) hab_lt hcont
      fun t ht ↦ hH_deriv t ⟨ht.1.le, ht.2.le⟩
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab_lt.ne'
    have hdiff : H b - H a = 0 := by
      rw [eq_div_iff hba] at hc
      linarith
    exact sub_eq_zero.mp hdiff

/-! ## General Finite-Population Fixation-Probability Comparisons -/

/-- Under identically zero fitness differences (`df = 0`), the single-mutant fixation probability
equals `1 / Z` for every population size `1 ≤ Z` and selection strength `β`. -/
theorem fixationProb_zero_diff {Z : ℕ} (hZ : 1 ≤ Z) (β : ℝ) :
    fixationProb Z β (fun _ ↦ 0) = 1 / (Z : ℝ) := by
  rw [fixationProb_eq_exp_sum hZ β (fun _ ↦ 0)]
  simp only [Finset.sum_const_zero, mul_zero, Real.exp_zero, Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hZ, Nat.cast_one, add_sub_cancel, one_div]

private lemma exp_sum_lt_sub_one {Z : ℕ} {β : ℝ} (hZ : 2 ≤ Z) (hβ : 0 < β) {df : ℕ → ℝ}
    (hdf : ∀ j ∈ Finset.Icc 1 (Z - 1), 0 < df j) :
    ∑ i ∈ Finset.Icc 1 (Z - 1), Real.exp (-β * ∑ j ∈ Finset.Icc 1 i, df j) < (Z : ℝ) - 1 := by
  have hne : (Finset.Icc 1 (Z - 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hlt :
      ∑ i ∈ Finset.Icc 1 (Z - 1), Real.exp (-β * ∑ j ∈ Finset.Icc 1 i, df j) <
        ∑ _i ∈ Finset.Icc 1 (Z - 1), (1 : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hne_i : (Finset.Icc 1 i).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hi.1⟩⟩
    have hsum_pos : 0 < ∑ j ∈ Finset.Icc 1 i, df j := by
      refine Finset.sum_pos (fun j hj ↦ hdf j ?_) hne_i
      rw [Finset.mem_Icc] at hj ⊢
      omega
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have hconst : ∑ _i ∈ Finset.Icc 1 (Z - 1), (1 : ℝ) = (Z : ℝ) - 1 := by
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  exact hlt.trans_eq hconst

private lemma sub_one_lt_exp_sum {Z : ℕ} {β : ℝ} (hZ : 2 ≤ Z) (hβ : 0 < β) {df : ℕ → ℝ}
    (hdf : ∀ j ∈ Finset.Icc 1 (Z - 1), df j < 0) :
    (Z : ℝ) - 1 < ∑ i ∈ Finset.Icc 1 (Z - 1), Real.exp (-β * ∑ j ∈ Finset.Icc 1 i, df j) := by
  have hne : (Finset.Icc 1 (Z - 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hconst : ∑ _i ∈ Finset.Icc 1 (Z - 1), (1 : ℝ) = (Z : ℝ) - 1 := by
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hconst]
  refine Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hne_i : (Finset.Icc 1 i).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hi.1⟩⟩
  have hsum_neg : ∑ j ∈ Finset.Icc 1 i, df j < 0 := by
    have hpos : 0 < ∑ j ∈ Finset.Icc 1 i, -df j := by
      refine Finset.sum_pos (fun j hj ↦ neg_pos.mpr (hdf j ?_)) hne_i
      rw [Finset.mem_Icc] at hj ⊢
      omega
    rw [Finset.sum_neg_distrib] at hpos
    linarith
  exact Real.one_lt_exp_iff.mpr (by nlinarith)

/-- Whenever `2 ≤ Z`, `0 < β`, and the mutant fitness advantage `df j` is strictly positive on
all interior counts `1 ≤ j ≤ Z - 1`, the fixation probability strictly exceeds `1 / Z`. -/
theorem one_div_lt_fixationProb_of_pos {Z : ℕ} {β : ℝ} (hZ : 2 ≤ Z) (hβ : 0 < β)
    {df : ℕ → ℝ} (hdf : ∀ j ∈ Finset.Icc 1 (Z - 1), 0 < df j) :
    1 / (Z : ℝ) < fixationProb Z β df := by
  rw [fixationProb_eq_exp_sum (by omega) β df, one_div]
  have hsum_nonneg :
      0 ≤ ∑ i ∈ Finset.Icc 1 (Z - 1), Real.exp (-β * ∑ j ∈ Finset.Icc 1 i, df j) :=
    Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
  have hden_pos :
      0 < 1 + ∑ i ∈ Finset.Icc 1 (Z - 1), Real.exp (-β * ∑ j ∈ Finset.Icc 1 i, df j) := by
    linarith
  have hden_lt :
      1 + ∑ i ∈ Finset.Icc 1 (Z - 1), Real.exp (-β * ∑ j ∈ Finset.Icc 1 i, df j) < (Z : ℝ) := by
    linarith [exp_sum_lt_sub_one hZ hβ hdf]
  exact (inv_lt_inv₀ (by positivity) hden_pos).mpr hden_lt

/-- Whenever `2 ≤ Z`, `0 < β`, and the mutant fitness advantage `df j` is strictly negative on
all interior counts `1 ≤ j ≤ Z - 1`, the fixation probability is strictly less than `1 / Z`. -/
theorem fixationProb_lt_one_div_of_neg {Z : ℕ} {β : ℝ} (hZ : 2 ≤ Z) (hβ : 0 < β)
    {df : ℕ → ℝ} (hdf : ∀ j ∈ Finset.Icc 1 (Z - 1), df j < 0) :
    fixationProb Z β df < 1 / (Z : ℝ) := by
  rw [fixationProb_eq_exp_sum (by omega) β df, one_div]
  have hZ_pos : (0 : ℝ) < Z := by positivity
  have hden_gt :
      (Z : ℝ) < 1 + ∑ i ∈ Finset.Icc 1 (Z - 1), Real.exp (-β * ∑ j ∈ Finset.Icc 1 i, df j) := by
    linarith [sub_one_lt_exp_sum hZ hβ hdf]
  exact (inv_lt_inv₀ (lt_trans hZ_pos hden_gt) hZ_pos).mpr hden_gt

/-- Whenever `2 ≤ Z`, `0 < β`, and `df j > 0` on all interior counts `1 ≤ j ≤ Z - 1`, the
reversed transition fixation probability is strictly smaller than the forward fixation
probability. -/
theorem fixationProb_lt_reverse_of_pos {Z : ℕ} {β : ℝ} (hZ : 2 ≤ Z) (hβ : 0 < β)
    {df : ℕ → ℝ} (hdf : ∀ j ∈ Finset.Icc 1 (Z - 1), 0 < df j) :
    fixationProb Z β (fun j ↦ -df j) < fixationProb Z β df :=
  (fixationProb_lt_one_div_of_neg hZ hβ fun j hj ↦ neg_neg_of_pos (hdf j hj)).trans
    (one_div_lt_fixationProb_of_pos hZ hβ hdf)

/-! ## Edge Payoff Differences and Finite-Population Dominance Transitions -/

/-- In the extended regulator-reward game with `0 < cR`, along the `TCC ↔ TCD` edge (`x = 1`,
`y = 1`), `f^R_C - f^R_D = -cR`, so `TCD` fixation-dominates `TCC`. -/
theorem reward_TCD_dominates_TCC (bU ε bP cP bR cR v u bfo : ℝ) {Z : ℕ} {β : ℝ}
    (hZ : 2 ≤ Z) (hβ : 0 < β) (hcR : 0 < cR) :
    (multilinearPayoff (rewardPayoff bU ε bP cP bR cR v u bfo) 2
        (pureRegulatorProfile 1 1 0) -
      multilinearPayoff (rewardPayoff bU ε bP cP bR cR v u bfo) 2
        (pureRegulatorProfile 1 1 1) = -cR) ∧
      fixationProb Z β (fun _ ↦ -cR) < 1 / (Z : ℝ) ∧
      1 / (Z : ℝ) < fixationProb Z β (fun _ ↦ cR) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [reward_regulator_fitness_diff]
    ring
  · exact fixationProb_lt_one_div_of_neg hZ hβ fun _ _ ↦ neg_neg_of_pos hcR
  · exact one_div_lt_fixationProb_of_pos hZ hβ fun _ _ ↦ hcR

/-- In the conditional-trust game with `cR < bR`, along the `TCC ↔ TCD` edge (`x = 1`, `y = 1`),
`f^R_C - f^R_D = bR - cR > 0`, so `TCC` fixation-dominates `TCD` and breaks the regulator-creator
cycle. -/
theorem conditionalTrust_TCC_dominates_TCD (bU ε bP cP bR cR v u bfo : ℝ) {Z : ℕ} {β : ℝ}
    (hZ : 2 ≤ Z) (hβ : 0 < β) (hcb : cR < bR) :
    (multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 2
        (pureRegulatorProfile 1 1 0) -
      multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 2
        (pureRegulatorProfile 1 1 1) = bR - cR) ∧
      fixationProb Z β (fun _ ↦ cR - bR) < 1 / (Z : ℝ) ∧
      1 / (Z : ℝ) < fixationProb Z β (fun _ ↦ bR - cR) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [conditionalTrust_regulator_fitness_diff]
    ring
  · exact fixationProb_lt_one_div_of_neg hZ hβ fun _ _ ↦ sub_neg.mpr hcb
  · exact one_div_lt_fixationProb_of_pos hZ hβ fun _ _ ↦ sub_pos.mpr hcb

/-- In the conditional-trust game with high regulation cost (`bR < cR`), along the `TCC ↔ TCD`
edge (`x = 1`, `y = 1`), `f^R_C - f^R_D = bR - cR < 0`, so `TCD` still dominates `TCC`. -/
theorem conditionalTrust_TCD_dominates_TCC_of_high_cost (bU ε bP cP bR cR v u bfo : ℝ)
    {Z : ℕ} {β : ℝ} (hZ : 2 ≤ Z) (hβ : 0 < β) (hbc : bR < cR) :
    (multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 2
        (pureRegulatorProfile 1 1 0) -
      multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 2
        (pureRegulatorProfile 1 1 1) = bR - cR) ∧
      fixationProb Z β (fun _ ↦ bR - cR) < 1 / (Z : ℝ) ∧
      1 / (Z : ℝ) < fixationProb Z β (fun _ ↦ cR - bR) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [conditionalTrust_regulator_fitness_diff]
    ring
  · exact fixationProb_lt_one_div_of_neg hZ hβ fun _ _ ↦ sub_neg.mpr hbc
  · exact one_div_lt_fixationProb_of_pos hZ hβ fun _ _ ↦ sub_pos.mpr hbc

/-- In the extended regulator-reward game with `0 < cP`, along the `TCD ↔ TDD` edge (`x = 1`,
`z = 0`), `f^C_C - f^C_D = -cP`, so `TDD` fixation-dominates `TCD`. -/
theorem reward_TDD_dominates_TCD (bU ε bP cP bR cR v u bfo : ℝ) {Z : ℕ} {β : ℝ}
    (hZ : 2 ≤ Z) (hβ : 0 < β) (hcP : 0 < cP) :
    (multilinearPayoff (rewardPayoff bU ε bP cP bR cR v u bfo) 1
        (pureCreatorProfile 1 0 0) -
      multilinearPayoff (rewardPayoff bU ε bP cP bR cR v u bfo) 1
        (pureCreatorProfile 1 1 0) = -cP) ∧
      fixationProb Z β (fun _ ↦ -cP) < 1 / (Z : ℝ) ∧
      1 / (Z : ℝ) < fixationProb Z β (fun _ ↦ cP) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [reward_creator_fitness_diff]
    ring
  · exact fixationProb_lt_one_div_of_neg hZ hβ fun _ _ ↦ neg_neg_of_pos hcP
  · exact one_div_lt_fixationProb_of_pos hZ hβ fun _ _ ↦ hcP

/-- In the conditional-trust game with `0 < cP`, along the `TCD ↔ TDD` edge (`x = 1`, `z = 0`),
`f^C_C - f^C_D = -cP`, so `TDD` fixation-dominates `TCD`. -/
theorem conditionalTrust_TDD_dominates_TCD (bU ε bP cP bR cR v u bfo : ℝ) {Z : ℕ} {β : ℝ}
    (hZ : 2 ≤ Z) (hβ : 0 < β) (hcP : 0 < cP) :
    (multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 1
        (pureCreatorProfile 1 0 0) -
      multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 1
        (pureCreatorProfile 1 1 0) = -cP) ∧
      fixationProb Z β (fun _ ↦ -cP) < 1 / (Z : ℝ) ∧
      1 / (Z : ℝ) < fixationProb Z β (fun _ ↦ cP) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [conditionalTrust_creator_fitness_diff]
    ring
  · exact fixationProb_lt_one_div_of_neg hZ hβ fun _ _ ↦ neg_neg_of_pos hcP
  · exact one_div_lt_fixationProb_of_pos hZ hβ fun _ _ ↦ hcP

/-- In the extended regulator-reward game with `v + cR < bfo`, along the `TDD ↔ TDC` edge
(`x = 1`, `y = 0`), `f^R_C - f^R_D = bfo - v - cR > 0`, so `TDC` fixation-dominates `TDD`. -/
theorem reward_TDC_dominates_TDD (bU ε bP cP bR cR v u bfo : ℝ) {Z : ℕ} {β : ℝ}
    (hZ : 2 ≤ Z) (hβ : 0 < β) (hvcb : v + cR < bfo) :
    (multilinearPayoff (rewardPayoff bU ε bP cP bR cR v u bfo) 2
        (pureRegulatorProfile 1 0 0) -
      multilinearPayoff (rewardPayoff bU ε bP cP bR cR v u bfo) 2
        (pureRegulatorProfile 1 0 1) = bfo - v - cR) ∧
      fixationProb Z β (fun _ ↦ v + cR - bfo) < 1 / (Z : ℝ) ∧
      1 / (Z : ℝ) < fixationProb Z β (fun _ ↦ bfo - v - cR) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [reward_regulator_fitness_diff]
    ring
  · exact fixationProb_lt_one_div_of_neg hZ hβ fun _ _ ↦ by linarith
  · exact one_div_lt_fixationProb_of_pos hZ hβ fun _ _ ↦ by linarith

/-- In the conditional-trust game with `v + cR < bR + bfo`, along the `TDD ↔ TDC` edge (`x = 1`,
`y = 0`), `f^R_C - f^R_D = bR + bfo - v - cR > 0`, so `TDC` fixation-dominates `TDD`. -/
theorem conditionalTrust_TDC_dominates_TDD (bU ε bP cP bR cR v u bfo : ℝ) {Z : ℕ} {β : ℝ}
    (hZ : 2 ≤ Z) (hβ : 0 < β) (hvcb : v + cR < bR + bfo) :
    (multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 2
        (pureRegulatorProfile 1 0 0) -
      multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 2
        (pureRegulatorProfile 1 0 1) = bR + bfo - v - cR) ∧
      fixationProb Z β (fun _ ↦ v + cR - bR - bfo) < 1 / (Z : ℝ) ∧
      1 / (Z : ℝ) < fixationProb Z β (fun _ ↦ bR + bfo - v - cR) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [conditionalTrust_regulator_fitness_diff]
    ring
  · exact fixationProb_lt_one_div_of_neg hZ hβ fun _ _ ↦ by linarith
  · exact one_div_lt_fixationProb_of_pos hZ hβ fun _ _ ↦ by linarith

/-- In both the extended regulator-reward and conditional-trust games with `cP < u`, along the
`TDC ↔ TCC` edge (`x = 1`, `z = 1`), `f^C_C - f^C_D = u - cP > 0`, so `TCC` fixation-dominates
`TDC`. -/
theorem bothModels_TCC_dominates_TDC (bU ε bP cP bR cR v u bfo : ℝ) {Z : ℕ} {β : ℝ}
    (hZ : 2 ≤ Z) (hβ : 0 < β) (hcu : cP < u) :
    (multilinearPayoff (rewardPayoff bU ε bP cP bR cR v u bfo) 1
        (pureCreatorProfile 1 0 1) -
      multilinearPayoff (rewardPayoff bU ε bP cP bR cR v u bfo) 1
        (pureCreatorProfile 1 1 1) = u - cP ∧
      multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 1
        (pureCreatorProfile 1 0 1) -
      multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 1
        (pureCreatorProfile 1 1 1) = u - cP) ∧
      fixationProb Z β (fun _ ↦ cP - u) < 1 / (Z : ℝ) ∧
      1 / (Z : ℝ) < fixationProb Z β (fun _ ↦ u - cP) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [reward_creator_fitness_diff]
    ring
  · rw [conditionalTrust_creator_fitness_diff]
    ring
  · exact fixationProb_lt_one_div_of_neg hZ hβ fun _ _ ↦ sub_neg.mpr hcu
  · exact one_div_lt_fixationProb_of_pos hZ hβ fun _ _ ↦ sub_pos.mpr hcu

/-- When all regulators defect (`z = 0`), the User fitness difference `f^U_{CT} - f^U_N` in the
conditional-trust game vanishes identically for every creator cooperation frequency `y`. -/
theorem conditionalTrust_user_fitness_diff_z_zero (bU ε bP cP bR cR v u bfo y : ℝ) :
    multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
        (pureUserProfile 0 y 0) -
      multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
        (pureUserProfile 1 y 0) = 0 := by
  rw [conditionalTrust_user_fitness_diff]
  ring

/-- In the conditional-trust game, when `1 ≤ Z`, the User transition `NDD ↔ TDD` (`y = 0`,
`z = 0`) is neutral (`fixationProb = 1 / Z` in both directions). -/
theorem conditionalTrust_neutral_NDD_TDD (bU ε bP cP bR cR v u bfo : ℝ)
    {Z : ℕ} {β : ℝ} (hZ : 1 ≤ Z) :
    fixationProb Z β (fun _ ↦
        multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
          (pureUserProfile 0 0 0) -
        multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
          (pureUserProfile 1 0 0)) = 1 / (Z : ℝ) ∧
      fixationProb Z β (fun _ ↦
        multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
          (pureUserProfile 1 0 0) -
        multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
          (pureUserProfile 0 0 0)) = 1 / (Z : ℝ) := by
  have hdiff :
      multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
          (pureUserProfile 0 0 0) -
        multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
          (pureUserProfile 1 0 0) = 0 :=
    conditionalTrust_user_fitness_diff_z_zero bU ε bP cP bR cR v u bfo 0
  have hrev :
      multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
          (pureUserProfile 1 0 0) -
        multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
          (pureUserProfile 0 0 0) = 0 := by
    linarith
  refine ⟨?_, ?_⟩
  · simpa only [hdiff] using fixationProb_zero_diff hZ β
  · simpa only [hrev] using fixationProb_zero_diff hZ β

/-- In the conditional-trust game, when `1 ≤ Z`, the User transition `NCD ↔ TCD` (`y = 1`,
`z = 0`) is neutral (`fixationProb = 1 / Z` in both directions). -/
theorem conditionalTrust_neutral_NCD_TCD (bU ε bP cP bR cR v u bfo : ℝ)
    {Z : ℕ} {β : ℝ} (hZ : 1 ≤ Z) :
    fixationProb Z β (fun _ ↦
        multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
          (pureUserProfile 0 1 0) -
        multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
          (pureUserProfile 1 1 0)) = 1 / (Z : ℝ) ∧
      fixationProb Z β (fun _ ↦
        multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
          (pureUserProfile 1 1 0) -
        multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
          (pureUserProfile 0 1 0)) = 1 / (Z : ℝ) := by
  have hdiff :
      multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
          (pureUserProfile 0 1 0) -
        multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
          (pureUserProfile 1 1 0) = 0 :=
    conditionalTrust_user_fitness_diff_z_zero bU ε bP cP bR cR v u bfo 1
  have hrev :
      multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
          (pureUserProfile 1 1 0) -
        multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
          (pureUserProfile 0 1 0) = 0 := by
    linarith
  refine ⟨?_, ?_⟩
  · simpa only [hdiff] using fixationProb_zero_diff hZ β
  · simpa only [hrev] using fixationProb_zero_diff hZ β

end

end Papers.arxiv_2403_09510
