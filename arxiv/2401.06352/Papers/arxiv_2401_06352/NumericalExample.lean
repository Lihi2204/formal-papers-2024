module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Liu, Chris Manzie, Peter M. Dower,
   "A Hamilton-Jacobi-Bellman Approach to Ellipsoidal Approximations of Reachable Sets for
   Linear Time-Varying Systems", arXiv:2401.06352 (v2), https://arxiv.org/abs/2401.06352, DOI:
   https://doi.org/10.1109/TAC.2024.3512619. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06352.LTVUnderApprox
public import Papers.arxiv_2401_06352.LTVOverApprox

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Remarks 7–8 and Section 5: Non-Ellipsoidal Sets, Forward Reachability, and Oscillator Example

This module formalizes Remarks 7 and 8 (`text/LTV_reachability.tex:454-461`) and the analytical
results of Section 5 (`text/numerical_examples.tex:1-37, 75`) from Vincent Liu, Chris Manzie, and
Peter M. Dower, *A Hamilton-Jacobi-Bellman Approach to Ellipsoidal Approximations of Reachable
Sets for Linear Time-Varying Systems*, `arXiv:2401.06352v2`. All results are proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2401.06352».underApprox_brs_ltv_of_subset`,
  `Papers.«arxiv-2401.06352».underApprox_brs_ltv_of_subset_assumption3`,
  `Papers.«arxiv-2401.06352».overApprox_brs_ltv_of_superset`,
  `Papers.«arxiv-2401.06352».brs_subset_overApprox_ltv_of_superset`: Remark 7 (extension of
  Theorems 5 and 6 to non-ellipsoidal input and terminal sets `U, X` via ellipsoidal inner and
  outer approximations).
* `Papers.«arxiv-2401.06352».IsUnderApproxIVP`, `Papers.«arxiv-2401.06352».IsOverApproxIVP`,
  `Papers.«arxiv-2401.06352».underApprox_frs_ltv`,
  `Papers.«arxiv-2401.06352».existsUnique_overApproxIVP`,
  `Papers.«arxiv-2401.06352».frs_subset_overApprox_ltv`,
  `Papers.«arxiv-2401.06352».mem_frontier_underApprox_and_frs_of_pmp`,
  `Papers.«arxiv-2401.06352».mem_frontier_overApprox_and_frs_of_boundary_sol`: Remark 8 (forward
  reachable set under- and over-approximations and tightness via time-reversed initial value
  problems).
* `Papers.«arxiv-2401.06352».oscillatorFreq`, `Papers.«arxiv-2401.06352».oscillatorA`,
  `Papers.«arxiv-2401.06352».oscillatorB`, `Papers.«arxiv-2401.06352».oscillator_posDef_sets`,
  `Papers.«arxiv-2401.06352».oscillator_overApprox_wellPosed_and_sound`,
  `Papers.«arxiv-2401.06352».oscillator_overApprox_concrete_witness`,
  `Papers.«arxiv-2401.06352».oscillator_underApprox_of_assumption3`,
  `Papers.«arxiv-2401.06352».oscillator_underApprox_antipodal_symmetry`,
  `Papers.«arxiv-2401.06352».oscillator_alg_tolerances_spec`: Section 5 forced parametric
  oscillator (`n = 2, m = 1, T = 1.5`) verification, joint assumption witnesses, recursive
  feasibility/infeasibility, and antipodal boundary symmetry.

## Source correspondence

- `remark: ellipsoidal approx: generalising input and terminal set`
  (`text/LTV_reachability.tex:454-457`): `underApprox_brs_ltv_of_subset`,
  `underApprox_brs_ltv_of_subset_assumption3`, `overApprox_brs_ltv_of_superset`,
  `brs_subset_overApprox_ltv_of_superset`.
- `remark: ellipsoidal approx: under and over approx for FRS`
  (`text/LTV_reachability.tex:458-461`): `IsUnderApproxIVP`, `IsOverApproxIVP`,
  `underApprox_frs_ltv`, `existsUnique_overApproxIVP`, `frs_subset_overApprox_ltv`,
  `mem_frontier_underApprox_and_frs_of_pmp`, `mem_frontier_overApprox_and_frs_of_boundary_sol`.
- `eq: numerical ex: forced oscillator system description`,
  `eq: numerical ex: forced oscillator ellipsoidal sets`,
  `text/numerical_examples.tex:1-37, 75`: `oscillatorFreq`, `oscillatorA`, `oscillatorB`,
  `oscillator_posDef_sets`, `oscillator_overApprox_wellPosed_and_sound`,
  `oscillator_overApprox_concrete_witness`, `oscillator_underApprox_of_assumption3`,
  `oscillator_underApprox_antipodal_symmetry`, `oscillator_alg_tolerances_spec`.

## Formalization notes

None for Remarks 7–8 or Section 5.
-/

public section

namespace Papers.arxiv_2401_06352

open Filter Function MeasureTheory Set Topology intervalIntegral
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology ContDiff

/-! ### Private Matrix, Flow-Field, and Time-Reversal Helpers -/

private lemma toEuclideanLin_one (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.toEuclideanLin (1 : Matrix n n ℝ) = LinearMap.id := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

private lemma toEuclideanLin_mul {m k n : Type*} [Fintype k] [DecidableEq k] [Fintype n]
    [DecidableEq n] (A : Matrix m k ℝ) (B : Matrix k n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma continuous_matrix_transpose (n : ℕ) :
    Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ Mᵀ :=
  ((Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap).continuous_of_finiteDimensional

private lemma continuousOn_matrix_mul {l k r : ℕ} {f : ℝ → Matrix (Fin l) (Fin k) ℝ}
    {g : ℝ → Matrix (Fin k) (Fin r) ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun t ↦ f t * g t) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hf hg ⊢; exact hf.matrix_mul hg

private lemma continuousOn_rev {α : Type*} [TopologicalSpace α]
    {f : ℝ → α} {t T : ℝ} (hf : ContinuousOn f (Icc t T)) :
    ContinuousOn (fun σ ↦ f (T - σ)) (Icc 0 (T - t)) := by
  have hsub : ContinuousOn (fun σ : ℝ ↦ T - σ) (Icc 0 (T - t)) :=
    (continuous_const.sub continuous_id).continuousOn
  exact (hf.comp hsub fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).congr fun _ _ ↦ rfl

private lemma continuousOn_neg_rev {α : Type*} [AddGroup α] [TopologicalSpace α] [ContinuousNeg α]
    {f : ℝ → α} {t T : ℝ} (ht0 : 0 ≤ t) (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (fun σ ↦ -f (T - σ)) (Icc 0 (T - t)) := by
  have hsub : ContinuousOn (fun σ : ℝ ↦ T - σ) (Icc 0 (T - t)) :=
    (continuous_const.sub continuous_id).continuousOn
  exact ((hf.comp hsub fun _ hτ ↦
    ⟨by linarith [ht0, hτ.2], by linarith [hτ.1]⟩).neg).congr fun _ _ ↦ rfl

private lemma ltvField_neg_rev {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (T : ℝ) :
    (fun τ x u ↦ -(ltvField A B (T - τ) x u)) =
      ltvField (fun σ ↦ -A (T - σ)) (fun σ ↦ -B (T - σ)) := by
  ext τ x u i
  simp [ltvField_apply, map_neg]; ring

private lemma isControlFlowFieldOn_ltvField_loc {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (p : EuclideanSpace ℝ (Fin m)) (P : Matrix (Fin m) (Fin m) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T)) :
    ∃ Lf : ℝ, Dynamics.IsControlFlowFieldOn (ltvField A B) (ellipsoidSet p P) 0 T Lf :=
  isControlFlowFieldOn_ltvField p P hT hA hB

private lemma backwardReachableSet_mono_left_right
    {E U₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace U₀]
    {f : ℝ → E → U₀ → E} {U₁ U₂ : Set U₀} {t T : ℝ} {X₁ X₂ : Set E}
    (hU : U₁ ⊆ U₂) (hX : X₁ ⊆ X₂) :
    Dynamics.backwardReachableSet f U₁ t T X₁ ⊆ Dynamics.backwardReachableSet f U₂ t T X₂ := by
  intro x hx
  obtain ⟨u, hu, hxT⟩ := Dynamics.mem_backwardReachableSet_iff.mp hx
  exact Dynamics.mem_backwardReachableSet_iff.mpr
    ⟨u, Dynamics.isAdmissibleControlOn_iff.mpr
      ⟨fun s hs ↦ hU (hu.mem_of_mem_Icc hs), hu.aestronglyMeasurable⟩, hX hxT⟩

private lemma measurePreserving_sub_left_Icc (t T : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ T - s) (volume.restrict (Icc 0 (T - t)))
      (volume.restrict (Icc t T)) := by
  have hmp : MeasurePreserving (fun s : ℝ ↦ T - s) (volume : Measure ℝ) (volume : Measure ℝ) :=
    Measure.measurePreserving_sub_left (volume : Measure ℝ) T
  have hemb := (Homeomorph.subLeft T).isClosedEmbedding.measurableEmbedding
  have hres := hmp.restrict_preimage_emb hemb (Icc t T)
  have heq : (fun s : ℝ ↦ T - s) ⁻¹' Icc t T = Icc 0 (T - t) := by
    ext s; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  rwa [heq] at hres

private lemma measurePreserving_sub_left_Icc' (t T : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ T - s) (volume.restrict (Icc t T))
      (volume.restrict (Icc 0 (T - t))) := by
  have hmp : MeasurePreserving (fun s : ℝ ↦ T - s) (volume : Measure ℝ) (volume : Measure ℝ) :=
    Measure.measurePreserving_sub_left (volume : Measure ℝ) T
  have hemb := (Homeomorph.subLeft T).isClosedEmbedding.measurableEmbedding
  have hres := hmp.restrict_preimage_emb hemb (Icc 0 (T - t))
  have heq : (fun s : ℝ ↦ T - s) ⁻¹' Icc 0 (T - t) = Icc t T := by
    ext s; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  rwa [heq] at hres

private lemma isAdmissibleControlOn_rev_zero {U₀ : Type*} [TopologicalSpace U₀] {U : Set U₀}
    {t T : ℝ} {u : ℝ → U₀} (hu : Dynamics.IsAdmissibleControlOn U t T u) :
    Dynamics.IsAdmissibleControlOn U 0 (T - t) (fun τ ↦ u (T - τ)) :=
  Dynamics.isAdmissibleControlOn_iff.mpr
    ⟨fun _ hτ ↦ hu.mem_of_mem_Icc ⟨by linarith [hτ.2], by linarith [hτ.1]⟩,
      hu.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_sub_left_Icc t T).quasiMeasurePreserving⟩

private lemma isAdmissibleControlOn_rev_Icc {U₀ : Type*} [TopologicalSpace U₀] {U : Set U₀}
    {t T : ℝ} {u : ℝ → U₀} (hu : Dynamics.IsAdmissibleControlOn U 0 (T - t) u) :
    Dynamics.IsAdmissibleControlOn U t T (fun s ↦ u (T - s)) :=
  Dynamics.isAdmissibleControlOn_iff.mpr
    ⟨fun _ hs ↦ hu.mem_of_mem_Icc ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      hu.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_sub_left_Icc' t T).quasiMeasurePreserving⟩

private lemma isControlFlowFieldOn_rev {E U₀ : Type*} [NormedAddCommGroup E]
    [TopologicalSpace U₀] {f : ℝ → E → U₀ → E} {U : Set U₀} {t T Lf : ℝ} (ht0 : 0 ≤ t)
    (htT : t ≤ T) (hf : Dynamics.IsControlFlowFieldOn f U 0 T Lf) :
    Dynamics.IsControlFlowFieldOn (fun τ x u ↦ -f (T - τ) x u) U 0 (T - t) Lf := by
  rw [Dynamics.isControlFlowFieldOn_iff]
  refine ⟨sub_nonneg.mpr htT, hf.lip_nonneg, ?_, ?_⟩
  · have hcont_rev : ContinuousOn (fun q : (ℝ × E) × U₀ ↦ ((T - q.1.1, q.1.2), q.2))
        ((Icc 0 (T - t) ×ˢ Set.univ) ×ˢ U) :=
      (((continuous_const.sub (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd).continuousOn
    refine ((hf.continuousOn.comp hcont_rev ?_).neg).congr fun _ _ ↦ rfl
    rintro ⟨⟨τ, x⟩, u⟩ ⟨⟨hτ, _⟩, hu⟩
    exact ⟨⟨⟨by linarith [ht0, hτ.2], by linarith [hτ.1]⟩, mem_univ x⟩, hu⟩
  · intro τ hτ u hu x y
    have hs : T - τ ∈ Icc 0 T := ⟨by linarith [ht0, hτ.2], by linarith [hτ.1]⟩
    simpa only [neg_sub_neg, norm_sub_rev] using hf.lipschitz_state hs hu x y

private lemma forwardReachableSet_eq_backwardReachableSet_rev_zero
    {E U₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → E → U₀ → E} {U : Set U₀} {t T Lf : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hf : Dynamics.IsControlFlowFieldOn f U 0 T Lf) (hU : IsCompact U) (X : Set E) :
    Dynamics.forwardReachableSet f U t T X =
      Dynamics.backwardReachableSet (fun τ x u ↦ -f (T - τ) x u) U 0 (T - t) X := by
  let f_rev : ℝ → E → U₀ → E := fun τ x u ↦ -f (T - τ) x u
  have hf_tT : Dynamics.IsControlFlowFieldOn f U t T Lf := hf.mono ht0 htT le_rfl
  have hf_rev : Dynamics.IsControlFlowFieldOn f_rev U 0 (T - t) Lf :=
    isControlFlowFieldOn_rev ht0 htT hf
  ext y; rw [Dynamics.mem_forwardReachableSet_iff, Dynamics.mem_backwardReachableSet_iff]
  constructor
  · rintro ⟨x, hxX, u, hu, rfl⟩
    let u_rev : ℝ → U₀ := fun τ ↦ u (T - τ)
    have hu_rev : Dynamics.IsAdmissibleControlOn U 0 (T - t) u_rev :=
      isAdmissibleControlOn_rev_zero hu
    let z : ℝ → E := fun τ ↦ Dynamics.controlFlow f (T - τ) t x u
    have hsub_t : ContinuousOn (fun σ : ℝ ↦ T - σ) (Icc 0 (T - t)) :=
      (continuous_const.sub continuous_id).continuousOn
    have hz_cont : ContinuousOn z (Icc 0 (T - t)) :=
      (Dynamics.continuousOn_controlFlow_forward hf_tT hU hu (left_mem_Icc.mpr htT) x).comp
        hsub_t fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hz_int : ∀ r ∈ Icc 0 (T - t), z r = z 0 + ∫ τ in 0..r, f_rev τ (z τ) (u_rev τ) := by
      intro r hr
      let φ : ℝ → E := fun s ↦ f s (Dynamics.controlFlow f s t x u) (u s)
      have hφ_int : IntervalIntegrable φ volume t T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr
          ((hf_tT.isCaratheodoryLipschitzOn hU hu).integrableOn_comp
            (Dynamics.continuousOn_controlFlow_forward hf_tT hU hu (left_mem_Icc.mpr htT) x))
      have hT_eq := Dynamics.controlFlow_eq_add_intervalIntegral hf_tT hU hu
        (left_mem_Icc.mpr htT) x T (right_mem_Icc.mpr htT)
      have hr_eq := Dynamics.controlFlow_eq_add_intervalIntegral hf_tT hU hu
        (left_mem_Icc.mpr htT) x (T - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have hTr_uIcc : T - r ∈ uIcc t T :=
        uIcc_of_le htT ▸ ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hφ_int.mono_set (uIcc_subset_uIcc_left hTr_uIcc))
        (hφ_int.mono_set (uIcc_subset_uIcc_right hTr_uIcc))
      have hsub : ∫ τ in 0..r, f_rev τ (z τ) (u_rev τ) = -(∫ s in T - r..T, φ s) := by
        dsimp only [f_rev, z, u_rev]
        rw [intervalIntegral.integral_neg,
          intervalIntegral.integral_comp_sub_left (fun s ↦ φ s) T, sub_zero]
      dsimp only [φ] at hadd hsub
      rw [← hadd] at hT_eq
      dsimp only [z]; rw [sub_zero, hsub, hT_eq, hr_eq]; abel
    have hflow_rev := Dynamics.eq_controlFlow_of_eq_add_intervalIntegral hf_rev hU hu_rev
      (left_mem_Icc.mpr (sub_nonneg.mpr htT)) hz_cont hz_int (T - t)
      (right_mem_Icc.mpr (sub_nonneg.mpr htT))
    refine ⟨u_rev, hu_rev, ?_⟩
    dsimp only [z, f_rev] at hflow_rev
    rw [sub_sub_cancel, sub_zero, Dynamics.controlFlow_self] at hflow_rev
    rwa [← hflow_rev]
  · rintro ⟨u_rev, hu_rev, hyX⟩
    let u : ℝ → U₀ := fun s ↦ u_rev (T - s)
    have hu : Dynamics.IsAdmissibleControlOn U t T u := isAdmissibleControlOn_rev_Icc hu_rev
    let x := Dynamics.controlFlow f_rev (T - t) 0 y u_rev
    let z : ℝ → E := fun s ↦ Dynamics.controlFlow f_rev (T - s) 0 y u_rev
    have hsub_t : ContinuousOn (fun s : ℝ ↦ T - s) (Icc t T) :=
      (continuous_const.sub continuous_id).continuousOn
    have hz_cont : ContinuousOn z (Icc t T) :=
      (Dynamics.continuousOn_controlFlow_forward hf_rev hU hu_rev
        (left_mem_Icc.mpr (sub_nonneg.mpr htT)) y).comp
        hsub_t fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hz_int : ∀ s ∈ Icc t T, z s = z t + ∫ r in t..s, f r (z r) (u r) := by
      intro s hs
      let φ_rev : ℝ → E := fun τ ↦ f_rev τ (Dynamics.controlFlow f_rev τ 0 y u_rev) (u_rev τ)
      have hφ_int : IntervalIntegrable φ_rev volume 0 (T - t) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (sub_nonneg.mpr htT)).mpr
          ((hf_rev.isCaratheodoryLipschitzOn hU hu_rev).integrableOn_comp
            (Dynamics.continuousOn_controlFlow_forward hf_rev hU hu_rev
              (left_mem_Icc.mpr (sub_nonneg.mpr htT)) y))
      have hTt_eq := Dynamics.controlFlow_eq_add_intervalIntegral hf_rev hU hu_rev
        (left_mem_Icc.mpr (sub_nonneg.mpr htT)) y (T - t)
        (right_mem_Icc.mpr (sub_nonneg.mpr htT))
      have hs_eq := Dynamics.controlFlow_eq_add_intervalIntegral hf_rev hU hu_rev
        (left_mem_Icc.mpr (sub_nonneg.mpr htT)) y (T - s)
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hTs_uIcc : T - s ∈ uIcc 0 (T - t) :=
        uIcc_of_le (sub_nonneg.mpr htT) ▸ ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hφ_int.mono_set (uIcc_subset_uIcc_left hTs_uIcc))
        (hφ_int.mono_set (uIcc_subset_uIcc_right hTs_uIcc))
      have hrev : ∫ r in t..s, f r (z r) (u r) = -(∫ τ in T - s..T - t, φ_rev τ) := by
        have hid : ∫ r in t..s, f r (z r) (u r) = ∫ r in t..s, -φ_rev (T - r) :=
          intervalIntegral.integral_congr fun r _ ↦ by
            simp only [φ_rev, f_rev, z, u, sub_sub_cancel, neg_neg]
        rw [hid, intervalIntegral.integral_neg,
          intervalIntegral.integral_comp_sub_left (fun τ ↦ φ_rev τ) T]
      dsimp only [φ_rev] at hadd hrev
      rw [← hadd] at hTt_eq
      dsimp only [z]; rw [hrev, hTt_eq, hs_eq]; abel
    have hflow := Dynamics.eq_controlFlow_of_eq_add_intervalIntegral hf_tT hU hu
      (left_mem_Icc.mpr htT) hz_cont hz_int T (right_mem_Icc.mpr htT)
    refine ⟨x, hyX, u, hu, ?_⟩
    dsimp only [z, x] at hflow ⊢
    rw [sub_self, Dynamics.controlFlow_self] at hflow; exact hflow.symm

private lemma hasDerivAt_rev_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {g' : E} {T τ : ℝ} (hg : HasDerivAt g g' (T - τ)) :
    HasDerivAt (fun s ↦ g (T - s)) (-g') τ := by
  have hd : HasDerivAt (fun s : ℝ ↦ T - s) (-1) τ :=
    (((hasDerivAt_const τ T).sub (hasDerivAt_id τ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (zero_sub 1)
  exact ((hg.scomp τ hd).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by simp)

private lemma eq_of_continuousOn_Icc_of_hasDerivAt_zero_loc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} {f : ℝ → E}
    (hcont : ContinuousOn f (Icc 0 T)) (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt f 0 t)
    (t : ℝ) (htIcc : t ∈ Icc 0 T) : f t = f T := by
  have hsub : Set.uIcc t T ⊆ Icc 0 T := by
    rw [Set.uIcc_of_le htIcc.2]; exact Icc_subset_Icc_left htIcc.1
  have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right (hcont.mono hsub)
    (fun s hs ↦ by
      rw [min_eq_left htIcc.2, max_eq_right htIcc.2] at hs
      exact (hderiv s ⟨htIcc.1.trans_lt hs.1, hs.2⟩).hasDerivWithinAt)
    IntervalIntegrable.zero
  simp only [Pi.zero_apply, intervalIntegral.integral_zero] at hint
  exact (sub_eq_zero.mp hint.symm).symm

/-! ### 1. Remark 7: Non-Ellipsoidal Input and Terminal Sets -/

section Remark7

/-- **Remark 7 (under-approximation)** (`remark: ellipsoidal approx: generalising input and
terminal set`, `text/LTV_reachability.tex:454-457`): if general (non-ellipsoidal) input and
terminal sets `U, X` are under-approximated by ellipsoids `ellipsoidSet p P ⊆ U` and
`ellipsoidSet x_e X_e ⊆ X`, then any finite family `(S i, q i, Q i)` solving the
under-approximation FVP produces a union under-approximating
`Dynamics.backwardReachableSet (ltvField A B) U t T X` on `[0, T]`. -/
theorem underApprox_brs_ltv_of_subset {n m n_q : ℕ} [NeZero n_q]
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hU : ellipsoidSet p P ⊆ U) (hX : ellipsoidSet x_e X_e ⊆ X)
    {T : ℝ} (hT : 0 < T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hP : P.PosDef) (hXe : X_e.PosDef)
    {S : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n)} {Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hFVP : ∀ i : Fin n_q, IsUnderApproxFVP A B p P x_e X_e T (S i) (q i) (Q i)) :
    ∀ t ∈ Icc 0 T, (⋃ i : Fin n_q, ellipsoidSet (q i t) (Q i t)) ⊆
      Dynamics.backwardReachableSet (ltvField A B) U t T X := fun t ht ↦
  (underApprox_brs_ltv hT hA hB hP hXe hFVP t ht).trans
    (backwardReachableSet_mono_left_right hU hX)

/-- Wrapper for **Remark 7 (under-approximation)** under **Assumption 3**. -/
theorem underApprox_brs_ltv_of_subset_assumption3 {n m n_q : ℕ} [NeZero n_q]
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hU : ellipsoidSet p P ⊆ U) (hX : ellipsoidSet x_e X_e ⊆ X)
    {T : ℝ} (hT : 0 < T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hP : P.PosDef) (hXe : X_e.PosDef) {S : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hAssump : ∀ i : Fin n_q, HasUniqueUnderApproxFVPSol A B p P x_e X_e T (S i)) :
    ∃ (q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n))
      (Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ),
      (∀ i : Fin n_q, IsUnderApproxFVP A B p P x_e X_e T (S i) (q i) (Q i)) ∧
      ∀ t ∈ Icc 0 T, (⋃ i : Fin n_q, ellipsoidSet (q i t) (Q i t)) ⊆
        Dynamics.backwardReachableSet (ltvField A B) U t T X := by
  simp_rw [hasUniqueUnderApproxFVPSol_iff] at hAssump
  choose q Q hFVP _ using hAssump
  exact ⟨q, Q, hFVP, underApprox_brs_ltv_of_subset hU hX hT hA hB hP hXe hFVP⟩

/-- **Remark 7 (over-approximation, full Theorem 6 conclusion)** (`remark: ellipsoidal approx:
generalising input and terminal set`, `text/LTV_reachability.tex:454-457`): if general input and
terminal sets `U, X` are over-approximated by `U ⊆ ellipsoidSet p P` and
`X ⊆ ellipsoidSet x_e X_e`, then both assertions of Theorem 6 hold on `[0, T]` with the explicit
Duhamel center and shape solutions `overApproxCenter` and `overApproxShape`. -/
theorem overApprox_brs_ltv_of_superset {n m n_q : ℕ} [NeZero n_q]
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hU : U ⊆ ellipsoidSet p P) (hX : X ⊆ ellipsoidSet x_e X_e)
    {T : ℝ} (hT : 0 < T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hP : P.PosDef) (hXe : X_e.PosDef) {κ : Fin n_q → ℝ → ℝ}
    (hκ_cont : ∀ i : Fin n_q, ContinuousOn (κ i) (Icc 0 T))
    (hκ_pos : ∀ i : Fin n_q, ∀ t ∈ Icc 0 T, 0 < κ i t) :
    (∀ i : Fin n_q,
      IsOverApproxFVP A B p P x_e X_e T (κ i) (overApproxCenter A B p x_e T)
          (overApproxShape A B P X_e (κ i) T) ∧
        ∀ (q : ℝ → EuclideanSpace ℝ (Fin n)) (Q : ℝ → Matrix (Fin n) (Fin n) ℝ),
          IsOverApproxFVP A B p P x_e X_e T (κ i) q Q →
            ∀ t ∈ Icc 0 T,
              q t = overApproxCenter A B p x_e T t ∧
                Q t = overApproxShape A B P X_e (κ i) T t) ∧
      ∀ t ∈ Icc 0 T,
        Dynamics.backwardReachableSet (ltvField A B) U t T X ⊆
          ⋂ i : Fin n_q,
            ellipsoidSet (overApproxCenter A B p x_e T t)
              (overApproxShape A B P X_e (κ i) T t) := by
  have huniq : ∀ i : Fin n_q,
      IsOverApproxFVP A B p P x_e X_e T (κ i) (overApproxCenter A B p x_e T)
          (overApproxShape A B P X_e (κ i) T) ∧
        ∀ (q : ℝ → EuclideanSpace ℝ (Fin n)) (Q : ℝ → Matrix (Fin n) (Fin n) ℝ),
          IsOverApproxFVP A B p P x_e X_e T (κ i) q Q →
            ∀ t ∈ Icc 0 T,
              q t = overApproxCenter A B p x_e T t ∧
                Q t = overApproxShape A B P X_e (κ i) T t :=
    fun i ↦ existsUnique_overApproxFVP hT hA hB hP hXe (hκ_cont i) (hκ_pos i)
  refine ⟨huniq, fun t ht ↦ (backwardReachableSet_mono_left_right hU hX).trans ?_⟩
  exact brs_subset_overApprox_ltv hT hA hB hP hXe hκ_cont hκ_pos (fun i ↦ (huniq i).1) t ht

/-- **Remark 7 (over-approximation inclusion for any FVP family)**: if `U ⊆ ellipsoidSet p P`
and `X ⊆ ellipsoidSet x_e X_e`, any solution family `(q, Q)` to `IsOverApproxFVP` yields an
over-approximation of `Dynamics.backwardReachableSet (ltvField A B) U t T X`. -/
theorem brs_subset_overApprox_ltv_of_superset {n m n_q : ℕ} [NeZero n_q]
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hU : U ⊆ ellipsoidSet p P) (hX : X ⊆ ellipsoidSet x_e X_e)
    {T : ℝ} (hT : 0 < T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hP : P.PosDef) (hXe : X_e.PosDef) {κ : Fin n_q → ℝ → ℝ}
    (hκ_cont : ∀ i : Fin n_q, ContinuousOn (κ i) (Icc 0 T))
    (hκ_pos : ∀ i : Fin n_q, ∀ t ∈ Icc 0 T, 0 < κ i t)
    {q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n)} {Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hFVP : ∀ i : Fin n_q, IsOverApproxFVP A B p P x_e X_e T (κ i) (q i) (Q i)) :
    ∀ t ∈ Icc 0 T,
      Dynamics.backwardReachableSet (ltvField A B) U t T X ⊆
        ⋂ i : Fin n_q, ellipsoidSet (q i t) (Q i t) := fun t ht ↦
  (backwardReachableSet_mono_left_right hU hX).trans
    (brs_subset_overApprox_ltv hT hA hB hP hXe hκ_cont hκ_pos hFVP t ht)

end Remark7

/-! ### 2. Remark 8: Forward Reachable Sets via Time-Reversed Initial Value Problems -/

section Remark8

/-- Forward under-approximation initial value problem (IVP) from `Remark 8`
(`remark: ellipsoidal approx: under and over approx for FRS`, `text/LTV_reachability.tex:458-461`):
`q t = x_e`, `Q t = X_e`, `q̇ = A q + B p`, and `Q̇ = A Q + Q Aᵀ + underForcingOp B P S s Q` on
`[t, T]`. -/
def IsUnderApproxIVP {n m : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (P : Matrix (Fin m) (Fin m) ℝ)
    (x_e : EuclideanSpace ℝ (Fin n)) (X_e : Matrix (Fin n) (Fin n) ℝ)
    (t T : ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ContinuousOn S (Icc t T) ∧ (∀ s ∈ Icc t T, S s ∈ Matrix.orthogonalGroup (Fin n) ℝ) ∧
    ContinuousOn q (Icc t T) ∧ ContinuousOn Q (Icc t T) ∧ (∀ s ∈ Icc t T, (Q s).PosDef) ∧
    q t = x_e ∧ Q t = X_e ∧
    (∀ s ∈ Ioo t T, HasDerivAt q ((A s).toEuclideanLin (q s) + (B s).toEuclideanLin p) s) ∧
    (∀ s ∈ Ioo t T, HasDerivAt Q (A s * Q s + Q s * (A s)ᵀ + underForcingOp B P S s (Q s)) s)

/-- Function-level unfolding of `IsUnderApproxIVP`. -/
theorem isUnderApproxIVP_def {n m : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (P : Matrix (Fin m) (Fin m) ℝ)
    (x_e : EuclideanSpace ℝ (Fin n)) (X_e : Matrix (Fin n) (Fin n) ℝ)
    (t T : ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsUnderApproxIVP A B p P x_e X_e t T S q Q =
      (ContinuousOn S (Icc t T) ∧ (∀ s ∈ Icc t T, S s ∈ Matrix.orthogonalGroup (Fin n) ℝ) ∧
        ContinuousOn q (Icc t T) ∧ ContinuousOn Q (Icc t T) ∧ (∀ s ∈ Icc t T, (Q s).PosDef) ∧
        q t = x_e ∧ Q t = X_e ∧
        (∀ s ∈ Ioo t T, HasDerivAt q ((A s).toEuclideanLin (q s) + (B s).toEuclideanLin p) s) ∧
        (∀ s ∈ Ioo t T,
          HasDerivAt Q (A s * Q s + Q s * (A s)ᵀ + underForcingOp B P S s (Q s)) s)) := by rfl

/-- Equivalence characterization of `IsUnderApproxIVP`. -/
@[simp, grind =]
theorem isUnderApproxIVP_iff {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {t T : ℝ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsUnderApproxIVP A B p P x_e X_e t T S q Q ↔
      ContinuousOn S (Icc t T) ∧ (∀ s ∈ Icc t T, S s ∈ Matrix.orthogonalGroup (Fin n) ℝ) ∧
        ContinuousOn q (Icc t T) ∧ ContinuousOn Q (Icc t T) ∧ (∀ s ∈ Icc t T, (Q s).PosDef) ∧
        q t = x_e ∧ Q t = X_e ∧
        (∀ s ∈ Ioo t T, HasDerivAt q ((A s).toEuclideanLin (q s) + (B s).toEuclideanLin p) s) ∧
        (∀ s ∈ Ioo t T,
          HasDerivAt Q (A s * Q s + Q s * (A s)ᵀ + underForcingOp B P S s (Q s)) s) := Iff.rfl

/-- Forward over-approximation initial value problem (IVP) from `Remark 8`
(`remark: ellipsoidal approx: under and over approx for FRS`, `text/LTV_reachability.tex:458-461`):
`q t = x_e`, `Q t = X_e`, `q̇ = A q + B p`, and `Q̇ = A Q + Q Aᵀ + overForcingOp B P κ s Q` on
`[t, T]`. -/
def IsOverApproxIVP {n m : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (P : Matrix (Fin m) (Fin m) ℝ)
    (x_e : EuclideanSpace ℝ (Fin n)) (X_e : Matrix (Fin n) (Fin n) ℝ)
    (t T : ℝ) (κ : ℝ → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ContinuousOn q (Icc t T) ∧ ContinuousOn Q (Icc t T) ∧ (∀ s ∈ Icc t T, (Q s).PosDef) ∧
    q t = x_e ∧ Q t = X_e ∧
    (∀ s ∈ Ioo t T, HasDerivAt q ((A s).toEuclideanLin (q s) + (B s).toEuclideanLin p) s) ∧
    (∀ s ∈ Ioo t T, HasDerivAt Q (A s * Q s + Q s * (A s)ᵀ + overForcingOp B P κ s (Q s)) s)

/-- Function-level unfolding of `IsOverApproxIVP`. -/
theorem isOverApproxIVP_def {n m : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (P : Matrix (Fin m) (Fin m) ℝ)
    (x_e : EuclideanSpace ℝ (Fin n)) (X_e : Matrix (Fin n) (Fin n) ℝ)
    (t T : ℝ) (κ : ℝ → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsOverApproxIVP A B p P x_e X_e t T κ q Q =
      (ContinuousOn q (Icc t T) ∧ ContinuousOn Q (Icc t T) ∧ (∀ s ∈ Icc t T, (Q s).PosDef) ∧
        q t = x_e ∧ Q t = X_e ∧
        (∀ s ∈ Ioo t T, HasDerivAt q ((A s).toEuclideanLin (q s) + (B s).toEuclideanLin p) s) ∧
        (∀ s ∈ Ioo t T,
          HasDerivAt Q (A s * Q s + Q s * (A s)ᵀ + overForcingOp B P κ s (Q s)) s)) := by rfl

/-- Equivalence characterization of `IsOverApproxIVP`. -/
@[simp, grind =]
theorem isOverApproxIVP_iff {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {t T : ℝ} {κ : ℝ → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsOverApproxIVP A B p P x_e X_e t T κ q Q ↔
      ContinuousOn q (Icc t T) ∧ ContinuousOn Q (Icc t T) ∧ (∀ s ∈ Icc t T, (Q s).PosDef) ∧
        q t = x_e ∧ Q t = X_e ∧
        (∀ s ∈ Ioo t T, HasDerivAt q ((A s).toEuclideanLin (q s) + (B s).toEuclideanLin p) s) ∧
        (∀ s ∈ Ioo t T,
          HasDerivAt Q (A s * Q s + Q s * (A s)ᵀ + overForcingOp B P κ s (Q s)) s) := Iff.rfl

private lemma qStarOp_neg_B {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (T τ : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    qStarOp (fun σ ↦ -B (T - σ)) P τ Q = qStarOp B P (T - τ) Q := by
  simp only [qStarOp_apply, Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]

private lemma underForcingOp_neg_B {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ) (T τ : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    underForcingOp (fun σ ↦ -B (T - σ)) P (fun σ ↦ S (T - σ)) τ Q =
      underForcingOp B P S (T - τ) Q := by
  simp only [underForcingOp_apply, qStarOp_neg_B]

private lemma overForcingOp_neg_B {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ → ℝ) (T τ : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    overForcingOp (fun σ ↦ -B (T - σ)) P (fun σ ↦ κ (T - σ)) τ Q =
      overForcingOp B P κ (T - τ) Q := by
  simp only [overForcingOp_apply, Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]

private lemma isUnderApproxIVP_rev {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {t T : ℝ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hIVP : IsUnderApproxIVP A B p P x_e X_e t T S q Q) :
    IsUnderApproxFVP (fun σ ↦ -A (T - σ)) (fun σ ↦ -B (T - σ)) p P x_e X_e (T - t)
      (fun σ ↦ S (T - σ)) (fun σ ↦ q (T - σ)) (fun σ ↦ Q (T - σ)) := by
  rw [isUnderApproxIVP_iff] at hIVP
  rw [isUnderApproxFVP_iff]
  rcases hIVP with ⟨hS_c, hS_o, hq_c, hQ_c, hQ_pd, hqt, hQt, hq_d, hQ_d⟩
  have hmap : MapsTo (fun σ : ℝ ↦ T - σ) (Icc 0 (T - t)) (Icc t T) := fun _ hτ ↦
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  refine ⟨continuousOn_rev hS_c, fun _ hτ ↦ hS_o _ (hmap hτ), continuousOn_rev hq_c,
    continuousOn_rev hQ_c, fun _ hτ ↦ hQ_pd _ (hmap hτ), ?_, ?_, ?_, ?_⟩
  · simpa only [sub_sub_cancel] using hqt
  · simpa only [sub_sub_cancel] using hQt
  · intro τ hτ
    have hd := hasDerivAt_rev_comp (hq_d (T - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
    refine hd.congr_deriv ?_
    simp only [map_neg, LinearMap.neg_apply]; abel
  · intro τ hτ
    have hd := hasDerivAt_rev_comp (hQ_d (T - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
    refine hd.congr_deriv ?_
    rw [underForcingOp_neg_B]
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg]; abel

private lemma isOverApproxIVP_iff_rev {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {t T : ℝ} {κ : ℝ → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsOverApproxIVP A B p P x_e X_e t T κ q Q ↔
      IsOverApproxFVP (fun σ ↦ -A (T - σ)) (fun σ ↦ -B (T - σ)) p P x_e X_e (T - t)
        (fun σ ↦ κ (T - σ)) (fun σ ↦ q (T - σ)) (fun σ ↦ Q (T - σ)) := by
  rw [isOverApproxIVP_iff, isOverApproxFVP_iff]
  have hmap₀ : MapsTo (fun σ : ℝ ↦ T - σ) (Icc 0 (T - t)) (Icc t T) := fun _ hτ ↦
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hmap₁ : MapsTo (fun s : ℝ ↦ T - s) (Icc t T) (Icc 0 (T - t)) := fun _ hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  constructor
  · rintro ⟨hq_c, hQ_c, hQ_pd, hqt, hQt, hq_d, hQ_d⟩
    refine ⟨continuousOn_rev hq_c, continuousOn_rev hQ_c, fun _ hτ ↦ hQ_pd _ (hmap₀ hτ),
      by simpa only [sub_sub_cancel] using hqt, by simpa only [sub_sub_cancel] using hQt,
      fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
    · refine (hasDerivAt_rev_comp (hq_d _ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)).congr_deriv
        ?_
      simp only [map_neg, LinearMap.neg_apply]; abel
    · refine (hasDerivAt_rev_comp (hQ_d _ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)).congr_deriv
        ?_
      rw [overForcingOp_neg_B]
      simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg]; abel
  · rintro ⟨hq_c, hQ_c, hQ_pd, hqt, hQt, hq_d, hQ_d⟩
    have hsub₁ : ContinuousOn (fun s : ℝ ↦ T - s) (Icc t T) :=
      (continuous_const.sub continuous_id).continuousOn
    refine ⟨(hq_c.comp hsub₁ hmap₁).congr fun _ _ ↦ by
        simp only [Function.comp_apply, sub_sub_cancel],
      (hQ_c.comp hsub₁ hmap₁).congr fun _ _ ↦ by
        simp only [Function.comp_apply, sub_sub_cancel],
      fun s hs ↦ by simpa only [sub_sub_cancel] using hQ_pd _ (hmap₁ hs),
      by simpa only [sub_sub_cancel] using hqt, by simpa only [sub_sub_cancel] using hQt,
      fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hd := hasDerivAt_rev_comp (hq_d (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
        by simp only [sub_sub_cancel])).congr_deriv ?_
      simp only [sub_sub_cancel, map_neg, LinearMap.neg_apply, neg_add_rev, neg_neg]; abel
    · have hd := hasDerivAt_rev_comp (hQ_d (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
        by simp only [sub_sub_cancel])).congr_deriv ?_
      rw [overForcingOp_neg_B, sub_sub_cancel]
      simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg]; abel

/-- **Remark 8 (under-approximation of `forwardReachableSet`)** (`remark: ellipsoidal approx:
under and over approx for FRS`, `text/LTV_reachability.tex:458-461`): if `(S i, q i, Q i)` solves
the forward under-approximation IVP on `[t, T]` for `0 ≤ t ≤ T`, then the terminal union
`⋃ i, ellipsoidSet (q i T) (Q i T)` under-approximates `Dynamics.forwardReachableSet (ltvField A B)
(ellipsoidSet p P) t T (ellipsoidSet x_e X_e)`. -/
theorem underApprox_frs_ltv {n m n_q : ℕ} [NeZero n_q]
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hP : P.PosDef) (hXe : X_e.PosDef)
    {S : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n)} {Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hIVP : ∀ i : Fin n_q, IsUnderApproxIVP A B p P x_e X_e t T (S i) (q i) (Q i)) :
    (⋃ i : Fin n_q, ellipsoidSet (q i T) (Q i T)) ⊆
      Dynamics.forwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
        (ellipsoidSet x_e X_e) := by
  rcases eq_or_lt_of_le htT with rfl | htT_lt
  · rw [Dynamics.forwardReachableSet_self _ (nonempty_ellipsoidSet p P)]
    intro x hx; rcases mem_iUnion.mp hx with ⟨i, hxi⟩
    have hivp := isUnderApproxIVP_iff.mp (hIVP i)
    rwa [hivp.2.2.2.2.2.1, hivp.2.2.2.2.2.2.1] at hxi
  · obtain ⟨Lf, hflow⟩ := isControlFlowFieldOn_ltvField_loc p P (ht0.trans htT) hA hB
    rw [forwardReachableSet_eq_backwardReachableSet_rev_zero ht0 htT hflow
      (isCompact_ellipsoidSet p hP), ltvField_neg_rev]
    have hA_rev := continuousOn_neg_rev ht0 hA (t := t)
    have hB_rev := continuousOn_neg_rev ht0 hB (t := t)
    have hres := underApprox_brs_ltv (sub_pos.mpr htT_lt) hA_rev hB_rev hP hXe
      (fun i ↦ isUnderApproxIVP_rev (hIVP i)) 0 (left_mem_Icc.mpr (sub_pos.mpr htT_lt).le)
    simp only [sub_zero] at hres
    exact hres

/-- **Remark 8 (existence and uniqueness of forward over-approximation IVP)** (`remark:
ellipsoidal approx: under and over approx for FRS`, `text/LTV_reachability.tex:458-461`): for
`0 ≤ t < T`, continuous `A, B` on `[0, T]`, continuous `κ > 0` on `[t, T]`, and positive-definite
`P, X_e`, the forward over-approximation IVP admits a unique positive-definite solution `(q, Q)`
on `[t, T]`. -/
theorem existsUnique_overApproxIVP {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {t T : ℝ} {κ : ℝ → ℝ} (ht0 : 0 ≤ t) (htT : t < T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hP : P.PosDef) (hXe : X_e.PosDef)
    (hκ_cont : ContinuousOn κ (Icc t T)) (hκ_pos : ∀ s ∈ Icc t T, 0 < κ s) :
    ∃ q Q, IsOverApproxIVP A B p P x_e X_e t T κ q Q ∧
      ∀ (q' : ℝ → EuclideanSpace ℝ (Fin n)) (Q' : ℝ → Matrix (Fin n) (Fin n) ℝ),
        IsOverApproxIVP A B p P x_e X_e t T κ q' Q' →
          ∀ s ∈ Icc t T, q' s = q s ∧ Q' s = Q s := by
  have hmap_tT : MapsTo (fun σ : ℝ ↦ T - σ) (Icc 0 (T - t)) (Icc t T) := fun _ hτ ↦
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  let A_rev := fun σ ↦ -A (T - σ)
  let B_rev := fun σ ↦ -B (T - σ)
  let κ_rev := fun σ ↦ κ (T - σ)
  have hA_rev : ContinuousOn A_rev (Icc 0 (T - t)) := continuousOn_neg_rev ht0 hA
  have hB_rev : ContinuousOn B_rev (Icc 0 (T - t)) := continuousOn_neg_rev ht0 hB
  have hκ_rev : ContinuousOn κ_rev (Icc 0 (T - t)) := continuousOn_rev hκ_cont
  obtain ⟨hFVP, huniq⟩ := existsUnique_overApproxFVP (sub_pos.mpr htT) hA_rev hB_rev hP hXe
    hκ_rev fun _ hτ ↦ hκ_pos _ (hmap_tT hτ)
  let q : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ overApproxCenter A_rev B_rev p x_e (T - t) (T - s)
  let Q : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s ↦ overApproxShape A_rev B_rev P X_e κ_rev (T - t) (T - s)
  have hIVP : IsOverApproxIVP A B p P x_e X_e t T κ q Q :=
    isOverApproxIVP_iff_rev.mpr (by simpa only [q, Q, sub_sub_cancel] using hFVP)
  refine ⟨q, Q, hIVP, fun q' Q' hIVP' s hs ↦ ?_⟩
  have hres := huniq (fun σ ↦ q' (T - σ)) (fun σ ↦ Q' (T - σ)) (isOverApproxIVP_iff_rev.mp hIVP')
    (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simpa only [q, Q, sub_sub_cancel] using hres

/-- **Remark 8 (over-approximation of `forwardReachableSet`)** (`remark: ellipsoidal approx: under
and over approx for FRS`, `text/LTV_reachability.tex:458-461`): for any finite family `(q i, Q i)`
solving the forward over-approximation IVP on `[t, T]`, the terminal intersection
`⋂ i, ellipsoidSet (q i T) (Q i T)` over-approximates `Dynamics.forwardReachableSet (ltvField A B)
(ellipsoidSet p P) t T (ellipsoidSet x_e X_e)`. -/
theorem frs_subset_overApprox_ltv {n m n_q : ℕ} [NeZero n_q]
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hP : P.PosDef) (hXe : X_e.PosDef) {κ : Fin n_q → ℝ → ℝ}
    (hκ_cont : ∀ i : Fin n_q, ContinuousOn (κ i) (Icc t T))
    (hκ_pos : ∀ i : Fin n_q, ∀ s ∈ Icc t T, 0 < κ i s)
    {q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n)} {Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hIVP : ∀ i : Fin n_q, IsOverApproxIVP A B p P x_e X_e t T (κ i) (q i) (Q i)) :
    Dynamics.forwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
        (ellipsoidSet x_e X_e) ⊆
      ⋂ i : Fin n_q, ellipsoidSet (q i T) (Q i T) := by
  rcases eq_or_lt_of_le htT with rfl | htT_lt
  · rw [Dynamics.forwardReachableSet_self _ (nonempty_ellipsoidSet p P)]
    intro x hx; refine mem_iInter.mpr fun i ↦ ?_
    have hivp := isOverApproxIVP_iff.mp (hIVP i)
    rwa [hivp.2.2.2.1, hivp.2.2.2.2.1]
  · obtain ⟨Lf, hflow⟩ := isControlFlowFieldOn_ltvField_loc p P (ht0.trans htT) hA hB
    rw [forwardReachableSet_eq_backwardReachableSet_rev_zero ht0 htT hflow
      (isCompact_ellipsoidSet p hP), ltvField_neg_rev]
    have hmap_tT : MapsTo (fun σ : ℝ ↦ T - σ) (Icc 0 (T - t)) (Icc t T) := fun _ hτ ↦
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hA_rev := continuousOn_neg_rev ht0 hA (t := t)
    have hB_rev := continuousOn_neg_rev ht0 hB (t := t)
    have hres := brs_subset_overApprox_ltv (sub_pos.mpr htT_lt) hA_rev hB_rev hP hXe
      (fun i ↦ continuousOn_rev (hκ_cont i)) (fun i _ hτ ↦ hκ_pos i _ (hmap_tT hτ))
      (fun i ↦ isOverApproxIVP_iff_rev.mp (hIVP i)) 0 (left_mem_Icc.mpr (sub_pos.mpr htT_lt).le)
    simp only [sub_zero] at hres
    exact hres

private lemma ac_rev_Icc {E : Type*} [NormedAddCommGroup E]
    {x : ℝ → E} {t T : ℝ} (htT : t ≤ T) (hx_ac : AbsolutelyContinuousOnInterval x t T) :
    AbsolutelyContinuousOnInterval (fun σ ↦ x (T - σ)) 0 (T - t) := by
  have hmap : MapsTo (fun σ : ℝ ↦ (-1 : ℝ) * σ + T) (uIcc 0 (T - t)) (uIcc t T) := by
    rw [uIcc_of_le (sub_nonneg.mpr htT), uIcc_of_le htT]
    intro σ hσ; exact ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  rw [show (fun σ ↦ x (T - σ)) = x ∘ (fun σ : ℝ ↦ (-1 : ℝ) * σ + T) by
    exact funext fun σ ↦ congrArg x (by ring)]
  exact hx_ac.comp_affine (-1) T hmap

private lemma ltvPropagator_adjoint_rev_eq {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {t T : ℝ} (ht0 : 0 ≤ t) (htT : t < T) (hA : ContinuousOn A (Icc 0 T)) (τ : ℝ)
    (hτ : τ ∈ Icc 0 (T - t)) :
    ltvPropagator (fun σ ↦ -(-(A (T - σ)))ᵀ) (T - t) τ (T - t) =
      ltvPropagator (fun σ ↦ -(A σ)ᵀ) T (T - τ) t := by
  have hneg_simp : (fun σ ↦ -(-(A (T - σ)))ᵀ) = fun σ ↦ (A (T - σ))ᵀ :=
    funext fun _ ↦ by rw [Matrix.transpose_neg, neg_neg]
  simp_rw [hneg_simp]
  have hT := ht0.trans htT.le
  have hTt := sub_pos.mpr htT
  have hmap : MapsTo (fun σ : ℝ ↦ T - σ) (Icc 0 (T - t)) (Icc 0 T) := fun _ hσ ↦
    ⟨by linarith [ht0, hσ.2], by linarith [hσ.1]⟩
  have hAT : ContinuousOn (fun σ ↦ -(A σ)ᵀ) (Icc 0 T) :=
    (((continuous_matrix_transpose n).comp_continuousOn hA).neg).congr fun _ _ ↦ rfl
  have hAT_rev : ContinuousOn (fun σ ↦ (A (T - σ))ᵀ) (Icc 0 (T - t)) :=
    (continuous_matrix_transpose n).comp_continuousOn
      (continuousOn_rev (hA.mono (Icc_subset_Icc_left ht0)))
  let Φ₁ := fun σ ↦ ltvPropagator (fun u ↦ (A (T - u))ᵀ) (T - t) σ (T - t)
  let Φ₂ := fun σ ↦ ltvPropagator (fun u ↦ -(A u)ᵀ) T (T - σ) t
  let Ψ := fun σ ↦ ltvPropagator (fun u ↦ (A (T - u))ᵀ) (T - t) (T - t) σ * (Φ₁ σ - Φ₂ σ)
  have hΦ₁_cont : ContinuousOn Φ₁ (Icc 0 (T - t)) :=
    ((continuous_ltvPropagator hTt.le hAT_rev).comp
      (continuous_id.prodMk continuous_const)).continuousOn
  have hΦ₂_cont : ContinuousOn Φ₂ (Icc 0 (T - t)) :=
    ((continuous_ltvPropagator hT hAT).comp
      ((continuous_const.sub continuous_id).prodMk continuous_const)).continuousOn
  have hΨ_cont : ContinuousOn Ψ (Icc 0 (T - t)) :=
    continuousOn_matrix_mul ((continuous_ltvPropagator hTt.le hAT_rev).comp
      (continuous_const.prodMk continuous_id)).continuousOn (hΦ₁_cont.sub hΦ₂_cont)
  have hΨ_deriv : ∀ σ ∈ Ioo 0 (T - t), HasDerivAt Ψ 0 σ := fun σ hσ ↦ by
    have hσIcc := Ioo_subset_Icc_self hσ
    have hΦl := hasDerivAt_ltvPropagator_left hTt.le hAT_rev hσIcc (T - t)
    have hΦr := hasDerivAt_ltvPropagator_right hTt.le hAT_rev (T - t) hσIcc
    have hΦ₂d : HasDerivAt Φ₂ ((A (T - σ))ᵀ * Φ₂ σ) σ := by
      have hd := hasDerivAt_ltvPropagator_left hT hAT (hmap hσIcc) t
      refine (hasDerivAt_rev_comp hd).congr_deriv ?_
      rw [Matrix.neg_mul, neg_neg]
    have hdiff_d : HasDerivAt (fun u ↦ Φ₁ u - Φ₂ u) ((A (T - σ))ᵀ * (Φ₁ σ - Φ₂ σ)) σ := by
      refine (hΦl.sub hΦ₂d).congr_deriv ?_
      rw [Matrix.mul_sub]
    refine (hΦr.mul hdiff_d).congr_deriv ?_
    simp only [Matrix.neg_mul, Matrix.mul_assoc]; abel
  have hΨ_T := eq_of_continuousOn_Icc_of_hasDerivAt_zero_loc hΨ_cont hΨ_deriv τ hτ
  have hΨ_end : Ψ (T - t) = 0 := by
    dsimp only [Ψ, Φ₁, Φ₂]
    rw [sub_sub_cancel, ltvPropagator_self hTt.le hAT_rev (T - t),
      ltvPropagator_self hT hAT t, sub_self, Matrix.mul_zero]
  have hmul := congrArg (fun M ↦
      ltvPropagator (fun u ↦ (A (T - u))ᵀ) (T - t) τ (T - t) * M) (hΨ_T.trans hΨ_end)
  rw [← Matrix.mul_assoc, ltvPropagator_mul_swap hTt.le hAT_rev τ (T - t),
    Matrix.one_mul, Matrix.mul_zero] at hmul
  exact sub_eq_zero.mp hmul

/-- **Remark 8 (tightness for forward under-approximation via PMP IVP)** (`remark: ellipsoidal
approx: under and over approx for FRS`, `text/LTV_reachability.tex:458-461`): converting the PMP
backward dynamics (`eq: ellipsoidal approx: PMP backwards dynamics for LTV system`) to an initial
value problem with `x_star t ∈ frontier (ellipsoidSet x_e X_e)` and
`lam t = -(2 : ℝ) • X_e⁻¹ (x_star t - x_e)`, `x_star T` lies on both
`frontier (ellipsoidSet (q T) (Q T))` and `frontier (Dynamics.forwardReachableSet (ltvField A B)
(ellipsoidSet p P) t T (ellipsoidSet x_e X_e))`. -/
theorem mem_frontier_underApprox_and_frs_of_pmp {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {t T : ℝ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hP : P.PosDef) (hXe : X_e.PosDef) (hIVP : IsUnderApproxIVP A B p P x_e X_e t T S q Q)
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_adm : Dynamics.IsAdmissibleControlOn (ellipsoidSet p P) t T u_star)
    {x_star : ℝ → EuclideanSpace ℝ (Fin n)} (hx_ac : AbsolutelyContinuousOnInterval x_star t T)
    (hx_deriv : ∀ᵐ s ∂volume.restrict (Icc t T),
      HasDerivAt x_star (ltvField A B s (x_star s) (u_star s)) s)
    (hxt : x_star t ∈ frontier (ellipsoidSet x_e X_e))
    (hmax :
      let lam := fun s ↦ (ltvPropagator (fun τ ↦ -(A τ)ᵀ) T s t).toEuclideanLin
        (-((2 : ℝ) • X_e⁻¹.toEuclideanLin (x_star t - x_e)));
      ∀ᵐ s ∂volume.restrict (Icc t T), ∀ u ∈ ellipsoidSet p P,
        ⟪-lam s, (B s).toEuclideanLin u⟫_ℝ ≤ ⟪-lam s, (B s).toEuclideanLin (u_star s)⟫_ℝ)
    (halign : ∀ s ∈ Icc t T,
      let w_hat := ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
      let q_w := (CFC.sqrt (qStarOp B P s (Q s))).toEuclideanLin w_hat
      q_w ≠ 0 → (‖w_hat‖)⁻¹ • (S s).toEuclideanLin w_hat = (‖q_w‖)⁻¹ • q_w) :
    x_star T ∈ frontier (ellipsoidSet (q T) (Q T)) ∩
      frontier (Dynamics.forwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
        (ellipsoidSet x_e X_e)) := by
  rcases eq_or_lt_of_le htT with rfl | htT_lt
  · have hivp := isUnderApproxIVP_iff.mp hIVP
    rw [hivp.2.2.2.2.2.1, hivp.2.2.2.2.2.2.1,
      Dynamics.forwardReachableSet_self _ (nonempty_ellipsoidSet p P)]
    exact ⟨hxt, hxt⟩
  · have hTt := sub_pos.mpr htT_lt
    obtain ⟨Lf, hflow⟩ := isControlFlowFieldOn_ltvField_loc p P (ht0.trans htT) hA hB
    rw [forwardReachableSet_eq_backwardReachableSet_rev_zero ht0 htT hflow
      (isCompact_ellipsoidSet p hP), ltvField_neg_rev]
    have hA_rev := continuousOn_neg_rev ht0 hA (t := t)
    have hB_rev := continuousOn_neg_rev ht0 hB (t := t)
    have hqmp := (measurePreserving_sub_left_Icc t T).quasiMeasurePreserving
    have hderiv_rev : ∀ᵐ τ ∂volume.restrict (Icc 0 (T - t)),
        HasDerivAt (fun σ ↦ x_star (T - σ))
          (ltvField (fun σ ↦ -A (T - σ)) (fun σ ↦ -B (T - σ)) τ (x_star (T - τ))
            (u_star (T - τ))) τ := by
      filter_upwards [hqmp.ae hx_deriv] with τ hτ
      refine (hasDerivAt_rev_comp hτ).congr_deriv ?_
      simp only [ltvField_apply, map_neg, LinearMap.neg_apply]; abel
    have hmax_rev :
        let lam_rev := fun τ ↦ (ltvPropagator (fun σ ↦ -(-(A (T - σ)))ᵀ) (T - t) τ (T - t)
          ).toEuclideanLin ((2 : ℝ) • X_e⁻¹.toEuclideanLin (x_star (T - (T - t)) - x_e))
        ∀ᵐ τ ∂volume.restrict (Icc 0 (T - t)), ∀ u ∈ ellipsoidSet p P,
          ⟪-lam_rev τ, (-B (T - τ)).toEuclideanLin u⟫_ℝ ≤
            ⟪-lam_rev τ, (-B (T - τ)).toEuclideanLin (u_star (T - τ))⟫_ℝ := by
      filter_upwards [hqmp.ae hmax, ae_restrict_mem measurableSet_Icc] with τ hτ_max hτ_Icc u hu
      have hprop := ltvPropagator_adjoint_rev_eq ht0 htT_lt hA τ hτ_Icc
      have hlam_eq :
          (ltvPropagator (fun σ ↦ -(-(A (T - σ)))ᵀ) (T - t) τ (T - t)).toEuclideanLin
            ((2 : ℝ) • X_e⁻¹.toEuclideanLin (x_star (T - (T - t)) - x_e)) =
            (ltvPropagator (fun σ ↦ -(A σ)ᵀ) T (T - τ) t).toEuclideanLin
              ((2 : ℝ) • X_e⁻¹.toEuclideanLin (x_star t - x_e)) := by
        rw [sub_sub_cancel, hprop]
      rw [hlam_eq, map_neg Matrix.toEuclideanLin, LinearMap.neg_apply, LinearMap.neg_apply,
        inner_neg_left, inner_neg_left, inner_neg_right, inner_neg_right, neg_neg, neg_neg]
      have hτ := hτ_max u hu
      rw [map_neg, neg_neg] at hτ
      exact hτ
    have halign_rev : ∀ τ ∈ Icc 0 (T - t),
        let w_hat := ((CFC.sqrt (Q (T - τ)))⁻¹).toEuclideanLin (x_star (T - τ) - q (T - τ))
        let q_w :=
          (CFC.sqrt (qStarOp (fun σ ↦ -B (T - σ)) P τ (Q (T - τ)))).toEuclideanLin w_hat
        q_w ≠ 0 → (‖w_hat‖)⁻¹ • (S (T - τ)).toEuclideanLin w_hat = (‖q_w‖)⁻¹ • q_w := by
      intro τ hτ; dsimp only; rw [qStarOp_neg_B]
      exact halign (T - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hres := mem_frontier_underApprox_and_brs_of_pmp hTt
      (left_mem_Icc.mpr hTt.le) hA_rev hB_rev hP hXe (isUnderApproxIVP_rev hIVP)
      (isAdmissibleControlOn_rev_zero hu_adm) (ac_rev_Icc htT_lt.le hx_ac) hderiv_rev
      (by simpa only [sub_sub_cancel] using hxt) hmax_rev halign_rev
    simp only [sub_zero] at hres
    exact hres

/-- **Remark 8 (tightness for forward over-approximation via boundary IVP)** (`remark:
ellipsoidal approx: under and over approx for FRS`, `text/LTV_reachability.tex:458-461`): converting
the over-approximation boundary dynamics (`eq: ellipsoidal approx: over approx BRS kappa choice` and
`eq: ellipsoidal approx: over approx boundary soln dynamics`) to a forward boundary problem starting
at `x_star t ∈ frontier (ellipsoidSet x_e X_e)`, `x_star T` lies on both
`frontier (ellipsoidSet (q T) (Q T))` and `frontier (Dynamics.forwardReachableSet (ltvField A B)
(ellipsoidSet p P) t T (ellipsoidSet x_e X_e))`. -/
theorem mem_frontier_overApprox_and_frs_of_boundary_sol {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {t T : ℝ} {κ : ℝ → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hP : P.PosDef) (hXe : X_e.PosDef)
    (hκ_cont : ContinuousOn κ (Icc t T)) (hκ_pos : ∀ s ∈ Icc t T, 0 < κ s)
    (hIVP : IsOverApproxIVP A B p P x_e X_e t T κ q Q)
    {x_star : ℝ → EuclideanSpace ℝ (Fin n)} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_adm : Dynamics.IsAdmissibleControlOn (ellipsoidSet p P) t T u_star)
    (hx_ac : AbsolutelyContinuousOnInterval x_star t T)
    (hx_deriv : ∀ᵐ s ∂volume.restrict (Icc t T),
      HasDerivAt x_star (ltvField A B s (x_star s) (u_star s)) s)
    (hxt : x_star t ∈ frontier (ellipsoidSet x_e X_e))
    (hκ_eq :
      let w_hat := fun s ↦ ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
      let Q_star := fun s ↦ (CFC.sqrt (Q s))⁻¹ * B s * P * (B s)ᵀ * (CFC.sqrt (Q s))⁻¹
      ∀ s ∈ Icc t T, w_hat s ≠ 0 →
        κ s = ‖(CFC.sqrt (Q_star s)).toEuclideanLin (w_hat s)‖ / ‖w_hat s‖)
    (hu_max :
      let w_hat := fun s ↦ ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
      ∀ᵐ s ∂volume.restrict (Icc t T), ∀ u ∈ ellipsoidSet p P,
        ⟪(B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (w_hat s)), u⟫_ℝ ≤
          ⟪(B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (w_hat s)),
            u_star s⟫_ℝ) :
    x_star T ∈ frontier (ellipsoidSet (q T) (Q T)) ∩
      frontier (Dynamics.forwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
        (ellipsoidSet x_e X_e)) := by
  rcases eq_or_lt_of_le htT with rfl | htT_lt
  · have hivp := isOverApproxIVP_iff.mp hIVP
    rw [hivp.2.2.2.1, hivp.2.2.2.2.1,
      Dynamics.forwardReachableSet_self _ (nonempty_ellipsoidSet p P)]
    exact ⟨hxt, hxt⟩
  · have hTt := sub_pos.mpr htT_lt
    obtain ⟨Lf, hflow⟩ := isControlFlowFieldOn_ltvField_loc p P (ht0.trans htT) hA hB
    rw [forwardReachableSet_eq_backwardReachableSet_rev_zero ht0 htT hflow
      (isCompact_ellipsoidSet p hP), ltvField_neg_rev]
    have hmap_tT : MapsTo (fun σ : ℝ ↦ T - σ) (Icc 0 (T - t)) (Icc t T) := fun _ hτ ↦
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hA_rev := continuousOn_neg_rev ht0 hA (t := t)
    have hB_rev := continuousOn_neg_rev ht0 hB (t := t)
    have hκ_rev := continuousOn_rev hκ_cont
    have hqmp := (measurePreserving_sub_left_Icc t T).quasiMeasurePreserving
    have hderiv_rev : ∀ᵐ τ ∂volume.restrict (Icc 0 (T - t)),
        HasDerivAt (fun σ ↦ x_star (T - σ))
          (ltvField (fun σ ↦ -A (T - σ)) (fun σ ↦ -B (T - σ)) τ (x_star (T - τ))
            (u_star (T - τ))) τ := by
      filter_upwards [hqmp.ae hx_deriv] with τ hτ
      refine (hasDerivAt_rev_comp hτ).congr_deriv ?_
      simp only [ltvField_apply, map_neg, LinearMap.neg_apply]; abel
    have hκ_eq_rev :
        let w_hat := fun τ ↦ ((CFC.sqrt (Q (T - τ)))⁻¹).toEuclideanLin (x_star (T - τ) - q (T - τ))
        let Q_star := fun τ ↦ (CFC.sqrt (Q (T - τ)))⁻¹ * (-B (T - τ)) * P * (-B (T - τ))ᵀ *
          (CFC.sqrt (Q (T - τ)))⁻¹
        ∀ τ ∈ Icc 0 (T - t), w_hat τ ≠ 0 →
          κ (T - τ) = ‖(CFC.sqrt (Q_star τ)).toEuclideanLin (w_hat τ)‖ / ‖w_hat τ‖ := by
      intro w_hat Q_star τ hτ hw
      have hQeq : Q_star τ = (CFC.sqrt (Q (T - τ)))⁻¹ * B (T - τ) * P * (B (T - τ))ᵀ *
          (CFC.sqrt (Q (T - τ)))⁻¹ := by
        simp only [Q_star, Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      rw [hQeq]
      exact hκ_eq (T - τ) (hmap_tT hτ) hw
    have hu_max_rev :
        let w_hat := fun τ ↦ ((CFC.sqrt (Q (T - τ)))⁻¹).toEuclideanLin (x_star (T - τ) - q (T - τ))
        ∀ᵐ τ ∂volume.restrict (Icc 0 (T - t)), ∀ u ∈ ellipsoidSet p P,
          ⟪-((-B (T - τ))ᵀ.toEuclideanLin (((CFC.sqrt (Q (T - τ)))⁻¹).toEuclideanLin
              (w_hat τ))), u⟫_ℝ ≤
            ⟪-((-B (T - τ))ᵀ.toEuclideanLin (((CFC.sqrt (Q (T - τ)))⁻¹).toEuclideanLin
              (w_hat τ))), u_star (T - τ)⟫_ℝ := by
      filter_upwards [hqmp.ae hu_max] with τ hτ u hu
      simpa only [Matrix.transpose_neg, map_neg, LinearMap.neg_apply, neg_neg] using hτ u hu
    have hres := mem_frontier_overApprox_and_brs_of_boundary_sol hTt hA_rev hB_rev hP hXe hκ_rev
      (fun τ hτ ↦ hκ_pos _ (hmap_tT hτ)) (isOverApproxIVP_iff_rev.mp hIVP)
      (left_mem_Icc.mpr hTt.le) (isAdmissibleControlOn_rev_zero hu_adm)
      (ac_rev_Icc htT_lt.le hx_ac) hderiv_rev
      (by simpa only [sub_sub_cancel] using hxt) hκ_eq_rev hu_max_rev
    simp only [sub_zero] at hres
    exact hres

end Remark8

/-! ### 3. Section 5: Forced Parametric Oscillator Example -/

section NumericalExample

/-- Time-varying frequency `ω(s) = √(4 + 2 cos(2s))` of the forced parametric oscillator
(`text/numerical_examples.tex:9`). -/
noncomputable def oscillatorFreq (s : ℝ) : ℝ :=
  Real.sqrt (4 + 2 * Real.cos (2 * s))

/-- Function-level unfolding of `oscillatorFreq`. -/
theorem oscillatorFreq_def :
    oscillatorFreq = fun s ↦ Real.sqrt (4 + 2 * Real.cos (2 * s)) := by rfl

/-- Pointwise evaluation of `oscillatorFreq`. -/
@[simp, grind =]
theorem oscillatorFreq_apply (s : ℝ) :
    oscillatorFreq s = Real.sqrt (4 + 2 * Real.cos (2 * s)) := by rfl

/-- Squared frequency identity `oscillatorFreq s ^ 2 = 4 + 2 * cos (2s)`
(since `4 + 2 cos(2s) ≥ 2`). -/
@[grind =]
theorem oscillatorFreq_sq (s : ℝ) : oscillatorFreq s ^ 2 = 4 + 2 * Real.cos (2 * s) := by
  rw [oscillatorFreq_apply, Real.sq_sqrt]
  linarith [Real.neg_one_le_cos (2 * s)]

/-- State matrix `A(s) = [[0, 1], [-ω(s)^2, 0]]` of the forced parametric oscillator
(`eq: numerical ex: forced oscillator system description`, `text/numerical_examples.tex:4-8`). -/
noncomputable def oscillatorA (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-(oscillatorFreq s ^ 2), 0]]

/-- Function-level unfolding of `oscillatorA`. -/
theorem oscillatorA_def :
    oscillatorA = fun s ↦ Matrix.of ![![0, 1], ![-(oscillatorFreq s ^ 2), 0]] := by rfl

/-- Pointwise evaluation of `oscillatorA`. -/
@[simp, grind =]
theorem oscillatorA_apply (s : ℝ) (i j : Fin 2) :
    oscillatorA s i j = Matrix.of ![![0, 1], ![-(oscillatorFreq s ^ 2), 0]] i j := by rfl

/-- Constant input matrix `B(s) = [[0], [1]]` of the forced parametric oscillator
(`eq: numerical ex: forced oscillator system description`, `text/numerical_examples.tex:4-8`). -/
def oscillatorB (_s : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![1]]

/-- Function-level unfolding of `oscillatorB`. -/
theorem oscillatorB_def :
    oscillatorB = fun _ ↦ Matrix.of ![![0], ![1]] := by rfl

/-- Pointwise evaluation of `oscillatorB`. -/
@[simp, grind =]
theorem oscillatorB_apply (s : ℝ) (i : Fin 2) (j : Fin 1) :
    oscillatorB s i j = Matrix.of ![![0], ![1]] i j := by rfl

/-- Continuity of `oscillatorA` on all of `ℝ`. -/
theorem continuous_oscillatorA : Continuous oscillatorA := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [oscillatorA_apply, Matrix.of_apply, oscillatorFreq_sq]
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_const.add
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).neg
  · exact continuous_const

/-- Continuity of `oscillatorB` on all of `ℝ`. -/
theorem continuous_oscillatorB : Continuous oscillatorB := continuous_const

/-- Verification of positive definiteness and Assumptions 1–2 for the forced parametric oscillator
(`n = 2, m = 1, T = 1.5`, `P = 1`, `X_e = 0.1^2 • 1`, `text/numerical_examples.tex:4-13`). -/
theorem oscillator_posDef_sets :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      ((0.1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      (∃ Lf : ℝ, Dynamics.IsControlFlowFieldOn (ltvField oscillatorA oscillatorB)
        (ellipsoidSet 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 1.5 Lf) ∧
      Dynamics.HasConvexVelocitySetOn (ltvField oscillatorA oscillatorB)
        (ellipsoidSet 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 1.5 := by
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one.smul (by norm_num),
    isControlFlowFieldOn_ltvField 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) (by norm_num)
      continuous_oscillatorA.continuousOn continuous_oscillatorB.continuousOn,
    hasConvexVelocitySetOn_ltvField oscillatorA oscillatorB 0 Matrix.PosDef.one 1.5⟩

/-- **Section 5 over-approximation** (`text/numerical_examples.tex:33, 75`): for any `n_q` (e.g.
`n_q = 5`) and continuous positive functions `κ : Fin n_q → ℝ → ℝ` on `[0, 1.5]`, Theorem 6
yields a unique positive-definite family `(q_i, Q_i)` whose intersection over-approximates the
oscillator BRS `G(t)` for all `t ∈ [0, 1.5]` and inherits Corollary 2 recursive infeasibility. -/
theorem oscillator_overApprox_wellPosed_and_sound {n_q : ℕ} [NeZero n_q]
    (κ : Fin n_q → ℝ → ℝ) (hκ_cont : ∀ i : Fin n_q, ContinuousOn (κ i) (Icc 0 1.5))
    (hκ_pos : ∀ i : Fin n_q, ∀ t ∈ Icc 0 1.5, 0 < κ i t) :
    let U := ellipsoidSet (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let X := ellipsoidSet (0 : EuclideanSpace ℝ (Fin 2))
      ((0.1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let q : EuclideanSpace ℝ (Fin 2) := 0
    let Q := fun i : Fin n_q ↦
      overApproxShape oscillatorA oscillatorB (1 : Matrix (Fin 1) (Fin 1) ℝ)
        ((0.1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (κ i) 1.5
    (∀ i : Fin n_q,
      IsOverApproxFVP oscillatorA oscillatorB 0 1 0
        ((0.1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1.5 (κ i)
        (overApproxCenter oscillatorA oscillatorB 0 q 1.5) (Q i)) ∧
      (∀ t ∈ Icc 0 1.5,
        Dynamics.backwardReachableSet (ltvField oscillatorA oscillatorB) U t 1.5 X ⊆
          ⋂ i : Fin n_q,
            ellipsoidSet (overApproxCenter oscillatorA oscillatorB 0 q 1.5 t) (Q i t)) ∧
      (∀ t₁ ∈ Icc 0 1.5, ∀ t₂ ∈ Icc 0 1.5, t₁ ≤ t₂ →
        ∀ x_bar ∉ (⋂ i : Fin n_q,
          ellipsoidSet (overApproxCenter oscillatorA oscillatorB 0 q 1.5 t₁) (Q i t₁)),
        ∀ u : ℝ → EuclideanSpace ℝ (Fin 1), Dynamics.IsAdmissibleControlOn U t₁ t₂ u →
          Dynamics.controlFlow (ltvField oscillatorA oscillatorB) t₂ t₁ x_bar u ∉
            ⋂ i : Fin n_q,
              ellipsoidSet (overApproxCenter oscillatorA oscillatorB 0 q 1.5 t₂) (Q i t₂)) := by
  have hP := oscillator_posDef_sets.1
  have hXe := oscillator_posDef_sets.2.1
  have hA := continuous_oscillatorA.continuousOn (s := Icc 0 1.5)
  have hB := continuous_oscillatorB.continuousOn (s := Icc 0 1.5)
  have hFVP : ∀ i : Fin n_q,
      IsOverApproxFVP oscillatorA oscillatorB 0 1 0
        ((0.1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1.5 (κ i)
        (overApproxCenter oscillatorA oscillatorB 0 0 1.5)
        (overApproxShape oscillatorA oscillatorB 1
          ((0.1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (κ i) 1.5) :=
    fun i ↦ (existsUnique_overApproxFVP (by norm_num) hA hB hP hXe (hκ_cont i) (hκ_pos i)).1
  exact ⟨hFVP, brs_subset_overApprox_ltv (by norm_num) hA hB hP hXe hκ_cont hκ_pos hFVP,
    fun t₁ ht₁ t₂ ht₂ ht₁₂ x_bar hx_bar u hu ↦
      recursive_infeasibility_overApprox_ltv (by norm_num) hA hB hP hκ_cont hκ_pos hFVP
        ht₁ ht₂ ht₁₂ hx_bar hu⟩

/-- **Section 5 concrete witness**: with `n_q = 5` and constant positive choice `κ _ _ = 1`, all
hypotheses of Theorem 6 hold jointly for the forced parametric oscillator on `[0, 1.5]` and the
resulting intersection over-approximates `G(t)` for every `t ∈ [0, 1.5]` (and at `t = 0`), with
recursive infeasibility for any state outside the intersection. -/
theorem oscillator_overApprox_concrete_witness :
    let U := ellipsoidSet (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let X := ellipsoidSet (0 : EuclideanSpace ℝ (Fin 2))
      ((0.1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let q_c := overApproxCenter oscillatorA oscillatorB (0 : EuclideanSpace ℝ (Fin 1))
      (0 : EuclideanSpace ℝ (Fin 2)) 1.5
    let Q_c := overApproxShape oscillatorA oscillatorB (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ((0.1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 1) 1.5
    IsOverApproxFVP oscillatorA oscillatorB 0 1 0
        ((0.1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1.5 (fun _ ↦ 1) q_c Q_c ∧
      (∀ t ∈ Icc 0 1.5,
        Dynamics.backwardReachableSet (ltvField oscillatorA oscillatorB) U t 1.5 X ⊆
          ⋂ _ : Fin 5, ellipsoidSet (q_c t) (Q_c t)) ∧
      (Dynamics.backwardReachableSet (ltvField oscillatorA oscillatorB) U 0 1.5 X ⊆
        ⋂ _ : Fin 5, ellipsoidSet (q_c 0) (Q_c 0)) := by
  have h := oscillator_overApprox_wellPosed_and_sound (n_q := 5)
    (fun _ _ ↦ 1) (fun _ ↦ continuousOn_const) (fun _ _ _ ↦ zero_lt_one)
  refine ⟨h.1 0, h.2.1, h.2.1 0 ⟨le_rfl, by norm_num⟩⟩

/-- **Section 5 under-approximation (`n_q = 21`)** (`text/numerical_examples.tex:30, 75`): under
Assumption 3 (`HasUniqueUnderApproxFVPSol`) on `[0, 1.5]`, Theorem 5(a) produces `n_q = 21`
ellipsoids whose union under-approximates the forced parametric oscillator BRS `G(t)` for every
`t ∈ [0, 1.5]`. -/
theorem oscillator_underApprox_of_assumption3
    {S : Fin 21 → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hAssump : ∀ i : Fin 21,
      HasUniqueUnderApproxFVPSol oscillatorA oscillatorB 0 1 0
        ((0.1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1.5 (S i)) :
    ∃ (q : Fin 21 → ℝ → EuclideanSpace ℝ (Fin 2))
      (Q : Fin 21 → ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i : Fin 21,
        IsUnderApproxFVP oscillatorA oscillatorB 0 1 0
          ((0.1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1.5 (S i) (q i) (Q i)) ∧
      ∀ t ∈ Icc 0 1.5,
        (⋃ i : Fin 21, ellipsoidSet (q i t) (Q i t)) ⊆
          Dynamics.backwardReachableSet (ltvField oscillatorA oscillatorB)
            (ellipsoidSet 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) t 1.5
            (ellipsoidSet 0 ((0.1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) :=
  underApprox_brs_ltv_of_assumption3 (by norm_num) continuous_oscillatorA.continuousOn
    continuous_oscillatorB.continuousOn oscillator_posDef_sets.1 oscillator_posDef_sets.2.1 hAssump

/-- **Section 5 antipodal boundary symmetry** (`text/numerical_examples.tex:30`): for any
ellipsoid center `q` and positive-definite shape `Q` in `ℝ^2`,
`x_star ∈ frontier (ellipsoidSet q Q)` if and only if its reflection
`2 • q - x_star` lies on `frontier (ellipsoidSet q Q)`. -/
theorem oscillator_underApprox_antipodal_symmetry (q : EuclideanSpace ℝ (Fin 2))
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) (x_star : EuclideanSpace ℝ (Fin 2)) :
    x_star ∈ frontier (ellipsoidSet q Q) ↔ (2 : ℝ) • q - x_star ∈ frontier (ellipsoidSet q Q) := by
  rw [frontier_ellipsoidSet_eq q hQ]
  simp only [mem_ofPred_eq, ellipsoidQuad_antipodal]

/-- **Section 5 algorithm tolerances** (`text/numerical_examples.tex:30, 33`): with `Q_min = 1e-4`
and `κ_min = 1e-4`, `alg1StepOrthog` always yields an orthogonal matrix (satisfying
`eq: ellipsoidal approx: under approx BRS orthogonal matrix` outside the tolerance branch) and
`alg2StepKappa` always yields a strictly positive scalar (satisfying
`eq: ellipsoidal approx: over approx BRS kappa choice` whenever `Q_star^{1/2} w_hat ≠ 0`). -/
theorem oscillator_alg_tolerances_spec (s : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (w_hat : EuclideanSpace ℝ (Fin 2)) :
    let Q_star := qStarOp oscillatorB 1 s Q
    (alg1StepOrthog oscillatorB 1 s Q w_hat (1e-4) ∈ Matrix.orthogonalGroup (Fin 2) ℝ) ∧
      0 < alg2StepKappa Q_star w_hat (1e-4) := by
  intro Q_star
  exact ⟨(alg1StepOrthog_spec oscillatorB 1 s Q w_hat (1e-4)).1,
    (alg2StepKappa_spec Q_star w_hat (by norm_num : (0 : ℝ) < 1e-4)).1⟩

end NumericalExample

end Papers.arxiv_2401_06352
