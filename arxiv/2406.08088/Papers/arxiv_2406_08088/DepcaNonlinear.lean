module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chávez, Lenin Quiñones Huatangari,
   "Vector valued piecewise continuous almost automorphic functions and some consequences",
   arXiv:2406.08088, https://arxiv.org/abs/2406.08088, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128768. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_08088.CompositionZAA
public import Papers.arxiv_2406_08088.DepcaLinear

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonlinear DEPCA and the Piecewise Delayed Lasota–Wazewska Model

This module formalizes the second half of Section 4.3 of Chávez and Quiñones Huatangari (2025,
`arXiv:2406.08088`) under standard Lean axioms:

1. **Nonlinear DEPCA Theorem (Equation (20), Theorem 4.8)**:
   `existsUnique_compactAlmostAutomorphic_sol_nonlinearDEPCA` (on complex Banach spaces `E` and
   specifically on `EuclideanSpace ℂ (Fin p)`), establishing existence and uniqueness of a compact
   almost automorphic solution to `y'(t) = A(t) y(t) + B(t) y(⌊t⌋) + f(t, y(t), y(⌊t⌋))` for
   sufficiently small Lipschitz constant `0 ≤ L_f < M^*` via the Banach contraction principle on
   `AlmostAutomorphic.compactAlmostAutomorphicSubmodule ℂ E`.
2. **Scalar DEPCA Model (Equation (29), Theorem 4.9)**:
   `scalarNegComplexOp`, `hasDiscreteBiAAExpDichotomy_scalarNeg`, and
   `existsUnique_compactAlmostAutomorphic_sol_scalarModel`, proving existence, uniqueness, and
   nonnegativity of the compact almost automorphic solution to
   `y'(t) = -δ(t) y(t) + p(t) f(y(⌊t⌋))` for sufficiently small Lipschitz constant `γ`.
3. **Piecewise Constant Delayed Lasota–Wazewska Model (Equation (30), Corollary 4.10)**:
   `existsUnique_compactAlmostAutomorphic_sol_lasotaWazewska`, proving existence and
   unconditional uniqueness in `KAA(ℝ; ℝ)` (together with nonnegativity) of the compact almost
   automorphic solution to `y'(t) = -δ(t) y(t) + p(t) exp (-γ y(⌊t⌋))` for sufficiently small
   `γ > 0`, plus a concrete non-vacuity witness (`lasotaWazewska_witness`).

## Source correspondence

* `main.tex` lines 1324–1347: Equations (20), (29), and (30), Theorem 4.8 (nonlinear DEPCA),
  Theorem 4.9 (scalar DEPCA), and Corollary 4.10 (piecewise constant delayed Lasota–Wazewska).
-/

public section

open Filter MeasureTheory Set Topology AlmostAutomorphic
open scoped Interval NNReal

namespace Papers.arxiv_2406_08088

/-! ### 1. Nonlinear DEPCA Theorem (Equation (20), Theorem 4.8) -/

section NonlinearDEPCA

private lemma isBoundedZAlmostAutomorphic_prodMk {E : Type*} [NormedAddCommGroup E]
    {x₁ x₂ : ℝ → E} (hx₁ : IsBoundedZAlmostAutomorphic x₁)
    (hx₂ : IsBoundedZAlmostAutomorphic x₂) :
    IsBoundedZAlmostAutomorphic (fun t : ℝ ↦ (x₁ t, x₂ t)) := by
  obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.mp hx₁.isBounded_range
  obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.mp hx₂.isBounded_range
  have hpc : IsPiecewiseContinuousZ (fun t : ℝ ↦ (x₁ t, x₂ t)) :=
    isPiecewiseContinuousZ_iff.mpr
      ⟨fun n ↦ ((isPiecewiseContinuousZ_iff.mp hx₁.isZAlmostAutomorphic.isPiecewiseContinuousZ).1
        n).prodMk
        ((isPiecewiseContinuousZ_iff.mp hx₂.isZAlmostAutomorphic.isPiecewiseContinuousZ).1 n),
       fun n ↦ ⟨(leftLimit x₁ n, leftLimit x₂ n), by
        rw [nhds_prod_eq]
        exact (tendsto_leftLimit hx₁.isZAlmostAutomorphic.isPiecewiseContinuousZ n).prodMk
          (tendsto_leftLimit hx₂.isZAlmostAutomorphic.isPiecewiseContinuousZ n)⟩⟩
  refine isBoundedZAlmostAutomorphic_iff.mpr ⟨isZAlmostAutomorphic_iff.mpr ⟨hpc, fun s' ↦ ?_⟩,
    isBounded_iff_forall_norm_le.mpr ⟨max (max M₁ 0) (max M₂ 0), by
      rintro _ ⟨t, rfl⟩
      rw [Prod.norm_def]
      exact max_le_max ((hM₁ _ ⟨t, rfl⟩).trans (le_max_left _ _))
        ((hM₂ _ ⟨t, rfl⟩).trans (le_max_left _ _))⟩⟩
  obtain ⟨φ₁, hφ₁, xtilde₁, h1⟩ := (isZAlmostAutomorphic_iff.mp hx₁.isZAlmostAutomorphic).2 s'
  obtain ⟨φ₂, hφ₂, xtilde₂, h2⟩ :=
    (isZAlmostAutomorphic_iff.mp hx₂.isZAlmostAutomorphic).2 (s' ∘ φ₁)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun t ↦ (xtilde₁ t, xtilde₂ t), fun t ↦ ⟨?_, ?_⟩⟩
  · rw [nhds_prod_eq]
    simpa [Function.comp_def] using ((h1 t).1.comp hφ₂.tendsto_atTop).prodMk (h2 t).1
  · rw [nhds_prod_eq]
    simpa [Function.comp_def] using ((h1 t).2.comp hφ₂.tendsto_atTop).prodMk (h2 t).2

private lemma isCompactAlmostAutomorphic_sub {E : Type*} [NormedAddCommGroup E]
    {f g : ℝ → E} (hf : IsCompactAlmostAutomorphic f) (hg : IsCompactAlmostAutomorphic g) :
    IsCompactAlmostAutomorphic (f - g) :=
  isCompactAlmostAutomorphic_iff_isAlmostAutomorphic_and_uniformContinuous.mpr
    ⟨hf.isAlmostAutomorphic.sub hg.isAlmostAutomorphic,
      hf.uniformContinuous.sub hg.uniformContinuous⟩

private lemma isBoundedZAlmostAutomorphic_nonlinear_comp {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E → E → E} {L_f : ℝ}
    (hf : IsParamZAlmostAutomorphic (fun t (p : E × E) ↦ f t p.1 p.2))
    (hf0 : Bornology.IsBounded (Set.range fun t : ℝ ↦ f t 0 0))
    (hlip : ∀ (t : ℝ) (x₁ y₁ x₂ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ L_f * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {z : ℝ → E} (hz : IsCompactAlmostAutomorphic z) :
    IsBoundedZAlmostAutomorphic (fun t : ℝ ↦ f t (z t) (z (⌊t⌋ : ℝ))) := by
  let L' : ℝ := max L_f 0
  have hL0 : 0 ≤ L' := le_max_right L_f 0
  have hLL' : L_f ≤ L' := le_max_left L_f 0
  let F : ℝ → E × E → E := fun t p ↦ f t p.1 p.2
  let w : ℝ → E × E := fun t ↦ (z t, z (⌊t⌋ : ℝ))
  have hw : IsBoundedZAlmostAutomorphic w :=
    isBoundedZAlmostAutomorphic_prodMk
      (isBoundedZAlmostAutomorphic_of_isCompactAlmostAutomorphic hz)
      (isBoundedZAlmostAutomorphic_comp_floor_of_isAlmostAutomorphic hz.isAlmostAutomorphic)
  have huc : IsUniformlyContinuousOnSecond (Set.range w) Set.univ F :=
    (isUniformlyContinuousOnSecond_univ_of_lipschitzWith
      ⟨Real.toNNReal (2 * L'), fun t _ ↦ LipschitzWith.of_dist_le_mul fun p q ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
        have hpq : ‖p.1 - q.1‖ + ‖p.2 - q.2‖ ≤ 2 * ‖p - q‖ := by
          rw [Prod.norm_def]
          change ‖p.1 - q.1‖ + ‖p.2 - q.2‖ ≤ 2 * max ‖p.1 - q.1‖ ‖p.2 - q.2‖
          linarith [le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖, le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖]
        exact (hlip t p.1 p.2 q.1 q.2).trans
          ((mul_le_mul_of_nonneg_right hLL' (by positivity)).trans
            ((mul_le_mul_of_nonneg_left hpq hL0).trans_eq (by ring)))⟩).mono
      (subset_univ _) subset_rfl
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hf0
  obtain ⟨Mw, hMw⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range
  have hbdd : Bornology.IsBounded (Function.uncurry F '' (Set.univ ×ˢ Set.range w)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M₀ + L' * (2 * max Mw 0), ?_⟩
    rintro _ ⟨⟨t, p⟩, ⟨_, ⟨s, rfl⟩⟩, rfl⟩
    have hws : ‖w s‖ ≤ max Mw 0 := (hMw _ ⟨s, rfl⟩).trans (le_max_left _ _)
    rw [Prod.norm_def] at hws
    calc ‖f t (w s).1 (w s).2‖
        = ‖f t 0 0 + (f t (w s).1 (w s).2 - f t 0 0)‖ := by simp
      _ ≤ ‖f t 0 0‖ + ‖f t (w s).1 (w s).2 - f t 0 0‖ := norm_add_le _ _
      _ ≤ M₀ + L_f * (‖(w s).1 - 0‖ + ‖(w s).2 - 0‖) :=
          add_le_add (hM₀ _ ⟨t, rfl⟩) (hlip t (w s).1 (w s).2 0 0)
      _ ≤ M₀ + L' * (2 * max Mw 0) := by
          simp only [sub_zero]
          have hsum : ‖(w s).1‖ + ‖(w s).2‖ ≤ 2 * max Mw 0 := by
            linarith [le_trans (le_max_left ‖(w s).1‖ ‖(w s).2‖) hws,
              le_trans (le_max_right ‖(w s).1‖ ‖(w s).2‖) hws]
          exact add_le_add_right
            ((mul_le_mul_of_nonneg_right hLL' (by positivity)).trans
              (mul_le_mul_of_nonneg_left hsum hL0)) _
  exact isBoundedZAlmostAutomorphic_comp (x := w) (f := F) hw hf huc hbdd

/-- **Nonlinear DEPCA Theorem (Equation (20), Theorem 4.8)**: let `A, B` be almost automorphic
operator families on a complex Banach space `E`, and suppose the discrete homogeneous system
`y(n + 1) = C(n) y(n)` has a discrete Bi-almost automorphic exponential dichotomy with parameters
`(α, K, P)` and fundamental family `Y`. Then there exists `M^* > 0` (depending only on
`A, B, α, K`) such that for any `f : ℝ → E → E → E` in `ℤAA(ℝ × E × E; E)` (with `t ↦ f t 0 0`
bounded) satisfying the joint Lipschitz condition
`‖f t x₁ y₁ - f t x₂ y₂‖ ≤ L_f * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)` with `0 ≤ L_f < M^*`, the nonlinear
DEPCA `y'(t) = A(t) y(t) + B(t) y(⌊t⌋) + f(t, y(t), y(⌊t⌋))` admits a unique compact almost
automorphic solution. -/
theorem existsUnique_compactAlmostAutomorphic_sol_nonlinearDEPCA
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A B : ℝ → (E →L[ℂ] E)} {α K : ℝ} {P : E →L[ℂ] E} {Y : ℤ → (E ≃L[ℂ] E)}
    (hA : IsAlmostAutomorphic A) (hB : IsAlmostAutomorphic B)
    (hdich : HasDiscreteBiAAExpDichotomy (depcaDiscreteCoeff A B) α K P Y) :
    ∃ M_star : ℝ, 0 < M_star ∧ ∀ {f : ℝ → E → E → E} {L_f : ℝ},
      IsParamZAlmostAutomorphic (fun t (p : E × E) ↦ f t p.1 p.2) →
      Bornology.IsBounded (Set.range fun t : ℝ ↦ f t 0 0) →
      0 ≤ L_f → L_f < M_star →
      (∀ (t : ℝ) (x₁ y₁ x₂ y₂ : E),
        ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ L_f * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) →
      ∃! y : ℝ → E, IsDEPCASolution (fun t u v ↦ A t u + B t v + f t u v) y ∧
        IsCompactAlmostAutomorphic y := by
  obtain ⟨Ma, hMa⟩ := isBounded_iff_forall_norm_le.mp hA.isBounded_range
  obtain ⟨Mb, hMb⟩ := isBounded_iff_forall_norm_le.mp hB.isBounded_range
  let M_A : ℝ := max Ma 0
  let M_B : ℝ := max Mb 0
  have hMA : ∀ t : ℝ, ‖A t‖ ≤ M_A := fun t ↦ (hMa _ ⟨t, rfl⟩).trans (le_max_left _ _)
  have hMB : ∀ t : ℝ, ‖B t‖ ≤ M_B := fun t ↦ (hMb _ ⟨t, rfl⟩).trans (le_max_left _ _)
  obtain ⟨hα, hK, _, _, _, _⟩ := hasDiscreteBiAAExpDichotomy_iff.mp hdich
  have h1m_pos : 0 < 1 - Real.exp (-α) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))
  have hgeo_nonneg : 0 ≤ (1 + Real.exp (-α)) / (1 - Real.exp (-α)) := by positivity
  let C₀ : ℝ := 2 * Real.exp M_A *
    (Real.exp M_A * (1 + M_B) * K * ((1 + Real.exp (-α)) / (1 - Real.exp (-α))) + 1)
  have hC₀_pos : 0 < C₀ := by
    have : 0 ≤ Real.exp M_A * (1 + M_B) * K * ((1 + Real.exp (-α)) / (1 - Real.exp (-α))) := by
      positivity
    positivity
  refine ⟨C₀⁻¹, inv_pos.mpr hC₀_pos, fun {f L_f} hf hf0 hL0 hL_lt hlip ↦ ?_⟩
  let KAA := compactAlmostAutomorphicSubmodule ℂ E
  have h_comp_zaa : ∀ z : KAA, IsBoundedZAlmostAutomorphic (fun t : ℝ ↦ f t (z.1 t) (z.1 ⌊t⌋)) :=
    fun z ↦ isBoundedZAlmostAutomorphic_nonlinear_comp hf hf0 hlip
      ((mem_compactAlmostAutomorphicSubmodule z.1).mp z.2)
  let solData : ∀ z : KAA, {y : ℝ → E //
      IsDEPCASolution (linearDEPCARhs A B (fun t : ℝ ↦ f t (z.1 t) (z.1 ⌊t⌋))) y ∧
      IsCompactAlmostAutomorphic y} := fun z ↦
    let hex := existsUnique_compactAlmostAutomorphic_sol_linearDEPCA hA hB (h_comp_zaa z) hdich
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  let T : KAA → KAA := fun z ↦
    ⟨(solData z).2.2.isAlmostAutomorphic.toBCF, (mem_compactAlmostAutomorphicSubmodule _).mpr <| by
      convert (solData z).2.2
      ext t
      exact (solData z).2.2.isAlmostAutomorphic.toBCF_apply t⟩
  have hT_apply : ∀ (z : KAA) (t : ℝ), (T z).1 t = (solData z).1 t := fun z t ↦
    (solData z).2.2.isAlmostAutomorphic.toBCF_apply t
  have hT_sol : ∀ z : KAA,
      IsDEPCASolution (linearDEPCARhs A B (fun t : ℝ ↦ f t (z.1 t) (z.1 ⌊t⌋))) (T z).1 :=
    fun z ↦ by
      convert (solData z).2.1 using 1
      ext t
      exact hT_apply z t
  have hT_kaa : ∀ z : KAA, IsCompactAlmostAutomorphic (T z).1 := fun z ↦
    (mem_compactAlmostAutomorphicSubmodule (T z).1).mp (T z).2
  let r : ℝ≥0 := Real.toNNReal (L_f * C₀)
  have hr_lt_one : r < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
    calc L_f * C₀ < C₀⁻¹ * C₀ := mul_lt_mul_of_pos_right hL_lt hC₀_pos
      _ = 1 := inv_mul_cancel₀ hC₀_pos.ne'
  have hT_contr : ContractingWith r T := by
    refine ⟨hr_lt_one, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    rw [Real.coe_toNNReal _ (by positivity), Subtype.dist_eq, dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t ↦ ?_
    have hdiff_sol : IsDEPCASolution (linearDEPCARhs A B
        ((fun s : ℝ ↦ f s (z₁.1 s) (z₁.1 ⌊s⌋)) - (fun s : ℝ ↦ f s (z₂.1 s) (z₂.1 ⌊s⌋))))
        ((T z₁).1 - (T z₂).1) :=
      (hT_sol z₁).sub_linear (hT_sol z₂)
    have hdiff_kaa : IsCompactAlmostAutomorphic ((T z₁).1 - (T z₂).1) :=
      isCompactAlmostAutomorphic_sub (hT_kaa z₁) (hT_kaa z₂)
    have hf_diff_bound : ∀ s : ℝ,
        ‖((fun u : ℝ ↦ f u (z₁.1 u) (z₁.1 ⌊u⌋)) - (fun u : ℝ ↦ f u (z₂.1 u) (z₂.1 ⌊u⌋))) s‖ ≤
          (2 * L_f) * dist z₁ z₂ := fun s ↦ by
      rw [Pi.sub_apply]
      have hd1 : ‖z₁.1 s - z₂.1 s‖ ≤ dist z₁ z₂ := by
        rw [← dist_eq_norm]
        exact BoundedContinuousFunction.dist_coe_le_dist s
      have hd2 : ‖z₁.1 (⌊s⌋ : ℝ) - z₂.1 (⌊s⌋ : ℝ)‖ ≤ dist z₁ z₂ := by
        rw [← dist_eq_norm]
        exact BoundedContinuousFunction.dist_coe_le_dist (⌊s⌋ : ℝ)
      exact (hlip s (z₁.1 s) (z₁.1 ⌊s⌋) (z₂.1 s) (z₂.1 ⌊s⌋)).trans
        ((mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) hL0).trans_eq (by ring))
    have hnorm := norm_le_of_isCompactAlmostAutomorphic_sol_linearDEPCA hA hB
      ((h_comp_zaa z₁).sub (h_comp_zaa z₂)) hdich hMA hMB hf_diff_bound hdiff_sol hdiff_kaa t
    simpa [FunLike.coe_sub, Pi.sub_apply] using
      hnorm.trans_eq (by dsimp [C₀]; ring)
  let z_star : KAA := hT_contr.fixedPoint T
  have hz_fix : T z_star = z_star := hT_contr.fixedPoint_isFixedPt
  refine ⟨z_star.1, ⟨?_, (mem_compactAlmostAutomorphicSubmodule z_star.1).mp z_star.2⟩,
    fun y ⟨hy_sol, hy_kaa⟩ ↦ ?_⟩
  · have hsol := hT_sol z_star
    rw [hz_fix] at hsol
    rw [isDEPCASolution_iff] at hsol ⊢
    simpa only [linearDEPCARhs_apply, Int.floor_intCast] using hsol
  · let zy : KAA := ⟨hy_kaa.isAlmostAutomorphic.toBCF,
      (mem_compactAlmostAutomorphicSubmodule _).mpr <| by
        convert hy_kaa
        ext t
        exact hy_kaa.isAlmostAutomorphic.toBCF_apply t⟩
    have hzy_apply : (zy.1 : ℝ → E) = y := funext fun t ↦ hy_kaa.isAlmostAutomorphic.toBCF_apply t
    have hzy_sol :
        IsDEPCASolution (linearDEPCARhs A B (fun t : ℝ ↦ f t (zy.1 t) (zy.1 ⌊t⌋))) zy.1 := by
      rw [hzy_apply, isDEPCASolution_iff]
      rw [isDEPCASolution_iff] at hy_sol
      simpa only [linearDEPCARhs_apply, Int.floor_intCast] using hy_sol
    have hzy_uniq := (existsUnique_compactAlmostAutomorphic_sol_linearDEPCA hA hB
      (h_comp_zaa zy) hdich).unique
      ⟨hzy_sol, (mem_compactAlmostAutomorphicSubmodule zy.1).mp zy.2⟩ (solData zy).2
    have hzy_fix : Function.IsFixedPt T zy := Subtype.ext (BoundedContinuousFunction.ext fun t ↦ by
      change (T zy).1 t = zy.1 t
      rw [hT_apply, ← hzy_uniq])
    ext t
    rw [← congrFun hzy_apply t, hT_contr.fixedPoint_unique hzy_fix]

/-- Specialization of `existsUnique_compactAlmostAutomorphic_sol_nonlinearDEPCA` to `ℂ^p`
(`EuclideanSpace ℂ (Fin p)`). -/
theorem existsUnique_compactAlmostAutomorphic_sol_nonlinearDEPCA_euclidean (p : ℕ)
    {A B : ℝ → (EuclideanSpace ℂ (Fin p) →L[ℂ] EuclideanSpace ℂ (Fin p))}
    {α K : ℝ} {P : EuclideanSpace ℂ (Fin p) →L[ℂ] EuclideanSpace ℂ (Fin p)}
    {Y : ℤ → (EuclideanSpace ℂ (Fin p) ≃L[ℂ] EuclideanSpace ℂ (Fin p))}
    (hA : IsAlmostAutomorphic A) (hB : IsAlmostAutomorphic B)
    (hdich : HasDiscreteBiAAExpDichotomy (depcaDiscreteCoeff A B) α K P Y) :
    ∃ M_star : ℝ, 0 < M_star ∧
      ∀ {f : ℝ → EuclideanSpace ℂ (Fin p) → EuclideanSpace ℂ (Fin p) → EuclideanSpace ℂ (Fin p)}
        {L_f : ℝ},
        IsParamZAlmostAutomorphic
          (fun t (q : EuclideanSpace ℂ (Fin p) × EuclideanSpace ℂ (Fin p)) ↦ f t q.1 q.2) →
        Bornology.IsBounded (Set.range fun t : ℝ ↦ f t 0 0) →
        0 ≤ L_f → L_f < M_star →
        (∀ (t : ℝ) (x₁ y₁ x₂ y₂ : EuclideanSpace ℂ (Fin p)),
          ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ L_f * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) →
        ∃! y : ℝ → EuclideanSpace ℂ (Fin p),
          IsDEPCASolution (fun t u v ↦ A t u + B t v + f t u v) y ∧
            IsCompactAlmostAutomorphic y :=
  existsUnique_compactAlmostAutomorphic_sol_nonlinearDEPCA hA hB hdich

end NonlinearDEPCA

/-! ### 2. Scalar DEPCA Model (Equation (29), Theorem 4.9) and Lasota–Wazewska Corollary
(Equation (30), Corollary 4.10) -/

section ScalarAndLasotaWazewska

private lemma clm_comp_isAlmostAutomorphic {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ℝ → E} (hf : IsAlmostAutomorphic f) :
    IsAlmostAutomorphic (fun t : ℝ ↦ L (f t)) := by
  obtain ⟨hf_cont, hf_lim⟩ := isAlmostAutomorphic_iff.mp hf
  refine isAlmostAutomorphic_iff.mpr ⟨L.continuous.comp hf_cont, fun s' ↦ ?_⟩
  obtain ⟨φ, hφ, ftilde, hlim⟩ := hf_lim s'
  refine ⟨φ, hφ, fun t ↦ L (ftilde t), fun t ↦ ⟨?_, ?_⟩⟩
  · exact (L.continuous.tendsto _).comp (hlim t).1
  · exact (L.continuous.tendsto _).comp (hlim t).2

private lemma clm_comp_isCompactAlmostAutomorphic {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ℝ → E} (hf : IsCompactAlmostAutomorphic f) :
    IsCompactAlmostAutomorphic (fun t : ℝ ↦ L (f t)) :=
  isCompactAlmostAutomorphic_iff_isAlmostAutomorphic_and_uniformContinuous.mpr
    ⟨clm_comp_isAlmostAutomorphic L hf.isAlmostAutomorphic,
      L.uniformContinuous.comp hf.uniformContinuous⟩

/-- Complex scalar multiplication operator `t ↦ (-δ(t) : ℂ) • Id` associated with a real scalar
decay coefficient `δ : ℝ → ℝ`. -/
noncomputable def scalarNegComplexOp (δ : ℝ → ℝ) (t : ℝ) : ℂ →L[ℂ] ℂ :=
  (-(δ t : ℂ)) • ContinuousLinearMap.id ℂ ℂ

/-- Definitional unfolding of `scalarNegComplexOp`. -/
theorem scalarNegComplexOp_def (δ : ℝ → ℝ) :
    scalarNegComplexOp δ = fun t ↦ (-(δ t : ℂ)) • ContinuousLinearMap.id ℂ ℂ := by rfl

/-- Evaluation of `scalarNegComplexOp`. -/
@[simp, grind =]
theorem scalarNegComplexOp_apply (δ : ℝ → ℝ) (t : ℝ) (z : ℂ) :
    scalarNegComplexOp δ t z = -(δ t : ℂ) * z := by
  simp [scalarNegComplexOp, smul_apply, ContinuousLinearMap.id_apply]

private lemma isAlmostAutomorphic_scalarNegComplexOp {δ : ℝ → ℝ} (hδ : IsAlmostAutomorphic δ) :
    IsAlmostAutomorphic (scalarNegComplexOp δ) := by
  have h1 : IsAlmostAutomorphic (fun t : ℝ ↦ (δ t : ℂ)) :=
    clm_comp_isAlmostAutomorphic Complex.ofRealCLM hδ
  have h2 : IsAlmostAutomorphic (fun t : ℝ ↦ -(δ t : ℂ)) := h1.neg
  refine isAlmostAutomorphic_iff.mpr ⟨?_, fun s' ↦ ?_⟩
  · exact (isAlmostAutomorphic_iff.mp h2).1.smul continuous_const
  · obtain ⟨φ, hφ, dtilde, hlim⟩ := (isAlmostAutomorphic_iff.mp h2).2 s'
    refine ⟨φ, hφ, fun t ↦ dtilde t • ContinuousLinearMap.id ℂ ℂ, fun t ↦ ⟨?_, ?_⟩⟩
    · exact (hlim t).1.smul_const (ContinuousLinearMap.id ℂ ℂ)
    · exact (hlim t).2.smul_const (ContinuousLinearMap.id ℂ ℂ)

private lemma propagator_scalarNegComplexOp {δ : ℝ → ℝ} (hδ : Continuous δ) (t s : ℝ) :
    propagator (scalarNegComplexOp δ) t s =
      (Real.exp (-∫ u in s..t, δ u) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
  have hA_cont : Continuous (scalarNegComplexOp δ) :=
    (Complex.continuous_ofReal.comp hδ).neg.smul continuous_const
  let T : ℝ → ℝ → ℂ →L[ℝ] ℂ := fun τ σ ↦
    ((Real.exp (-∫ u in σ..τ, δ u) : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  have hT : Dynamics.IsLinearODEEvol (fun τ ↦ (scalarNegComplexOp δ τ).restrictScalars ℝ) T := by
    refine ⟨fun τ ↦ ?_, fun τ σ ↦ ?_⟩
    · simp only [T, intervalIntegral.integral_same, neg_zero, Real.exp_zero, Complex.ofReal_one,
        one_smul]
      rfl
    · have hd_int : HasDerivAt (fun x : ℝ ↦ ∫ u in σ..x, δ u) (δ τ) τ :=
        intervalIntegral.integral_hasDerivAt_right (hδ.intervalIntegrable σ τ)
          (hδ.stronglyMeasurableAtFilter volume (𝓝 τ)) hδ.continuousAt
      have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-∫ u in σ..x, δ u))
          (-δ τ * Real.exp (-∫ u in σ..τ, δ u)) τ := by
        simpa [mul_comm] using hd_int.neg.exp
      have hd_op := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ hd_exp).smul_const
        ((ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
      refine hd_op.congr_deriv (ContinuousLinearMap.ext fun x ↦ ?_)
      simp only [T, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, scalarNegComplexOp_apply, Complex.ofRealCLM_apply,
        Complex.ofReal_mul, Complex.ofReal_neg, smul_eq_mul]
      ring
  have hfun := congrArg (fun F ↦ F t s) (hT.eq_linearODEEvol
    ((ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ).continuous.comp hA_cont))
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [propagator_apply hA_cont]
  exact (DFunLike.congr_fun hfun x).symm

/-- **Scalar Exponential Dichotomy**: if `δ : ℝ → ℝ` is almost automorphic and bounded below by
`δ_min > 0`, then the discrete coefficient `depcaDiscreteCoeff (scalarNegComplexOp δ) 0` admits a
discrete Bi-almost automorphic exponential dichotomy with `α = δ_min`, `K = 1`, and `P = Id`. -/
theorem hasDiscreteBiAAExpDichotomy_scalarNeg {δ : ℝ → ℝ} (hδ : IsAlmostAutomorphic δ)
    {δ_min : ℝ} (hδ_pos : 0 < δ_min) (hδ_min : ∀ s : ℝ, δ_min ≤ δ s) :
    ∃ Y : ℤ → (ℂ ≃L[ℂ] ℂ), HasDiscreteBiAAExpDichotomy
      (depcaDiscreteCoeff (scalarNegComplexOp δ) 0) δ_min 1 (ContinuousLinearMap.id ℂ ℂ) Y := by
  have hδ_cont : Continuous δ := (isAlmostAutomorphic_iff.mp hδ).1
  have hA_aa : IsAlmostAutomorphic (scalarNegComplexOp δ) :=
    isAlmostAutomorphic_scalarNegComplexOp hδ
  let Y : ℤ → (ℂ ≃L[ℂ] ℂ) := fun n ↦ ContinuousLinearEquiv.equivOfInverse
    ((Real.exp (-∫ u in (0 : ℝ)..(n : ℝ), δ u) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    ((Real.exp (∫ u in (0 : ℝ)..(n : ℝ), δ u) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (fun x ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul, ← Complex.ofReal_mul,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_smul])
    (fun x ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul, ← Complex.ofReal_mul,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_smul])
  have hY_apply : ∀ (n : ℤ) (x : ℂ),
      Y n x = (Real.exp (-∫ u in (0 : ℝ)..(n : ℝ), δ u) : ℂ) • x := fun _ _ ↦ rfl
  have hY_symm : ∀ (n : ℤ) (x : ℂ),
      (Y n).symm x = (Real.exp (∫ u in (0 : ℝ)..(n : ℝ), δ u) : ℂ) • x := fun _ _ ↦ rfl
  have hgreen : ∀ m n : ℤ,
      discreteGreen Y (ContinuousLinearMap.id ℂ ℂ) m n =
        if n ≤ m then propagator (scalarNegComplexOp δ) (m : ℝ) (n : ℝ) else 0 := by
    intro m n
    by_cases hnm : n ≤ m
    · rw [discreteGreen_of_le _ _ hnm, ite_eq_left_iff.mpr (fun h ↦ absurd hnm h),
        propagator_scalarNegComplexOp hδ_cont (m : ℝ) (n : ℝ)]
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        hY_apply, hY_symm, ContinuousLinearMap.id_apply, smul_apply, smul_smul,
        ← Complex.ofReal_mul, ← Real.exp_add]
      have hint_split : -(∫ u in (0 : ℝ)..(m : ℝ), δ u) + (∫ u in (0 : ℝ)..(n : ℝ), δ u) =
          -(∫ u in (n : ℝ)..(m : ℝ), δ u) := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hδ_cont.intervalIntegrable (μ := volume) (0 : ℝ) (n : ℝ))
          (hδ_cont.intervalIntegrable (μ := volume) (n : ℝ) (m : ℝ))
        linarith
      rw [hint_split]
    · rw [discreteGreen_of_gt _ _ (lt_of_not_ge hnm), ite_eq_right_iff.mpr (fun h ↦ absurd h hnm)]
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self]
  refine ⟨Y, hasDiscreteBiAAExpDichotomy_iff.mpr
    ⟨hδ_pos, zero_lt_one, IsIdempotentElem.one, fun n ↦ ?_, fun m n ↦ ?_,
     isDiscreteBiAlmostAutomorphic_iff.mpr fun s' ↦ ?_⟩⟩
  · rw [depcaDiscreteCoeff_def, propagator_scalarNegComplexOp hδ_cont ((n : ℝ) + 1) (n : ℝ)]
    simp only [Pi.zero_apply, ContinuousLinearMap.comp_zero, intervalIntegral.integral_zero,
      add_zero]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      hY_apply, ContinuousLinearMap.id_apply, smul_apply, smul_smul, ← Complex.ofReal_mul,
      ← Real.exp_add]
    have hint_succ : -(∫ u in (n : ℝ)..((n : ℝ) + 1), δ u) +
        -(∫ u in (0 : ℝ)..(n : ℝ), δ u) =
        -(∫ u in (0 : ℝ)..((n + 1 : ℤ) : ℝ), δ u) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hδ_cont.intervalIntegrable (μ := volume) (0 : ℝ) (n : ℝ))
        (hδ_cont.intervalIntegrable (μ := volume) (n : ℝ) ((n : ℝ) + 1))
      push_cast
      linarith
    rw [hint_succ]
  · rw [hgreen m n]
    split_ifs with hnm
    · rw [one_mul, propagator_scalarNegComplexOp hδ_cont (m : ℝ) (n : ℝ), norm_smul,
        ContinuousLinearMap.norm_id, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      have hmn : (n : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hnm
      rw [abs_of_nonneg (sub_nonneg.mpr hmn)]
      have hint_ge : δ_min * ((m : ℝ) - (n : ℝ)) ≤ ∫ u in (n : ℝ)..(m : ℝ), δ u := by
        have hm := intervalIntegral.integral_mono_on hmn
          (intervalIntegrable_const (c := δ_min))
          (hδ_cont.intervalIntegrable (μ := volume) (n : ℝ) (m : ℝ))
          (fun u _ ↦ hδ_min u)
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hm
      linarith
    · rw [norm_zero, one_mul]
      exact (Real.exp_pos _).le
  · obtain ⟨φ, Phitilde, hφ, _, hPhi_unif⟩ :=
      tendstoUniformlyOn_propagator_of_isAlmostAutomorphic hA_aa s'
    refine ⟨φ, hφ, fun m n : ℤ ↦ if n ≤ m then Phitilde (m : ℝ) (n : ℝ) else 0, fun m n ↦ ?_⟩
    simp only [hgreen]
    by_cases hnm : n ≤ m
    · have hnm_add : ∀ k : ℕ, n + s' (φ k) ≤ m + s' (φ k) := fun k ↦ by omega
      have hnm_sub : ∀ k : ℕ, n - s' (φ k) ≤ m - s' (φ k) := fun k ↦ by omega
      simp only [hnm, ↓reduceIte, hnm_add, hnm_sub, Int.cast_add, Int.cast_sub]
      have hK := hPhi_unif ({((m : ℝ), (n : ℝ))}) isCompact_singleton
      exact ⟨hK.1.tendsto_at (mem_singleton _), hK.2.tendsto_at (mem_singleton _)⟩
    · have hnm_add : ∀ k : ℕ, ¬ (n + s' (φ k) ≤ m + s' (φ k)) := fun k ↦ by omega
      have hnm_sub : ∀ k : ℕ, ¬ (n - s' (φ k) ≤ m - s' (φ k)) := fun k ↦ by omega
      simp only [hnm, ↓reduceIte, hnm_add, hnm_sub]
      exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

private lemma isDEPCASolution_real_iff_complex {δ : ℝ → ℝ} {g y : ℝ → ℝ} :
    IsDEPCASolution (fun t u _ ↦ -δ t * u + g t) y ↔
      IsDEPCASolution (linearDEPCARhs (scalarNegComplexOp δ) 0 (fun t : ℝ ↦ (g t : ℂ)))
        (fun t : ℝ ↦ (y t : ℂ)) := by
  have hrhs_ofReal : ∀ (t u : ℝ),
      Complex.ofRealCLM (-δ t * u + g t) =
        linearDEPCARhs (scalarNegComplexOp δ) 0 (fun s : ℝ ↦ (g s : ℂ)) t (u : ℂ)
          ((y (⌊t⌋ : ℝ) : ℝ) : ℂ) := fun t u ↦ by
    rw [linearDEPCARhs_apply]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
      scalarNegComplexOp_apply, Pi.zero_apply, zero_apply, add_zero]
  have hrhs_re : ∀ (t u : ℝ),
      Complex.reCLM (linearDEPCARhs (scalarNegComplexOp δ) 0 (fun s : ℝ ↦ (g s : ℂ)) t (u : ℂ)
        ((y (⌊t⌋ : ℝ) : ℝ) : ℂ)) = -δ t * u + g t := fun t u ↦ by
    rw [linearDEPCARhs_apply]
    simp only [Complex.reCLM_apply, scalarNegComplexOp_apply, Pi.zero_apply, zero_apply, add_zero,
      Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, neg_zero, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [isDEPCASolution_iff, isDEPCASolution_iff]
  refine ⟨fun ⟨hc, hd1, hd2⟩ ↦ ⟨Complex.continuous_ofReal.comp hc, fun t ht ↦ ?_, fun n ↦ ⟨?_, ?_⟩⟩,
    fun ⟨hc, hd1, hd2⟩ ↦ ⟨Complex.continuous_re.comp hc, fun t ht ↦ ?_, fun n ↦ ⟨?_, ?_⟩⟩⟩
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd1 t ht)).congr_deriv
      (hrhs_ofReal t (y t))
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt (n : ℝ) (hd2 n).1).congr_deriv
      (by simpa only [Int.floor_intCast] using hrhs_ofReal (n : ℝ) (y n))
  · exact Complex.ofRealCLM.differentiableAt.comp_differentiableWithinAt (n : ℝ) (hd2 n).2
  · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd1 t ht)).congr_deriv
      (hrhs_re t (y t))
  · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt (n : ℝ) (hd2 n).1).congr_deriv
      (by simpa only [Int.floor_intCast] using hrhs_re (n : ℝ) (y n))
  · exact Complex.reCLM.differentiableAt.comp_differentiableWithinAt (n : ℝ) (hd2 n).2

private lemma ofReal_isBoundedZAlmostAutomorphic {g : ℝ → ℝ}
    (hg : IsBoundedZAlmostAutomorphic g) :
    IsBoundedZAlmostAutomorphic (fun t : ℝ ↦ (g t : ℂ)) := by
  refine isBoundedZAlmostAutomorphic_iff.mpr ⟨isZAlmostAutomorphic_iff.mpr
    ⟨isPiecewiseContinuousZ_iff.mpr
      ⟨fun n ↦ Complex.continuous_ofReal.comp_continuousOn
        ((isPiecewiseContinuousZ_iff.mp hg.isZAlmostAutomorphic.isPiecewiseContinuousZ).1 n),
       fun n ↦ ⟨((leftLimit g n : ℝ) : ℂ), Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_leftLimit hg.isZAlmostAutomorphic.isPiecewiseContinuousZ n)⟩⟩,
     fun s' ↦ ?_⟩, ?_⟩
  · obtain ⟨φ, hφ, gtilde, hlim⟩ := (isZAlmostAutomorphic_iff.mp hg.isZAlmostAutomorphic).2 s'
    refine ⟨φ, hφ, fun s ↦ (gtilde s : ℂ), fun s ↦ ⟨?_, ?_⟩⟩
    · exact Complex.continuous_ofReal.continuousAt.tendsto.comp (hlim s).1
    · exact Complex.continuous_ofReal.continuousAt.tendsto.comp (hlim s).2
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hg.isBounded_range
    exact isBounded_iff_forall_norm_le.mpr ⟨M, by
      rintro _ ⟨s, rfl⟩
      simpa [Complex.norm_real] using hM _ ⟨s, rfl⟩⟩

private lemma scalar_integral_re_nonneg {δ g : ℝ → ℝ} (hδ : Continuous δ)
    (hg_pc : IsPiecewiseContinuousZ g) (hg_nonneg : ∀ u : ℝ, 0 ≤ g u)
    (n : ℤ) {t : ℝ} (ht : t ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    0 ≤ (∫ u in (n : ℝ)..t,
      propagator (scalarNegComplexOp δ) t u ((g u : ℂ))).re := by
  have hprim_cont : Continuous (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, δ v) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (intervalIntegral.integral_hasDerivAt_right (hδ.intervalIntegrable 0 u)
        (hδ.stronglyMeasurableAtFilter volume (𝓝 u)) hδ.continuousAt).continuousAt
  have hint_eq : ∀ u : ℝ,
      (∫ v in u..t, δ v) = (∫ v in (0 : ℝ)..t, δ v) - (∫ v in (0 : ℝ)..u, δ v) :=
    fun u ↦ by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hδ.intervalIntegrable (μ := volume) (0 : ℝ) u)
        (hδ.intervalIntegrable (μ := volume) u t)
      linarith
  have hint_cont : Continuous (fun u : ℝ ↦ ∫ v in u..t, δ v) := by
    rw [show (fun u : ℝ ↦ ∫ v in u..t, δ v) =
      fun u : ℝ ↦ (∫ v in (0 : ℝ)..t, δ v) - (∫ v in (0 : ℝ)..u, δ v) from funext hint_eq]
    exact continuous_const.sub hprim_cont
  let k_ext : ℝ → ℝ := fun u ↦ Real.exp (-∫ v in u..t, δ v) * piecewiseExtension g n u
  have hk_cont : ContinuousOn k_ext (Icc (n : ℝ) ((n : ℝ) + 1)) :=
    (Real.continuous_exp.comp hint_cont.neg).continuousOn.mul
      (continuousOn_piecewiseExtension hg_pc n)
  have hk_C_int : IntervalIntegrable (fun u : ℝ ↦ ((k_ext u : ℝ) : ℂ)) volume (n : ℝ) t :=
    (Complex.continuous_ofReal.comp_continuousOn
      (hk_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr (by linarith)) ht))).intervalIntegrable
        (μ := volume)
  have hcongr_C : (∫ u in (n : ℝ)..t, propagator (scalarNegComplexOp δ) t u ((g u : ℂ))) =
      ∫ u in (n : ℝ)..t, ((k_ext u : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr_uIoo fun u hu ↦ ?_
    rw [uIoo_of_le ht.1] at hu
    have hu_ne : u ≠ (n : ℝ) + 1 := (hu.2.trans_le ht.2).ne
    rw [propagator_scalarNegComplexOp hδ t u]
    simp [k_ext, piecewiseExtension_apply_of_ne hu_ne, smul_apply, ContinuousLinearMap.id_apply,
      Complex.ofReal_mul]
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) hk_C_int
  change 0 ≤ Complex.reCLM (∫ u in (n : ℝ)..t, propagator (scalarNegComplexOp δ) t u ((g u : ℂ)))
  rw [hcongr_C, ← hcomm]
  have hreal_eq : (∫ u in (n : ℝ)..t, Complex.reCLM ((k_ext u : ℝ) : ℂ)) =
      ∫ u in (n : ℝ)..t, k_ext u :=
    intervalIntegral.integral_congr fun u _ ↦ rfl
  rw [hreal_eq]
  refine intervalIntegral.integral_nonneg ht.1 fun u _ ↦ ?_
  dsimp only [k_ext]
  refine mul_nonneg (Real.exp_pos _).le ?_
  by_cases hu_eq : u = (n : ℝ) + 1
  · rw [hu_eq, piecewiseExtension_apply_right]
    exact ge_of_tendsto (tendsto_leftLimit hg_pc (n + 1)) (Eventually.of_forall hg_nonneg)
  · rw [piecewiseExtension_apply_of_ne hu_eq]
    exact hg_nonneg u

private lemma nonneg_of_isCompactAlmostAutomorphic_sol_scalar_linear
    {δ g y : ℝ → ℝ} (hδ : IsAlmostAutomorphic δ)
    {δ_min : ℝ} (hδ_pos : 0 < δ_min) (hδ_min : ∀ s : ℝ, δ_min ≤ δ s)
    (hg_zaa : IsBoundedZAlmostAutomorphic g) (hg_nonneg : ∀ t : ℝ, 0 ≤ g t)
    (hy_sol : IsDEPCASolution (fun t u _ ↦ -δ t * u + g t) y)
    (hy_kaa : IsCompactAlmostAutomorphic y) (t : ℝ) :
    0 ≤ y t := by
  have hδ_cont : Continuous δ := (isAlmostAutomorphic_iff.mp hδ).1
  have hA_aa : IsAlmostAutomorphic (scalarNegComplexOp δ) :=
    isAlmostAutomorphic_scalarNegComplexOp hδ
  have hA_cont : Continuous (scalarNegComplexOp δ) := (isAlmostAutomorphic_iff.mp hA_aa).1
  obtain ⟨Y, hdich⟩ := hasDiscreteBiAAExpDichotomy_scalarNeg hδ hδ_pos hδ_min
  let g_C : ℝ → ℂ := fun s ↦ (g s : ℂ)
  let y_C : ℝ → ℂ := fun s ↦ (y s : ℂ)
  have hg_C_zaa : IsBoundedZAlmostAutomorphic g_C := ofReal_isBoundedZAlmostAutomorphic hg_zaa
  have hy_C_sol : IsDEPCASolution (linearDEPCARhs (scalarNegComplexOp δ) 0 g_C) y_C :=
    isDEPCASolution_real_iff_complex.mp hy_sol
  have hy_C_kaa : IsCompactAlmostAutomorphic y_C :=
    clm_comp_isCompactAlmostAutomorphic Complex.ofRealCLM hy_kaa
  have hy_bdd : Bornology.IsBounded (Set.range fun k : ℤ ↦ y_C k) :=
    hy_C_kaa.isAlmostAutomorphic.isBounded_range.subset (by rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩)
  have h_aa := isDiscreteAlmostAutomorphic_depcaDiscreteForcing hA_aa hg_C_zaa
  have hy_seq := hdich.eq_greenSum_of_isBounded h_aa hy_bdd
    (depca_recurrence_of_isDEPCASolution_linear hA_cont continuous_zero
      hg_C_zaa.isZAlmostAutomorphic.isPiecewiseContinuousZ hy_C_sol)
  have hh_nonneg : ∀ k : ℤ, 0 ≤ (depcaDiscreteForcing (scalarNegComplexOp δ) g_C k).re := fun k ↦ by
    rw [depcaDiscreteForcing_def]
    exact scalar_integral_re_nonneg hδ_cont hg_zaa.isZAlmostAutomorphic.isPiecewiseContinuousZ
      hg_nonneg k (right_mem_Icc.mpr (by linarith))
  have hy_int_nonneg : ∀ m : ℤ, 0 ≤ y m := fun m ↦ by
    have hre : y m = Complex.reCLM (greenSum Y (ContinuousLinearMap.id ℂ ℂ)
        (depcaDiscreteForcing (scalarNegComplexOp δ) g_C) m) := by
      change (y_C m).re = _
      rw [congrFun hy_seq m]
      rfl
    rw [hre, greenSum_apply, Complex.reCLM.map_tsum (hdich.summable_greenSum h_aa m)]
    exact tsum_nonneg fun k ↦ by
      by_cases hkm : k + 1 ≤ m
      · rw [discreteGreen_of_le Y (ContinuousLinearMap.id ℂ ℂ) hkm]
        simp only [Complex.reCLM_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.id_apply]
        have hY_comp : Y m ((Y (k + 1)).symm (depcaDiscreteForcing (scalarNegComplexOp δ) g_C k)) =
            propagator (scalarNegComplexOp δ) (m : ℝ) ((k + 1 : ℤ) : ℝ)
              (depcaDiscreteForcing (scalarNegComplexOp δ) g_C k) := by
          obtain ⟨_, _, _, hYC, _, _⟩ := hasDiscreteBiAAExpDichotomy_iff.mp hdich
          obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = (k + 1) + (d : ℤ) := ⟨(m - (k + 1)).toNat, by omega⟩
          clear hre hkm
          induction d with
          | zero => simp [propagator_self hA_cont]
          | succ d ih =>
            have hstep : (k + 1 + ↑(d + 1) : ℤ) = (k + 1 + ↑d) + 1 := by omega
            rw [hstep]
            have hY_rec : Y ((k + 1 + ↑d) + 1)
                ((Y (k + 1)).symm (depcaDiscreteForcing (scalarNegComplexOp δ) g_C k)) =
                depcaDiscreteCoeff (scalarNegComplexOp δ) 0 (k + 1 + ↑d)
                  (Y (k + 1 + ↑d)
                    ((Y (k + 1)).symm (depcaDiscreteForcing (scalarNegComplexOp δ) g_C k))) := by
              simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hYC (k + 1 + ↑d)) _
            rw [hY_rec, ih, depcaDiscreteCoeff_def]
            simp only [Pi.zero_apply, ContinuousLinearMap.comp_zero, intervalIntegral.integral_zero,
              add_zero, Int.cast_add, Int.cast_one]
            exact propagator_comp_apply hA_cont _ _ _ _
        rw [hY_comp, propagator_scalarNegComplexOp hδ_cont (m : ℝ) ((k + 1 : ℤ) : ℝ)]
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_nonneg (Real.exp_pos _).le (hh_nonneg k)
      · rw [discreteGreen_of_gt Y (ContinuousLinearMap.id ℂ ℂ) (lt_of_not_ge hkm)]
        simp
  let n : ℤ := ⌊t⌋
  have ht_Icc : t ∈ Icc (n : ℝ) ((n : ℝ) + 1) :=
    ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩
  have hvoc : y t =
      (depcaPiecewiseMap (scalarNegComplexOp δ) (0 : ℝ → (ℂ →L[ℂ] ℂ)) g_C
        (fun k ↦ y_C k) t).re :=
    congrArg Complex.re
      (eq_depcaPiecewiseMap_of_isDEPCASolution_linear hA_cont continuous_zero
        hg_C_zaa.isZAlmostAutomorphic.isPiecewiseContinuousZ hy_C_sol t)
  rw [hvoc, depcaPiecewiseMap_def]
  change 0 ≤ ((propagator (scalarNegComplexOp δ) t (n : ℝ) +
      ∫ u in (n : ℝ)..t, (propagator (scalarNegComplexOp δ) t u).comp
        ((0 : ℝ → (ℂ →L[ℂ] ℂ)) u)) (y_C n) +
    ∫ u in (n : ℝ)..t, propagator (scalarNegComplexOp δ) t u (g_C u)).re
  simp only [Pi.zero_apply, ContinuousLinearMap.comp_zero, intervalIntegral.integral_zero,
    add_zero, Complex.add_re]
  have h1 : 0 ≤ (propagator (scalarNegComplexOp δ) t (n : ℝ) (y_C n)).re := by
    rw [propagator_scalarNegComplexOp hδ_cont t (n : ℝ)]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (Real.exp_pos _).le (hy_int_nonneg n)
  exact add_nonneg h1 (scalar_integral_re_nonneg hδ_cont
    hg_zaa.isZAlmostAutomorphic.isPiecewiseContinuousZ hg_nonneg n ht_Icc)

private lemma isParamZAlmostAutomorphic_mul_lipschitz {X : Type*} [NormedAddCommGroup X]
    {a : ℝ → ℂ} (ha : IsBoundedZAlmostAutomorphic a) {g : X → ℂ} {L : ℝ}
    (hg : ∀ x₁ x₂ : X, ‖g x₁ - g x₂‖ ≤ L * ‖x₁ - x₂‖) :
    IsParamZAlmostAutomorphic (fun (t : ℝ) (x : X) ↦ a t * g x) := by
  let L' : ℝ := max L 0
  have hL0 : 0 ≤ L' := le_max_right L 0
  have hLL' : L ≤ L' := le_max_left L 0
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε / (L' + 1), by positivity, fun y hy ↦ by
        rw [dist_eq_norm] at hy ⊢
        calc ‖g y - g x‖ ≤ L * ‖y - x‖ := hg y x
          _ ≤ L' * ‖y - x‖ := mul_le_mul_of_nonneg_right hLL' (norm_nonneg _)
          _ ≤ (L' + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (L' + 1) * (ε / (L' + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)⟩
  refine isParamZAlmostAutomorphic_iff.mpr
    ⟨isPiecewiseContinuousZParam_iff.mpr
      ⟨fun x ↦ ha.isZAlmostAutomorphic.isPiecewiseContinuousZ.mul (isPiecewiseContinuousZ_const _),
       fun _ ↦ continuous_const.mul hg_cont⟩,
     fun B hB s' ↦ ?_⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hB
  let Mg : ℝ := ‖g 0‖ + L' * max R 0
  have hMg_nonneg : 0 ≤ Mg := by positivity
  have hMg : ∀ x ∈ B, ‖g x‖ ≤ Mg := fun x hx ↦ by
    have hgx0 : ‖g x - g 0‖ ≤ L' * ‖x‖ := by
      simpa only [sub_zero] using (hg x 0).trans (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _))
    calc ‖g x‖ = ‖g 0 + (g x - g 0)‖ := by simp
      _ ≤ ‖g 0‖ + ‖g x - g 0‖ := norm_add_le _ _
      _ ≤ ‖g 0‖ + L' * ‖x‖ := add_le_add_right hgx0 _
      _ ≤ ‖g 0‖ + L' * max R 0 := by
          gcongr
          exact (hR x hx).trans (le_max_left R 0)
  obtain ⟨φ, hφ, atilde, hlim⟩ := (isZAlmostAutomorphic_iff.mp ha.isZAlmostAutomorphic).2 s'
  refine ⟨φ, hφ, fun t x ↦ atilde t * g x, fun t ↦ ⟨?_, ?_⟩⟩
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp (hlim t).1 (ε / (Mg + 1)) (by positivity)] with n hn x hx
    rw [dist_eq_norm] at hn ⊢
    calc ‖atilde t * g x - a (t + s' (φ n)) * g x‖
        = ‖a (t + s' (φ n)) - atilde t‖ * ‖g x‖ := by rw [← sub_mul, norm_sub_rev, norm_mul]
      _ ≤ ‖a (t + s' (φ n)) - atilde t‖ * (Mg + 1) :=
          mul_le_mul_of_nonneg_left ((hMg x hx).trans (by linarith)) (norm_nonneg _)
      _ < (ε / (Mg + 1)) * (Mg + 1) := mul_lt_mul_of_pos_right hn (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp (hlim t).2 (ε / (Mg + 1)) (by positivity)] with n hn x hx
    rw [dist_eq_norm] at hn ⊢
    calc ‖a t * g x - atilde (t - s' (φ n)) * g x‖
        = ‖atilde (t - s' (φ n)) - a t‖ * ‖g x‖ := by rw [← sub_mul, norm_sub_rev, norm_mul]
      _ ≤ ‖atilde (t - s' (φ n)) - a t‖ * (Mg + 1) :=
          mul_le_mul_of_nonneg_left ((hMg x hx).trans (by linarith)) (norm_nonneg _)
      _ < (ε / (Mg + 1)) * (Mg + 1) := mul_lt_mul_of_pos_right hn (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)

/-- **Scalar DEPCA Theorem (Equation (29), Theorem 4.9)**: let `δ, p : ℝ → ℝ` be nonnegative almost
automorphic functions with `0 < ⨅ s : ℝ, δ s`. Then there exists `γ^* > 0` such that whenever
`0 ≤ γ < γ^*` and `f : ℝ → ℝ` is nonnegative and `γ`-Lipschitz, the scalar DEPCA
`y'(t) = -δ(t) y(t) + p(t) f(y(⌊t⌋))` admits a unique compact almost automorphic solution `y`
in `KAA(ℝ; ℝ)` (without a priori positivity restriction), and moreover `0 ≤ y t` for all
`t : ℝ`. -/
theorem existsUnique_compactAlmostAutomorphic_sol_scalarModel
    {δ p : ℝ → ℝ} (hδ : IsAlmostAutomorphic δ) (hp : IsAlmostAutomorphic p)
    (hδ_pos : ∀ s : ℝ, 0 < δ s) (hδ_inf : 0 < ⨅ s : ℝ, δ s)
    (hp_nonneg : ∀ t : ℝ, 0 ≤ p t) :
    ∃ γ_star : ℝ, 0 < γ_star ∧ ∀ {γ : ℝ}, 0 ≤ γ → γ < γ_star →
      ∀ {f : ℝ → ℝ}, (∀ x : ℝ, 0 ≤ f x) → (∀ x₁ x₂ : ℝ, |f x₁ - f x₂| ≤ γ * |x₁ - x₂|) →
        (∃! y : ℝ → ℝ, IsDEPCASolution (fun t u v ↦ -δ t * u + p t * f v) y ∧
          IsCompactAlmostAutomorphic y) ∧
          ∀ y : ℝ → ℝ, IsDEPCASolution (fun t u v ↦ -δ t * u + p t * f v) y →
            IsCompactAlmostAutomorphic y → ∀ t : ℝ, 0 ≤ y t := by
  have hδ_bddBelow : BddBelow (Set.range δ) := ⟨0, by rintro _ ⟨s, rfl⟩; exact (hδ_pos s).le⟩
  have hδ_min : ∀ s : ℝ, (⨅ r : ℝ, δ r) ≤ δ s := fun s ↦ ciInf_le hδ_bddBelow s
  obtain ⟨Y, hdich⟩ := hasDiscreteBiAAExpDichotomy_scalarNeg hδ hδ_inf hδ_min
  obtain ⟨Mp, hMp⟩ := isBounded_iff_forall_norm_le.mp hp.isBounded_range
  let M_p : ℝ := max Mp 0
  have hMp_le : ∀ t : ℝ, |p t| ≤ M_p := fun t ↦ by
    have h1 : ‖p t‖ ≤ Mp := hMp _ ⟨t, rfl⟩
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  obtain ⟨M_star, hM_star, hmain⟩ := existsUnique_compactAlmostAutomorphic_sol_nonlinearDEPCA
    (isAlmostAutomorphic_scalarNegComplexOp hδ) (isAlmostAutomorphic_const 0) hdich
  refine ⟨M_star / (M_p + 1), by positivity, fun {γ} hγ0 hγ_lt {f} hf_nonneg hf_lip ↦ ?_⟩
  let f_C : ℝ → ℂ → ℂ → ℂ := fun t _ w ↦ ((p t * f w.re : ℝ) : ℂ)
  have hp_C_zaa : IsBoundedZAlmostAutomorphic (fun t : ℝ ↦ (p t : ℂ)) :=
    isBoundedZAlmostAutomorphic_of_isAlmostAutomorphic
      (clm_comp_isAlmostAutomorphic Complex.ofRealCLM hp)
  have hf_C_paa : IsParamZAlmostAutomorphic (fun t (q : ℂ × ℂ) ↦ f_C t q.1 q.2) := by
    have heq : (fun t (q : ℂ × ℂ) ↦ f_C t q.1 q.2) =
        fun t (q : ℂ × ℂ) ↦ (p t : ℂ) * ((f q.2.re : ℝ) : ℂ) := by
      funext t q
      simp [f_C, Complex.ofReal_mul]
    rw [heq]
    refine isParamZAlmostAutomorphic_mul_lipschitz hp_C_zaa (L := γ) fun q₁ q₂ ↦ ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (hf_lip q₁.2.re q₂.2.re).trans (mul_le_mul_of_nonneg_left ?_ hγ0)
    have hre_le : |q₁.2.re - q₂.2.re| ≤ ‖q₁.2 - q₂.2‖ := by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm (q₁.2 - q₂.2)
    rw [Prod.norm_def]
    exact hre_le.trans (le_max_right _ _)
  have hf_C_0 : Bornology.IsBounded (Set.range fun t : ℝ ↦ f_C t 0 0) :=
    isBounded_iff_forall_norm_le.mpr ⟨M_p * |f 0|, by
      rintro _ ⟨t, rfl⟩
      simp only [f_C, Complex.zero_re, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hMp_le t) (abs_nonneg _)⟩
  have hf_C_lip : ∀ (t : ℝ) (u₁ w₁ u₂ w₂ : ℂ),
      ‖f_C t u₁ w₁ - f_C t u₂ w₂‖ ≤ (M_p * γ) * (‖u₁ - u₂‖ + ‖w₁ - w₂‖) := fun t u₁ w₁ u₂ w₂ ↦ by
    simp only [f_C, ← Complex.ofReal_sub, ← mul_sub, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hre : |w₁.re - w₂.re| ≤ ‖w₁ - w₂‖ := by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm (w₁ - w₂)
    calc |p t| * |f w₁.re - f w₂.re|
        ≤ M_p * (γ * |w₁.re - w₂.re|) :=
          mul_le_mul (hMp_le t) (hf_lip w₁.re w₂.re) (abs_nonneg _) (by positivity)
      _ ≤ M_p * (γ * (‖u₁ - u₂‖ + ‖w₁ - w₂‖)) := by
          gcongr
          linarith [norm_nonneg (u₁ - u₂)]
      _ = (M_p * γ) * (‖u₁ - u₂‖ + ‖w₁ - w₂‖) := by ring
  have hL_lt : M_p * γ < M_star := by
    calc M_p * γ ≤ (M_p + 1) * γ := mul_le_mul_of_nonneg_right (by linarith) hγ0
      _ < (M_p + 1) * (M_star / (M_p + 1)) := mul_lt_mul_of_pos_left hγ_lt (by positivity)
      _ = M_star := mul_div_cancel₀ M_star (by positivity)
  obtain ⟨y_C, ⟨hy_C_sol, hy_C_kaa⟩, hy_C_uniq⟩ :=
    hmain hf_C_paa hf_C_0 (by positivity) hL_lt hf_C_lip
  let y : ℝ → ℝ := fun t ↦ (y_C t).re
  have hy_kaa : IsCompactAlmostAutomorphic y :=
    clm_comp_isCompactAlmostAutomorphic Complex.reCLM hy_C_kaa
  have hy_sol : IsDEPCASolution (fun t u v ↦ -δ t * u + p t * f v) y := by
    rw [isDEPCASolution_iff] at hy_C_sol ⊢
    refine ⟨Complex.continuous_re.comp hy_C_sol.1, fun t ht ↦ ?_, fun n ↦ ⟨?_, ?_⟩⟩
    · refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hy_C_sol.2.1 t ht)).congr_deriv ?_
      simp [y, f_C, scalarNegComplexOp_apply]
    · refine (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt
        (n : ℝ) (hy_C_sol.2.2 n).1).congr_deriv ?_
      simp [y, f_C, scalarNegComplexOp_apply]
    · exact Complex.reCLM.differentiableAt.comp_differentiableWithinAt (n : ℝ) (hy_C_sol.2.2 n).2
  have hg_zaa : IsBoundedZAlmostAutomorphic (fun t : ℝ ↦ p t * f (y ⌊t⌋)) := by
    have hfl_zaa : IsBoundedZAlmostAutomorphic (fun t : ℝ ↦ y ⌊t⌋) :=
      isBoundedZAlmostAutomorphic_comp_floor_of_isAlmostAutomorphic hy_kaa.isAlmostAutomorphic
    have hf_comp : IsBoundedZAlmostAutomorphic (fun t : ℝ ↦ f (y ⌊t⌋)) := by
      have hF_paa : IsParamZAlmostAutomorphic (fun (_ : ℝ) (x : ℝ) ↦ f x) := by
        refine isParamZAlmostAutomorphic_iff.mpr
          ⟨isPiecewiseContinuousZParam_iff.mpr
            ⟨fun x ↦ isPiecewiseContinuousZ_const (f x), fun _ ↦ ?_⟩,
           fun B hB s' ↦ ⟨id, strictMono_id, fun _ x ↦ f x, fun _ ↦
            ⟨Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
              Eventually.of_forall fun _ _ _ ↦ by simpa using hε,
             Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
              Eventually.of_forall fun _ _ _ ↦ by simpa using hε⟩⟩⟩
        exact continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
          ⟨ε / (γ + 1), by positivity, fun x' hx' ↦ by
            rw [Real.dist_eq] at hx' ⊢
            calc |f x' - f x| ≤ γ * |x' - x| := hf_lip x' x
              _ ≤ (γ + 1) * |x' - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
              _ < (γ + 1) * (ε / (γ + 1)) := mul_lt_mul_of_pos_left hx' (by positivity)
              _ = ε := mul_div_cancel₀ ε (by positivity)⟩
      obtain ⟨My, hMy⟩ := isBounded_iff_forall_norm_le.mp hfl_zaa.isBounded_range
      refine isBoundedZAlmostAutomorphic_comp hfl_zaa hF_paa
        ((isUniformlyContinuousOnSecond_univ_of_lipschitzWith
          ⟨Real.toNNReal γ, fun _ _ ↦ LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
            rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal γ hγ0]
            exact hf_lip x₁ x₂⟩).mono (subset_univ _) subset_rfl)
        (isBounded_iff_forall_norm_le.mpr ⟨|f 0| + γ * max My 0, ?_⟩)
      rintro _ ⟨⟨_, x⟩, ⟨_, ⟨s, rfl⟩⟩, rfl⟩
      have hxs : |y ⌊s⌋| ≤ max My 0 := by
        have h1 : ‖y ⌊s⌋‖ ≤ My := hMy _ ⟨s, rfl⟩
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (le_max_left _ _)
      have hfs0 : |f (y ⌊s⌋) - f 0| ≤ γ * |y ⌊s⌋| := by
        simpa only [sub_zero] using hf_lip (y ⌊s⌋) 0
      calc ‖f (y ⌊s⌋)‖ = |f 0 + (f (y ⌊s⌋) - f 0)| := by simp [Real.norm_eq_abs]
        _ ≤ |f 0| + |f (y ⌊s⌋) - f 0| := abs_add_le _ _
        _ ≤ |f 0| + γ * |y ⌊s⌋| := add_le_add_right hfs0 _
        _ ≤ |f 0| + γ * max My 0 := by gcongr
    exact (isBoundedZAlmostAutomorphic_of_isAlmostAutomorphic hp).mul hf_comp
  have hy_sol_lin : IsDEPCASolution (fun t u _ ↦ -δ t * u + p t * f (y ⌊t⌋)) y := by
    rw [isDEPCASolution_iff] at hy_sol ⊢
    refine ⟨hy_sol.1, hy_sol.2.1, fun n ↦ ⟨?_, (hy_sol.2.2 n).2⟩⟩
    exact (hy_sol.2.2 n).1.congr_deriv
      (congrArg (fun m : ℤ ↦ -δ (n : ℝ) * y n + p (n : ℝ) * f (y m))
        (Int.floor_intCast n).symm)
  have hy_nonneg : ∀ t : ℝ, 0 ≤ y t :=
    nonneg_of_isCompactAlmostAutomorphic_sol_scalar_linear hδ hδ_inf hδ_min hg_zaa
      (fun t ↦ mul_nonneg (hp_nonneg t) (hf_nonneg (y ⌊t⌋))) hy_sol_lin hy_kaa
  have hy_uniq : ∀ y₂ : ℝ → ℝ,
      IsDEPCASolution (fun t u v ↦ -δ t * u + p t * f v) y₂ ∧
        IsCompactAlmostAutomorphic y₂ → y₂ = y := fun y₂ ⟨hy₂_sol, hy₂_kaa⟩ ↦ by
    let y₂_C : ℝ → ℂ := fun t ↦ (y₂ t : ℂ)
    have hy₂_C_kaa : IsCompactAlmostAutomorphic y₂_C :=
      clm_comp_isCompactAlmostAutomorphic Complex.ofRealCLM hy₂_kaa
    have hy₂_C_sol : IsDEPCASolution
        (fun t u w ↦ scalarNegComplexOp δ t u + (0 : ℝ → (ℂ →L[ℂ] ℂ)) t w + f_C t u w) y₂_C := by
      rw [isDEPCASolution_iff] at hy₂_sol ⊢
      refine ⟨Complex.continuous_ofReal.comp hy₂_sol.1, fun t ht ↦ ?_, fun n ↦ ⟨?_, ?_⟩⟩
      · refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy₂_sol.2.1 t ht)).congr_deriv ?_
        simp [y₂_C, f_C, scalarNegComplexOp_apply]
      · refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt (n : ℝ)
          (hy₂_sol.2.2 n).1).congr_deriv ?_
        simp [y₂_C, f_C, scalarNegComplexOp_apply]
      · exact Complex.ofRealCLM.differentiableAt.comp_differentiableWithinAt (n : ℝ)
          (hy₂_sol.2.2 n).2
    have heq_C : y₂_C = y_C := hy_C_uniq y₂_C ⟨hy₂_C_sol, hy₂_C_kaa⟩
    ext t
    exact congrArg Complex.re (congrFun heq_C t)
  exact ⟨⟨y, ⟨hy_sol, hy_kaa⟩, hy_uniq⟩, fun y₂ hy₂_sol hy₂_kaa t ↦ by
    rw [hy_uniq y₂ ⟨hy₂_sol, hy₂_kaa⟩]; exact hy_nonneg t⟩

/-- **Piecewise Constant Delayed Lasota–Wazewska Corollary (Equation (30), Corollary 4.10)**:
let `δ, p : ℝ → ℝ` be nonnegative almost automorphic functions with `0 < ⨅ s : ℝ, δ s`. Then
there exists `γ^* > 0` such that whenever `0 ≤ γ < γ^*`, the piecewise constant delayed
Lasota–Wazewska equation `y'(t) = -δ(t) y(t) + p(t) exp (-γ y(⌊t⌋))` admits a unique compact
almost automorphic solution `y` in `KAA(ℝ; ℝ)` (without a priori positivity restriction), and
moreover `0 ≤ y t` for all `t : ℝ`. -/
theorem existsUnique_compactAlmostAutomorphic_sol_lasotaWazewska
    {δ p : ℝ → ℝ} (hδ : IsAlmostAutomorphic δ) (hp : IsAlmostAutomorphic p)
    (hδ_pos : ∀ s : ℝ, 0 < δ s) (hδ_inf : 0 < ⨅ s : ℝ, δ s)
    (hp_nonneg : ∀ t : ℝ, 0 ≤ p t) :
    ∃ γ_star : ℝ, 0 < γ_star ∧ ∀ {γ : ℝ}, 0 ≤ γ → γ < γ_star →
      (∃! y : ℝ → ℝ, IsDEPCASolution (fun t u v ↦ -δ t * u + p t * Real.exp (-γ * v)) y ∧
        IsCompactAlmostAutomorphic y) ∧
        ∀ y : ℝ → ℝ, IsDEPCASolution (fun t u v ↦ -δ t * u + p t * Real.exp (-γ * v)) y →
          IsCompactAlmostAutomorphic y → ∀ t : ℝ, 0 ≤ y t := by
  have hδ_bddBelow : BddBelow (Set.range δ) := ⟨0, by rintro _ ⟨s, rfl⟩; exact (hδ_pos s).le⟩
  have hδ_min : ∀ s : ℝ, (⨅ r : ℝ, δ r) ≤ δ s := fun s ↦ ciInf_le hδ_bddBelow s
  obtain ⟨γ_star, hγ_star, hscalar⟩ :=
    existsUnique_compactAlmostAutomorphic_sol_scalarModel hδ hp hδ_pos hδ_inf hp_nonneg
  refine ⟨γ_star, hγ_star, fun {γ} hγ0 hγ_lt ↦ ?_⟩
  let f_LW : ℝ → ℝ := fun x ↦ Real.exp (-γ * max x 0)
  have hf_LW_nonneg : ∀ x : ℝ, 0 ≤ f_LW x := fun _ ↦ (Real.exp_pos _).le
  have hexp_lip_Ici : LipschitzOnWith (Real.toNNReal γ)
      (fun x : ℝ ↦ Real.exp (-γ * x)) (Ici (0 : ℝ)) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun x : ℝ ↦ -γ * Real.exp (-γ * x)) (convex_Ici (0 : ℝ)) (fun x _ ↦ ?_)
      (fun x hx ↦ ?_)
    · have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-γ * s)) (-γ * Real.exp (-γ * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-γ)).exp
      exact hd.hasDerivWithinAt
    · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg hγ0, abs_of_pos (Real.exp_pos _), Real.coe_toNNReal γ hγ0]
      have hexp_le_one : Real.exp (-γ * x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp hx])
      nlinarith
  have hf_LW_lip : ∀ x₁ x₂ : ℝ, |f_LW x₁ - f_LW x₂| ≤ γ * |x₁ - x₂| := fun x₁ x₂ ↦ by
    have h1 := hexp_lip_Ici.dist_le_mul (max x₁ 0) (le_max_right x₁ 0)
      (max x₂ 0) (le_max_right x₂ 0)
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal γ hγ0] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hγ0)
    exact abs_max_sub_max_le_abs x₁ x₂ 0
  obtain ⟨⟨y, ⟨hy_sol_LW, hy_kaa⟩, hy_uniq_LW⟩, hy_all_nonneg_LW⟩ :=
    hscalar hγ0 hγ_lt hf_LW_nonneg hf_LW_lip
  have hy_nonneg : ∀ t : ℝ, 0 ≤ y t := hy_all_nonneg_LW y hy_sol_LW hy_kaa
  have h_eq_LW : ∀ s : ℝ, f_LW (y ⌊s⌋) = Real.exp (-γ * y ⌊s⌋) := fun s ↦ by
    simp [f_LW, max_eq_left (hy_nonneg (⌊s⌋ : ℝ))]
  have h_eq_LW_int : ∀ m : ℤ, f_LW (y m) = Real.exp (-γ * y m) := fun m ↦ by
    simpa only [Int.floor_intCast] using h_eq_LW (m : ℝ)
  have hy_sol : IsDEPCASolution (fun t u v ↦ -δ t * u + p t * Real.exp (-γ * v)) y := by
    rw [isDEPCASolution_iff] at hy_sol_LW ⊢
    refine ⟨hy_sol_LW.1, fun t ht ↦ ?_, fun n ↦ ⟨?_, (hy_sol_LW.2.2 n).2⟩⟩
    · exact (hy_sol_LW.2.1 t ht).congr_deriv
        (congrArg (fun z ↦ -δ t * y t + p t * z) (h_eq_LW t))
    · exact (hy_sol_LW.2.2 n).1.congr_deriv
        (congrArg (fun z ↦ -δ (n : ℝ) * y n + p (n : ℝ) * z) (h_eq_LW_int n))
  have hy_uniq : ∀ y₂ : ℝ → ℝ,
      IsDEPCASolution (fun t u v ↦ -δ t * u + p t * Real.exp (-γ * v)) y₂ ∧
        IsCompactAlmostAutomorphic y₂ → y₂ = y := fun y₂ ⟨hy₂_sol, hy₂_kaa⟩ ↦ by
    have hg₂_zaa : IsBoundedZAlmostAutomorphic (fun t : ℝ ↦ p t * Real.exp (-γ * y₂ ⌊t⌋)) := by
      have hfl₂ : IsBoundedZAlmostAutomorphic (fun t : ℝ ↦ y₂ ⌊t⌋) :=
        isBoundedZAlmostAutomorphic_comp_floor_of_isAlmostAutomorphic hy₂_kaa.isAlmostAutomorphic
      obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.mp hfl₂.isBounded_range
      have hexp₂ : IsBoundedZAlmostAutomorphic (fun t : ℝ ↦ Real.exp (-γ * y₂ ⌊t⌋)) := by
        refine isBoundedZAlmostAutomorphic_iff.mpr ⟨isZAlmostAutomorphic_iff.mpr
          ⟨isPiecewiseContinuousZ_iff.mpr
            ⟨fun n ↦ Real.continuous_exp.comp_continuousOn
              (((isPiecewiseContinuousZ_iff.mp
                hfl₂.isZAlmostAutomorphic.isPiecewiseContinuousZ).1 n).const_mul (-γ)),
             fun n ↦ ⟨Real.exp (-γ * leftLimit (fun s : ℝ ↦ y₂ ⌊s⌋) n),
              Real.continuous_exp.continuousAt.tendsto.comp
                (tendsto_const_nhds.mul
                  (tendsto_leftLimit hfl₂.isZAlmostAutomorphic.isPiecewiseContinuousZ n))⟩⟩,
           fun s' ↦ ?_⟩, ?_⟩
        · obtain ⟨φ, hφ, ytilde, hlim⟩ :=
            (isZAlmostAutomorphic_iff.mp hfl₂.isZAlmostAutomorphic).2 s'
          refine ⟨φ, hφ, fun t ↦ Real.exp (-γ * ytilde t), fun t ↦ ⟨?_, ?_⟩⟩
          · exact Real.continuous_exp.continuousAt.tendsto.comp
              (tendsto_const_nhds.mul (hlim t).1)
          · exact Real.continuous_exp.continuousAt.tendsto.comp
              (tendsto_const_nhds.mul (hlim t).2)
        · refine isBounded_iff_forall_norm_le.mpr ⟨Real.exp (γ * max M₂ 0), ?_⟩
          rintro _ ⟨t, rfl⟩
          have ht_le : |y₂ ⌊t⌋| ≤ max M₂ 0 := by
            have h1 : ‖y₂ ⌊t⌋‖ ≤ M₂ := hM₂ _ ⟨t, rfl⟩
            rw [Real.norm_eq_abs] at h1
            exact h1.trans (le_max_left _ _)
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
          nlinarith [neg_abs_le (y₂ ⌊t⌋)]
      exact (isBoundedZAlmostAutomorphic_of_isAlmostAutomorphic hp).mul hexp₂
    have hy₂_sol_lin :
        IsDEPCASolution (fun t u _ ↦ -δ t * u + p t * Real.exp (-γ * y₂ ⌊t⌋)) y₂ := by
      rw [isDEPCASolution_iff] at hy₂_sol ⊢
      refine ⟨hy₂_sol.1, hy₂_sol.2.1, fun n ↦ ⟨?_, (hy₂_sol.2.2 n).2⟩⟩
      exact (hy₂_sol.2.2 n).1.congr_deriv
        (congrArg (fun m : ℤ ↦ -δ (n : ℝ) * y₂ n + p (n : ℝ) * Real.exp (-γ * y₂ m))
          (Int.floor_intCast n).symm)
    have hy₂_nonneg : ∀ t : ℝ, 0 ≤ y₂ t :=
      nonneg_of_isCompactAlmostAutomorphic_sol_scalar_linear hδ hδ_inf hδ_min hg₂_zaa
        (fun t ↦ mul_nonneg (hp_nonneg t) (Real.exp_pos _).le) hy₂_sol_lin hy₂_kaa
    have h_eq₂_LW : ∀ s : ℝ, f_LW (y₂ ⌊s⌋) = Real.exp (-γ * y₂ ⌊s⌋) := fun s ↦ by
      simp [f_LW, max_eq_left (hy₂_nonneg (⌊s⌋ : ℝ))]
    have h_eq₂_LW_int : ∀ m : ℤ, f_LW (y₂ m) = Real.exp (-γ * y₂ m) := fun m ↦ by
      simpa only [Int.floor_intCast] using h_eq₂_LW (m : ℝ)
    have hy₂_sol_LW : IsDEPCASolution (fun t u v ↦ -δ t * u + p t * f_LW v) y₂ := by
      rw [isDEPCASolution_iff] at hy₂_sol ⊢
      refine ⟨hy₂_sol.1, fun t ht ↦ ?_, fun n ↦ ⟨?_, (hy₂_sol.2.2 n).2⟩⟩
      · exact (hy₂_sol.2.1 t ht).congr_deriv
          (congrArg (fun z ↦ -δ t * y₂ t + p t * z) (h_eq₂_LW t).symm)
      · exact (hy₂_sol.2.2 n).1.congr_deriv
          (congrArg (fun z ↦ -δ (n : ℝ) * y₂ n + p (n : ℝ) * z) (h_eq₂_LW_int n).symm)
    exact hy_uniq_LW y₂ ⟨hy₂_sol_LW, hy₂_kaa⟩
  exact ⟨⟨y, ⟨hy_sol, hy_kaa⟩, hy_uniq⟩, fun y₂ hy₂_sol hy₂_kaa t ↦ by
    rw [hy_uniq y₂ ⟨hy₂_sol, hy₂_kaa⟩]; exact hy_nonneg t⟩

/-- Non-vacuity witness for the piecewise constant delayed Lasota–Wazewska model with `δ = 1` and
`p = 1`. -/
theorem lasotaWazewska_witness :
    ∃ γ_star : ℝ, 0 < γ_star ∧ ∀ {γ : ℝ}, 0 ≤ γ → γ < γ_star →
      (∃! y : ℝ → ℝ, IsDEPCASolution (fun _ u v ↦ -(1 : ℝ) * u + (1 : ℝ) * Real.exp (-γ * v)) y ∧
        IsCompactAlmostAutomorphic y) ∧
        ∀ y : ℝ → ℝ, IsDEPCASolution (fun _ u v ↦ -(1 : ℝ) * u + (1 : ℝ) * Real.exp (-γ * v)) y →
          IsCompactAlmostAutomorphic y → ∀ t : ℝ, 0 ≤ y t := by
  have hinf : (⨅ _ : ℝ, (1 : ℝ)) = 1 := ciInf_const
  exact existsUnique_compactAlmostAutomorphic_sol_lasotaWazewska
    (isAlmostAutomorphic_const 1) (isAlmostAutomorphic_const 1)
    (fun _ ↦ zero_lt_one) (by rw [hinf]; exact zero_lt_one) (fun _ ↦ zero_le_one)

end ScalarAndLasotaWazewska

end Papers.arxiv_2406_08088
