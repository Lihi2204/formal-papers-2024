module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Conte, Romina Travaglini, "A
   kinetic derivation of spatial distributed models for tumor-immune system interactions",
   arXiv:2410.17420 (v3), https://arxiv.org/abs/2410.17420, DOI:
   https://doi.org/10.1016/j.chaos.2025.116969. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.SimpleEigenvalue
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.Bifurcation.CrandallRabinowitz
import PaperLib.Analysis.Bifurcation.ScalarNormalForm
import PaperLib.Analysis.ODE.FirstInstability
import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.Compartmental
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.ScalarLinear

/-! # Spatially Homogeneous Conservative Tumor-Immune Systems
Qualitative analysis of the Conte-Travaglini conservative homogeneous tumor-immune ODEs under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/

public section
namespace Papers.arxiv_2410_17420
open Filter Matrix Polynomial Set Topology
open scoped ContDiff

/-! ## 1. Dimensional-to-Dimensionless Reduction -/

/-- Positive dimensional parameters for the conservative tumor-immune models. -/
@[ext] structure ConsDimParams where
  /-- Tumor-active immune destruction rate `d̄₁₂`. -/
  d12 : ℝ
  /-- Active immune inactivation rate `d̄₂₁`. -/
  d21 : ℝ
  /-- Passive immune activation rate `d̄₃₅` by interleukins. -/
  d35 : ℝ
  /-- Tumor proliferation rate `δ₁₃` from tumor-passive immune interactions. -/
  delta13 : ℝ
  /-- Tumor proliferation rate `δ₁₄` from tumor-host interactions. -/
  delta14 : ℝ
  /-- Constant host cell density `n₄`. -/
  n4 : ℝ
  /-- Constant interleukin density `n₅`. -/
  n5 : ℝ
  /-- Conserved total immune cell density `I`. -/
  I_dim : ℝ
  (d12_pos : 0 < d12) (d21_pos : 0 < d21)
  (d35_pos : 0 < d35) (delta13_pos : 0 < delta13) (delta14_pos : 0 < delta14)
  (n4_pos : 0 < n4) (n5_pos : 0 < n5) (I_dim_pos : 0 < I_dim) (d_eq : d12 = d21)
/-- Positive dimensionless parameters `(A, B, C, I)` for conservative homogeneous models. -/
@[ext] structure ConsParams where
  /-- Dimensionless tumor-active immune interaction rate `A = d̄₁₂ / δ₁₄`. -/
  A : ℝ
  /-- Dimensionless tumor-passive immune proliferation ratio `B = δ₁₃ / δ₁₄`. -/
  B : ℝ
  /-- Dimensionless interleukin activation rate `C = d̄₃₅ Y₅ / δ₁₄`. -/
  C : ℝ
  /-- Dimensionless conserved total immune density `I = I_dim / n₄`. -/
  I : ℝ
  (A_pos : 0 < A) (B_pos : 0 < B) (C_pos : 0 < C) (I_pos : 0 < I)
/-- Dimensionless parameters associated to dimensional conservative parameters. -/
noncomputable def toConsParams (p : ConsDimParams) : ConsParams :=
  ⟨p.d12 / p.delta14, p.delta13 / p.delta14, p.d35 * (p.n5 / p.n4) / p.delta14, p.I_dim / p.n4,
    div_pos p.d12_pos p.delta14_pos, div_pos p.delta13_pos p.delta14_pos, div_pos (mul_pos
      p.d35_pos (div_pos p.n5_pos p.n4_pos)) p.delta14_pos, div_pos p.I_dim_pos p.n4_pos⟩
theorem toConsParams_def : toConsParams = fun p ↦ ⟨p.d12 / p.delta14, p.delta13 / p.delta14,
    p.d35 * (p.n5 / p.n4) / p.delta14, p.I_dim / p.n4, div_pos p.d12_pos p.delta14_pos,
    div_pos p.delta13_pos p.delta14_pos, div_pos (mul_pos p.d35_pos (div_pos p.n5_pos p.n4_pos))
      p.delta14_pos, div_pos p.I_dim_pos p.n4_pos⟩ := by rfl
@[simp] theorem toConsParams_A (p) : (toConsParams p).A = p.d12 / p.delta14 := by rfl
@[simp] theorem toConsParams_B (p) : (toConsParams p).B = p.delta13 / p.delta14 := by rfl
@[simp] theorem toConsParams_C (p) :
    (toConsParams p).C = p.d35 * (p.n5 / p.n4) / p.delta14 := by rfl
@[simp] theorem toConsParams_I (p) : (toConsParams p).I = p.I_dim / p.n4 := by rfl
/-- Three-population dimensional ODE field under conservative immune switching. -/
def homoCons3PopField (p : ConsDimParams) (n : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-p.d12 * n.1 * n.2.1 + p.delta13 * n.1 * n.2.2 + p.delta14 * p.n4 * n.1,
   -p.d21 * n.1 * n.2.1 + p.d35 * p.n5 * n.2.2, -p.d35 * p.n5 * n.2.2 + p.d21 * n.1 * n.2.1)
theorem homoCons3PopField_def : homoCons3PopField = fun p n ↦ (-p.d12 * n.1 * n.2.1 + p.delta13 *
    n.1 * n.2.2 + p.delta14 * p.n4 * n.1, -p.d21 * n.1 * n.2.1 + p.d35 * p.n5 * n.2.2,
    -p.d35 * p.n5 * n.2.2 + p.d21 * n.1 * n.2.1) := by rfl
@[simp] theorem homoCons3PopField_apply (p n) : homoCons3PopField p n = (-p.d12 * n.1 * n.2.1 +
    p.delta13 * n.1 * n.2.2 + p.delta14 * p.n4 * n.1, -p.d21 * n.1 * n.2.1 +
    p.d35 * p.n5 * n.2.2, -p.d35 * p.n5 * n.2.2 + p.d21 * n.1 * n.2.1) := by rfl
/-- Dimensionless planar vector field for the conservative linear-diffusion model. -/
def homoLin1Field (p : ConsParams) (Y : ℝ × ℝ) : ℝ × ℝ :=
  (-p.A * Y.1 * Y.2 + p.B * Y.1 * (p.I - Y.2) + Y.1, -p.A * Y.1 * Y.2 + p.C * (p.I - Y.2))
theorem homoLin1Field_def : homoLin1Field = fun p Y ↦ (-p.A * Y.1 * Y.2 +
    p.B * Y.1 * (p.I - Y.2) + Y.1, -p.A * Y.1 * Y.2 + p.C * (p.I - Y.2)) := by rfl
@[simp] theorem homoLin1Field_apply (p Y) : homoLin1Field p Y = (-p.A * Y.1 * Y.2 +
    p.B * Y.1 * (p.I - Y.2) + Y.1, -p.A * Y.1 * Y.2 + p.C * (p.I - Y.2)) := by rfl
/-- Any forward solution of `homoCons3PopField` preserves total immune mass `n₂ + n₃`. -/
theorem homoCons3Pop_immune_conserved (p : ConsDimParams) {x₀ : ℝ × ℝ × ℝ} {n : ℝ → ℝ × ℝ × ℝ}
    (hn : ODE.IsGlobalForwardODESol (homoCons3PopField p) univ x₀ n) : ∀ t ≥ 0, (n t).2.1 +
      (n t).2.2 = x₀.2.1 + x₀.2.2 := fun t ht ↦ (isPreconnected_Ici.eq_of_hasDerivWithinAt_zero
    (fun s hs ↦ let d := hasFDerivAt_snd.comp_hasDerivWithinAt s (hn.hasDerivWithinAt hs)
      ((hasFDerivAt_fst.comp_hasDerivWithinAt s d).fun_add
        (hasFDerivAt_snd.comp_hasDerivWithinAt s d)).congr_deriv (by simp))
    ht self_mem_Ici).trans (by simp [hn.apply_zero])
/-- Exact nondimensionalization from `homoCons3PopField` to `homoLin1Field`. -/
theorem homoCons3Pop_reduction (p : ConsDimParams) {x₀ : ℝ × ℝ × ℝ} {n : ℝ → ℝ × ℝ × ℝ}
    (hn : ODE.IsGlobalForwardODESol (homoCons3PopField p) univ x₀ n) (hcons : x₀.2.1 + x₀.2.2 =
      p.I_dim) : let Y : ℝ → ℝ × ℝ := fun τ ↦ ((n (τ / (p.delta14 * p.n4))).1 / p.n4,
      (n (τ / (p.delta14 * p.n4))).2.1 / p.n4)
    ODE.IsGlobalForwardODESol (homoLin1Field (toConsParams p)) univ
      (x₀.1 / p.n4, x₀.2.1 / p.n4) Y := by
  intro Y; have hsc := mul_pos p.delta14_pos p.n4_pos
  refine ⟨by simp [Y, hn.apply_zero], fun _ _ ↦ mem_univ _, fun τ hτ ↦ ?_⟩
  let t := τ / (p.delta14 * p.n4); have hτm : t ∈ Ici (0 : ℝ) := div_nonneg hτ hsc.le
  have hc := (hn.hasDerivWithinAt hτm).scomp τ ((hasDerivAt_id' τ).div_const
    (p.delta14 * p.n4)).hasDerivWithinAt fun _ hs ↦ div_nonneg (mem_Ici.mp hs) hsc.le
  have hn3 := eq_sub_of_add_eq' ((homoCons3Pop_immune_conserved p hn _ hτm).trans hcons)
  refine (((hasFDerivAt_fst.comp_hasDerivWithinAt τ hc).div_const p.n4).prodMk
    ((hasFDerivAt_fst.comp_hasDerivWithinAt τ (hasFDerivAt_snd.comp_hasDerivWithinAt τ
      hc)).div_const p.n4)).congr_deriv ?_
  ext <;> simp [Y, t, hn3, p.d_eq] <;> field_simp [p.delta14_pos.ne', p.n4_pos.ne']

/-! ## 2. Invariant Sets and Equilibria of the Planar Conservative System -/

/-- Closed first quadrant `{Y : ℝ × ℝ | 0 ≤ Y.1 ∧ 0 ≤ Y.2}`. -/
def firstQuadrant : Set (ℝ × ℝ) := {Y | 0 ≤ Y.1 ∧ 0 ≤ Y.2}
theorem firstQuadrant_def : firstQuadrant = {Y : ℝ × ℝ | 0 ≤ Y.1 ∧ 0 ≤ Y.2} := by rfl
@[simp] theorem mem_firstQuadrant_iff {Y : ℝ × ℝ} : Y ∈ firstQuadrant ↔ 0 ≤ Y.1 ∧ 0 ≤ Y.2 := by rfl
/-- Physical bounded-immune strip `{Y : ℝ × ℝ | 0 ≤ Y.1 ∧ 0 ≤ Y.2 ∧ Y.2 ≤ p.I}`. -/
def physicalStrip (p : ConsParams) : Set (ℝ × ℝ) := {Y | 0 ≤ Y.1 ∧ 0 ≤ Y.2 ∧ Y.2 ≤ p.I}
theorem physicalStrip_def :
    physicalStrip = fun p : ConsParams ↦ {Y : ℝ × ℝ | 0 ≤ Y.1 ∧ 0 ≤ Y.2 ∧ Y.2 ≤ p.I} := by rfl
@[simp] theorem mem_physicalStrip_iff {p} {Y : ℝ × ℝ} :
    Y ∈ physicalStrip p ↔ 0 ≤ Y.1 ∧ 0 ≤ Y.2 ∧ Y.2 ≤ p.I := by rfl
/-- Tumor-free invariant axis `{Y : ℝ × ℝ | Y.1 = 0}`. -/
def tumorZeroLine : Set (ℝ × ℝ) := {Y | Y.1 = 0}
theorem tumorZeroLine_def : tumorZeroLine = {Y : ℝ × ℝ | Y.1 = 0} := by rfl
@[simp] theorem mem_tumorZeroLine_iff {Y : ℝ × ℝ} : Y ∈ tumorZeroLine ↔ Y.1 = 0 := by rfl
theorem contDiff_homoLin1Field (p : ConsParams) : ContDiff ℝ (⊤ : ℕ∞ω) (homoLin1Field p) := by
  rw [homoLin1Field_def]; fun_prop
private lemma locallyLipschitzOn_homoLin1 (p : ConsParams) (s : Set (ℝ × ℝ)) :
    LocallyLipschitzOn s (homoLin1Field p) := fun _ _ ↦ let ⟨L, U, hU, hL⟩ :=
  ((contDiff_homoLin1Field p).of_le le_top).contDiffAt.exists_lipschitzOnWith
  ⟨L, U, nhdsWithin_le_nhds hU, hL⟩
theorem homoLin1_tumor_eq_mul_exp (p : ConsParams) {x₀ : ℝ × ℝ} {Y : ℝ → ℝ × ℝ}
    (hY : ODE.IsGlobalForwardODESol (homoLin1Field p) univ x₀ Y) : ∀ t ≥ 0, (Y t).1 = x₀.1 *
      Real.exp (∫ s in (0 : ℝ)..t, (1 + p.B * p.I - (p.A + p.B) * (Y s).2)) := fun t ht ↦ by
  let g : ℝ → ℝ := fun s ↦ 1 + p.B * p.I - (p.A + p.B) * (Y s).2
  have hg : ContinuousOn g (Ici 0) := continuousOn_const.sub
    (continuousOn_const.mul (continuous_snd.comp_continuousOn hY.continuousOn))
  simpa [g, hY.apply_zero, smul_eq_mul, mul_comm] using
    TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici hg (fun u hu ↦
      (hasFDerivAt_fst.comp_hasDerivWithinAt u (hY.hasDerivWithinAt hu)).congr_deriv
        (by simp [g, smul_eq_mul]; ring)) self_mem_Ici ht
/-- The tumor-free axis `{Y₁ = 0}` is positively invariant for `homoLin1Field`. -/
theorem isPositivelyInvariant_tumorZero (p : ConsParams) :
    ODE.IsPositivelyInvariant (homoLin1Field p) tumorZeroLine := fun Y hY hY0 t ht ↦ by
  rw [mem_tumorZeroLine_iff, homoLin1_tumor_eq_mul_exp p hY t ht, mem_tumorZeroLine_iff.mp hY0,
    zero_mul]
/-- Any solution of `homoLin1Field` starting with `0 < x₀.1` has `0 < (Y t).1` for `t ≥ 0`. -/
theorem homoLin1_tumor_pos (p : ConsParams) {x₀ : ℝ × ℝ} {Y : ℝ → ℝ × ℝ}
    (hY : ODE.IsGlobalForwardODESol (homoLin1Field p) univ x₀ Y) (hx₀ : 0 < x₀.1) :
    ∀ t ≥ 0, 0 < (Y t).1 := fun t ht ↦
  (homoLin1_tumor_eq_mul_exp p hY t ht).symm ▸ mul_pos hx₀ (Real.exp_pos _)
private noncomputable def prodEuclidCLE : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ({ toFun := fun p ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then p.1 else p.2
     map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
     map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
     invFun := fun y ↦ (y 0, y 1), left_inv := fun ⟨_, _⟩ ↦ rfl
     right_inv := fun y ↦ by ext i; fin_cases i <;> rfl } :
    (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toContinuousLinearEquiv
/-- The closed first quadrant is positively invariant for `homoLin1Field`. -/
theorem isPositivelyInvariant_firstQuadrant (p : ConsParams) :
    ODE.IsPositivelyInvariant (homoLin1Field p) firstQuadrant := fun Y hY hY0 t ht ↦ by
  obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) (t + 1))).exists_bound_of_continuousOn
    (hY.continuousOn.mono Icc_subset_Ici_self)
  let R := max K 1; have hR : 0 ≤ R := zero_le_one.trans (le_max_right _ _)
  have hR_le : -R ≤ R := by linarith
  let cp (y : EuclideanSpace ℝ (Fin 2)) := (ODE.clampCube hR_le y 0, ODE.clampCube hR_le y 1)
  let vC (_ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) := prodEuclidCLE (homoLin1Field p (cp y))
  obtain ⟨L, hL⟩ := (locallyLipschitzOn_homoLin1 p (Metric.closedBall 0 R)
    ).exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 R)
  have hx_d : ∀ s ∈ Ioo 0 (t + 1), HasDerivAt (fun s ↦ prodEuclidCLE (Y s))
      (vC s (prodEuclidCLE (Y s))) s := fun s hs ↦ by
    have hns := (hK s (Ioo_subset_Icc_self hs)).trans (le_max_left K 1)
    have hbox : prodEuclidCLE (Y s) ∈ ODE.boxCube (Fin 2) (-R) R := fun i ↦ by
      fin_cases i <;> [exact abs_le.mp ((le_max_left _ _).trans hns);
        exact abs_le.mp ((le_max_right _ _).trans hns)]
    rw [show vC s (prodEuclidCLE (Y s)) = prodEuclidCLE (homoLin1Field p (Y s)) by
      dsimp only [vC, cp]; rw [ODE.clampCube_eq_self hR_le hbox]; rfl]
    exact prodEuclidCLE.hasFDerivAt.comp_hasDerivAt s (hY.hasDerivAt hs.1)
  have hm := ODE.mem_nonnegOrthant_of_inward (v := vC)
    (prodEuclidCLE.continuous.comp_continuousOn (hY.continuousOn.mono Icc_subset_Ici_self)) hx_d
    (fun i ↦ by fin_cases i <;> [exact hY0.1; exact hY0.2])
    (L := ‖(prodEuclidCLE : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ * L) (fun _ _ y z ↦ by
      have hm' (w) : cp w ∈ Metric.closedBall (0 : ℝ × ℝ) R := Metric.mem_closedBall.mpr <|
        dist_zero_right (cp w) ▸ max_le (abs_le.mpr (ODE.clampCube_mem_boxCube hR_le w 0))
          (abs_le.mpr (ODE.clampCube_mem_boxCube hR_le w 1))
      have hc (i : Fin 2) := (PiLp.norm_apply_le (ODE.clampCube hR_le y -
        ODE.clampCube hR_le z) i).trans (by simpa [dist_eq_norm] using
          (ODE.lipschitzWith_one_clampCube hR_le).dist_le_mul y z)
      have hd := (hL.dist_le_mul _ (hm' y) _ (hm' z)).trans
        (mul_le_mul_of_nonneg_left (max_le (hc 0) (hc 1)) L.2)
      rw [show vC 0 y - vC 0 z = prodEuclidCLE (homoLin1Field p (cp y) - homoLin1Field p (cp z))
        from (map_sub prodEuclidCLE _ _).symm, mul_assoc]
      exact (prodEuclidCLE.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hd) (norm_nonneg _)))
    (fun _ _ y _ i hyi ↦ by
      have hcl (j : Fin 2) (hyj : y j = 0) : ODE.clampCube hR_le y j = 0 := by
        rw [ODE.clampCube_apply, hyj, Set.projIcc_of_mem hR_le ⟨by linarith, hR⟩]
      fin_cases i
      · change 0 ≤ (homoLin1Field p (cp y)).1; dsimp only [cp]; rw [hcl 0 hyi]; simp
      · change 0 ≤ (homoLin1Field p (cp y)).2; dsimp only [cp]; rw [hcl 1 hyi]
        simp [mul_nonneg p.C_pos.le p.I_pos.le]) t ⟨ht, by linarith⟩
  exact ⟨hm 0, hm 1⟩
/-- The physical strip `{Y | 0 ≤ Y.1 ∧ 0 ≤ Y.2 ∧ Y.2 ≤ p.I}` is positively invariant. -/
theorem isPositivelyInvariant_physicalStrip (p : ConsParams) :
    ODE.IsPositivelyInvariant (homoLin1Field p) (physicalStrip p) := fun Y hY hY0 t ht ↦ by
  have hq := isPositivelyInvariant_firstQuadrant p Y hY ⟨hY0.1, hY0.2.1⟩
  refine ⟨(hq t ht).1, (hq t ht).2, ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
    (continuous_snd.comp_continuousOn hY.continuousOn) (fun s hs ↦
      hasFDerivAt_snd.comp_hasDerivWithinAt s (hY.hasDerivWithinAt_Ici hs)) hY0.2.2
    (fun s hs (_ : p.I < (Y s).2) ↦ by
      have := mul_nonneg (mul_nonneg p.A_pos.le (hq s hs).1) (hq s hs).2
      change (homoLin1Field p (Y s)).2 ≤ 0; rw [homoLin1Field_apply]; nlinarith [p.C_pos]) t ht⟩
/-- Solutions starting with `0 ≤ x₀.1` and `0 < x₀.2` maintain `0 < (Y t).2` for all `t ≥ 0`. -/
theorem homoLin1_activeImmune_pos (p : ConsParams) {x₀ : ℝ × ℝ} {Y : ℝ → ℝ × ℝ}
    (hY : ODE.IsGlobalForwardODESol (homoLin1Field p) univ x₀ Y) (hx₀_1 : 0 ≤ x₀.1)
    (hx₀_2 : 0 < x₀.2) : ∀ t ≥ 0, 0 < (Y t).2 := fun t ht ↦ by
  have hq := isPositivelyInvariant_firstQuadrant p Y (hY.apply_zero.symm ▸ hY)
    ⟨hY.apply_zero.symm ▸ hx₀_1, hY.apply_zero.symm ▸ hx₀_2.le⟩
  exact neg_lt_zero.mp (ODE.lt_of_hasDerivWithinAt_neg_of_ge_Ici (fun s hs ↦
    (hasFDerivAt_snd.comp_hasDerivWithinAt s (hY.hasDerivWithinAt hs)).neg)
    (by change -(Y 0).2 < 0; rw [hY.apply_zero]; exact neg_lt_zero.mpr hx₀_2) (fun s hs hle ↦ by
      have := mul_nonneg p.A_pos.le (hq s hs).1; have hY2 : (Y s).2 = 0 := le_antisymm
        (by simpa using hle) (hq s hs).2; change -(homoLin1Field p (Y s)).2 < 0
      rw [homoLin1Field_apply, hY2]; nlinarith [p.C_pos, p.I_pos]) t ht)
/-- Disease-free equilibrium `E₁ = (0, I)` of `homoLin1Field`. -/
def consLin1E1 (p : ConsParams) : ℝ × ℝ := (0, p.I)
theorem consLin1E1_def : consLin1E1 = fun p : ConsParams ↦ (0, p.I) := by rfl
@[simp] theorem consLin1E1_apply (p) : consLin1E1 p = (0, p.I) := by rfl
/-- Coexistence equilibrium `E₂` of `homoLin1Field`. -/
noncomputable def consLin1E2 (p : ConsParams) : ℝ × ℝ :=
  (p.C / p.A * (p.A * p.I - 1) / (1 + p.B * p.I), (1 + p.B * p.I) / (p.A + p.B))
theorem consLin1E2_def : consLin1E2 = fun p : ConsParams ↦
    (p.C / p.A * (p.A * p.I - 1) / (1 + p.B * p.I), (1 + p.B * p.I) / (p.A + p.B)) := by rfl
@[simp] theorem consLin1E2_apply (p) : consLin1E2 p =
    (p.C / p.A * (p.A * p.I - 1) / (1 + p.B * p.I), (1 + p.B * p.I) / (p.A + p.B)) := by rfl
/-- Exact equilibrium classification for `homoLin1Field`. -/
theorem homoLin1Field_eq_zero_iff (p : ConsParams) (Y : ℝ × ℝ) :
    homoLin1Field p Y = 0 ↔ Y = consLin1E1 p ∨ Y = consLin1E2 p := by
  have hB := p.B_pos; have hI := p.I_pos; have hAB : p.A + p.B ≠ 0 := (add_pos p.A_pos hB).ne'
  have hBI : 1 + p.B * p.I ≠ 0 := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun he ↦ by simp [he]) (fun he ↦ by rw [he]; ext <;>
    simp [consLin1E2_apply, homoLin1Field_apply] <;> field_simp [p.A_pos.ne', hAB, hBI] <;> ring)⟩
  have h1 : Y.1 * (1 + p.B * p.I - (p.A + p.B) * Y.2) = 0 := by
    have := congrArg Prod.fst h; simp at this; linear_combination this
  have h2 : -p.A * Y.1 * Y.2 + p.C * (p.I - Y.2) = 0 := by simpa using congrArg Prod.snd h
  rcases mul_eq_zero.mp h1 with hy1 | hy2
  · rw [hy1, mul_zero, zero_mul, zero_add] at h2; exact Or.inl (Prod.ext hy1 (by
      simp; linarith [(mul_eq_zero.mp h2).resolve_left p.C_pos.ne']))
  · have hy2_eq : Y.2 = (1 + p.B * p.I) / (p.A + p.B) := (eq_div_iff hAB).mpr (by linarith)
    refine Or.inr (Prod.ext ?_ hy2_eq); rw [hy2_eq] at h2; rw [consLin1E2_apply]
    field_simp [p.A_pos.ne', p.C_pos.ne', hAB, hBI] at h2 ⊢; linarith
theorem consLin1E2_mem_firstQuadrant_iff (p : ConsParams) :
    consLin1E2 p ∈ firstQuadrant ↔ 1 / p.I ≤ p.A := by
  have hB := p.B_pos; have hI := p.I_pos; have h1 := div_pos p.C_pos p.A_pos
  have h2 : 0 < 1 + p.B * p.I := by positivity
  rw [mem_firstQuadrant_iff, consLin1E2_apply]; exact ⟨fun ⟨h, _⟩ ↦ (div_le_iff₀ hI).mpr (by
      linarith [nonneg_of_mul_nonneg_right ((div_nonneg_iff.mp h).resolve_right
        (fun x ↦ h2.not_ge x.2)).1 h1]), fun hA ↦ ⟨div_nonneg (mul_nonneg h1.le
      (sub_nonneg.mpr ((div_le_iff₀ hI).mp hA))) h2.le, (div_pos h2 (add_pos p.A_pos hB)).le⟩⟩
theorem consLin1E2_mem_physicalStrip_iff (p : ConsParams) :
    consLin1E2 p ∈ physicalStrip p ↔ 1 / p.I ≤ p.A := ⟨fun h ↦
    (consLin1E2_mem_firstQuadrant_iff p).mp ⟨h.1, h.2.1⟩, fun h ↦ by
    have hq := (consLin1E2_mem_firstQuadrant_iff p).mpr h
    have hAI : 1 ≤ p.A * p.I := (div_le_iff₀ p.I_pos).mp h
    refine ⟨hq.1, hq.2, ?_⟩
    rw [consLin1E2_apply, div_le_iff₀ (add_pos p.A_pos p.B_pos)]
    nlinarith⟩
theorem consLin1E2_eq_E1_of_eq (p : ConsParams) (h : p.A = 1 / p.I) :
    consLin1E2 p = consLin1E1 p := by
  have hAI : p.A * p.I = 1 := by rw [h]; field_simp [p.I_pos.ne']
  ext <;> simp [hAI]; field_simp [(add_pos p.A_pos p.B_pos).ne', p.I_pos.ne']; nlinarith [hAI]

/-! ## 3. Jacobian, Sharp Stability, Saddle Instability, and Bifurcation -/

/-- Jacobian matrix of `homoLin1Field p` at `Y : ℝ × ℝ`. -/
def consLin1Jacobian (p : ConsParams) (Y : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 + p.B * p.I - (p.A + p.B) * Y.2 | 0, 1 => -(p.A + p.B) * Y.1
    | 1, 0 => -p.A * Y.2 | 1, 1 => -p.A * Y.1 - p.C
theorem consLin1Jacobian_def : consLin1Jacobian = fun p Y ↦ Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 1 + p.B * p.I - (p.A + p.B) * Y.2 | 0, 1 => -(p.A + p.B) * Y.1
    | 1, 0 => -p.A * Y.2 | 1, 1 => -p.A * Y.1 - p.C := by rfl
@[simp] theorem consLin1Jacobian_apply (p Y) (i j : Fin 2) : consLin1Jacobian p Y i j =
    match i, j with
    | 0, 0 => 1 + p.B * p.I - (p.A + p.B) * Y.2 | 0, 1 => -(p.A + p.B) * Y.1
    | 1, 0 => -p.A * Y.2 | 1, 1 => -p.A * Y.1 - p.C := by rfl
theorem hasFDerivAt_homoLin1Field (p : ConsParams) (Y : ℝ × ℝ) :
    HasFDerivAt (homoLin1Field p) (ODE.prodMatrixCLM (consLin1Jacobian p Y)) Y := by
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := Y)
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := Y)
  have ha := (hf.const_mul (-p.A)).fun_mul hs; have hb := (hasFDerivAt_const p.I Y).fun_sub hs
  rw [homoLin1Field_def]; exact (((ha.fun_add ((hf.const_mul p.B).fun_mul hb)).fun_add hf).prodMk
    (ha.fun_add (hb.const_mul p.C))).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
      ext <;> simp [ODE.prodMatrixCLM_apply] <;> ring)
theorem consLin1Jacobian_E1 (p : ConsParams) :
    consLin1Jacobian p (consLin1E1 p) 0 0 = 1 - p.A * p.I ∧ consLin1Jacobian p (consLin1E1 p)
      0 1 = 0 ∧ consLin1Jacobian p (consLin1E1 p) 1 0 = -p.A * p.I ∧
    consLin1Jacobian p (consLin1E1 p) 1 1 = -p.C := by simp; ring
theorem charpoly_consLin1Jacobian_E1_eval_iff (p : ConsParams) (μ : ℂ) :
    ((consLin1Jacobian p (consLin1E1 p)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((1 - p.A * p.I : ℝ) : ℂ) ∨ μ = ((-p.C : ℝ) : ℂ) := by
  obtain ⟨h00, h01, h10, h11⟩ := consLin1Jacobian_E1 p
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff, h00, h01, h10, h11, show μ ^ 2
      - (((1 - p.A * p.I + -p.C : ℝ) : ℂ)) * μ + (((1 - p.A * p.I) * -p.C - 0 * (-p.A * p.I) :
      ℝ) : ℂ) = (μ - ((1 - p.A * p.I : ℝ) : ℂ)) * (μ - ((-p.C : ℝ) : ℂ)) by push_cast; ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]
theorem consLin1Jacobian_E2 (p : ConsParams) : consLin1Jacobian p (consLin1E2 p) 0 0 = 0 ∧
    consLin1Jacobian p (consLin1E2 p) 0 1 = -p.C * ((p.A * p.I - 1) * (p.A + p.B)) /
      (p.A * (1 + p.B * p.I)) ∧ consLin1Jacobian p (consLin1E2 p) 1 0 = -p.A * (1 + p.B * p.I) /
      (p.A + p.B) ∧ consLin1Jacobian p (consLin1E2 p) 1 1 =
      -p.C * p.I * (p.A + p.B) / (1 + p.B * p.I) := by
  have hB := p.B_pos; have hI := p.I_pos
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [consLin1Jacobian_apply, consLin1E2_apply] <;>
    field_simp [p.A_pos.ne', (add_pos p.A_pos hB).ne', (by positivity : 1 + p.B * p.I ≠ 0)] <;> ring
theorem det_consLin1Jacobian_E2 (p : ConsParams) :
    (consLin1Jacobian p (consLin1E2 p)).det = -p.C * (p.A * p.I - 1) := by
  have hB := p.B_pos; have hI := p.I_pos; obtain ⟨h00, h01, h10, h11⟩ := consLin1Jacobian_E2 p
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  field_simp [p.A_pos.ne', (add_pos p.A_pos hB).ne', (by positivity : 1 + p.B * p.I ≠ 0)]; ring
theorem trace_consLin1Jacobian_E2 (p : ConsParams) : (consLin1Jacobian p (consLin1E2 p)).trace =
    -p.C * p.I * (p.A + p.B) / (1 + p.B * p.I) := by
  obtain ⟨h00, _, _, h11⟩ := consLin1Jacobian_E2 p; rw [Matrix.trace_fin_two, h00, h11, zero_add]
theorem trace_consLin1Jacobian_E2_neg (p : ConsParams) :
    (consLin1Jacobian p (consLin1E2 p)).trace < 0 := by
  have hB := p.B_pos; have hI := p.I_pos; rw [trace_consLin1Jacobian_E2, neg_mul, neg_mul,
    neg_div, neg_neg_iff_pos]; exact div_pos (mul_pos (mul_pos p.C_pos hI) (add_pos p.A_pos hB))
    (by positivity)
private lemma exists_global_in_ball_of_stable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E] {f : E → E} {Ω : Set E} {x₀ : E} {ε : ℝ}
    (hΩ : IsOpen Ω) (hlip : LocallyLipschitzOn Ω f) (hstab : ODE.IsLyapunovStable f x₀)
    (hε : 0 < ε) (hsub : Metric.closedBall x₀ ε ⊆ Ω) : ∃ δ > 0, ∀ z₀ : E, ‖z₀ - x₀‖ < min δ ε →
      ∃ Y : ℝ → E, ODE.IsGlobalForwardODESol f Ω z₀ Y ∧ ∀ t ≥ 0, Y t ∈ Metric.closedBall x₀ ε :=
  let ⟨δ, hδ, hδ_s⟩ := hstab.2 ε hε; ⟨δ, hδ, fun z₀ hz₀ ↦
    ODE.exists_globalForwardODESol_of_compact_trap hΩ hlip (isCompact_closedBall x₀ ε) hsub
      (Metric.mem_closedBall.mpr (dist_eq_norm z₀ x₀ ▸ hz₀.le.trans (min_le_right _ _)))
      fun T hT x hx t ht ↦ Metric.mem_closedBall.mpr (dist_eq_norm (x t) x₀ ▸ (hδ_s T hT x
        (hx.apply_zero.symm ▸ hx.mono_domain (subset_univ _)) (by
          rw [hx.apply_zero]; exact hz₀.trans_le (min_le_left _ _)) t ht).le)⟩
private lemma absurd_drift_le {y y' : ℝ → ℝ} {c ε : ℝ} (hc : 0 < c) (h0 : 0 ≤ y 0)
    (hy : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (y' t) (Ici 0) t)
    (hdy : ∀ t ≥ 0, c ≤ y' t) (hle : ∀ t ≥ 0, y t ≤ ε) : False := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (ContinuousOn.sub (fun t ht ↦
    (hy t ht).continuousWithinAt) (continuousOn_const.mul continuousOn_id)) (fun t ht ↦
    ((hy t (interior_subset ht)).mono interior_subset).fun_sub
      ((hasDerivAt_id t).const_mul c).hasDerivWithinAt) fun t ht ↦ by
    have := hdy t (interior_subset ht); linarith
  set T := (max ε 0 + 1) / c; have hT : 0 ≤ T := by positivity
  have h1 : y 0 - c * 0 ≤ y T - c * T := hm self_mem_Ici hT hT
  linarith [hle T hT, le_max_left ε 0, mul_div_cancel₀ (max ε 0 + 1) hc.ne']
theorem not_isLyapunovStable_consLin1E1_of_eq (p : ConsParams) (h : p.A = 1 / p.I) :
    ¬ ODE.IsLyapunovStable (homoLin1Field p) (consLin1E1 p) := by
  intro hstab; have hA := p.A_pos; have hC := p.C_pos; have hI := p.I_pos
  have hAI : p.A * p.I = 1 := by rw [h]; field_simp [hI.ne']
  obtain ⟨δ, hδ, hex⟩ := exists_global_in_ball_of_stable isOpen_univ
    (locallyLipschitzOn_homoLin1 p univ) hstab (by positivity : 0 < p.I / 4) (subset_univ _)
  let s := min (δ / 2) (p.I / 8); let η := min s (p.C * s); let m := η / (2 * p.C)
  have hs : 0 < s := lt_min (half_pos hδ) (by positivity)
  have hη : 0 < η := lt_min hs (mul_pos hC hs); have hm : 0 < m := by positivity
  have hm_s : m < s := (div_lt_iff₀ (mul_pos two_pos hC)).mpr (by
    linarith [min_le_right s (p.C * s)])
  have hs_lt : s < min δ (p.I / 4) := lt_min ((min_le_left _ _).trans_lt (half_lt_self hδ))
    ((min_le_right _ _).trans_lt (by linarith))
  obtain ⟨Y, hY_sol, hY_ball⟩ := hex (η, p.I - m) (by
    change max |η - 0| |p.I - m - p.I| < min δ (p.I / 4)
    rw [sub_zero, sub_sub_cancel_left, abs_neg, abs_of_pos hη, abs_of_pos hm, max_lt_iff]
    exact ⟨(min_le_left _ _).trans_lt hs_lt, hm_s.trans hs_lt⟩)
  have hstrip := isPositivelyInvariant_physicalStrip p Y (hY_sol.apply_zero.symm ▸ hY_sol) (by
    rw [hY_sol.apply_zero]; exact ⟨hη.le, by linarith [hm_s.le.trans (min_le_right _ _)],
      by linarith⟩)
  have hY1_ge : ∀ t ≥ 0, η ≤ (Y t).1 := fun t ht ↦ by
    rw [homoLin1_tumor_eq_mul_exp p (hY_sol.apply_zero.symm ▸ hY_sol) t ht, hY_sol.apply_zero]
    exact le_mul_of_one_le_right hη.le (Real.one_le_exp (intervalIntegral.integral_nonneg ht
      fun s hs ↦ by have := (hstrip s hs.1).2.2; nlinarith [add_pos hA p.B_pos, hAI]))
  have hY2_le : ∀ t ∈ Ici (0 : ℝ), (Y t).2 ≤ p.I - m := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
    (continuous_snd.comp_continuousOn hY_sol.continuousOn) (fun s hs ↦
      hasFDerivAt_snd.comp_hasDerivWithinAt s (hY_sol.hasDerivWithinAt_Ici hs))
    (le_of_eq (congrArg Prod.snd hY_sol.apply_zero)) fun s hs (hgt : p.I - m < (Y s).2) ↦ by
      have : p.A * (p.I / 8) = 1 / 8 := by linarith [hAI]
      have h2 : 7 / 8 ≤ p.A * (Y s).2 := by
        have hm_le : m ≤ p.I / 8 := hm_s.le.trans (min_le_right (δ / 2) (p.I / 8))
        linarith [mul_le_mul_of_nonneg_left hm_le hA.le, mul_lt_mul_of_pos_left hgt hA]
      have h3 : p.C * (p.I - (Y s).2) ≤ η / 2 := by
        have : p.C * m = η / 2 := by dsimp [m]; field_simp [hC.ne']
        nlinarith [hC.le]
      have h4 := mul_le_mul (hY1_ge s hs) h2 (by norm_num) (hstrip s hs).1
      change -p.A * (Y s).1 * (Y s).2 + p.C * (p.I - (Y s).2) ≤ 0; linarith
  exact absurd_drift_le (mul_pos (mul_pos (add_pos hA p.B_pos) hη) hm) (by
      simpa [hY_sol.apply_zero] using hη.le) (fun t ht ↦ hasFDerivAt_fst.comp_hasDerivWithinAt t
      (hY_sol.hasDerivWithinAt ht)) (fun t ht ↦ by
      have hval : (homoLin1Field p (Y t)).1 = (p.A + p.B) * (Y t).1 * (p.I - (Y t).2) := by
        simp; linear_combination -((Y t).1 * hAI)
      change (p.A + p.B) * η * m ≤ (homoLin1Field p (Y t)).1; rw [hval, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hY1_ge t ht) (by linarith [hY2_le t ht])
        hm.le (hstrip t ht).1) (add_pos hA p.B_pos).le) (fun t ht ↦ (le_abs_self _).trans (by
      have h1 := (norm_fst_le (Y t - consLin1E1 p)).trans (Metric.mem_closedBall.mp (hY_ball t ht))
      rwa [Prod.fst_sub, consLin1E1_apply, sub_zero, Real.norm_eq_abs] at h1))
private lemma not_isLyapunovStable_consLin1E1_of_lt (p : ConsParams) (h : p.A < 1 / p.I) :
    ¬ ODE.IsLyapunovStable (homoLin1Field p) (consLin1E1 p) := by
  have hAI : p.A * p.I < 1 := (lt_div_iff₀ p.I_pos).mp h; obtain ⟨h00, h01, h10, h11⟩ :=
    consLin1Jacobian_E1 p
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg ((homoLin1Field_eq_zero_iff p _).mpr
    (Or.inl rfl)) ((contDiff_homoLin1Field p).of_le le_top).contDiffAt (hasFDerivAt_homoLin1Field
    p _) (by rw [Matrix.det_fin_two, h00, h01, h10, h11]; nlinarith [p.C_pos])
/-- Sharp local asymptotic stability criterion for `E₁`: stable iff `1 / I < A`. -/
theorem isLocallyAsymptoticallyStable_consLin1E1_iff (p : ConsParams) :
    ODE.IsLocallyAsymptoticallyStable (homoLin1Field p) (consLin1E1 p) ↔ 1 / p.I < p.A :=
  ⟨fun h ↦ by_contra fun hnot ↦ (le_iff_lt_or_eq.mp (not_lt.mp hnot)).elim
      (not_isLyapunovStable_consLin1E1_of_lt p · h.isLyapunovStable)
      (not_isLyapunovStable_consLin1E1_of_eq p · h.isLyapunovStable), fun h ↦ by
    have hAI : 1 < p.A * p.I := (div_lt_iff₀ p.I_pos).mp h; obtain ⟨h00, h01, h10, h11⟩ :=
      consLin1Jacobian_E1 p
    exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz ((homoLin1Field_eq_zero_iff p
        _).mpr (Or.inl rfl)) (hasFDerivAt_homoLin1Field p _) (by
      rw [Matrix.trace_fin_two, h00, h11]; linarith [p.C_pos]) (by
      rw [Matrix.det_fin_two, h00, h01, h10, h11]; nlinarith [p.C_pos])⟩
theorem isLyapunovStable_consLin1E1_iff (p : ConsParams) :
    ODE.IsLyapunovStable (homoLin1Field p) (consLin1E1 p) ↔ 1 / p.I < p.A :=
  ⟨fun h ↦ by_contra fun hnot ↦ (le_iff_lt_or_eq.mp (not_lt.mp hnot)).elim
      (not_isLyapunovStable_consLin1E1_of_lt p · h) (not_isLyapunovStable_consLin1E1_of_eq p · h),
   fun h ↦ ((isLocallyAsymptoticallyStable_consLin1E1_iff p).mpr h).isLyapunovStable⟩
/-- Saddle instability of `E₂` whenever `1 / I < A`. -/
theorem not_isLyapunovStable_consLin1E2 (p : ConsParams) (h : 1 / p.I < p.A) :
    ¬ ODE.IsLyapunovStable (homoLin1Field p) (consLin1E2 p) := by
  have hAI : 1 < p.A * p.I := (div_lt_iff₀ p.I_pos).mp h
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg ((homoLin1Field_eq_zero_iff p
    (consLin1E2 p)).mpr (Or.inr rfl)) ((contDiff_homoLin1Field p).of_le le_top).contDiffAt
    (hasFDerivAt_homoLin1Field p _) (by rw [det_consLin1Jacobian_E2]; nlinarith [p.C_pos])
/-- Boundary counterexample at `A = 1 / I`: `E₂ = E₁` with `det(J(E₂)) = 0` and unstable. -/
theorem consLin1E2_boundary_counterexample (p : ConsParams) (h : p.A = 1 / p.I) :
    consLin1E2 p ∈ firstQuadrant ∧ consLin1E2 p = consLin1E1 p ∧
    (consLin1Jacobian p (consLin1E2 p)).det = 0 ∧
    ¬ ODE.IsLyapunovStable (homoLin1Field p) (consLin1E2 p) := by
  have heq := consLin1E2_eq_E1_of_eq p h; have hAI : p.A * p.I = 1 := by
    rw [h]; field_simp [p.I_pos.ne']
  exact ⟨(consLin1E2_mem_firstQuadrant_iff p).mpr h.ge, heq, by
    rw [det_consLin1Jacobian_E2, hAI, sub_self, mul_zero], heq ▸
    not_isLyapunovStable_consLin1E1_of_eq p h⟩
/-- Parameter-dependent planar field `(A, Y) ↦ homoLin1Field (A, B, C, I) Y`. -/
def consLin1ParamField (B C I : ℝ) (q : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  (-q.1 * q.2.1 * q.2.2 + B * q.2.1 * (I - q.2.2) + q.2.1, -q.1 * q.2.1 * q.2.2 + C * (I - q.2.2))
theorem consLin1ParamField_def : consLin1ParamField = fun B C I q ↦ (-q.1 * q.2.1 * q.2.2 +
    B * q.2.1 * (I - q.2.2) + q.2.1, -q.1 * q.2.1 * q.2.2 + C * (I - q.2.2)) := by rfl
@[simp] theorem consLin1ParamField_apply (B C I A : ℝ) (Y : ℝ × ℝ) : consLin1ParamField B C I
    (A, Y) = (-A * Y.1 * Y.2 + B * Y.1 * (I - Y.2) + Y.1, -A * Y.1 * Y.2 + C * (I - Y.2)) := by rfl
private lemma contDiff_consLin1Shift (B C I : ℝ) : ContDiff ℝ (⊤ : ℕ∞ω)
    (fun q : ℝ × (ℝ × ℝ) ↦ consLin1ParamField B C I (q.1, (0, I) + q.2)) := by
  rw [consLin1ParamField_def]; fun_prop
/-- Crandall-Rabinowitz simple-eigenvalue condition for `homoLin1Field` at `A₀ = 1 / I`. -/
theorem isCrandallRabinowitzAt_consLin1 {B C I : ℝ} (hC : 0 < C) (hI : 0 < I) :
    Bifurcation.IsCrandallRabinowitzAt
      (fun q : ℝ × (ℝ × ℝ) ↦ consLin1ParamField B C I (q.1, (0, I) + q.2)) (1 / I) (C, -1) := by
  let F : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ consLin1ParamField B C I (q.1, (0, I) + q.2)
  have hF_c2 : ContDiff ℝ 2 F := (contDiff_consLin1Shift B C I).of_le (by norm_num)
  let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ; let π₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let Lconst : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ((1 : ℝ) • π₁).prod ((-C) • π₂)
  let Lslope : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ((-I) • π₁).prod ((-I) • π₁)
  have hsp : ∀ A : ℝ, spatialFDeriv (𝕜 := ℝ) F 0 A = Lconst + A • Lslope := fun A ↦ by
    have hf := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))
    have hs := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))
    have hm : HasFDerivAt (fun u : ℝ × ℝ ↦ u.1 * u.2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
      simpa using hf.fun_mul hs
    have h0 := (hm.const_mul (-A)).fun_add (hf.const_mul (-A * I))
    rw [← fderiv_timeSlice (hF_c2.differentiable (by norm_num) (A, (0 : ℝ × ℝ)))]
    exact ((((h0.fun_sub (hm.const_mul B)).fun_add hf).prodMk (h0.fun_sub
      (hs.const_mul C))).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
        ext <;> simp [Lconst, Lslope, π₁, π₂, ContinuousLinearMap.prod_apply] <;> ring)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ext <;> simp [F] <;> ring)).fderiv
  have hL0 := hsp (1 / I)
  have hL0_apply (v : ℝ × ℝ) : (Lconst + (1 / I) • Lslope) v = (0, -v.1 - C * v.2) := by
    ext <;> simp [Lconst, Lslope, π₁, π₂] <;> field_simp [hI.ne'] <;> ring
  have hker : (Lconst + (1 / I) • Lslope).ker = Submodule.span ℝ {(C, -1)} := by
    ext v; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hL0_apply,
      Submodule.mem_span_singleton, Prod.mk_eq_zero, true_and]
    exact ⟨fun hv ↦ ⟨-v.2, by ext <;> simp; linarith⟩, fun ⟨_, ha⟩ ↦ by rw [← ha]; simp; ring⟩
  have hd_sp : _root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) (1 / I) = Lslope := by
    rw [funext hsp]; simpa using ((hasDerivAt_const (1 / I) Lconst).add
      ((hasDerivAt_id (1 / I)).smul_const Lslope)).deriv
  have hrange : (Lconst + (1 / I) • Lslope).range = LinearMap.ker (π₁ : (ℝ × ℝ) →ₗ[ℝ] ℝ) :=
    Submodule.ext fun y ↦ ⟨fun ⟨v, hv⟩ ↦ (congrArg Prod.fst ((hL0_apply v).symm.trans hv)).symm,
      fun hy1 ↦ ⟨(-y.2, 0), (hL0_apply (-y.2, 0)).trans
        (Prod.ext (show (0 : ℝ) = y.1 from hy1.symm) (by ring))⟩⟩
  refine ⟨hF_c2.contDiffAt, Filter.Eventually.of_forall fun _ ↦ by simp, fun h0 ↦ by
      have := congrArg Prod.snd h0; norm_num at this, hL0 ▸ hker,
    hL0 ▸ hrange ▸ (isClosed_singleton.preimage π₁.continuous), by
      rw [hL0, hrange]; exact (LinearMap.quotKerEquivOfSurjective _ fun r ↦ ⟨(r, 0), rfl⟩
        ).rank_eq.trans (by simp), by rw [hL0, hd_sp, hrange]; simp [Lslope, π₁, hI.ne', hC.ne']⟩
/-- `1 / I` is a bifurcation point of `homoLin1Field` along `A ↦ (0, I)`. -/
theorem isBifurcationPointAlong_consLin1 {B C I : ℝ} (hC : 0 < C) (hI : 0 < I) :
    Bifurcation.IsBifurcationPointAlong (consLin1ParamField B C I) (fun _ ↦ (0, I)) (1 / I) :=
  (Bifurcation.isBifurcationPointAlong_iff_isBifurcationPoint_translate continuousAt_const).mpr
    (isCrandallRabinowitzAt_consLin1 hC hI).isBifurcationPoint
/-- Forward transcritical bifurcation of `homoLin1Field` at `A = 1 / I`. -/
theorem exists_forward_transcritical_consLin1 {B C I : ℝ} (hB : 0 < B) (hC : 0 < C) (hI : 0 < I) :
    let E2 : ℝ → ℝ × ℝ := fun A ↦ (C / A * (A * I - 1) / (1 + B * I), (1 + B * I) / (A + B))
    (∃ (Z : Submodule ℝ (ℝ × ℝ)) (ε : ℝ) (W : Set (ℝ × (ℝ × ℝ))) (μ : ℝ → ℝ) (z : ℝ → Z),
      IsClosed (Z : Set (ℝ × ℝ)) ∧ IsCompl (Submodule.span ℝ {(C, -1)}) Z ∧ 0 < ε ∧
      IsOpen W ∧ (1 / I, (0 : ℝ × ℝ)) ∈ W ∧ μ 0 = 1 / I ∧ z 0 = 0 ∧ ContDiffOn ℝ (⊤ : ℕ∞) μ
      (Ioo (-ε) ε) ∧ ContDiffOn ℝ (⊤ : ℕ∞) z (Ioo (-ε) ε) ∧ (∀ s ∈ Ioo (-ε) ε,
        consLin1ParamField B C I (μ s, (0, I) + (s • (C, -1) + s • (z s : ℝ × ℝ))) = 0)) ∧
    E2 (1 / I) = (0, I) ∧ (∀ A > 0, consLin1ParamField B C I (A, E2 A) = 0) ∧ HasDerivAt
      (fun A ↦ (E2 A).1) (C * I ^ 2 / (1 + B * I)) (1 / I) ∧ 0 < C * I ^ 2 / (1 + B * I) := by
  intro E2; have hBI : 1 + B * I ≠ 0 := by positivity
  obtain ⟨Z, ε, W, μ, z, hZ_cl, hZ_c, hε, hW, hmW, -, hμ0, hz0, hμ_cd, hz_cd, -, -, hbr, -⟩ :=
    Bifurcation.exists_crandallRabinowitz_branch_of_simple (k := ⊤) isOpen_univ (mem_univ _)
      (by simp) ((contDiff_consLin1Shift B C I).of_le le_top).contDiffOn
      (isCrandallRabinowitzAt_consLin1 hC hI)
  refine ⟨⟨Z, ε, W, μ, z, hZ_cl, hZ_c, hε, hW, hmW, hμ0, hz0, hμ_cd, hz_cd, fun s hs ↦
      (hbr s hs).2⟩, (by ext <;> simp only [E2] <;> [field_simp [hI.ne']; field_simp [hI.ne',
      (add_pos (one_div_pos.mpr hI) hB).ne']]; ring), fun A hA ↦ (homoLin1Field_eq_zero_iff
      ⟨A, B, C, I, hA, hB, hC, hI⟩ (consLin1E2 ⟨A, B, C, I, hA, hB, hC, hI⟩)).mpr (Or.inr rfl), ?_,
    div_pos (mul_pos hC (sq_pos_of_pos hI)) (by positivity)⟩
  have hfun : (fun A : ℝ ↦ (E2 A).1) =ᶠ[𝓝 (1 / I)] fun A ↦ C * (I - A⁻¹) / (1 + B * I) :=
    Filter.eventually_of_mem (Ioi_mem_nhds (one_div_pos.mpr hI)) fun A (hA : 0 < A) ↦ by
      dsimp only [E2]; field_simp [hA.ne', hBI]
  exact ((((hasDerivAt_const (1 / I) I).sub (hasDerivAt_inv (one_div_pos.mpr hI).ne')).const_mul
    C).div_const (1 + B * I) |>.congr_of_eventuallyEq hfun).congr_deriv
      (by field_simp [hI.ne', hBI]; ring)

/-! ## 4. Scalar Cross-Diffusion ODE and Stability Witness -/

/-- Dimensional scalar ODE vector field for the conservative cross-diffusion system. -/
noncomputable def homoCrossDimField (p : ConsDimParams) (n₁ : ℝ) : ℝ :=
  n₁ * p.I_dim / (p.d35 * p.n5 + p.d21 * n₁) * (p.d21 * p.delta13 * n₁ - p.d12 * p.d35 * p.n5) +
    p.delta14 * n₁ * p.n4
theorem homoCrossDimField_def : homoCrossDimField = fun p n₁ ↦ n₁ * p.I_dim /
    (p.d35 * p.n5 + p.d21 * n₁) * (p.d21 * p.delta13 * n₁ - p.d12 * p.d35 * p.n5) +
    p.delta14 * n₁ * p.n4 := by rfl
@[simp] theorem homoCrossDimField_apply (p n₁) : homoCrossDimField p n₁ = n₁ * p.I_dim /
    (p.d35 * p.n5 + p.d21 * n₁) * (p.d21 * p.delta13 * n₁ - p.d12 * p.d35 * p.n5) +
    p.delta14 * n₁ * p.n4 := by rfl
/-- Dimensionless scalar cross-diffusion vector field. -/
noncomputable def homoCrossField (A B C I₀ Y₁ : ℝ) : ℝ :=
  A * I₀ * Y₁ / (C + A * Y₁) * (B * Y₁ - C) + Y₁
theorem homoCrossField_def : homoCrossField = fun A B C I₀ Y₁ ↦
    A * I₀ * Y₁ / (C + A * Y₁) * (B * Y₁ - C) + Y₁ := by rfl
@[simp] theorem homoCrossField_apply (A B C I₀ Y₁) :
    homoCrossField A B C I₀ Y₁ = A * I₀ * Y₁ / (C + A * Y₁) * (B * Y₁ - C) + Y₁ := by rfl
/-- Exact nondimensionalization of `homoCrossDimField` to `homoCrossField` on `n₁ ≥ 0`. -/
theorem homoCross_reduction (p : ConsDimParams) {n₁ : ℝ → ℝ}
    (hn : ∀ t ≥ 0, HasDerivWithinAt n₁ (homoCrossDimField p (n₁ t)) (Ici 0) t)
    (hnonneg : ∀ t ≥ 0, 0 ≤ n₁ t) : let q := toConsParams p
    let Y₁ : ℝ → ℝ := fun τ ↦ n₁ (τ / (p.delta14 * p.n4)) / p.n4
    ∀ τ ≥ 0, HasDerivWithinAt Y₁ (homoCrossField q.A q.B q.C q.I (Y₁ τ)) (Ici 0) τ := by
  intro q Y₁ τ hτ; have hsc := mul_pos p.delta14_pos p.n4_pos
  let t := τ / (p.delta14 * p.n4); have hτm : t ∈ Ici (0 : ℝ) := div_nonneg hτ hsc.le
  refine (((hn _ hτm).scomp τ ((hasDerivAt_id' τ).div_const (p.delta14 * p.n4)).hasDerivWithinAt
    (fun _ hs ↦ div_nonneg (mem_Ici.mp hs) hsc.le)).div_const p.n4).congr_deriv ?_
  have hnn := hnonneg _ hτm
  have hd1 : p.d35 * p.n5 + p.d21 * n₁ t ≠ 0 :=
    (add_pos_of_pos_of_nonneg (mul_pos p.d35_pos p.n5_pos) (mul_nonneg p.d21_pos.le hnn)).ne'
  have hd2 : q.C + q.A * Y₁ τ ≠ 0 := (add_pos_of_pos_of_nonneg q.C_pos
    (mul_nonneg q.A_pos.le (div_nonneg hnn p.n4_pos.le))).ne'
  simp only [Y₁, t, homoCrossDimField_apply, homoCrossField_apply, q, toConsParams_A,
    toConsParams_B, toConsParams_C, toConsParams_I, p.d_eq, smul_eq_mul] at hd1 hd2 ⊢
  field_simp [p.delta14_pos.ne', p.n4_pos.ne', hd1, hd2]
theorem homoCrossField_zero (A B C I₀ : ℝ) : homoCrossField A B C I₀ 0 = 0 := by simp
theorem homoCrossField_eq_mul_div {A B C I₀ Y₁ : ℝ} (hden : C + A * Y₁ ≠ 0) :
    homoCrossField A B C I₀ Y₁ =
      Y₁ * (C * (1 - A * I₀) + A * Y₁ * (1 + B * I₀)) / (C + A * Y₁) := by
  rw [homoCrossField_apply]; field_simp [hden]; ring
theorem homoCross_zero_sol (A B C I₀ : ℝ) :
    ODE.IsGlobalForwardODESol (homoCrossField A B C I₀) univ 0 (fun _ ↦ 0) :=
  ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ by
    simpa [homoCrossField_zero] using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)⟩
private lemma contDiffOn_homoCrossField {A B C I₀ : ℝ} (hA : 0 < A) :
    ContDiffOn ℝ (⊤ : ℕ∞ω) (homoCrossField A B C I₀) (Ioi (-C / A)) := by
  rw [homoCrossField_def]
  fun_prop (disch := intro y (hy : -C / A < y); linarith [(div_lt_iff₀' hA).mp hy])
private lemma homoCross_hit_eq_mul_exp {A B C I₀ t r : ℝ} (hA : 0 < A) {Y : ℝ → ℝ}
    (hY : ODE.IsGlobalForwardODESol (homoCrossField A B C I₀) univ (Y 0) Y) (ht : 0 ≤ t)
    (hr : -C / A < r) (h0 : r < Y 0) (hle : Y t ≤ r) : ∃ ts ∈ Ioc 0 t, r =
      Y 0 * Real.exp (∫ s in (0 : ℝ)..ts, (1 + A * I₀ * (B * Y s - C) / (C + A * Y s))) := by
  let S : Set ℝ := {s ∈ Icc 0 t | Y s ≤ r}
  have hYc : ContinuousOn Y (Icc 0 t) := hY.continuousOn.mono Icc_subset_Ici_self
  have hts := (hYc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem
    ⟨t, ⟨ht, le_rfl⟩, hle⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  set ts := sInf S; change ts ∈ S at hts
  have h0_lt : 0 < ts := lt_of_le_of_ne hts.1.1 fun h' ↦ by linarith [h' ▸ hts.2]
  have hgt : ∀ s ∈ Ico 0 ts, r < Y s := fun s hs ↦ by_contra fun hn ↦
    hs.2.not_ge (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hts.1.2⟩, not_lt.mp hn⟩)
  have : (𝓝[Ico 0 ts] ts).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT h0_lt]; infer_instance
  have hts_eq : Y ts = r := le_antisymm hts.2 (ge_of_tendsto ((hYc ts hts.1).mono
    (show Ico 0 ts ⊆ Icc 0 t from fun _ hs ↦ ⟨hs.1, hs.2.le.trans hts.1.2⟩))
    (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt s hs).le))
  have hden : ∀ s ∈ Icc 0 ts, C + A * Y s ≠ 0 := fun s hs ↦ by
    have : -C / A < Y s := hr.trans_le ((eq_or_lt_of_le hs.2).elim (· ▸ hts_eq.ge)
      fun hlt ↦ (hgt s ⟨hs.1, hlt⟩).le)
    linarith [(div_lt_iff₀' hA).mp this]
  have hYc2 := hYc.mono (Icc_subset_Icc_right hts.1.2)
  have hg : ContinuousOn (fun s ↦ 1 + A * I₀ * (B * Y s - C) / (C + A * Y s)) (Icc 0 ts) := by
    fun_prop (disch := exact hden)
  have hexp := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc hg
    (fun s hs ↦ ((hY.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self).congr_deriv (by
      rw [homoCrossField_apply, smul_eq_mul]; field_simp [hden s hs]; ring))
    ⟨le_rfl, h0_lt.le⟩ ⟨h0_lt.le, le_rfl⟩
  rw [hts_eq, smul_eq_mul, mul_comm] at hexp; exact ⟨ts, ⟨h0_lt, hts.1.2⟩, hexp⟩
/-- Positive invariance of `(0, ∞)` for `homoCrossField`. -/
theorem isPositivelyInvariant_homoCross_Ioi {A B C I₀ : ℝ} (hA : 0 < A) (hC : 0 < C) :
    ODE.IsPositivelyInvariant (homoCrossField A B C I₀) (Ioi 0) := fun Y hY hY0 t ht ↦ by
  by_contra hnot; rw [mem_Ioi, not_lt] at hnot
  obtain ⟨_, _, hexp⟩ := homoCross_hit_eq_mul_exp hA hY ht
    (by rw [neg_div, neg_lt_zero]; exact div_pos hC hA) hY0 hnot
  exact (mul_pos hY0 (Real.exp_pos _)).ne hexp
/-- Positive invariance of `[0, ∞)` for `homoCrossField`. -/
theorem isPositivelyInvariant_homoCross_Ici {A B C I₀ : ℝ} (hA : 0 < A) (hC : 0 < C) :
    ODE.IsPositivelyInvariant (homoCrossField A B C I₀) (Ici 0) := fun Y hY hY0 t ht ↦ by
  rcases lt_or_eq_of_le (hY0 : 0 ≤ Y 0) with hpos | hz0
  · exact (isPositivelyInvariant_homoCross_Ioi hA hC Y hY hpos t ht).le
  · by_contra hnot; rw [mem_Ici, not_le] at hnot
    have hltCA : -C / A < -C / (2 * A) := by
      rw [neg_div, neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (mul_pos two_pos hA) hA]; nlinarith
    have hr_neg : max (Y t) (-C / (2 * A)) < 0 :=
      max_lt hnot (by rw [neg_div, neg_lt_zero]; positivity)
    obtain ⟨_, _, hexp⟩ := homoCross_hit_eq_mul_exp hA hY ht (hltCA.trans_le (le_max_right _ _))
      (hz0 ▸ hr_neg) (le_max_left _ _)
    rw [← hz0, zero_mul] at hexp; exact hr_neg.ne hexp
/-- Disease-free equilibrium `E₁ = 0` of `homoCrossField`. -/
def consCrossE1 : ℝ := 0
theorem consCrossE1_def : consCrossE1 = (0 : ℝ) := by rfl
/-- Coexistence equilibrium `E₂` of `homoCrossField`. -/
noncomputable def consCrossE2 (A B C I₀ : ℝ) : ℝ := C / A * (A * I₀ - 1) / (1 + B * I₀)
theorem consCrossE2_def : consCrossE2 = fun A B C I₀ : ℝ ↦
    C / A * (A * I₀ - 1) / (1 + B * I₀) := by rfl
@[simp] theorem consCrossE2_apply (A B C I₀ : ℝ) :
    consCrossE2 A B C I₀ = C / A * (A * I₀ - 1) / (1 + B * I₀) := by rfl
/-- Exact equilibrium classification for `homoCrossField` on `Y₁ ≥ 0`. -/
theorem homoCrossField_eq_zero_iff {A B C I₀ Y₁ : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hI₀ : 0 ≤ I₀) (hY₁ : 0 ≤ Y₁) :
    homoCrossField A B C I₀ Y₁ = 0 ↔ Y₁ = 0 ∨ Y₁ = consCrossE2 A B C I₀ := by
  have hden : C + A * Y₁ ≠ 0 := by positivity
  have hBI : 1 + B * I₀ ≠ 0 := by positivity
  rw [homoCrossField_eq_mul_div hden, div_eq_zero_iff, mul_eq_zero, or_iff_left hden]
  exact or_congr_right ⟨fun h ↦ by rw [consCrossE2_apply]; field_simp [hA.ne', hBI]; linarith,
    fun h ↦ by rw [h, consCrossE2_apply]; field_simp [hA.ne', hBI]; ring⟩
theorem consCrossE2_nonneg_iff {A B C I₀ : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hI₀ : 0 ≤ I₀) : 0 ≤ consCrossE2 A B C I₀ ↔ 1 / A ≤ I₀ := by
  have h1 := div_pos hC hA; have h2 : 0 < 1 + B * I₀ := by positivity
  rw [consCrossE2_apply, div_nonneg_iff]
  exact ⟨fun h ↦ h.elim (fun h1' ↦ (div_le_iff₀ hA).mpr (mul_comm A I₀ ▸ by
      linarith [nonneg_of_mul_nonneg_right h1'.1 h1])) (fun h2' ↦ absurd h2'.2 h2.not_ge),
    fun h ↦ Or.inl ⟨mul_nonneg h1.le (sub_nonneg.mpr (mul_comm A I₀ ▸ (div_le_iff₀ hA).mp h)),
      h2.le⟩⟩
private lemma hasDerivAt_homoCrossField {A B C I₀ y : ℝ} (hden : C + A * y ≠ 0) :
    HasDerivAt (homoCrossField A B C I₀)
      (A * I₀ * (A * B * y ^ 2 + 2 * B * C * y - C ^ 2) / (C + A * y) ^ 2 + 1) y := by
  have h1 := ((hasDerivAt_id y).const_mul (A * I₀)).div
    ((hasDerivAt_const y C).add ((hasDerivAt_id y).const_mul A)) hden
  refine (((h1.mul (((hasDerivAt_id y).const_mul B).sub (hasDerivAt_const y C))).add
    (hasDerivAt_id y)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply, id_eq]; field_simp [hden]; ring
theorem hasDerivAt_homoCrossField_zero {A B C I₀ : ℝ} (hC : C ≠ 0) :
    HasDerivAt (homoCrossField A B C I₀) (1 - A * I₀) 0 :=
  (hasDerivAt_homoCrossField (A := A) (B := B) (I₀ := I₀) (by simpa using hC)).congr_deriv
    (by field_simp [hC]; ring)
theorem homoCrossField_factor_nonneg_iff {A B C I₀ Y₁ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hI₀ : 0 ≤ I₀) (hY₁ : 0 ≤ Y₁) :
    0 ≤ (C * (1 - A * I₀) + A * Y₁ * (1 + B * I₀)) / (C + A * Y₁) ↔
      consCrossE2 A B C I₀ ≤ Y₁ := by
  have hden : 0 < C + A * Y₁ := by positivity
  have hBI : 0 < 1 + B * I₀ := by positivity
  rw [div_nonneg_iff, consCrossE2_apply, div_le_iff₀ hBI]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by rw [div_mul_eq_mul_div, div_le_iff₀ hA]; linarith [h1.1])
      (fun h2 ↦ absurd h2.2 hden.not_ge),
    fun h ↦ Or.inl ⟨by rw [div_mul_eq_mul_div, div_le_iff₀ hA] at h; linarith, hden.le⟩⟩
theorem homoCrossField_nonneg_iff {A B C I₀ Y₁ : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hI₀ : 0 ≤ I₀) (hY₁ : 0 < Y₁) :
    0 ≤ homoCrossField A B C I₀ Y₁ ↔ consCrossE2 A B C I₀ ≤ Y₁ := by
  rw [homoCrossField_eq_mul_div (by positivity), mul_div_assoc,
    mul_nonneg_iff_right_nonneg_of_pos hY₁, homoCrossField_factor_nonneg_iff hA hB hC hI₀ hY₁.le]
private lemma scalar_charpoly_eq (c : ℝ) :
    ((c • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).charpoly =
      (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).charpoly := by
  let b := Module.Basis.singleton (Fin 1) ℝ; rw [← LinearMap.charpoly_toMatrix _ b]
  congr 1; ext i j; fin_cases i; fin_cases j; simp [b, LinearMap.toMatrix_apply]
private lemma not_isLyapunovStable_real_of_deriv_pos {f : ℝ → ℝ} {x₀ lam : ℝ} (hf0 : f x₀ = 0)
    (hf_c1 : ContDiffAt ℝ 1 f x₀) (hd : HasDerivAt f lam x₀) (hlam : 0 < lam) :
    ¬ ODE.IsLyapunovStable f x₀ := by
  refine PaperLib.ODE.not_isLyapunovStable_of_contDiffAt_exists_re_pos (A := lam •
    ContinuousLinearMap.id ℝ ℝ) hf0 hf_c1 (hd.hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext_ring (by simp))) ⟨(lam : ℂ), ?_, by simpa⟩
  rw [scalar_charpoly_eq]
  change aeval (algebraMap ℝ ℂ lam) (lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)).charpoly = 0
  rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
    Polynomial.eval₂_id, Matrix.eval_charpoly, show Matrix.scalar (Fin 1) lam -
      lam • (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 from by ext i j; fin_cases i; fin_cases j; simp,
    Matrix.det_zero, map_zero]
theorem not_isLyapunovStable_homoCross_zero_of_eq {A B C I₀ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (h : I₀ = 1 / A) : ¬ ODE.IsLyapunovStable (homoCrossField A B C I₀) 0 := by
  intro hstab; have hAI : A * I₀ = 1 := by rw [h]; field_simp [hA.ne']
  have hI₀ : 0 < I₀ := h ▸ one_div_pos.mpr hA
  let ε := C / (2 * A); have hε : 0 < ε := by positivity
  have hsub : Metric.closedBall (0 : ℝ) ε ⊆ Ioi (-C / A) := fun y hy ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hy; rw [mem_Ioi, neg_div]
    have hlt : ε < C / A := by rw [div_lt_div_iff₀ (by positivity) hA]; nlinarith
    linarith [hy.1]
  have hloc : LocallyLipschitzOn (Ioi (-C / A)) (homoCrossField A B C I₀) := fun _ hz ↦
    let ⟨K, U, hU, hK⟩ := (((contDiffOn_homoCrossField hA).of_le le_top).contDiffAt
      (isOpen_Ioi.mem_nhds hz)).exists_lipschitzOnWith
    ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
  obtain ⟨δ, hδ, hex⟩ := exists_global_in_ball_of_stable isOpen_Ioi hloc hstab hε hsub
  let η := min (δ / 2) (ε / 2); have hη : 0 < η := lt_min (half_pos hδ) (half_pos hε)
  obtain ⟨x, hx_sol, hx_ball⟩ := hex η (by
    rw [sub_zero, Real.norm_of_nonneg hη.le]
    exact lt_min ((min_le_left _ _).trans_lt (half_lt_self hδ))
      ((min_le_right _ _).trans_lt (half_lt_self hε)))
  have hx_pos : ∀ t ≥ 0, 0 < x t := isPositivelyInvariant_homoCross_Ioi hA hC x
    (hx_sol.apply_zero.symm ▸ hx_sol.mono_domain (subset_univ _))
    (by simpa [hx_sol.apply_zero] using hη)
  have hval (y : ℝ) (hy : 0 < y) : homoCrossField A B C I₀ y = A * (1 + B * I₀) * y ^ 2 /
      (C + A * y) := by rw [homoCrossField_eq_mul_div (by nlinarith), hAI]; ring
  have hx_mono : MonotoneOn x (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    hx_sol.continuousOn (fun t ht ↦ (hx_sol.hasDerivWithinAt (interior_subset ht)).mono
      interior_subset) fun t ht ↦ by
      have hxp := hx_pos t (interior_subset ht); rw [hval _ hxp]; positivity
  have hx_le (t : ℝ) (ht : 0 ≤ t) : x t ≤ ε := (le_abs_self _).trans (by
    simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hx_ball t ht))
  exact absurd_drift_le (c := A * (1 + B * I₀) * η ^ 2 / (C + A * ε)) (by positivity)
    (by simpa [hx_sol.apply_zero] using hη.le) (fun t ht ↦ hx_sol.hasDerivWithinAt ht)
    (fun t ht ↦ by
      have hxp := hx_pos t ht
      have hxg : η ≤ x t := by simpa [hx_sol.apply_zero] using hx_mono (by simp) ht ht
      have hxl := hx_le t ht; have hden : 0 < C + A * x t := by nlinarith
      rw [hval _ hxp]; gcongr) hx_le
private lemma not_isLyapunovStable_homoCross_zero_of_lt {A B C I₀ : ℝ} (hA : 0 < A) (hC : 0 < C)
    (h : I₀ < 1 / A) : ¬ ODE.IsLyapunovStable (homoCrossField A B C I₀) 0 :=
  not_isLyapunovStable_real_of_deriv_pos (homoCrossField_zero A B C I₀)
    (((contDiffOn_homoCrossField hA).of_le le_top).contDiffAt (isOpen_Ioi.mem_nhds
      (by rw [neg_div, mem_Ioi, neg_lt_zero]; exact div_pos hC hA)))
    (hasDerivAt_homoCrossField_zero hC.ne') (sub_pos.mpr (mul_comm A I₀ ▸ (lt_div_iff₀ hA).mp h))
/-- Sharp local asymptotic stability characterization for `E₁ = 0` in `homoCrossField`. -/
theorem isLocallyAsymptoticallyStable_homoCross_zero_iff {A B C I₀ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) : ODE.IsLocallyAsymptoticallyStable (homoCrossField A B C I₀) 0 ↔ 1 / A < I₀ :=
  ⟨fun h ↦ by_contra fun hnot ↦ (le_iff_lt_or_eq.mp (not_lt.mp hnot)).elim
      (not_isLyapunovStable_homoCross_zero_of_lt hA hC · h.isLyapunovStable)
      (not_isLyapunovStable_homoCross_zero_of_eq hA hB hC · h.isLyapunovStable), fun h ↦ by
    have hM : ((1 - A * I₀) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHurwitzStable :=
      (Matrix.isHurwitzStable_smul_one_iff (1 - A * I₀)).mpr
        (sub_neg.mpr (mul_comm A I₀ ▸ (div_lt_iff₀ hA).mp h))
    refine PaperLib.ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable
      (A := (1 - A * I₀) • ContinuousLinearMap.id ℝ ℝ) (homoCrossField_zero A B C I₀)
      ((hasDerivAt_homoCrossField_zero hC.ne').hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext_ring (by simp))) ?_
    rw [ContinuousLinearMap.isHurwitzStable_iff, scalar_charpoly_eq]
    exact fun z hz ↦ (Matrix.isHurwitzStable_iff.mp hM) z hz⟩
theorem isLyapunovStable_homoCross_zero_iff {A B C I₀ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) : ODE.IsLyapunovStable (homoCrossField A B C I₀) 0 ↔ 1 / A < I₀ :=
  ⟨fun h ↦ by_contra fun hnot ↦ (le_iff_lt_or_eq.mp (not_lt.mp hnot)).elim
      (not_isLyapunovStable_homoCross_zero_of_lt hA hC · h)
      (not_isLyapunovStable_homoCross_zero_of_eq hA hB hC · h),
   fun h ↦ ((isLocallyAsymptoticallyStable_homoCross_zero_iff hA hB hC).mpr h).isLyapunovStable⟩
/-- Boundary counterexample at `A = B = C = I₀ = 1`: `I₀ = 1 / A` and `f(Y₁) > 0` for `Y₁ > 0`. -/
theorem homoCross_boundary_counterexample :
    (1 : ℝ) = 1 / 1 ∧ (∀ Y₁ > 0, homoCrossField 1 1 1 1 Y₁ = 2 * Y₁ ^ 2 / (1 + Y₁) ∧
      0 < homoCrossField 1 1 1 1 Y₁) ∧ ¬ ODE.IsLyapunovStable (homoCrossField 1 1 1 1) 0 :=
  ⟨by norm_num, fun Y₁ hY₁ ↦ by
    have h := homoCrossField_eq_mul_div (A := 1) (B := 1) (C := 1) (I₀ := 1) (by positivity)
    rw [show Y₁ * (1 * (1 - 1 * 1) + 1 * Y₁ * (1 + 1 * 1)) / (1 + 1 * Y₁) =
      2 * Y₁ ^ 2 / (1 + Y₁) by ring] at h
    exact ⟨h, h ▸ div_pos (mul_pos two_pos (sq_pos_of_pos hY₁)) (by positivity)⟩,
   not_isLyapunovStable_homoCross_zero_of_eq one_pos one_pos one_pos (by norm_num)⟩
/-- Instability of the coexistence equilibrium `E₂` of `homoCrossField` whenever `1 / A < I₀`. -/
theorem not_isLyapunovStable_homoCross_E2 {A B C I₀ : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h : 1 / A < I₀) :
    ¬ ODE.IsLyapunovStable (homoCrossField A B C I₀) (consCrossE2 A B C I₀) := by
  have hI₀ := (one_div_pos.mpr hA).trans h
  have hAI : 1 < A * I₀ := mul_comm A I₀ ▸ (div_lt_iff₀ hA).mp h
  set E₂ := consCrossE2 A B C I₀
  have hE₂_pos : 0 < E₂ := div_pos (mul_pos (div_pos hC hA) (sub_pos.mpr hAI)) (by positivity)
  have hden : C + A * E₂ ≠ 0 := by positivity
  have hd : HasDerivAt (homoCrossField A B C I₀)
      ((A * I₀ - 1) * (1 + B * I₀) / ((A + B) * I₀)) E₂ :=
    (hasDerivAt_homoCrossField hden).congr_deriv (by
      simp only [E₂, consCrossE2_apply] at hden ⊢
      field_simp [hA.ne', hC.ne', hI₀.ne', (add_pos hA hB).ne', hden,
        (by positivity : 1 + B * I₀ ≠ 0)]; ring)
  exact not_isLyapunovStable_real_of_deriv_pos
    ((homoCrossField_eq_zero_iff hA hB hC hI₀.le hE₂_pos.le).mpr (Or.inr rfl))
    (((contDiffOn_homoCrossField hA).of_le le_top).contDiffAt (isOpen_Ioi.mem_nhds
      (lt_trans (by rw [neg_div, neg_lt_zero]; positivity) hE₂_pos)))
    hd (div_pos (mul_pos (sub_pos.mpr hAI) (by positivity)) (mul_pos (add_pos hA hB) hI₀))
/-- Forward transcritical bifurcation of `homoCrossField` at `I₀ = 1 / A`. -/
theorem exists_transcritical_branch_homoCross {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    let f : ℝ × ℝ → ℝ := fun q ↦ homoCrossField A B C q.1 q.2
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ uBranch : ℝ → ℝ,
      ContDiffOn ℝ 1 uBranch (Ioo (1 / A - η) (1 / A + η)) ∧ uBranch (1 / A) = 0 ∧
      (∀ μ ∈ Ioo (1 / A - η) (1 / A + η), μ ≠ 1 / A → uBranch μ ≠ 0) ∧
      (∀ μ ∈ Ioo (1 / A - η) (1 / A + η), f (μ, uBranch μ) = 0) ∧
      deriv uBranch (1 / A) = A * C / (A + B) ∧ 0 < deriv uBranch (1 / A) ∧
      (∀ μ ∈ Ioo (1 / A - η) (1 / A + η), μ ≠ 1 / A →
        deriv (fun u ↦ f (μ, u)) 0 * deriv (fun u ↦ f (μ, u)) (uBranch μ) < 0) := by
  intro f; let Ω : Set (ℝ × ℝ) := univ ×ˢ Ioi (-C / A)
  have hden : ∀ q ∈ Ω, C + A * q.2 ≠ 0 := fun q hq ↦ by
    linarith [(div_lt_iff₀' hA).mp (hq.2 : -C / A < q.2)]
  have hf_cd : ContDiffOn ℝ ((1 + 1 : ℕ∞) : ℕ∞ω) f Ω := by
    rw [show f = fun q : ℝ × ℝ ↦ A * q.1 * q.2 / (C + A * q.2) * (B * q.2 - C) + q.2 by
      ext q; simp [f]]; fun_prop (disch := exact hden)
  have hdu0 : deriv (fun u ↦ f (1 / A, u)) 0 = 0 := by
    rw [(hasDerivAt_homoCrossField_zero hC.ne').deriv]; field_simp [hA.ne']; ring
  have htrans : deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) (1 / A) = -A := by
    rw [show (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) = fun μ ↦ 1 - A * μ from funext fun _ ↦
      (hasDerivAt_homoCrossField_zero hC.ne').deriv]
    exact (((hasDerivAt_const (1 / A) 1).sub ((hasDerivAt_id _).const_mul A)).deriv).trans (by ring)
  have huu : deriv (deriv (fun u ↦ f (1 / A, u))) 0 = 2 * (A + B) / C := by
    have hev : deriv (fun u ↦ f (1 / A, u)) =ᶠ[𝓝 (0 : ℝ)] fun y ↦
        (A * B * y ^ 2 + 2 * B * C * y - C ^ 2) / (C + A * y) ^ 2 + 1 :=
      mem_of_superset (isOpen_Ioi.mem_nhds (by rw [mem_Ioi, neg_div, neg_lt_zero]; positivity))
        fun y hy ↦ ((hasDerivAt_homoCrossField (hden (1 / A, y) ⟨mem_univ _, hy⟩)).deriv).trans
          (by change A * (1 / A) * _ / _ + 1 = _; rw [mul_one_div_cancel hA.ne', one_mul])
    have hnum : HasDerivAt (fun y : ℝ ↦ A * B * y ^ 2 + 2 * B * C * y - C ^ 2) (2 * B * C) 0 := by
      simpa using ((((hasDerivAt_id 0).pow 2).const_mul (A * B)).fun_add
        ((hasDerivAt_id 0).const_mul (2 * B * C))).fun_sub (hasDerivAt_const 0 (C ^ 2))
    have hden0 : HasDerivAt (fun y : ℝ ↦ (C + A * y) ^ 2) (2 * C * A) 0 := by
      simpa using ((hasDerivAt_const 0 C).fun_add ((hasDerivAt_id 0).const_mul A)).fun_pow 2
    exact hev.deriv_eq.trans (((hnum.div hden0 (by simp [hC.ne'])).fun_add
      (hasDerivAt_const 0 (1 : ℝ))).congr_deriv (by simp; field_simp [hC.ne']; ring)).deriv
  obtain ⟨ε, hε, η, hη, _, uB, hcd, h0, _, hne, hsol, _, hderiv, _, _, _, hex⟩ :=
    Bifurcation.exists_transcritical_branch (k := 1) (isOpen_univ.prod isOpen_Ioi)
      ⟨mem_univ _, by rw [mem_Ioi, neg_div, neg_lt_zero]; positivity⟩ le_rfl hf_cd
      (fun μ _ ↦ homoCrossField_zero A B C μ) hdu0 (by rw [htrans]; exact neg_ne_zero.mpr hA.ne')
      (by rw [huu]; exact div_ne_zero (mul_ne_zero two_ne_zero (add_pos hA hB).ne') hC.ne')
  have hslope : deriv uB (1 / A) = A * C / (A + B) := by
    rw [hderiv, htrans, huu]; field_simp [hC.ne', (add_pos hA hB).ne']
  exact ⟨ε, hε, η, hη, uB, hcd, h0, hne, hsol, hslope,
    hslope ▸ div_pos (mul_pos hA hC) (add_pos hA hB), hex⟩
/-- Parameter witness (`A = 5`, `B = 2`, `C = 1`, `I = 0.33`) where both conservative models have
an asymptotically stable disease-free equilibrium. -/
noncomputable def fig1ConsParams : ConsParams :=
  ⟨5, 2, 1, 33 / 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem fig1ConsParams_def : fig1ConsParams =
    ⟨5, 2, 1, 33 / 100, by norm_num, by norm_num, by norm_num, by norm_num⟩ := by rfl
@[simp] theorem fig1ConsParams_A : fig1ConsParams.A = 5 := by rfl
@[simp] theorem fig1ConsParams_B : fig1ConsParams.B = 2 := by rfl
@[simp] theorem fig1ConsParams_C : fig1ConsParams.C = 1 := by rfl
@[simp] theorem fig1ConsParams_I : fig1ConsParams.I = 33 / 100 := by rfl
/-- Stability witness for `fig1ConsParams`: `1 / I < A` and `E₁` is stable for both models. -/
theorem fig1_stability_witness : 1 / fig1ConsParams.I < fig1ConsParams.A ∧
    ODE.IsLocallyAsymptoticallyStable (homoLin1Field fig1ConsParams) (consLin1E1 fig1ConsParams) ∧
    ODE.IsLocallyAsymptoticallyStable (homoCrossField 5 2 1 (33 / 100)) 0 := by
  have hgt : 1 / fig1ConsParams.I < fig1ConsParams.A := by simp; norm_num
  exact ⟨hgt, (isLocallyAsymptoticallyStable_consLin1E1_iff fig1ConsParams).mpr hgt,
    (isLocallyAsymptoticallyStable_homoCross_zero_iff (by norm_num) (by norm_num)
      (by norm_num)).mpr (by norm_num)⟩

end Papers.arxiv_2410_17420
end


