module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejian Li, John R. Singler, Xiaoming He,
   "Incremental data compression for PDE-constrained optimization with a data assimilation
   application", arXiv:2404.09323, https://arxiv.org/abs/2404.09323. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09323.GradientErrorNavierStokes

import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity

/-!
# Concrete 2D Navier–Stokes Gradient Error Witness

Non-vacuity witness on the 2D unit disc (`nsUnitDisc2D`) verifying joint consistency and
non-degeneracy of all hypotheses and conclusions of Theorem `thm2`
(`Papers.arxiv_2404_09323.NavierStokesPDE.ns_pde_gradient_error_bound`) from Section 4.2.2
(`\label{NGD}`) of Xuejian Li, John R. Singler, and Xiaoming He, "Incremental data compression for
PDE-constrained optimization with a data assimilation application" (`arXiv:2404.09323`).

## Main declarations

* `Papers.arxiv_2404_09323.NavierStokesPDE.nsUnitDisc2D`: open 2D unit disc `B(0, 1) ⊆ ℝ²`.
* `Papers.arxiv_2404_09323.NavierStokesPDE.ns_2d_gradient_error_witness`: non-degenerate 2D
  Navier–Stokes forward/adjoint trajectory witness with nonzero gradient error obeying `thm2`.

## Formalization notes: None.
-/

@[expose] public section

noncomputable section

open Bornology MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_09323.NavierStokesPDE

open TauCeti TauCeti.PDE

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### One-Mode Helpers and Concrete 2D Unit-Disc Witness -/

section ConcreteWitness2D

private def valOf {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SobolevH10Vec Ω) :
    VelocityL2 Ω := sobolevH10VecValueL u

private lemma strain_le_grad {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevH10Vec Ω) :
    ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ≤ ‖sobolevH10VecGradL u‖ := by
  rw [sobolevH10VecGradL_def, ContinuousLinearMap.comp_apply]
  exact norm_sobolevSymmStrainL_le_norm_sobolevGradL (sobolevH10VecInclL u)

private lemma inner_smul_smul_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : ℝ) (w : H) : ⟪a • w, b • w⟫_ℝ = a * b * ‖w‖ ^ 2 := by
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring

private lemma mem_set_of_eq {E : Type*} {S : Set E} {x y : E} (h : x = y) (hy : y ∈ S) : x ∈ S :=
  h ▸ hy

private lemma coe_smul_eq_of_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (V_h : Submodule ℝ (SobolevH10Vec Ω)) {w : SobolevH10Vec Ω} (u₀ : V_h)
    (hu₀ : (u₀ : SobolevH10Vec Ω) = w) (c : ℝ) :
    ((c • u₀ : V_h) : SobolevH10Vec Ω) = c • w :=
  (Submodule.coe_smul_of_tower c u₀).trans (congrArg (c • ·) hu₀)

section AbstractOneModeBasis
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [NoZeroSMulDivisors ℝ E]

private lemma abs_oneMode_li (w : E) (hw : w ≠ 0) :
    LinearIndependent ℝ (fun _ : Fin 1 ↦ w) :=
  Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hg
    rw [Fin.eq_zero i]
    exact (smul_eq_zero.mp hg).resolve_right hw

private noncomputable def abs_oneMode_phi (w : E) (hw : w ≠ 0) :
    Module.Basis (Fin 1) ℝ (Submodule.span ℝ (Set.range fun _ : Fin 1 ↦ w)) :=
  Module.Basis.span (abs_oneMode_li w hw)

private lemma abs_oneMode_phi0 (w : E) (hw : w ≠ 0) :
    ((abs_oneMode_phi w hw 0 : Submodule.span ℝ (Set.range fun _ : Fin 1 ↦ w)) : E) = w :=
  congrArg Subtype.val (Module.Basis.span_apply (abs_oneMode_li w hw) 0)

omit [NoZeroSMulDivisors ℝ E] in
private lemma abs_oneMode_span (w : E) :
    ∀ v ∈ Submodule.span ℝ (Set.range fun _ : Fin 1 ↦ w), ∃ s : ℝ, v = s • w := fun _ hv ↦
  ((Submodule.mem_span_range_iff_exists_fun ℝ).mp hv).elim fun s' hs' ↦
    ⟨s' 0, hs'.symm.trans (Fintype.sum_unique _)⟩

omit [NoZeroSMulDivisors ℝ E] in
private lemma abs_sum_fin1_const (u : Fin 1 → E) (c₀ : ℝ) :
    ∑ i : Fin 1, c₀ • u i = c₀ • u 0 := by
  rw [Fintype.sum_unique, Fin.default_eq_zero]

omit [NoZeroSMulDivisors ℝ E] in
private lemma abs_one_sub_two_smul (w : E) : (1 : ℝ) • w - (2 : ℝ) • w = -w := by
  rw [one_smul, two_smul]; abel

omit [NoZeroSMulDivisors ℝ E] in
private lemma abs_sub_smul_map {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    (f : E →ₗ[ℝ] L) (w : E) (a b diff : ℝ) (hab : a - b = diff)
    (hd : 0 < diff) (hw : f w ≠ 0) : 0 < ‖f (a • w - b • w)‖ := by
  rw [← sub_smul, hab, map_smul, norm_smul, Real.norm_of_nonneg hd.le]
  exact mul_pos hd (norm_pos_iff.mpr hw)
end AbstractOneModeBasis

private lemma ns_oneMode_props {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (V_h : Submodule ℝ (SobolevH10Vec Ω)) (w : SobolevH10Vec Ω) (u₀ : V_h)
    (hu₀ : (u₀ : SobolevH10Vec Ω) = w) :
    (∀ c : ℝ, ((c • u₀ : V_h) : SobolevH10Vec Ω) = c • w) ∧
    (∀ a b : ℝ, valOf (((a • u₀ : V_h) : SobolevH10Vec Ω) -
      ((b • u₀ : V_h) : SobolevH10Vec Ω)) = (a - b) • valOf w) ∧
    (∀ s : ℝ, valOf (s • w) = s • valOf w) ∧
    (∀ a b : ℝ, nsViscousForm Ω 1 (a • w) (b • w) = a * b * nsViscousForm Ω 1 w w) ∧
    (∀ a b c : ℝ, temamTrilinearForm hb hd1 hd3 (a • w) (b • w) (c • w) = 0) := by
  have hcoe (c : ℝ) := coe_smul_eq_of_eq V_h u₀ hu₀ c
  refine ⟨hcoe, fun a b ↦ ?_, fun s ↦ map_smul (sobolevH10VecValueL (Ω := Ω)) s w, fun a b ↦ ?_,
    fun a b c ↦ ?_⟩
  · exact (congrArg valOf ((congrArg₂ (· - ·) (hcoe a) (hcoe b)).trans (sub_smul a b w).symm)).trans
      (map_smul (sobolevH10VecValueL (Ω := Ω)) (a - b) w)
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, temamTrilinearForm_self_eq_zero,
      mul_zero]

private lemma ns_oneMode_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (V_h : Submodule ℝ (SobolevH10Vec Ω)) (u₀ : V_h) {c : ℝ} (hc : c = 0) :
    c • u₀ = 0 := by rw [hc, zero_smul]

private lemma abs_oneMode_step_arith {E L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (val : E → L) (visc : E → E → ℝ) (tri : E → E → E → ℝ)
    (w v uS0 du aW : E) (s' g0 g1 a₀ τ K L2w : ℝ)
    (hval1 : val du = (g0 - g1) • val w) (hvalv : val v = s' • val w)
    (hvala : val aW = a₀ • val w) (hvisc : visc uS0 v = g0 * s' * visc w w)
    (htri1 : tri v aW uS0 = 0) (htri2 : tri aW v uS0 = 0)
    (hK : K = (1 / τ) * L2w + visc w w) (hL2w : L2w = ‖val w‖ ^ 2)
    (hg : K * g0 - (1 / τ) * L2w * g1 = -a₀ * L2w) :
    (1 / τ) * ⟪val du, val v⟫_ℝ + visc uS0 v + tri v aW uS0 + tri aW v uS0 + 0 =
      ⟪(0 : L) - val aW, val v⟫_ℝ := by
  rw [hval1, hvalv, hvala, hvisc, htri1, htri2, zero_sub, inner_neg_left,
    inner_smul_smul_self, inner_smul_smul_self, ← hL2w, add_zero, add_zero, add_zero]
  calc (1 / τ) * ((g0 - g1) * s' * L2w) + g0 * s' * visc w w
      = s' * (K * g0 - (1 / τ) * L2w * g1) := by rw [hK]; ring
    _ = -(a₀ * s' * L2w) := by rw [hg]; ring

private lemma adjoint_oneMode_step_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (V_h : Submodule ℝ (SobolevH10Vec Ω)) (Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    {w : SobolevH10Vec Ω} (hw_mem : ∀ c : ℝ, c • w ∈ divFreeFESubspace V_h Q_h)
    (hspan : ∀ v ∈ V_h, ∃ s : ℝ, v = s • w)
    {τ K L2w a₀ : ℝ} (hK : K = (1 / τ) * L2w + nsViscousForm Ω 1 w w)
    (hL2w : L2w = ‖sobolevH10VecValueL w‖ ^ 2)
    (g : Fin 3 → ℝ) (hg2 : g 2 = 0)
    (hg1 : K * g 1 = -a₀ * L2w) (hg0 : K * g 0 - (1 / τ) * L2w * g 1 = -a₀ * L2w)
    (u₀ : V_h) (hu₀ : (u₀ : SobolevH10Vec Ω) = w) :
    IsNSAdjointMixedTrajectory hb (by omega) (by omega) V_h Q_h 1 τ (fun _ ↦ a₀ • w) 0
      (fun k ↦ g k • u₀) 0 := by
  have hp := ns_oneMode_props hb (by omega) (by omega) V_h w u₀ hu₀
  refine ⟨ns_oneMode_zero V_h u₀ hg2,
    fun j ↦ mem_set_of_eq (hp.1 (g j.castSucc)) (hw_mem (g j.castSucc)), fun j v hv ↦ ?_⟩
  refine (hspan v hv).elim fun s' hs' ↦ ?_
  have hg_step : K * g j.castSucc - (1 / τ) * L2w * g j.succ = -a₀ * L2w := by
    fin_cases j
    · simpa [Fin.succ, Fin.castSucc] using hg0
    · simpa [Fin.succ, Fin.castSucc, hg2] using hg1
  have h1 := hp.1 (g j.castSucc)
  have h0 := abs_oneMode_step_arith (valOf (Ω := Ω))
    (fun x y ↦ nsViscousForm Ω 1 x y)
    (fun x y z ↦ temamTrilinearForm hb (by omega) (by omega) x y z)
    w v ((g j.castSucc • u₀ : V_h) : SobolevH10Vec Ω)
    (((g j.castSucc • u₀ : V_h) : SobolevH10Vec Ω) - ((g j.succ • u₀ : V_h) : SobolevH10Vec Ω))
    (a₀ • w) s' (g j.castSucc) (g j.succ) a₀ τ K L2w
    (hp.2.1 (g j.castSucc) (g j.succ))
    ((congrArg (valOf (Ω := Ω)) hs').trans (hp.2.2.1 s')) (hp.2.2.1 a₀)
    ((congrArg₂ (nsViscousForm Ω 1 · ·) h1 hs').trans (hp.2.2.2.1 (g j.castSucc) s'))
    ((congrArg₂ (fun x z ↦ temamTrilinearForm hb (by omega) (by omega) x (a₀ • w) z) hs' h1).trans
      (hp.2.2.2.2 s' a₀ (g j.castSucc)))
    ((congrArg₂ (fun x z ↦ temamTrilinearForm hb (by omega) (by omega) (a₀ • w) x z) hs' h1).trans
      (hp.2.2.2.2 a₀ s' (g j.castSucc)))
    hK hL2w hg_step
  have hp0 : ⟪((0 : Fin 2 → Q_h) j : l2ZeroMeanSubmodule Ω).1, sobolevDivH10L v⟫_ℝ = 0 := by
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, inner_zero_left]
  have hrhs0 : (0 : Fin 2 → VelocityL2 Ω) j = 0 := rfl
  exact (congrArg (_ + ·) hp0).trans (h0.trans (congrArg (fun t ↦ ⟪t - _, _⟫_ℝ) hrhs0.symm))

private lemma abs_fwd_oneMode_step_arith {E L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℝ L] (val : E → L) (visc : E → E → ℝ) (tri : E → E → E → ℝ)
    (τ : ℝ) (du u0 v : E) (fVal : ℝ)
    (hdu : val du = 0) (htri : tri u0 u0 v = 0) (hvisc : visc u0 v = fVal) :
    (1 / τ) * ⟪val du, val v⟫_ℝ + visc u0 v + tri u0 u0 v = fVal := by
  rw [hdu, inner_zero_left, mul_zero, zero_add, htri, add_zero, hvisc]

private lemma fwd_oneMode_step_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (V_h : Submodule ℝ (SobolevH10Vec Ω)) (Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    {w : SobolevH10Vec Ω} (hw_mem : w ∈ divFreeFESubspace V_h Q_h)
    (hspan : ∀ v ∈ V_h, ∃ s : ℝ, v = s • w)
    (τ : ℝ) (u₀ : V_h) (hu₀ : (u₀ : SobolevH10Vec Ω) = w)
    (f₀ : StrongDual ℝ (SobolevH10Vec Ω))
    (hf₀ : ∀ v : SobolevH10Vec Ω, f₀ v = nsViscousForm Ω 1 w v) :
    IsNSForwardDivFreeTrajectory hb (by omega) (by omega) V_h Q_h 1 τ u₀
      (fun _ : Fin 2 ↦ f₀) (fun _ : Fin 3 ↦ u₀) := by
  refine ⟨rfl, fun _ ↦ mem_set_of_eq hu₀ hw_mem, fun _ v hv ↦ ?_⟩
  refine (hspan v (divFreeFESubspace_le V_h Q_h hv)).elim fun s' hs' ↦ ?_
  have hdu0 : valOf ((u₀ : SobolevH10Vec Ω) - (u₀ : SobolevH10Vec Ω)) = 0 := by
    rw [sub_self]; exact map_zero (sobolevH10VecValueL (Ω := Ω))
  have htri0 : temamTrilinearForm hb (by omega) (by omega)
      (u₀ : SobolevH10Vec Ω) (u₀ : SobolevH10Vec Ω) v = 0 := by
    refine (congrArg₂ (fun a b ↦ temamTrilinearForm hb (by omega) (by omega) a a b)
      hu₀ hs').trans ?_
    simp only [map_smul, smul_eq_mul, temamTrilinearForm_self_eq_zero, mul_zero]
  have hvisc : nsViscousForm Ω 1 (u₀ : SobolevH10Vec Ω) v = f₀ v :=
    (congrArg (nsViscousForm Ω 1 · v) hu₀).trans (hf₀ v).symm
  exact abs_fwd_oneMode_step_arith (valOf (Ω := Ω)) (fun x y ↦ nsViscousForm Ω 1 x y)
    (fun x y z ↦ temamTrilinearForm hb (by omega) (by omega) x y z)
    τ ((u₀ : SobolevH10Vec Ω) - (u₀ : SobolevH10Vec Ω)) (u₀ : SobolevH10Vec Ω) v (f₀ v)
    hdu0 htri0 hvisc

/-- Open 2D unit disc `B(0, 1) ⊆ ℝ²` used for the concrete Navier–Stokes witness. -/
def nsUnitDisc2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

private lemma nsUnitDisc2D_bounded :
    IsBounded (nsUnitDisc2D : Set (EuclideanSpace ℝ (Fin 2))) := Metric.isBounded_ball

private noncomputable def witnessNS_w : SobolevH10Vec nsUnitDisc2D :=
  (exists_ne_zero_mem_solenoidalH10Submodule (Ω := nsUnitDisc2D) (by omega)
    ⟨0, Metric.mem_ball_self zero_lt_one⟩).choose

private lemma witnessNS_w_ne : witnessNS_w ≠ 0 :=
  (exists_ne_zero_mem_solenoidalH10Submodule (Ω := nsUnitDisc2D) (by omega)
    ⟨0, Metric.mem_ball_self zero_lt_one⟩).choose_spec.1

private lemma witnessNS_val_ne : sobolevH10VecValueL witnessNS_w ≠ 0 := fun h0 ↦
  witnessNS_w_ne (sobolevH10VecValueL_injective
    (h0.trans (map_zero (sobolevH10VecValueL (Ω := nsUnitDisc2D))).symm))

private abbrev witnessNS_Vh : Submodule ℝ (SobolevH10Vec nsUnitDisc2D) :=
  Submodule.span ℝ (Set.range fun _ : Fin 1 ↦ witnessNS_w)

private noncomputable def witnessNS_phi : Module.Basis (Fin 1) ℝ witnessNS_Vh :=
  abs_oneMode_phi witnessNS_w witnessNS_w_ne

private lemma witnessNS_phi0 : (witnessNS_phi 0 : SobolevH10Vec nsUnitDisc2D) = witnessNS_w :=
  abs_oneMode_phi0 witnessNS_w witnessNS_w_ne

private lemma witnessNS_span : ∀ v ∈ witnessNS_Vh, ∃ s : ℝ, v = s • witnessNS_w :=
  abs_oneMode_span witnessNS_w

private def witnessNS_uExactVec : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
private def witnessNS_uApproxVec : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 2

private lemma witnessNS_fe_const (c₀ : ℝ) :
    (fun _ : Fin 2 ↦ (feExpand witnessNS_phi (fun _ ↦ c₀) : SobolevH10Vec nsUnitDisc2D)) =
      fun _ ↦ c₀ • witnessNS_w := by
  funext _
  have h1 : feExpand witnessNS_phi (fun _ : Fin 1 ↦ c₀) = c₀ • witnessNS_phi 0 :=
    (feExpand_def witnessNS_phi (fun _ ↦ c₀)).trans
      (abs_sum_fin1_const (fun i ↦ witnessNS_phi i) c₀)
  exact (congrArg Subtype.val h1).trans
    (coe_smul_eq_of_eq witnessNS_Vh (witnessNS_phi 0) witnessNS_phi0 c₀)

private noncomputable def witnessNS_f0 : StrongDual ℝ (SobolevH10Vec nsUnitDisc2D) :=
  LinearMap.mkContinuous (nsViscousForm nsUnitDisc2D 1 witnessNS_w)
    ‖sobolevSymmStrainL (sobolevH10VecInclL witnessNS_w)‖ fun v ↦ by
      rw [nsViscousForm_apply, one_mul]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((strain_le_grad v).trans (norm_sobolevH10VecGradL_le v)) (norm_nonneg _))

private lemma witnessNS_mem_div (c : ℝ) :
    c • witnessNS_w ∈ divFreeFESubspace witnessNS_Vh ⊥ := by
  rw [mem_divFreeFESubspace_iff]
  refine ⟨witnessNS_Vh.smul_mem c (mem_set_of_eq witnessNS_phi0.symm (witnessNS_phi 0).2),
    fun q hq ↦ ?_⟩
  rw [(Submodule.mem_bot ℝ).mp hq, ZeroMemClass.coe_zero, inner_zero_left]

private lemma witnessNS_L2w_pos : 0 < ‖sobolevH10VecValueL witnessNS_w‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr witnessNS_val_ne)

private lemma witnessNS_K_pos {τ : ℝ} (hτ : 0 < τ) :
    0 < (1 / τ) * ‖sobolevH10VecValueL witnessNS_w‖ ^ 2 +
      nsViscousForm nsUnitDisc2D 1 witnessNS_w witnessNS_w := by
  have hvisc : 0 ≤ nsViscousForm nsUnitDisc2D 1 witnessNS_w witnessNS_w := by
    rw [nsViscousForm_apply, one_mul, real_inner_self_eq_norm_sq]; positivity
  exact add_pos_of_pos_of_nonneg (mul_pos (one_div_pos.mpr hτ) witnessNS_L2w_pos) hvisc

private lemma witnessNS_eps_pos {τ : ℝ} (hτ : 0 < τ) :
    0 < (weightedMatrixOp (posDef_h1GramMatrix witnessNS_phi)
      (h1ScaledSnapshotMatrix τ witnessNS_uExactVec -
        h1ScaledSnapshotMatrix τ witnessNS_uApproxVec)).hilbertSchmidtNorm := by
  set ε := (weightedMatrixOp (posDef_h1GramMatrix witnessNS_phi)
    (h1ScaledSnapshotMatrix τ witnessNS_uExactVec -
      h1ScaledSnapshotMatrix τ witnessNS_uApproxVec)).hilbertSchmidtNorm
  have hsq : 0 < ε ^ 2 := by
    dsimp only [ε]
    rw [← sq_hilbertSchmidtNorm_h1ScaledSnapshotMatrix_sub witnessNS_phi hτ.le
      witnessNS_uExactVec witnessNS_uApproxVec]
    have hw_pos : 0 < ‖witnessNS_w‖ := norm_pos_iff.mpr witnessNS_w_ne
    have hterm (j : Fin 2) :
        ‖(feExpand witnessNS_phi (witnessNS_uExactVec j) : SobolevH10Vec nsUnitDisc2D) -
          (feExpand witnessNS_phi (witnessNS_uApproxVec j) :
            SobolevH10Vec nsUnitDisc2D)‖ ^ 2 = ‖witnessNS_w‖ ^ 2 := by
      have hdiff :
          (feExpand witnessNS_phi (witnessNS_uExactVec j) : SobolevH10Vec nsUnitDisc2D) -
          (feExpand witnessNS_phi (witnessNS_uApproxVec j) : SobolevH10Vec nsUnitDisc2D) =
          -witnessNS_w :=
        (congrArg₂ (· - ·) (congrFun (witnessNS_fe_const 1) j)
          (congrFun (witnessNS_fe_const 2) j)).trans (abs_one_sub_two_smul witnessNS_w)
      rw [hdiff, norm_neg]
    simp_rw [hterm]; positivity
  exact lt_of_le_of_ne (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    (fun h ↦ hsq.ne (by rw [← h]; norm_num))

private def oneModeVec (a₀ a₁ : ℝ) : Fin 3 → ℝ
  | 0 => a₀
  | 1 => a₁
  | 2 => 0

private lemma oneModeVec_zero (a₀ a₁ : ℝ) : oneModeVec a₀ a₁ 0 = a₀ := rfl
private lemma oneModeVec_one (a₀ a₁ : ℝ) : oneModeVec a₀ a₁ 1 = a₁ := rfl

private lemma abs_witness_grad_pos_clean
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {w : SobolevH10Vec Ω} (hw_val_ne : sobolevH10VecValueL w ≠ 0)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u₀ : Vh) (hu₀ : (u₀ : SobolevH10Vec Ω) = w)
    (a b diff : ℝ) (hab : a - b = diff) (hdiff : 0 < diff) :
    0 < ‖discreteNSGrad (Ω := Ω) 1 (sobolevH10VecValueL (Ω := Ω) (u₀ : SobolevH10Vec Ω))
          ((b • u₀ : Vh) : SobolevH10Vec Ω) -
        discreteNSGrad (Ω := Ω) 1 (sobolevH10VecValueL (Ω := Ω) (u₀ : SobolevH10Vec Ω))
          ((a • u₀ : Vh) : SobolevH10Vec Ω)‖ := by
  have hca : ((a • u₀ : Vh) : SobolevH10Vec Ω) = a • w := coe_smul_eq_of_eq Vh u₀ hu₀ a
  have hcb : ((b • u₀ : Vh) : SobolevH10Vec Ω) = b • w := coe_smul_eq_of_eq Vh u₀ hu₀ b
  have h1 := congrArg (fun x ↦ discreteNSGrad (Ω := Ω) 1
      (sobolevH10VecValueL (Ω := Ω) (u₀ : SobolevH10Vec Ω)) x) hcb
  have h2 := congrArg (fun x ↦ discreteNSGrad (Ω := Ω) 1
      (sobolevH10VecValueL (Ω := Ω) (u₀ : SobolevH10Vec Ω)) x) hca
  have h3 := congrArg norm ((congrArg₂ (· - ·) h1 h2).trans
    (discreteNSGrad_sub_discreteNSGrad 1 _ (a • w) (b • w)))
  exact lt_of_lt_of_eq (abs_sub_smul_map (sobolevH10VecValueL (Ω := Ω)).toLinearMap
    w a b diff hab hdiff hw_val_ne) h3.symm

private noncomputable def witnessNS_L2w : ℝ := ‖sobolevH10VecValueL witnessNS_w‖ ^ 2

private noncomputable def witnessNS_K (τ : ℝ) : ℝ :=
  (1 / τ) * witnessNS_L2w + nsViscousForm nsUnitDisc2D 1 witnessNS_w witnessNS_w

private noncomputable def witnessNS_adjVec (τ a₀ : ℝ) : Fin 3 → ℝ :=
  let L2w := witnessNS_L2w
  let K := witnessNS_K τ
  oneModeVec (((1 / τ) * L2w * (-a₀ * L2w / K) - a₀ * L2w) / K) (-a₀ * L2w / K)

private lemma witnessNS_adj {τ : ℝ} (hτ : 0 < τ) (a₀ : ℝ) :
    IsNSAdjointMixedTrajectory nsUnitDisc2D_bounded (by omega) (by omega) witnessNS_Vh ⊥ 1 τ
      (fun _ ↦ (feExpand witnessNS_phi (fun _ ↦ a₀) : SobolevH10Vec nsUnitDisc2D))
      0 (fun j ↦ witnessNS_adjVec τ a₀ j • witnessNS_phi 0) 0 := by
  have hK_ne : witnessNS_K τ ≠ 0 := (witnessNS_K_pos hτ).ne'
  have hg1 : witnessNS_K τ * witnessNS_adjVec τ a₀ 1 = -a₀ * witnessNS_L2w := by
    dsimp only [witnessNS_adjVec]; rw [oneModeVec_one]; field_simp [hK_ne]
  have hg0 : witnessNS_K τ * witnessNS_adjVec τ a₀ 0 -
      (1 / τ) * witnessNS_L2w * witnessNS_adjVec τ a₀ 1 = -a₀ * witnessNS_L2w := by
    dsimp only [witnessNS_adjVec]; rw [oneModeVec_zero, oneModeVec_one]
    field_simp [hK_ne, hτ.ne']; ring
  exact Eq.mp (congrArg (fun uFwd ↦ IsNSAdjointMixedTrajectory nsUnitDisc2D_bounded
      (by omega) (by omega) witnessNS_Vh ⊥ 1 τ uFwd 0
      (fun j ↦ witnessNS_adjVec τ a₀ j • witnessNS_phi 0) 0) (witnessNS_fe_const a₀).symm)
    (adjoint_oneMode_step_eq nsUnitDisc2D_bounded witnessNS_Vh ⊥ witnessNS_mem_div witnessNS_span
      rfl rfl (witnessNS_adjVec τ a₀) rfl hg1 hg0 (witnessNS_phi 0) witnessNS_phi0)

private lemma witnessNS_fwd {τ : ℝ} :
    IsNSForwardDivFreeTrajectory nsUnitDisc2D_bounded (by omega) (by omega) witnessNS_Vh ⊥ 1 τ
      (witnessNS_phi 0) (fun _ : Fin 2 ↦ witnessNS_f0) (fun _ : Fin 3 ↦ witnessNS_phi 0) :=
  fwd_oneMode_step_eq nsUnitDisc2D_bounded witnessNS_Vh ⊥
    (mem_set_of_eq (one_smul ℝ witnessNS_w).symm (witnessNS_mem_div 1))
    witnessNS_span τ (witnessNS_phi 0) witnessNS_phi0 witnessNS_f0 fun _ ↦ rfl

private lemma witnessNS_grad_pos {τ : ℝ} (hτ : 0 < τ) :
    0 < ‖discreteNSGrad (Ω := nsUnitDisc2D) 1
          (sobolevH10VecValueL (Ω := nsUnitDisc2D) (witnessNS_phi 0 : SobolevH10Vec nsUnitDisc2D))
          ((witnessNS_adjVec τ 2 0 • witnessNS_phi 0 : witnessNS_Vh) :
            SobolevH10Vec nsUnitDisc2D) -
        discreteNSGrad (Ω := nsUnitDisc2D) 1
          (sobolevH10VecValueL (Ω := nsUnitDisc2D) (witnessNS_phi 0 : SobolevH10Vec nsUnitDisc2D))
          ((witnessNS_adjVec τ 1 0 • witnessNS_phi 0 : witnessNS_Vh) :
            SobolevH10Vec nsUnitDisc2D)‖ := by
  have hL2 : 0 < witnessNS_L2w := witnessNS_L2w_pos
  have hK : 0 < witnessNS_K τ := witnessNS_K_pos hτ
  have hc_diff : witnessNS_adjVec τ 1 0 - witnessNS_adjVec τ 2 0 =
      (1 / τ) * witnessNS_L2w ^ 2 / (witnessNS_K τ) ^ 2 + witnessNS_L2w / witnessNS_K τ := by
    dsimp only [witnessNS_adjVec]; rw [oneModeVec_zero, oneModeVec_zero]
    field_simp [hK.ne', hτ.ne']; ring
  exact abs_witness_grad_pos_clean witnessNS_val_ne witnessNS_Vh (witnessNS_phi 0) witnessNS_phi0
    (witnessNS_adjVec τ 1 0) (witnessNS_adjVec τ 2 0) _ hc_diff (by positivity)


private lemma witnessNS_ex :
    ∃ τ_max > 0, ∀ {τ : ℝ}, 0 < τ → τ < τ_max →
      ∃ C₃ > 0,
        ∀ {uExactVec : Fin 2 → Fin 1 → ℝ} {uHat : Fin 2 → VelocityL2 nsUnitDisc2D}
          {uStar uStarR : Fin 3 → witnessNS_Vh} {pStar pStarR : Fin 2 → (⊥ : Submodule ℝ _)},
          IsNSAdjointMixedTrajectory nsUnitDisc2D_bounded (by omega) (by omega) witnessNS_Vh ⊥ 1 τ
            (fun j ↦ (feExpand witnessNS_phi (uExactVec j) : SobolevH10Vec nsUnitDisc2D))
            uHat uStar pStar →
          IsNSAdjointMixedTrajectory nsUnitDisc2D_bounded (by omega) (by omega) witnessNS_Vh ⊥ 1 τ
            (fun j ↦ (feExpand witnessNS_phi (witnessNS_uApproxVec j) : SobolevH10Vec nsUnitDisc2D))
            uHat uStarR pStarR →
          ∃ C₄ > 0, ∀ {u₀ : VelocityL2 nsUnitDisc2D} {γ ε : ℝ},
            (weightedMatrixOp (posDef_h1GramMatrix witnessNS_phi)
              (h1ScaledSnapshotMatrix τ uExactVec -
                h1ScaledSnapshotMatrix τ witnessNS_uApproxVec)).hilbertSchmidtNorm ≤ ε →
            ‖discreteNSGrad γ u₀ (uStarR 0 : SobolevH10Vec nsUnitDisc2D) -
              discreteNSGrad γ u₀ (uStar 0 : SobolevH10Vec nsUnitDisc2D)‖ ≤
              Real.sqrt (C₄ * Real.exp (C₃ * ((2 : ℝ) * τ))) * ε :=
  ns_pde_gradient_error_bound (V_h := witnessNS_Vh) (Q_h := ⊥)
    nsUnitDisc2D_bounded (by omega) (by omega) zero_lt_one witnessNS_phi witnessNS_uApproxVec

private noncomputable def witnessNS_tauMax : ℝ := witnessNS_ex.choose

private lemma witnessNS_tauMax_pos : 0 < witnessNS_tauMax := witnessNS_ex.choose_spec.1

private noncomputable def witnessNS_tau : ℝ := min (1 / 2) (witnessNS_tauMax / 2)

private lemma witnessNS_tau_pos : 0 < witnessNS_tau :=
  lt_min (by norm_num) (half_pos witnessNS_tauMax_pos)

private lemma witnessNS_tau_lt : witnessNS_tau < witnessNS_tauMax :=
  lt_of_le_of_lt (min_le_right _ _) (half_lt_self witnessNS_tauMax_pos)

private noncomputable def witnessNS_eps : ℝ :=
  (weightedMatrixOp (posDef_h1GramMatrix witnessNS_phi)
    (h1ScaledSnapshotMatrix witnessNS_tau witnessNS_uExactVec -
      h1ScaledSnapshotMatrix witnessNS_tau witnessNS_uApproxVec)).hilbertSchmidtNorm

private lemma witnessNS_uVec_ne : witnessNS_uExactVec ≠ witnessNS_uApproxVec := fun h ↦ by
  have h00 := congrArg (fun g : Fin 2 → Fin 1 → ℝ ↦ g 0 0) h
  norm_num [witnessNS_uExactVec, witnessNS_uApproxVec] at h00

private lemma witnessNS_huExact_rep (j : Fin 2) :
    witnessNS_phi 0 = feExpand witnessNS_phi (witnessNS_uExactVec j) :=
  ((one_smul ℝ (witnessNS_phi 0)).symm.trans
    (abs_sum_fin1_const (fun i ↦ witnessNS_phi i) 1).symm).trans
    (feExpand_def witnessNS_phi (witnessNS_uExactVec j)).symm

private lemma witnessNS_adj_exact {τ : ℝ} (hτ : 0 < τ) :
    IsNSAdjointMixedTrajectory nsUnitDisc2D_bounded (by omega) (by omega) witnessNS_Vh ⊥ 1 τ
      (fun j ↦ (feExpand witnessNS_phi (witnessNS_uExactVec j) : SobolevH10Vec nsUnitDisc2D))
      0 (fun j ↦ witnessNS_adjVec τ 1 j • witnessNS_phi 0) 0 :=
  witnessNS_adj hτ 1

private lemma witnessNS_adj_approx {τ : ℝ} (hτ : 0 < τ) :
    IsNSAdjointMixedTrajectory nsUnitDisc2D_bounded (by omega) (by omega) witnessNS_Vh ⊥ 1 τ
      (fun j ↦ (feExpand witnessNS_phi (witnessNS_uApproxVec j) : SobolevH10Vec nsUnitDisc2D))
      0 (fun j ↦ witnessNS_adjVec τ 2 j • witnessNS_phi 0) 0 :=
  witnessNS_adj hτ 2

private lemma witnessNS_bound :
    ∃ C₃ > 0, ∃ C₄ > 0,
      ‖discreteNSGrad (Ω := nsUnitDisc2D) 1
          (sobolevH10VecValueL (Ω := nsUnitDisc2D) (witnessNS_phi 0 : SobolevH10Vec nsUnitDisc2D))
          ((fun j ↦ witnessNS_adjVec witnessNS_tau 2 j • witnessNS_phi 0) 0 :
            SobolevH10Vec nsUnitDisc2D) -
        discreteNSGrad (Ω := nsUnitDisc2D) 1
          (sobolevH10VecValueL (Ω := nsUnitDisc2D) (witnessNS_phi 0 : SobolevH10Vec nsUnitDisc2D))
          ((fun j ↦ witnessNS_adjVec witnessNS_tau 1 j • witnessNS_phi 0) 0 :
            SobolevH10Vec nsUnitDisc2D)‖ ≤
        Real.sqrt (C₄ * Real.exp (C₃ * ((2 : ℝ) * witnessNS_tau))) * witnessNS_eps :=
  (witnessNS_ex.choose_spec.2 (τ := witnessNS_tau) witnessNS_tau_pos witnessNS_tau_lt).elim
    fun C₃ hC₃ ↦
      (hC₃.2
        (uExactVec := witnessNS_uExactVec) (uHat := 0)
        (uStar := fun j ↦ witnessNS_adjVec witnessNS_tau 1 j • witnessNS_phi 0)
        (uStarR := fun j ↦ witnessNS_adjVec witnessNS_tau 2 j • witnessNS_phi 0)
        (pStar := 0) (pStarR := 0)
        (witnessNS_adj_exact witnessNS_tau_pos) (witnessNS_adj_approx witnessNS_tau_pos)).elim
        fun C₄ hC₄ ↦
          ⟨C₃, hC₃.1, C₄, hC₄.1, hC₄.2
            (u₀ := sobolevH10VecValueL (Ω := nsUnitDisc2D)
              (witnessNS_phi 0 : SobolevH10Vec nsUnitDisc2D))
            (γ := 1) (ε := witnessNS_eps) le_rfl⟩

/-- **Concrete 2D Navier–Stokes intended-domain non-vacuity witness**: on `nsUnitDisc2D`,
there exist a nonzero solenoidal velocity mode `w ∈ V(Ω)`, finite-element pair `(V_h, Q_h)` with
`H¹` basis `φ`, time step `0 < τ < τ_max`, forcing `f`, exact/compressed forward trajectories
`uExactVec ≠ uApproxVec`, exact/compressed mixed adjoint trajectories solving `\label{NSeqnfordv}`,
`\label{NSeqnback}`, `\label{NSApp}`, positive HS error `0 < ε`, and nonzero gradient error
`0 < ‖ξ‖_{L²}` obeying `ns_pde_gradient_error_bound`. -/
theorem ns_2d_gradient_error_witness :
    have hb : IsBounded (nsUnitDisc2D : Set (EuclideanSpace ℝ (Fin 2))) := Metric.isBounded_ball
    ∃ (V_h : Submodule ℝ (SobolevH10Vec nsUnitDisc2D))
      (Q_h : Submodule ℝ (l2ZeroMeanSubmodule nsUnitDisc2D))
      (φ : Module.Basis (Fin 1) ℝ V_h) (ν τ τ_max γ ε : ℝ) (u₀ : V_h)
      (f : Fin 2 → StrongDual ℝ (SobolevH10Vec nsUnitDisc2D))
      (uExact : Fin 3 → V_h) (uExactVec uApproxVec : Fin 2 → Fin 1 → ℝ)
      (uHat : Fin 2 → VelocityL2 nsUnitDisc2D) (uStar uStarR : Fin 3 → V_h)
      (pStar pStarR : Fin 2 → Q_h),
      0 < ν ∧ 0 < τ ∧ τ < τ_max ∧ 0 < ε ∧ uExactVec ≠ uApproxVec ∧
      IsNSForwardDivFreeTrajectory hb (by omega) (by omega) V_h Q_h ν τ u₀ f uExact ∧
      (∀ j : Fin 2, uExact j.succ = feExpand φ (uExactVec j)) ∧
      IsNSAdjointMixedTrajectory hb (by omega) (by omega) V_h Q_h ν τ
        (fun j ↦ (feExpand φ (uExactVec j) : SobolevH10Vec nsUnitDisc2D)) uHat uStar pStar ∧
      IsNSAdjointMixedTrajectory hb (by omega) (by omega) V_h Q_h ν τ
        (fun j ↦ (feExpand φ (uApproxVec j) : SobolevH10Vec nsUnitDisc2D)) uHat uStarR pStarR ∧
      (weightedMatrixOp (posDef_h1GramMatrix φ)
        (h1ScaledSnapshotMatrix τ uExactVec -
          h1ScaledSnapshotMatrix τ uApproxVec)).hilbertSchmidtNorm ≤ ε ∧
      0 < ‖discreteNSGrad (Ω := nsUnitDisc2D) γ
          (sobolevH10VecValueL (Ω := nsUnitDisc2D) (u₀ : SobolevH10Vec nsUnitDisc2D))
          (uStarR 0 : SobolevH10Vec nsUnitDisc2D) -
        discreteNSGrad (Ω := nsUnitDisc2D) γ
          (sobolevH10VecValueL (Ω := nsUnitDisc2D) (u₀ : SobolevH10Vec nsUnitDisc2D))
          (uStar 0 : SobolevH10Vec nsUnitDisc2D)‖ ∧
      ∃ C₃ > 0, ∃ C₄ > 0,
        ‖discreteNSGrad (Ω := nsUnitDisc2D) γ
            (sobolevH10VecValueL (Ω := nsUnitDisc2D) (u₀ : SobolevH10Vec nsUnitDisc2D))
            (uStarR 0 : SobolevH10Vec nsUnitDisc2D) -
          discreteNSGrad (Ω := nsUnitDisc2D) γ
            (sobolevH10VecValueL (Ω := nsUnitDisc2D) (u₀ : SobolevH10Vec nsUnitDisc2D))
            (uStar 0 : SobolevH10Vec nsUnitDisc2D)‖ ≤
          Real.sqrt (C₄ * Real.exp (C₃ * ((2 : ℝ) * τ))) * ε :=
  ⟨witnessNS_Vh, ⊥, witnessNS_phi, 1, witnessNS_tau, witnessNS_tauMax, 1, witnessNS_eps,
    witnessNS_phi 0, fun _ ↦ witnessNS_f0, fun _ ↦ witnessNS_phi 0,
    witnessNS_uExactVec, witnessNS_uApproxVec, 0,
    fun j ↦ witnessNS_adjVec witnessNS_tau 1 j • witnessNS_phi 0,
    fun j ↦ witnessNS_adjVec witnessNS_tau 2 j • witnessNS_phi 0,
    0, 0, zero_lt_one, witnessNS_tau_pos, witnessNS_tau_lt, witnessNS_eps_pos witnessNS_tau_pos,
    witnessNS_uVec_ne, witnessNS_fwd, witnessNS_huExact_rep,
    witnessNS_adj_exact witnessNS_tau_pos, witnessNS_adj_approx witnessNS_tau_pos, le_rfl,
    witnessNS_grad_pos witnessNS_tau_pos, witnessNS_bound⟩

end ConcreteWitness2D

end Papers.arxiv_2404_09323.NavierStokesPDE

end
