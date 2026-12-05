module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Jerome, "Linear Reduction and
   Homotopy Control for Steady Drift-Diffusion Systems in Narrow Convex Domains",
   arXiv:2412.01918 (v1), https://arxiv.org/abs/2412.01918. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Papers.arxiv_2412_01918.LinearInverseBounds
public import Papers.arxiv_2412_01918.ZeroParamAndLinearInverse

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Counterexample to Uniform Inverse Norm Bound $M = 2$ (`Proposition 3.4`)

This module formalizes the counterexample (`prop3_4_inverse_norm_two_false`) for Section 3.5
(`Proposition 3.4`) of Joseph W. Jerome, *Linear Reduction and Homotopy Control for Steady
Drift-Diffusion Systems in Narrow Convex Domains* (`arXiv:2412.01918v1`), under standard Lean
axioms: for every $N \in \{2, 3\}$, every $d_1 > 0$, and every $R \ge 0$, taking a narrow
orthogonal box $\Omega \subset \mathbb{R}^N$ of width $d \le \min(d_1, 1/2)$ with $d_n = 1/10$ and
zero background/boundary data gives $d < d_0(P)$, $F(0, 0) = 0$, and an invertible linearization
$F_h(0, 0)$ whose inverse has operator norm at least $10 > 2$, ruling out the uniform $M = 2$
approximate inverse condition of `Proposition 3.4` (`Definition 2.1`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2412_01918

section Counterexample

private lemma ae_eq_zero_of_lp_eq_zero {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : Lp E 2 μ} (hf : f = 0) : ∀ᵐ x ∂μ, f x = 0 :=
  hf.symm ▸ Lp.coeFn_zero E 2 μ

private noncomputable def counterexampleDiagCLE {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) :
    DriftDiffusionState N Omega ≃L[ℝ] DriftDiffusionCodomain N Omega :=
  let E₁ := convexDirichletLaplacianCLE hN hne hbdd hconv
  let L₀ := dirichletLaplacianCLEOfBounded hN hbdd
  { toFun := fun h' ↦ (E₁ h'.1, P.d_n • L₀ h'.2.1, L₀ h'.2.2)
    invFun := fun g ↦ (E₁.symm g.1, L₀.symm (P.d_n⁻¹ • g.2.1), L₀.symm g.2.2)
    map_add' := fun x y ↦ Prod.ext (E₁.map_add x.1 y.1) (Prod.ext
      ((congrArg (P.d_n • ·) (L₀.map_add x.2.1 y.2.1)).trans
        (smul_add P.d_n (L₀ x.2.1) (L₀ y.2.1)))
      (L₀.map_add x.2.2 y.2.2))
    map_smul' := fun r x ↦ Prod.ext (E₁.map_smul r x.1) (Prod.ext
      ((congrArg (P.d_n • ·) (L₀.map_smul r x.2.1)).trans
        (smul_comm P.d_n r (L₀ x.2.1)))
      (L₀.map_smul r x.2.2))
    left_inv := fun x ↦ Prod.ext (E₁.symm_apply_apply x.1) (Prod.ext
      ((congrArg (fun z ↦ L₀.symm z)
        ((mul_smul P.d_n⁻¹ P.d_n (L₀ x.2.1)).symm.trans
          ((congrArg (· • L₀ x.2.1) (inv_mul_cancel₀ P.hd_n.ne')).trans
            (one_smul ℝ (L₀ x.2.1))))).trans (L₀.symm_apply_apply x.2.1))
      (L₀.symm_apply_apply x.2.2))
    right_inv := fun g ↦ Prod.ext (E₁.apply_symm_apply g.1) (Prod.ext
      ((congrArg (P.d_n • ·) (L₀.apply_symm_apply (P.d_n⁻¹ • g.2.1))).trans
        ((mul_smul P.d_n P.d_n⁻¹ g.2.1).symm.trans
          ((congrArg (· • g.2.1) (mul_inv_cancel₀ P.hd_n.ne')).trans (one_smul ℝ g.2.1))))
      (L₀.apply_symm_apply g.2.2))
    continuous_toFun :=
      (E₁.continuous.comp continuous_fst).prodMk
        (((continuous_const_smul P.d_n).comp (L₀.continuous.comp
          (continuous_fst.comp continuous_snd))).prodMk
          (L₀.continuous.comp (continuous_snd.comp continuous_snd)))
    continuous_invFun :=
      (E₁.symm.continuous.comp continuous_fst).prodMk
        ((L₀.symm.continuous.comp ((continuous_const_smul P.d_n⁻¹).comp
          (continuous_fst.comp continuous_snd))).prodMk
          (L₀.symm.continuous.comp (continuous_snd.comp continuous_snd))) }

private lemma add_zero_smul_sub_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c : E} (ha : a = 0) (hc : c = 0) : -a + (0 : ℝ) • b - c = 0 := by
  rw [ha, hc, neg_zero, zero_smul, add_zero, sub_zero]

private lemma counterexample_F_zero {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega)
    (hD : P.D = 0) (ha_u : P.a_u = 0) (ha_n : P.a_n = 0) (ha_p : P.a_p = 0) :
    driftDiffusionF hN hbdd hconv P 0 0 = 0 := by
  have hgu0_glob : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
      (((0 : DriftDiffusionState N Omega).1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) = 0 := by
    rw [ha_u]
    change TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
      ((0 : TauCeti.Wkp volume Omega 2 2) + 0)) = 0
    rw [zero_add, ← TauCeti.Wkp.firstOrderL_apply, ← TauCeti.W1p.gradientL_apply,
      map_zero, map_zero]
  have hvn0_glob : TauCeti.W1p.value
      (((0 : DriftDiffusionState N Omega).2.1 : TauCeti.W1p volume Omega 2) + P.a_n) = 0 := by
    rw [ha_n]
    change TauCeti.W1p.value ((0 : TauCeti.W1p volume Omega 2) + 0) = 0
    rw [zero_add, ← TauCeti.W1p.valueL_apply, map_zero]
  have hvp0_glob : TauCeti.W1p.value
      (((0 : DriftDiffusionState N Omega).2.2 : TauCeti.W1p volume Omega 2) + P.a_p) = 0 := by
    rw [ha_p]
    change TauCeti.W1p.value ((0 : TauCeti.W1p volume Omega 2) + 0) = 0
    rw [zero_add, ← TauCeti.W1p.valueL_apply, map_zero]
  have hgu0_ae := ae_eq_zero_of_lp_eq_zero hgu0_glob
  have hvn0_ae := ae_eq_zero_of_lp_eq_zero hvn0_glob
  have hvp0_ae := ae_eq_zero_of_lp_eq_zero hvp0_glob
  rw [driftDiffusionF_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have h1 : wkpLaplacian
        (((0 : DriftDiffusionState N Omega).1 : TauCeti.Wkp volume Omega 2 2) + P.a_u) = 0 := by
      rw [ha_u]
      change wkpLaplacian ((0 : TauCeti.Wkp volume Omega 2 2) + 0) = 0
      rw [zero_add, ← wkpLaplacianL_apply, map_zero]
    have h2 : P.dopingL2 hbdd = 0 := by
      refine Lp.ext ?_
      filter_upwards [P.dopingL2_apply_ae hbdd, Lp.coeFn_zero ℝ 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
        Lp.coeFn_zero ℝ ∞ (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))]
        with x hx hz1 hz2
      have h0_pt : ∀ (a b c : ℝ), a = b → b = c → a = c := fun _ _ _ h1 h2 ↦ h1.trans h2
      have hD_pt : (P.D : _ → ℝ) x = 0 := by rw [hD]; exact hz2
      exact h0_pt _ _ _ hx (hD_pt.trans hz1.symm)
    exact (driftDiffusionF1_apply hbdd P 0 0).trans (add_zero_smul_sub_zero h1 h2)
  · refine ContinuousLinearMap.ext fun φ ↦ ?_
    change driftDiffusionF2 hN hbdd hconv P 0 φ = 0
    refine (driftDiffusionF2_apply hN hbdd hconv P 0 φ).trans ?_
    have hg0 : TauCeti.W1p.gradient
        (((0 : DriftDiffusionState N Omega).2.1 : TauCeti.W1p volume Omega 2) + P.a_n) = 0 := by
      rw [ha_n]
      change TauCeti.W1p.gradient ((0 : TauCeti.W1p volume Omega 2) + 0) = 0
      rw [zero_add, ← TauCeti.W1p.gradientL_apply, map_zero]
    have hgn_ae := ae_eq_zero_of_lp_eq_zero hg0
    have hcongr : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
        ⟪P.d_n • TauCeti.W1p.gradient
            (((0 : DriftDiffusionState N Omega).2.1 : TauCeti.W1p volume Omega 2) + P.a_n) x -
            (P.c_n * TauCeti.W1p.value
              (((0 : DriftDiffusionState N Omega).2.1 : TauCeti.W1p volume Omega 2) + P.a_n) x) •
              TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
                (((0 : DriftDiffusionState N Omega).1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) x,
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ = 0 := by
      filter_upwards [hgn_ae, hvn0_ae, hgu0_ae] with x hgn hvn hgu
      have h0_pt : ∀ (g : EuclideanSpace ℝ (Fin N)) (v : ℝ) (gu : EuclideanSpace ℝ (Fin N)),
          g = 0 → v = 0 → gu = 0 →
          ⟪P.d_n • g - (P.c_n * v) • gu,
            TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ = 0 := by
        rintro _ _ _ rfl rfl rfl
        simp only [smul_zero, mul_zero, sub_zero, inner_zero_left]
      exact h0_pt _ _ _ hgn hvn hgu
    rw [integral_congr_ae hcongr, integral_zero]
  · refine ContinuousLinearMap.ext fun ψ ↦ ?_
    change driftDiffusionF3 hN hbdd hconv P 0 ψ = 0
    refine (driftDiffusionF3_apply hN hbdd hconv P 0 ψ).trans ?_
    have hg0 : TauCeti.W1p.gradient
        (((0 : DriftDiffusionState N Omega).2.2 : TauCeti.W1p volume Omega 2) + P.a_p) = 0 := by
      rw [ha_p]
      change TauCeti.W1p.gradient ((0 : TauCeti.W1p volume Omega 2) + 0) = 0
      rw [zero_add, ← TauCeti.W1p.gradientL_apply, map_zero]
    have hgp_ae := ae_eq_zero_of_lp_eq_zero hg0
    have hcongr : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
        ⟪P.d_p • TauCeti.W1p.gradient
            (((0 : DriftDiffusionState N Omega).2.2 : TauCeti.W1p volume Omega 2) + P.a_p) x +
            (P.c_p * TauCeti.W1p.value
              (((0 : DriftDiffusionState N Omega).2.2 : TauCeti.W1p volume Omega 2) + P.a_p) x) •
              TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
                (((0 : DriftDiffusionState N Omega).1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) x,
          TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ = 0 := by
      filter_upwards [hgp_ae, hvp0_ae, hgu0_ae] with x hgp hvp hgu
      have h0_pt : ∀ (g : EuclideanSpace ℝ (Fin N)) (v : ℝ) (gu : EuclideanSpace ℝ (Fin N)),
          g = 0 → v = 0 → gu = 0 →
          ⟪P.d_p • g + (P.c_p * v) • gu,
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ = 0 := by
        rintro _ _ _ rfl rfl rfl
        simp only [smul_zero, mul_zero, add_zero, inner_zero_left]
      exact h0_pt _ _ _ hgp hvp hgu
    rw [integral_congr_ae hcongr, integral_zero]

private lemma counterexample_Fh_eq {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega)
    (ha_u : P.a_u = 0) (ha_n : P.a_n = 0) (ha_p : P.a_p = 0) (hdp : P.d_p = 1)
    (h' : DriftDiffusionState N Omega) :
    counterexampleDiagCLE hN hne hbdd hconv P h' =
      driftDiffusionFh hN hbdd hconv P 0 0 h' := by
  let E₁ := convexDirichletLaplacianCLE hN hne hbdd hconv
  let L₀ := dirichletLaplacianCLEOfBounded hN hbdd
  let E := counterexampleDiagCLE hN hne hbdd hconv P
  have hgu0_glob : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
      (((0 : DriftDiffusionState N Omega).1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) = 0 := by
    rw [ha_u]
    change TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
      ((0 : TauCeti.Wkp volume Omega 2 2) + 0)) = 0
    rw [zero_add, ← TauCeti.Wkp.firstOrderL_apply, ← TauCeti.W1p.gradientL_apply,
      map_zero, map_zero]
  have hvn0_glob : TauCeti.W1p.value
      (((0 : DriftDiffusionState N Omega).2.1 : TauCeti.W1p volume Omega 2) + P.a_n) = 0 := by
    rw [ha_n]
    change TauCeti.W1p.value ((0 : TauCeti.W1p volume Omega 2) + 0) = 0
    rw [zero_add, ← TauCeti.W1p.valueL_apply, map_zero]
  have hvp0_glob : TauCeti.W1p.value
      (((0 : DriftDiffusionState N Omega).2.2 : TauCeti.W1p volume Omega 2) + P.a_p) = 0 := by
    rw [ha_p]
    change TauCeti.W1p.value ((0 : TauCeti.W1p volume Omega 2) + 0) = 0
    rw [zero_add, ← TauCeti.W1p.valueL_apply, map_zero]
  have hgu0_ae := ae_eq_zero_of_lp_eq_zero hgu0_glob
  have hvn0_ae := ae_eq_zero_of_lp_eq_zero hvn0_glob
  have hvp0_ae := ae_eq_zero_of_lp_eq_zero hvp0_glob
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have hE1 : (E h').1 = E₁ h'.1 := rfl
    have hA := convexDirichletLaplacianCLE_apply hN hne hbdd hconv h'.1
    have hB := driftDiffusionFh_fst_apply hN hbdd hconv P 0 0 h'
    refine (hE1.trans hA).trans (hB.trans ?_).symm
    rw [zero_smul, add_zero]
  · refine ContinuousLinearMap.ext fun φ ↦ ?_
    have hE2φ : (E h').2.1 φ = P.d_n * L₀ h'.2.1 φ := rfl
    have hL2 : (E h').2.1 φ =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          P.d_n * ⟪TauCeti.W1p.gradient (h'.2.1 : TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ :=
      hE2φ.trans ((congrArg (P.d_n * ·)
        (dirichletLaplacianCLEOfBounded_apply hN hbdd h'.2.1 φ)).trans
        (integral_const_mul P.d_n _).symm)
    refine hL2.trans ((driftDiffusionFh_snd_fst_apply hN hbdd hconv P 0 0 h' φ).trans ?_).symm
    refine (integral_congr_ae ?_).symm
    filter_upwards [hgu0_ae, hvn0_ae] with x hgz hvz
    have h0_pt : ∀ (gu : EuclideanSpace ℝ (Fin N)) (vn : ℝ),
        gu = 0 → vn = 0 →
        ⟪P.d_n • TauCeti.W1p.gradient (h'.2.1 : TauCeti.W1p volume Omega 2) x -
            (P.c_n * TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2) x) • gu -
            (P.c_n * vn) • TauCeti.W1p.gradient
              (TauCeti.Wkp.firstOrder 1 (h'.1 : TauCeti.Wkp volume Omega 2 2)) x,
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ =
          P.d_n * ⟪TauCeti.W1p.gradient (h'.2.1 : TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
      rintro _ _ rfl rfl
      simp only [smul_zero, mul_zero, zero_smul, sub_zero, inner_smul_left, RCLike.conj_to_real]
    exact (h0_pt _ _ hgz hvz).symm
  · refine ContinuousLinearMap.ext fun ψ ↦ ?_
    have hE3 : (E h').2.2 = L₀ h'.2.2 := rfl
    have hL3 : (E h').2.2 ψ =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ⟪TauCeti.W1p.gradient (h'.2.2 : TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ :=
      (congrArg (fun f : StrongDual ℝ (TauCeti.W1p0 volume Omega 2) ↦ f ψ) hE3).trans
        (dirichletLaplacianCLEOfBounded_apply hN hbdd h'.2.2 ψ)
    refine hL3.trans ((driftDiffusionFh_snd_snd_apply hN hbdd hconv P 0 0 h' ψ).trans ?_).symm
    refine (integral_congr_ae ?_).symm
    filter_upwards [hgu0_ae, hvp0_ae] with x hgz hvz
    have h0_pt : ∀ (gu : EuclideanSpace ℝ (Fin N)) (vp : ℝ),
        gu = 0 → vp = 0 →
        ⟪P.d_p • TauCeti.W1p.gradient (h'.2.2 : TauCeti.W1p volume Omega 2) x +
            (P.c_p * TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2) x) • gu +
            (P.c_p * vp) • TauCeti.W1p.gradient
              (TauCeti.Wkp.firstOrder 1 (h'.1 : TauCeti.Wkp volume Omega 2 2)) x,
          TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ =
          ⟪TauCeti.W1p.gradient (h'.2.2 : TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
      rintro _ _ rfl rfl
      simp only [hdp, one_smul, smul_zero, mul_zero, zero_smul, add_zero]
    exact (h0_pt _ _ hgz hvz).symm

private lemma counterexample_norm_L0_le {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (w₀ : TauCeti.W1p0 volume Omega 2) :
    ‖dirichletLaplacianCLEOfBounded hN hbdd w₀‖ ≤ ‖w₀‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w₀) fun φ ↦ ?_
  rw [Real.norm_eq_abs, dirichletLaplacianCLEOfBounded_apply hN hbdd w₀ φ]
  have hcs : |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      ⟪TauCeti.W1p.gradient (w₀ : TauCeti.W1p volume Omega 2) x,
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ| ≤
      ‖TauCeti.W1p.gradient (w₀ : TauCeti.W1p volume Omega 2)‖ *
        ‖TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2)‖ := by
    rw [← L2.inner_def]
    exact abs_real_inner_le_norm _ _
  exact hcs.trans (mul_le_mul (TauCeti.W1p.norm_gradient_le _) (TauCeti.W1p.norm_gradient_le _)
    (norm_nonneg _) (norm_nonneg w₀))

private lemma exists_nonzero_w1p0 {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty) :
    ∃ w : TauCeti.W1p0 volume Omega 2, w ≠ 0 := by
  have ⟨w₀, hw₀_val⟩ :=
    TauCeti.W1p0.exists_value_ne_zero (mu := volume) (Omega := Omega) (p := 2) hne
  exact ⟨w₀, fun h0 ↦ hw₀_val
    (by rw [h0, ZeroMemClass.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero])⟩

private lemma counterexampleDiagCLE_snd_fst {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h' : DriftDiffusionState N Omega) :
    (counterexampleDiagCLE hN hne hbdd hconv P h').2.1 =
      P.d_n • dirichletLaplacianCLEOfBounded hN hbdd h'.2.1 :=
  rfl

private lemma eq_of_norm_sub_le_two_mul_norm_zero {Y : Type*} [NormedAddCommGroup Y]
    {a g F0 : Y} (hF0 : F0 = 0) (hle : ‖a - g‖ ≤ (2 : ℝ) * ‖F0‖ * ‖g‖) : a = g := by
  subst hF0
  rw [norm_zero, mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

private lemma counterexample_no_approx_inv {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (hdn : P.d_n = 1 / 10)
    (hF0 : driftDiffusionF hN hbdd hconv P 0 0 = 0)
    (hE_eq : ∀ h' : DriftDiffusionState N Omega,
      counterexampleDiagCLE hN hne hbdd hconv P h' =
        driftDiffusionFh hN hbdd hconv P 0 0 h') :
    ¬ ∃ H : DriftDiffusionCodomain N Omega → DriftDiffusionState N Omega,
        ∀ g : DriftDiffusionCodomain N Omega,
          ‖driftDiffusionFh hN hbdd hconv P 0 0 (H g) - g‖ ≤
            (2 : ℝ) * ‖driftDiffusionF hN hbdd hconv P 0 0‖ * ‖g‖ ∧
          ‖H g‖ ≤ (2 : ℝ) * ‖g‖ := by
  have hex : ∃ w : TauCeti.W1p0 volume Omega 2, w ≠ 0 := exists_nonzero_w1p0 hne
  let w₀ : TauCeti.W1p0 volume Omega 2 := hex.choose
  have hw₀_ne : w₀ ≠ 0 := hex.choose_spec
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀_ne
  let g₀ : DriftDiffusionCodomain N Omega := (0, dirichletLaplacianCLEOfBounded hN hbdd w₀, 0)
  have hg₀_norm : ‖g₀‖ ≤ ‖w₀‖ :=
    max_le ((norm_zero (E := _)).trans_le (norm_nonneg w₀))
      (max_le (counterexample_norm_L0_le hN hbdd w₀)
        ((norm_zero (E := _)).trans_le (norm_nonneg w₀)))
  rintro ⟨H, hH⟩
  have hres := eq_of_norm_sub_le_two_mul_norm_zero hF0 (hH g₀).1
  have hnorm := (hH g₀).2
  rw [← hE_eq (H g₀)] at hres
  have h21 : ((counterexampleDiagCLE hN hne hbdd hconv P (H g₀)).2.1) = g₀.2.1 :=
    congrArg (fun z : DriftDiffusionCodomain N Omega ↦ z.2.1) hres
  rw [counterexampleDiagCLE_snd_fst] at h21
  have hinv_21 : (H g₀).2.1 = (10 : ℝ) • w₀ := by
    have hL : dirichletLaplacianCLEOfBounded hN hbdd (P.d_n • (H g₀).2.1) =
        dirichletLaplacianCLEOfBounded hN hbdd w₀ :=
      ((dirichletLaplacianCLEOfBounded hN hbdd).map_smul P.d_n (H g₀).2.1).trans h21
    have hscal : P.d_n • (H g₀).2.1 = w₀ := (dirichletLaplacianCLEOfBounded hN hbdd).injective hL
    rw [hdn] at hscal
    calc (H g₀).2.1 = (10 : ℝ) • ((1 / 10 : ℝ) • (H g₀).2.1) := by rw [smul_smul]; norm_num
      _ = (10 : ℝ) • w₀ := by rw [hscal]
  have hH_ge : 10 * ‖w₀‖ ≤ ‖H g₀‖ := by
    have hle : ‖(H g₀).2.1‖ ≤ ‖H g₀‖ := (le_max_left _ _).trans (le_max_right _ _)
    rw [hinv_21, norm_smul, Real.norm_of_nonneg (by norm_num)] at hle
    exact hle
  have hbd_2 : ‖H g₀‖ ≤ 2 * ‖w₀‖ :=
    hnorm.trans (mul_le_mul_of_nonneg_left hg₀_norm (by norm_num))
  linarith

private lemma opNorm_gt_two_of_no_approx_inv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (E : X ≃L[ℝ] Y) (F0 : Y) (Fh0 : X → Y)
    (hE_eq : ∀ h', E h' = Fh0 h')
    (hno_H : ¬ ∃ H : Y → X,
      ∀ g : Y, ‖Fh0 (H g) - g‖ ≤ (2 : ℝ) * ‖F0‖ * ‖g‖ ∧ ‖H g‖ ≤ (2 : ℝ) * ‖g‖) :
    (2 : ℝ) < ‖(E.symm : Y →L[ℝ] X)‖ := by
  by_contra hle
  push Not at hle
  refine hno_H ⟨E.symm, fun g ↦ ⟨?_, ?_⟩⟩
  · rw [← hE_eq (E.symm g), E.apply_symm_apply g, sub_self, norm_zero]
    positivity
  · exact ((E.symm : Y →L[ℝ] X).le_opNorm g).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg g))

private lemma prop3_4_witness_core {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {d₁ R d : ℝ} (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd_le1 : d ≤ d₁) (hd_half : d ≤ 1 / 2) (hR : 0 ≤ R)
    (P : DriftDiffusionParams N Omega)
    (hdn : P.d_n = 1 / 10) (hdp : P.d_p = 1)
    (hD : P.D = 0) (ha_u : P.a_u = 0) (ha_n : P.a_n = 0) (ha_p : P.a_p = 0) :
    ∃ (E : DriftDiffusionState N Omega ≃L[ℝ] DriftDiffusionCodomain N Omega),
      ‖(0 : DriftDiffusionState N Omega)‖ ≤ R ∧
      HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d ∧
      d ≤ d₁ ∧ d < zeroParamWidthThreshold P ∧
      driftDiffusionF hN hbdd hconv P 0 0 = 0 ∧
      (∀ h', E h' = driftDiffusionFh hN hbdd hconv P 0 0 h') ∧
      (2 : ℝ) < ‖(E.symm : DriftDiffusionCodomain N Omega →L[ℝ] DriftDiffusionState N Omega)‖ ∧
      ¬ ∃ H : DriftDiffusionCodomain N Omega → DriftDiffusionState N Omega,
          ∀ g : DriftDiffusionCodomain N Omega,
            ‖driftDiffusionFh hN hbdd hconv P 0 0 (H g) - g‖ ≤
              (2 : ℝ) * ‖driftDiffusionF hN hbdd hconv P 0 0‖ * ‖g‖ ∧
            ‖H g‖ ≤ (2 : ℝ) * ‖g‖ := by
  have hd_d0 : d < zeroParamWidthThreshold P := by
    have hden : ‖P.D‖ +
        (eLpNorm (TauCeti.Wkp.value 2 P.a_u) ∞
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal = 0 := by
      have ha : TauCeti.Wkp.value 2 P.a_u = 0 := by
        rw [ha_u, ← TauCeti.Wkp.valueL_apply, map_zero]
      rw [ha, eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))), eLpNorm_zero,
        ENNReal.toReal_zero, add_zero, hD, norm_zero]
    have hd0 : zeroParamWidthThreshold P = 1 := zeroParamWidthThreshold_eq_one P hden
    linarith [hd_half, hd0]
  have hF0 : driftDiffusionF hN hbdd hconv P 0 0 = 0 :=
    counterexample_F_zero hN hbdd hconv P hD ha_u ha_n ha_p
  have hE_eq : ∀ h' : DriftDiffusionState N Omega,
      counterexampleDiagCLE hN hne hbdd hconv P h' =
        driftDiffusionFh hN hbdd hconv P 0 0 h' :=
    counterexample_Fh_eq hN hne hbdd hconv P ha_u ha_n ha_p hdp
  have hno_H := counterexample_no_approx_inv hN hne hbdd hconv P hdn hF0 hE_eq
  have hE_symm_gt := opNorm_gt_two_of_no_approx_inv
    (X := DriftDiffusionState N Omega) (Y := DriftDiffusionCodomain N Omega)
    (counterexampleDiagCLE hN hne hbdd hconv P)
    (driftDiffusionF hN hbdd hconv P 0 0) (driftDiffusionFh hN hbdd hconv P 0 0)
    hE_eq hno_H
  exact ⟨counterexampleDiagCLE hN hne hbdd hconv P,
    (norm_zero (E := DriftDiffusionState N Omega)).trans_le hR, hwidth, hd_le1, hd_d0,
    hF0, hE_eq, hE_symm_gt, hno_H⟩

/-- Counterexample to the uniform bound $M = 2$ claimed in `Proposition 3.4`: for every
$N \in \{2, 3\}$, every $d_1 > 0$, and every $R \ge 0$, there exist a nonempty bounded open convex
domain $\Omega \subset \mathbb{R}^N$ of width $0 < d \le d_1$, physical parameters $P$ with
$d < d_0(P)$, and an invertible state linearization $F_h(0, 0)$ (with `‖0‖ ≤ R` and
$F(0, 0) = 0$) whose inverse operator norm strictly exceeds $2$ and for which no approximate
right inverse $H$ can satisfy the $M = 2$ residual and norm bounds of `Definition 2.1`. -/
theorem prop3_4_inverse_norm_two_false {N : ℕ} (hN : N = 2 ∨ N = 3)
    (d₁ R : ℝ) (hd₁ : 0 < d₁) (hR : 0 ≤ R) :
    ∃ (Omega : Opens (EuclideanSpace ℝ (Fin N)))
      (_hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
      (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
      (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
      (d : ℝ) (P : DriftDiffusionParams N Omega)
      (E : DriftDiffusionState N Omega ≃L[ℝ] DriftDiffusionCodomain N Omega),
      ‖(0 : DriftDiffusionState N Omega)‖ ≤ R ∧
      HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d ∧
      d ≤ d₁ ∧ d < zeroParamWidthThreshold P ∧
      driftDiffusionF hN hbdd hconv P 0 0 = 0 ∧
      (∀ h', E h' = driftDiffusionFh hN hbdd hconv P 0 0 h') ∧
      (2 : ℝ) < ‖(E.symm : DriftDiffusionCodomain N Omega →L[ℝ] DriftDiffusionState N Omega)‖ ∧
      ¬ ∃ H : DriftDiffusionCodomain N Omega → DriftDiffusionState N Omega,
          ∀ g : DriftDiffusionCodomain N Omega,
            ‖driftDiffusionFh hN hbdd hconv P 0 0 (H g) - g‖ ≤
              (2 : ℝ) * ‖driftDiffusionF hN hbdd hconv P 0 0‖ * ‖g‖ ∧
            ‖H g‖ ≤ (2 : ℝ) * ‖g‖ := by
  have : NeZero N := ⟨by omega⟩
  let d : ℝ := min d₁ (1 / 2)
  have hd_pos : 0 < d := lt_min hd₁ (by norm_num)
  have hd_le1 : d ≤ d₁ := min_le_left _ _
  have hd_half : d ≤ 1 / 2 := min_le_right _ _
  let a : Fin N → ℝ := fun _ ↦ 0
  let b : Fin N → ℝ := fun m ↦ if m = 0 then d else 1
  have hab : ∀ m : Fin N, a m < b m := fun m ↦ by
    by_cases hm : m = 0
    · simp [a, b, hm, hd_pos]
    · simp [a, b, hm]
  have hwidth : HasDomainWidth
      (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin N))) d := by
    have h := hasDomainWidth_polyhedronBox a b hab
    have hsub : b 0 - a 0 = d := by simp [a, b]
    rwa [hsub] at h
  let P : DriftDiffusionParams N (TauCeti.polyhedronBox a b) :=
    ⟨1 / 10, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, 0, 0, 0, 0⟩
  have hP1 : P.d_n = 1 / 10 := rfl
  have hP2 : P.d_p = 1 := rfl
  have hP3 : P.D = 0 := rfl
  have hP4 : P.a_u = 0 := rfl
  have hP5 : P.a_n = 0 := rfl
  have hP6 : P.a_p = 0 := rfl
  have hcore := @prop3_4_witness_core N hN (TauCeti.polyhedronBox a b)
    (TauCeti.nonempty_polyhedronBox hab) (TauCeti.isBounded_polyhedronBox a b)
    (convex_polyhedronBox a b) d₁ R d hwidth hd_le1 hd_half hR P hP1 hP2 hP3 hP4 hP5 hP6
  exact ⟨TauCeti.polyhedronBox a b, TauCeti.nonempty_polyhedronBox hab,
    TauCeti.isBounded_polyhedronBox a b, convex_polyhedronBox a b, d, P,
    hcore.choose, hcore.choose_spec⟩

end Counterexample

end Papers.arxiv_2412_01918
