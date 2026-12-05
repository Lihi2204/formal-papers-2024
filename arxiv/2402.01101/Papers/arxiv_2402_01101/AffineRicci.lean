module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyan Wang, Huiting Chang, "Some Hardy
   and Rellich type inequalities for affine connections", arXiv:2402.01101 (v1),
   https://arxiv.org/abs/2402.01101. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01101.AffineConnection

import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Affine Ricci Curvature (`arXiv:2402.01101v1`, Section 2.2(4))

Defines the **affine Ricci curvature** tensor `affineRicci` ($\mathrm{Ric}^{D^{\lambda,\mu}}$)
from Section 2 of Wang and Chang (`arXiv:2402.01101v1`), proves its symmetry, and
verifies that it coincides with the Ricci tensor of `affineConnection I M lam mu u`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2402_01101

section AffineRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **affine Ricci curvature** tensor $\mathrm{Ric}^{D^{\lambda,\mu}}$ (`aInt2` in
`arXiv:2402.01101v1`):
$\mathrm{Ric} - ((n-1)\lambda+\mu)\,\mathrm{Hess}\,u + ((n-1)\lambda^2-\mu^2)\,du\otimes du +
(\mu\,\Delta u + (\mu^2+(n-1)\lambda\mu)|\nabla u|^2)\,g$. -/
def affineRicci (lam mu : ℝ) (u : M → ℝ) (x : M) (v w : TangentSpace I x) : ℝ :=
  let n : ℝ := Module.finrank ℝ E
  (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v w -
    ((n - 1) * lam + mu) * TauCeti.Manifold.hessian I u x v w +
    ((n - 1) * lam ^ 2 - mu ^ 2) * (mvfderiv I u x v * mvfderiv I u x w) +
    (mu * TauCeti.Manifold.laplaceBeltrami I u x +
      (mu ^ 2 + (n - 1) * lam * mu) * ‖TauCeti.Manifold.mgradient I u x‖ ^ 2) *
        inner ℝ v w

/-- Definitional expansion of `affineRicci`. -/
theorem affineRicci_def (lam mu : ℝ) (u : M → ℝ) (x : M) (v w : TangentSpace I x) :
    affineRicci I M lam mu u x v w =
      let n : ℝ := Module.finrank ℝ E
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v w -
        ((n - 1) * lam + mu) * TauCeti.Manifold.hessian I u x v w +
        ((n - 1) * lam ^ 2 - mu ^ 2) * (mvfderiv I u x v * mvfderiv I u x w) +
        (mu * TauCeti.Manifold.laplaceBeltrami I u x +
          (mu ^ 2 + (n - 1) * lam * mu) * ‖TauCeti.Manifold.mgradient I u x‖ ^ 2) *
            inner ℝ v w := by
  rw [affineRicci]

/-- Symmetry of `affineRicci` for $C^2$ potential `u`. -/
theorem affineRicci_comm (lam mu : ℝ) {u : M → ℝ} (x : M) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x)
    (v w : TangentSpace I x) :
    affineRicci I M lam mu u x v w = affineRicci I M lam mu u x w v := by
  have hric : (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v w =
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x w v :=
    IsMetricCompatible.ricciTensor_comm
      (CovariantDerivative.leviCivitaConnection I M)
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I)
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I) x v w
  have hhess : TauCeti.Manifold.hessian I u x v w = TauCeti.Manifold.hessian I u x w v :=
    TauCeti.Manifold.hessian_symm x hu v w
  simp only [affineRicci_def, hric, hhess, real_inner_comm w v, mul_comm (mvfderiv I u x w)]

omit [T2Space M] in
private theorem leviCivitaConnection_affineOneForm (lam mu : ℝ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    {X Y Z : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    CovariantDerivative.leviCivitaConnection I M
        (fun y ↦ affineOneForm I lam mu u y (Z y) (Y y)) x (X x) -
      affineOneForm I lam mu u x
        (CovariantDerivative.leviCivitaConnection I M Z x (X x)) (Y x) -
      affineOneForm I lam mu u x (Z x)
        (CovariantDerivative.leviCivitaConnection I M Y x (X x)) =
      (lam * TauCeti.Manifold.hessian I u x (X x) (Y x)) • Z x +
        (lam * TauCeti.Manifold.hessian I u x (X x) (Z x)) • Y x +
        (mu * inner ℝ (Z x) (Y x)) •
          CovariantDerivative.leviCivitaConnection I M
            (TauCeti.Manifold.mgradient I u) x (X x) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let cov := CovariantDerivative.leviCivitaConnection I M
  let G := TauCeti.Manifold.mgradient I u
  have hG : CMDiff ∞ (T% G) := TauCeti.Manifold.contMDiff_mgradient (n := ∞) (by simpa using hu)
  have hGd : MDiffAt (T% G) x := hG.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := hZ.mdifferentiableAt (by simp)
  have hf1 : MDiffAt (fun y ↦ lam * inner ℝ (G y) (Y y)) x :=
    (contMDiff_const.mul (ContMDiff.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) hG hY : ContMDiff I 𝓘(ℝ) ∞ _)
      ).mdifferentiableAt (by simp)
  have hf2 : MDiffAt (fun y ↦ lam * inner ℝ (G y) (Z y)) x :=
    (contMDiff_const.mul (ContMDiff.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) hG hZ : ContMDiff I 𝓘(ℝ) ∞ _)
      ).mdifferentiableAt (by simp)
  have hf3 : MDiffAt (fun y ↦ mu * inner ℝ (Z y) (Y y)) x :=
    (contMDiff_const.mul (ContMDiff.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) hZ hY : ContMDiff I 𝓘(ℝ) ∞ _)
      ).mdifferentiableAt (by simp)
  have hfun : (fun y ↦ affineOneForm I lam mu u y (Z y) (Y y)) =
      (fun y ↦ lam * inner ℝ (G y) (Y y)) • Z +
        (fun y ↦ lam * inner ℝ (G y) (Z y)) • Y +
        (fun y ↦ mu * inner ℝ (Z y) (Y y)) • G := by
    funext y
    simp only [affineOneForm_apply, TauCeti.Manifold.inner_mgradient, G]
    rfl
  rw [hfun]
  have hs1Z : MDiffAt (T% ((fun y ↦ lam * inner ℝ (G y) (Y y)) • Z)) x := hf1.smul_section hZd
  have hs2Y : MDiffAt (T% ((fun y ↦ lam * inner ℝ (G y) (Z y)) • Y)) x := hf2.smul_section hYd
  have hs3G : MDiffAt (T% ((fun y ↦ mu * inner ℝ (Z y) (Y y)) • G)) x := hf3.smul_section hGd
  have hadd1 := cov.isCovariantDerivativeOnUniv.add hs1Z hs2Y
  have hadd2 := cov.isCovariantDerivativeOnUniv.add (mdifferentiableAt_add_section hs1Z hs2Y) hs3G
  change cov (((fun y ↦ lam * inner ℝ (G y) (Y y)) • Z +
    (fun y ↦ lam * inner ℝ (G y) (Z y)) • Y) +
    (fun y ↦ mu * inner ℝ (Z y) (Y y)) • G) x (X x) - _ - _ = _
  rw [hadd2, add_apply, hadd1, add_apply,
    cov.covariantDerivative_smul_section_apply hf1 hZd (X x),
    cov.covariantDerivative_smul_section_apply hf2 hYd (X x),
    cov.covariantDerivative_smul_section_apply hf3 hGd (X x)]
  have hd1 : mvfderiv I (fun y ↦ lam * inner ℝ (G y) (Y y)) x (X x) =
      lam * (inner ℝ (cov G x (X x)) (Y x) + inner ℝ (G x) (cov Y x (X x))) := by
    have hm := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      X hGd hYd
    have hgrad : TauCeti.Manifold.mgradient I (fun y ↦ lam * inner ℝ (G y) (Y y)) x =
        lam • TauCeti.Manifold.mgradient I (fun y ↦ inner ℝ (G y) (Y y)) x :=
      congrFun (TauCeti.Manifold.mgradient_smul (I := I) (f := fun y ↦ inner ℝ (G y) (Y y)) lam) x
    rw [← TauCeti.Manifold.inner_mgradient, hgrad, real_inner_smul_left,
      TauCeti.Manifold.inner_mgradient, hm]
  have hd2 : mvfderiv I (fun y ↦ lam * inner ℝ (G y) (Z y)) x (X x) =
      lam * (inner ℝ (cov G x (X x)) (Z x) + inner ℝ (G x) (cov Z x (X x))) := by
    have hm := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      X hGd hZd
    have hgrad : TauCeti.Manifold.mgradient I (fun y ↦ lam * inner ℝ (G y) (Z y)) x =
        lam • TauCeti.Manifold.mgradient I (fun y ↦ inner ℝ (G y) (Z y)) x :=
      congrFun (TauCeti.Manifold.mgradient_smul (I := I) (f := fun y ↦ inner ℝ (G y) (Z y)) lam) x
    rw [← TauCeti.Manifold.inner_mgradient, hgrad, real_inner_smul_left,
      TauCeti.Manifold.inner_mgradient, hm]
  have hd3 : mvfderiv I (fun y ↦ mu * inner ℝ (Z y) (Y y)) x (X x) =
      mu * (inner ℝ (cov Z x (X x)) (Y x) + inner ℝ (Z x) (cov Y x (X x))) := by
    have hm := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      X hZd hYd
    have hgrad : TauCeti.Manifold.mgradient I (fun y ↦ mu * inner ℝ (Z y) (Y y)) x =
        mu • TauCeti.Manifold.mgradient I (fun y ↦ inner ℝ (Z y) (Y y)) x :=
      congrFun (TauCeti.Manifold.mgradient_smul (I := I) (f := fun y ↦ inner ℝ (Z y) (Y y)) mu) x
    rw [← TauCeti.Manifold.inner_mgradient, hgrad, real_inner_smul_left,
      TauCeti.Manifold.inner_mgradient, hm]
  rw [hd1, hd2, hd3]
  dsimp only [G, cov]
  simp only [affineOneForm_apply, ← TauCeti.Manifold.inner_mgradient,
    TauCeti.Manifold.hessian_def, add_smul, mul_add,
    real_inner_comm (Y x) (CovariantDerivative.leviCivitaConnection I M Z x (X x))]
  module

/-- For a smooth potential `u`, the Ricci tensor of `affineConnection I M lam mu u` coincides
with `affineRicci I M lam mu u` (`aInt2` in `arXiv:2402.01101v1`). -/
theorem affineConnection_ricciTensor_eq_affineRicci (lam mu : ℝ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (x : M) (v w : TangentSpace I x) :
    @CovariantDerivative.ricciTensor E _ _ _ H _ I M _ _ _ _
        (affineConnection I M lam mu u)
        (contMDiffCovariantDerivative_affineConnection lam mu hu) x v w =
      affineRicci I M lam mu u x v w := by
  let _ := contMDiffCovariantDerivative_affineConnection lam mu hu
  let _ : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let cov := CovariantDerivative.leviCivitaConnection I M
  let D := affineConnection I M lam mu u
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let G := TauCeti.Manifold.mgradient I u
  have hG : CMDiff ∞ (T% G) := TauCeti.Manifold.contMDiff_mgradient (n := ∞) (by simpa using hu)
  rw [affineRicci_def, D.ricciTensor_eq_sum_inner x b v w, cov.ricciTensor_eq_sum_inner x b v w]
  have hcurv (z : TangentSpace I x) :
      D.curvatureTensor x z v w =
        cov.curvatureTensor x z v w +
          ((lam * TauCeti.Manifold.hessian I u x z v) • w +
            (lam * TauCeti.Manifold.hessian I u x z w) • v +
            (mu * inner ℝ w v) • cov G x z) -
          ((lam * TauCeti.Manifold.hessian I u x v z) • w +
            (lam * TauCeti.Manifold.hessian I u x v w) • z +
            (mu * inner ℝ w z) • cov G x v) +
          (affineOneForm I lam mu u x (affineOneForm I lam mu u x w v) z -
            affineOneForm I lam mu u x (affineOneForm I lam mu u x w z) v) := by
    obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
    obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
    have hA {U : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) :
        MDiffAt (T% (fun y ↦ affineOneForm I lam mu u y (Z y) (U y))) x := by
      have h1 : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ lam * inner ℝ (G y) (U y)) :=
        contMDiff_const.mul (ContMDiff.inner_bundle (IB := I) (F := E)
          (E := fun y : M ↦ TangentSpace I y) (b := id) hG hU)
      have h2 : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ lam * inner ℝ (G y) (Z y)) :=
        contMDiff_const.mul (ContMDiff.inner_bundle (IB := I) (F := E)
          (E := fun y : M ↦ TangentSpace I y) (b := id) hG hZ)
      have h3 : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ mu * inner ℝ (Z y) (U y)) :=
        contMDiff_const.mul (ContMDiff.inner_bundle (IB := I) (F := E)
          (E := fun y : M ↦ TangentSpace I y) (b := id) hZ hU)
      exact ((((h1.smul_section hZ).add_section (h2.smul_section hU)).add_section
        (h3.smul_section hG)).congr fun y ↦ by
          change TotalSpace.mk' E y _ = TotalSpace.mk' E y _
          congr 1
          simp only [affineOneForm_apply, TauCeti.Manifold.inner_mgradient, G, Pi.add_apply]
          rfl).mdifferentiableAt (by simp)
    have hXZ : MDiffAt (T% (fun y ↦ cov Z y (X y))) x :=
      (cov.contMDiff_apply hX (by simpa using hZ)).mdifferentiableAt (by simp)
    have hYZ : MDiffAt (T% (fun y ↦ cov Z y (Y y))) x :=
      (cov.contMDiff_apply hY (by simpa using hZ)).mdifferentiableAt (by simp)
    rw [D.curvatureTensor_apply x hX hY hZ, cov.curvatureTensor_apply x hX hY hZ]
    dsimp only [D]
    rw [affineConnection_def, curvatureOperator_addOneForm_of_torsion_eq_zero cov
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I)
      (affineOneForm I lam mu u) (hX.mdifferentiableAt (by simp))
      (hY.mdifferentiableAt (by simp)) hXZ hYZ (hA hX) (hA hY),
      leviCivitaConnection_affineOneForm I M lam mu hu hY hZ x,
      leviCivitaConnection_affineOneForm I M lam mu hu hX hZ x]
  have hsum_inner (a c : TangentSpace I x) :
      ∑ i, inner ℝ (b i) a * inner ℝ (b i) c = inner ℝ a c := by
    simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner a c
  have hhess_symm (a c : TangentSpace I x) :
      TauCeti.Manifold.hessian I u x a c = TauCeti.Manifold.hessian I u x c a :=
    TauCeti.Manifold.hessian_symm x (hu.contMDiffAt.of_le (by simp)) a c
  have hsum_hess (a c : TangentSpace I x) :
      ∑ i, TauCeti.Manifold.hessian I u x (b i) a * inner ℝ (b i) c =
        TauCeti.Manifold.hessian I u x c a := by
    calc
      ∑ i, TauCeti.Manifold.hessian I u x (b i) a * inner ℝ (b i) c
        = ∑ i, inner ℝ (b i) (cov G x a) * inner ℝ (b i) c := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hhess_symm (b i) a, TauCeti.Manifold.hessian_def, real_inner_comm]
      _ = inner ℝ (cov G x a) c := hsum_inner _ _
      _ = TauCeti.Manifold.hessian I u x c a := by
          rw [hhess_symm c a, TauCeti.Manifold.hessian_def]
  have hdiv : ∑ i, inner ℝ (b i) (cov G x (b i)) = TauCeti.Manifold.laplaceBeltrami I u x := by
    rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian I u x b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.Manifold.hessian_def, real_inner_comm]
  have hq1 :
      ∑ i, inner ℝ (b i) (affineOneForm I lam mu u x (affineOneForm I lam mu u x w v) (b i)) =
        affineTau E lam mu * (2 * lam * mvfderiv I u x v * mvfderiv I u x w +
          mu * inner ℝ w v * ‖G x‖ ^ 2) := by
    set W := affineOneForm I lam mu u x w v
    have hstep (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        inner ℝ (b i) (affineOneForm I lam mu u x W (b i)) =
          lam * mvfderiv I u x (b i) * inner ℝ (b i) W +
            lam * mvfderiv I u x W * inner ℝ (b i) (b i) +
            mu * inner ℝ W (b i) * inner ℝ (b i) (G x) := by
      dsimp only [G]
      simp only [affineOneForm_apply, inner_add_right, real_inner_smul_right,
        real_inner_comm (TauCeti.Manifold.mgradient I u x) (b i), mul_assoc]
    simp_rw [hstep, Finset.sum_add_distrib, b.inner_eq_one, mul_one]
    have hcard :
        (∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)), lam * mvfderiv I u x W) =
          (Module.finrank ℝ E : ℝ) * (lam * mvfderiv I u x W) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        TauCeti.finrank_tangentSpace]
    have hs1 : ∑ i, lam * mvfderiv I u x (b i) * inner ℝ (b i) W =
        lam * inner ℝ (G x) W := by
      have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
          lam * mvfderiv I u x (b i) * inner ℝ (b i) W =
            lam * (inner ℝ (b i) (G x) * inner ℝ (b i) W) := by
        dsimp only [G]
        rw [← TauCeti.Manifold.inner_mgradient,
          real_inner_comm (TauCeti.Manifold.mgradient I u x) (b i)]
        ring
      simp_rw [hterm, ← Finset.mul_sum, hsum_inner]
    have hs2 : ∑ i, mu * inner ℝ W (b i) * inner ℝ (b i) (G x) =
        mu * inner ℝ (G x) W := by
      have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
          mu * inner ℝ W (b i) * inner ℝ (b i) (G x) =
            mu * (inner ℝ (b i) (G x) * inner ℝ (b i) W) := by
        rw [real_inner_comm W (b i)]
        ring
      simp_rw [hterm, ← Finset.mul_sum, hsum_inner]
    rw [hcard, hs1, hs2]
    have hGW : inner ℝ (G x) W =
        2 * lam * mvfderiv I u x v * mvfderiv I u x w +
          mu * inner ℝ w v * ‖G x‖ ^ 2 := by
      dsimp only [W, G]
      simp only [affineOneForm_apply, inner_add_right, real_inner_smul_right,
        TauCeti.Manifold.inner_mgradient, real_inner_self_eq_norm_sq]
      ring
    rw [show mvfderiv I u x W = inner ℝ (G x) W from
      (TauCeti.Manifold.inner_mgradient (f := u) (x := x) W).symm, hGW, affineTau_def]
    ring
  have hq2 :
      ∑ i, inner ℝ (b i) (affineOneForm I lam mu u x (affineOneForm I lam mu u x w (b i)) v) =
        lam * affineTau E lam mu * mvfderiv I u x v * mvfderiv I u x w +
          lam * (2 * lam * mvfderiv I u x v * mvfderiv I u x w +
            mu * inner ℝ w v * ‖G x‖ ^ 2) +
          mu * (lam * ‖G x‖ ^ 2 * inner ℝ w v +
            (lam + mu) * mvfderiv I u x v * mvfderiv I u x w) := by
    have hstep (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        inner ℝ (b i) (affineOneForm I lam mu u x (affineOneForm I lam mu u x w (b i)) v) =
          lam * mvfderiv I u x v * inner ℝ (b i) (affineOneForm I lam mu u x w (b i)) +
            lam * inner ℝ (G x) (affineOneForm I lam mu u x w (b i)) * inner ℝ (b i) v +
            mu * inner ℝ (affineOneForm I lam mu u x w (b i)) v * inner ℝ (b i) (G x) := by
      dsimp only [G]
      simp only [affineOneForm_apply, inner_add_right, real_inner_smul_right,
        ← TauCeti.Manifold.inner_mgradient,
        real_inner_comm (TauCeti.Manifold.mgradient I u x) (b i), mul_assoc]
    simp_rw [hstep, Finset.sum_add_distrib]
    have ha :
        ∑ i, lam * mvfderiv I u x v * inner ℝ (b i) (affineOneForm I lam mu u x w (b i)) =
          lam * affineTau E lam mu * mvfderiv I u x v * mvfderiv I u x w := by
      rw [← Finset.mul_sum]
      have htr : ∑ i, inner ℝ (b i) (affineOneForm I lam mu u x w (b i)) =
          affineTau E lam mu * mvfderiv I u x w := by
        have hstepi (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
            inner ℝ (b i) (affineOneForm I lam mu u x w (b i)) =
              lam * inner ℝ (b i) (G x) * inner ℝ (b i) w +
                lam * mvfderiv I u x w * inner ℝ (b i) (b i) +
                mu * inner ℝ (b i) w * inner ℝ (b i) (G x) := by
          dsimp only [G]
          simp only [affineOneForm_apply, inner_add_right, real_inner_smul_right,
            ← TauCeti.Manifold.inner_mgradient,
            real_inner_comm (TauCeti.Manifold.mgradient I u x) (b i),
            real_inner_comm w (b i), mul_assoc]
        simp_rw [hstepi, Finset.sum_add_distrib, b.inner_eq_one, mul_one, mul_assoc,
          ← Finset.mul_sum, hsum_inner]
        have hcard_sum :
            (∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)), mvfderiv I u x w) =
              (Module.finrank ℝ E : ℝ) * mvfderiv I u x w := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            TauCeti.finrank_tangentSpace]
        rw [hcard_sum]
        dsimp only [G]
        rw [real_inner_comm (TauCeti.Manifold.mgradient I u x) w,
          TauCeti.Manifold.inner_mgradient, affineTau_def]
        ring
      rw [htr]
      ring
    have hb :
        ∑ i, lam * inner ℝ (G x) (affineOneForm I lam mu u x w (b i)) * inner ℝ (b i) v =
          lam * (2 * lam * mvfderiv I u x v * mvfderiv I u x w +
            mu * inner ℝ w v * ‖G x‖ ^ 2) := by
      have hrow (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
          lam * inner ℝ (G x) (affineOneForm I lam mu u x w (b i)) * inner ℝ (b i) v =
            lam * (lam * inner ℝ (G x) (b i) * inner ℝ (G x) w * inner ℝ (b i) v +
              lam * mvfderiv I u x w * inner ℝ (b i) (G x) * inner ℝ (b i) v +
              mu * ‖G x‖ ^ 2 * inner ℝ (b i) w * inner ℝ (b i) v) := by
        dsimp only [G]
        simp only [affineOneForm_apply, inner_add_right, real_inner_smul_right,
          ← TauCeti.Manifold.inner_mgradient, real_inner_self_eq_norm_sq,
          real_inner_comm (TauCeti.Manifold.mgradient I u x) (b i), real_inner_comm w (b i)]
        ring
      simp_rw [hrow, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hbt1 : ∑ i, lam * inner ℝ (G x) (b i) * inner ℝ (G x) w * inner ℝ (b i) v =
          lam * mvfderiv I u x w * mvfderiv I u x v := by
        have (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
            lam * inner ℝ (G x) (b i) * inner ℝ (G x) w * inner ℝ (b i) v =
              lam * inner ℝ (G x) w * (inner ℝ (b i) (G x) * inner ℝ (b i) v) := by
          rw [real_inner_comm (G x) (b i)]; ring
        simp_rw [this, ← Finset.mul_sum, hsum_inner]
        dsimp only [G]
        rw [TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient]
      have hbt2 : ∑ i, lam * mvfderiv I u x w * inner ℝ (b i) (G x) * inner ℝ (b i) v =
          lam * mvfderiv I u x w * mvfderiv I u x v := by
        simp_rw [mul_assoc, ← Finset.mul_sum, hsum_inner]
        dsimp only [G]
        rw [TauCeti.Manifold.inner_mgradient]
      have hbt3 : ∑ i, mu * ‖G x‖ ^ 2 * inner ℝ (b i) w * inner ℝ (b i) v =
          mu * inner ℝ w v * ‖G x‖ ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, hsum_inner]
        ring
      rw [hbt1, hbt2, hbt3]
      ring
    have hc :
        ∑ i, mu * inner ℝ (affineOneForm I lam mu u x w (b i)) v * inner ℝ (b i) (G x) =
          mu * (lam * ‖G x‖ ^ 2 * inner ℝ w v +
            (lam + mu) * mvfderiv I u x v * mvfderiv I u x w) := by
      have hrow (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
          mu * inner ℝ (affineOneForm I lam mu u x w (b i)) v * inner ℝ (b i) (G x) =
            mu * (lam * inner ℝ (b i) (G x) * inner ℝ w v * inner ℝ (b i) (G x) +
              lam * mvfderiv I u x w * inner ℝ (b i) v * inner ℝ (b i) (G x) +
              mu * inner ℝ (b i) w * mvfderiv I u x v * inner ℝ (b i) (G x)) := by
        dsimp only [G]
        simp only [affineOneForm_apply, inner_add_left, real_inner_smul_left,
          ← TauCeti.Manifold.inner_mgradient,
          real_inner_comm (TauCeti.Manifold.mgradient I u x) (b i),
          real_inner_comm w (b i)]
        ring
      simp_rw [hrow, ← Finset.mul_sum, Finset.sum_add_distrib]
      have ht1 : ∑ i, lam * inner ℝ (b i) (G x) * inner ℝ w v * inner ℝ (b i) (G x) =
          lam * inner ℝ w v * ‖G x‖ ^ 2 := by
        have (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
            lam * inner ℝ (b i) (G x) * inner ℝ w v * inner ℝ (b i) (G x) =
              lam * inner ℝ w v * (inner ℝ (b i) (G x) * inner ℝ (b i) (G x)) := by ring
        simp_rw [this, ← Finset.mul_sum, hsum_inner, real_inner_self_eq_norm_sq]
      have ht2 : ∑ i, lam * mvfderiv I u x w * inner ℝ (b i) v * inner ℝ (b i) (G x) =
          lam * mvfderiv I u x w * mvfderiv I u x v := by
        simp_rw [mul_assoc, ← Finset.mul_sum, hsum_inner]
        dsimp only [G]
        rw [real_inner_comm, TauCeti.Manifold.inner_mgradient]
      have ht3 : ∑ i, mu * inner ℝ (b i) w * mvfderiv I u x v * inner ℝ (b i) (G x) =
          mu * mvfderiv I u x v * mvfderiv I u x w := by
        have (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
            mu * inner ℝ (b i) w * mvfderiv I u x v * inner ℝ (b i) (G x) =
              mu * mvfderiv I u x v * (inner ℝ (b i) w * inner ℝ (b i) (G x)) := by ring
        simp_rw [this, ← Finset.mul_sum, hsum_inner]
        dsimp only [G]
        rw [real_inner_comm, TauCeti.Manifold.inner_mgradient]
      rw [ht1, ht2, ht3]
      ring
    rw [ha, hb, hc]
  simp only [hcurv, inner_add_right, inner_sub_right, real_inner_smul_right,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, b.inner_eq_one, mul_one]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    TauCeti.finrank_tangentSpace]
  have h1 :
      ∑ i, lam * TauCeti.Manifold.hessian I u x (b i) v * inner ℝ (b i) w =
        lam * TauCeti.Manifold.hessian I u x v w := by
    simp_rw [mul_assoc, ← Finset.mul_sum, hsum_hess, hhess_symm w v]
  have h2 :
      ∑ i, lam * TauCeti.Manifold.hessian I u x (b i) w * inner ℝ (b i) v =
        lam * TauCeti.Manifold.hessian I u x v w := by
    simp_rw [mul_assoc, ← Finset.mul_sum, hsum_hess]
  have h3 :
      ∑ i, mu * inner ℝ w v * inner ℝ (b i) (cov G x (b i)) =
        mu * inner ℝ w v * TauCeti.Manifold.laplaceBeltrami I u x := by
    simp_rw [← Finset.mul_sum, hdiv]
  have h4 :
      ∑ i, lam * TauCeti.Manifold.hessian I u x v (b i) * inner ℝ (b i) w =
        lam * TauCeti.Manifold.hessian I u x v w := by
    have hstep (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        lam * TauCeti.Manifold.hessian I u x v (b i) * inner ℝ (b i) w =
          lam * (TauCeti.Manifold.hessian I u x (b i) v * inner ℝ (b i) w) := by
      rw [hhess_symm v (b i)]; ring
    simp_rw [hstep, ← Finset.mul_sum, hsum_hess, hhess_symm w v]
  have h5 :
      ∑ i, mu * inner ℝ w (b i) * inner ℝ (b i) (cov G x v) =
        mu * TauCeti.Manifold.hessian I u x v w := by
    have hstep (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        mu * inner ℝ w (b i) * inner ℝ (b i) (cov G x v) =
          mu * (inner ℝ (b i) w * inner ℝ (b i) (cov G x v)) := by
      rw [real_inner_comm w (b i)]; ring
    simp_rw [hstep]
    rw [← Finset.mul_sum, hsum_inner, real_inner_comm, ← TauCeti.Manifold.hessian_def]
  rw [h1, h2, h3, h4, h5, hq1, hq2, affineTau_def]
  simp only [real_inner_comm w v]
  ring

end AffineRicci

end Papers.arxiv_2402_01101

end
