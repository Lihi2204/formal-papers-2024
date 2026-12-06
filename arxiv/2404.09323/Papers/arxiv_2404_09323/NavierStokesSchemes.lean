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

public import Papers.arxiv_2404_09323.NavierStokesForms
public import Papers.arxiv_2404_09323.WeightedSVD

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Navier–Stokes Discrete Assimilation Schemes and `H¹` Gram Matrix Bridge

Formalization of the discrete mixed and divergence-free Navier–Stokes forward/adjoint trajectories,
pressure equivalence/uniqueness, discrete objective gradient (`\label{NSeqnfor}`,
`\label{NSeqnfordv}`, `\label{NSeqnback}`, `\label{NSApp}`, `\label{NSeqngradient}`), and the
`H¹(Ω)` Gram matrix / snapshot Hilbert–Schmidt isometry (`\label{thm2}`, Remark 8) from
Section 4.2.2 (`\label{NGD}`) of Xuejian Li, John R. Singler, and Xiaoming He, "Incremental data
compression for PDE-constrained optimization with a data assimilation application"
(`arXiv:2404.09323`).

## Main declarations

* `Papers.arxiv_2404_09323.NavierStokesPDE.VelocityL2`,
  `IsNSForwardMixedTrajectory`, `IsNSForwardDivFreeTrajectory`,
  `isNSForwardDivFreeTrajectory_iff_exists_mixed`,
  `IsNSAdjointMixedTrajectory`, `IsNSAdjointDivFreeTrajectory`,
  `isNSAdjointDivFreeTrajectory_iff_exists_mixed`,
  `eq_of_isNSAdjointMixedTrajectory_infSup`,
  `discreteNSGrad`, `discreteNSGrad_sub_discreteNSGrad`.
* `Papers.arxiv_2404_09323.NavierStokesPDE.inner_sobolevH10Vec_eq`,
  `h1GramMatrix`, `posDef_h1GramMatrix`, `feExpand`, `norm_feExpand_h1_eq`,
  `h1ScaledSnapshotMatrix`, `sq_hilbertSchmidtNorm_h1ScaledSnapshotMatrix_sub`.

## Source correspondence

Section 4.2.2 (`\label{NGD}`) of `sn-article.tex`:
* `\label{NSeqnfor}`, `\label{NSeqnfordv}`: `IsNSForwardMixedTrajectory`,
  `IsNSForwardDivFreeTrajectory`, `isNSForwardDivFreeTrajectory_iff_exists_mixed`.
* `\label{NSeqnback}`, `\label{NSApp}`, `\label{NSeqngradient}`: `IsNSAdjointMixedTrajectory`,
  `IsNSAdjointDivFreeTrajectory`, `isNSAdjointDivFreeTrajectory_iff_exists_mixed`,
  `eq_of_isNSAdjointMixedTrajectory_infSup`, `discreteNSGrad`, `discreteNSGrad_sub_discreteNSGrad`.
* `\label{thm2}`, Remark 8: `inner_sobolevH10Vec_eq`, `h1GramMatrix`, `posDef_h1GramMatrix`,
  `feExpand`, `norm_feExpand_h1_eq`, `h1ScaledSnapshotMatrix`,
  `sq_hilbertSchmidtNorm_h1ScaledSnapshotMatrix_sub`.

## Formalization notes

* Forward and adjoint schemes use `TauCeti.PDE.temamTrilinearForm` (the standard Temam
  skew-symmetric convective form, agreeing with the printed form `b(u, w, v) = ((u · ∇) w, v)` on
  weakly divergence-free fields) so that skew-symmetry `b(·, v, v) = 0` holds unconditionally on
  `V_h^{div} ⊂ H¹₀(Ω)`.
-/

@[expose] public section

noncomputable section

open Bornology MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_09323.NavierStokesPDE

open TauCeti TauCeti.PDE

/-- Local `NormedAddCommGroup` instance on `W1p0 volume Ω 2` at priority 500. -/
local instance (priority := 500) instW1p0NACG {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    NormedAddCommGroup ↥(W1p0 volume Ω 2) := W1p0.instNormedAddCommGroup

/-- Local `InnerProductSpace ℝ` instance on `W1p0 volume Ω 2` at priority 500. -/
local instance (priority := 500) instW1p0IPS {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    InnerProductSpace ℝ ↥(W1p0 volume Ω 2) := W1p0.instInnerProductSpace

section PrivateHelpers

private def valLM {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SobolevH10Vec Ω →ₗ[ℝ]
      PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  (sobolevH10VecValueL (Ω := Ω)).toLinearMap

private def gradLM {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SobolevH10Vec Ω →ₗ[ℝ]
      PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :=
  (sobolevH10VecGradL (Ω := Ω)).toLinearMap

private def divLM {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SobolevH10Vec Ω →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (sobolevDivH10L (Ω := Ω)).toLinearMap

private lemma valLM_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevH10Vec Ω) : valLM Ω u = sobolevH10VecValueL u := rfl

private lemma divLM_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevH10Vec Ω) : divLM Ω u = sobolevDivH10L u := rfl

private lemma exists_dual_repr_of_vanishes_finDim {Q V : Type*}
    [AddCommGroup Q] [Module ℝ Q] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : Q →ₗ[ℝ] Module.Dual ℝ V) (ℓ : Module.Dual ℝ V)
    (hℓ : ∀ v : V, (∀ q : Q, B q v = 0) → ℓ v = 0) :
    ∃ q : Q, B q = ℓ := by
  let W : Submodule ℝ (Module.Dual ℝ V) := LinearMap.range B
  have hW_coann : W.dualCoannihilator ≤ LinearMap.ker ℓ := by
    intro v hv; rw [Submodule.mem_dualCoannihilator] at hv; rw [LinearMap.mem_ker]
    exact hℓ v fun q ↦ hv (B q) ⟨q, rfl⟩
  have hℓ_mem : ℓ ∈ W := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), Submodule.mem_dualAnnihilator]
    exact fun v hv ↦ by simpa [LinearMap.mem_ker] using hW_coann hv
  exact hℓ_mem

private lemma inner_sum_eq_self_add_of_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    (f₁ : H →ₗ[ℝ] V₁) (f₂ : H →ₗ[ℝ] V₂)
    (hsq : ∀ w : H, ‖w‖ ^ 2 = ‖f₁ w‖ ^ 2 + ‖f₂ w‖ ^ 2) (u v : H) :
    ⟪u, v⟫_ℝ = ⟪f₁ u, f₁ v⟫_ℝ + ⟪f₂ u, f₂ v⟫_ℝ := by
  have hadd := hsq (u + v)
  have hsub := hsq (u - v)
  simp only [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real] at hadd hsub
  linarith

private lemma eq_of_add_zero_eq {a b c : ℝ} (h : a + b = c) (hb : b = 0) : a = c := by
  rwa [hb, add_zero] at h

private lemma eq_add_of_sub_eq {a b c : ℝ} (h : b = c - a) : a + b = c := by linarith

private lemma sub_add3_eq_zero {a₁ a₂ a₃ r : ℝ} (h : a₁ + a₂ + a₃ = r) :
    r - (a₁ + a₂ + a₃) = 0 := by linarith

private lemma sub_add4_eq_zero_left {a₁ a₂ a₃ a₄ r : ℝ} (h : a₁ + a₂ + a₃ + a₄ = r) :
    r - (a₁ + a₂ + a₃ + a₄) = 0 := by linarith

private lemma eq_sub_add4_left {a₁ a₂ a₃ a₄ b r : ℝ} (h : b = r - (a₁ + a₂ + a₃ + a₄)) :
    a₁ + a₂ + a₃ + a₄ + b = r := by linarith

private lemma sub_eq_zero_of_add_eq {s x y r : ℝ} (h1 : s + x = r) (h2 : s + y = r) :
    x - y = 0 := by linarith

private lemma neg_add_sub_neg_add {E : Type*} [AddCommGroup E] (x y z : E) :
    (-x + z) - (-y + z) = y - x := by abel

end PrivateHelpers

/-! ### Section 1: Discrete Forward/Adjoint Navier–Stokes Trajectories and Gradient -/

section DiscreteSchemes
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma exists_pressure_of_vanishes_on_divFree
    (V_h : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ V_h]
    (Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (ℓ : V_h →ₗ[ℝ] ℝ)
    (hℓ : ∀ v : V_h, (∀ q ∈ Q_h,
      ⟪(q : l2ZeroMeanSubmodule Ω).1, divLM Ω (v : SobolevH10Vec Ω)⟫_ℝ = 0) → ℓ v = 0) :
    ∃ q : Q_h, ∀ v : V_h,
      ⟪((q : l2ZeroMeanSubmodule Ω).1), divLM Ω (v : SobolevH10Vec Ω)⟫_ℝ = ℓ v :=
  let B : Q_h →ₗ[ℝ] Module.Dual ℝ V_h :=
    { toFun := fun q ↦ (innerₗ _ (q : l2ZeroMeanSubmodule Ω).1).comp ((divLM Ω).comp V_h.subtype)
      map_add' := fun q₁ q₂ ↦ LinearMap.ext fun _ ↦
        inner_add_left (q₁ : l2ZeroMeanSubmodule Ω).1 (q₂ : l2ZeroMeanSubmodule Ω).1 _
      map_smul' := fun c q ↦ LinearMap.ext fun _ ↦
        real_inner_smul_left (q : l2ZeroMeanSubmodule Ω).1 _ c }
  (exists_dual_repr_of_vanishes_finDim B ℓ fun v hv ↦
    hℓ v fun q hq ↦ hv ⟨q, hq⟩).elim fun q hq ↦ ⟨q, fun v ↦ DFunLike.congr_fun hq v⟩

/-- Vector-valued `L²(Ω; ℝ^d)` space for velocities and data-assimilation observations. -/
abbrev VelocityL2 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))

/-- Mixed backward Euler finite-element Navier–Stokes forward trajectory (`\label{NSeqnfor}`). -/
def IsNSForwardMixedTrajectory (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (V_h : Submodule ℝ (SobolevH10Vec Ω))
    (Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (ν τ : ℝ) {n : ℕ} (u₀ : V_h)
    (f : Fin n → StrongDual ℝ (SobolevH10Vec Ω)) (u : Fin (n + 1) → V_h) (p : Fin n → Q_h) :
    Prop :=
  u 0 = u₀ ∧ (∀ j : Fin n, (u j.succ : SobolevH10Vec Ω) ∈ divFreeFESubspace V_h Q_h) ∧
    ∀ j : Fin n, ∀ v ∈ V_h,
      (1 / τ) * ⟪sobolevH10VecValueL
          ((u j.succ : SobolevH10Vec Ω) - (u j.castSucc : SobolevH10Vec Ω)),
          sobolevH10VecValueL v⟫_ℝ +
        nsViscousForm Ω ν (u j.succ : SobolevH10Vec Ω) v +
        temamTrilinearForm hb hd1 hd3 (u j.succ : SobolevH10Vec Ω) (u j.succ : SobolevH10Vec Ω) v +
        ⟪(p j : l2ZeroMeanSubmodule Ω).1, sobolevDivH10L v⟫_ℝ = f j v

@[simp, grind =]
theorem isNSForwardMixedTrajectory_iff (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (V_h : Submodule ℝ (SobolevH10Vec Ω))
    (Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (ν τ : ℝ) {n : ℕ} (u₀ : V_h)
    (f : Fin n → StrongDual ℝ (SobolevH10Vec Ω)) (u : Fin (n + 1) → V_h) (p : Fin n → Q_h) :
    IsNSForwardMixedTrajectory hb hd1 hd3 V_h Q_h ν τ u₀ f u p ↔
      u 0 = u₀ ∧ (∀ j : Fin n, (u j.succ : SobolevH10Vec Ω) ∈ divFreeFESubspace V_h Q_h) ∧
        ∀ j : Fin n, ∀ v ∈ V_h,
          (1 / τ) * ⟪sobolevH10VecValueL
              ((u j.succ : SobolevH10Vec Ω) - (u j.castSucc : SobolevH10Vec Ω)),
              sobolevH10VecValueL v⟫_ℝ + nsViscousForm Ω ν (u j.succ : SobolevH10Vec Ω) v +
            temamTrilinearForm hb hd1 hd3 (u j.succ : SobolevH10Vec Ω)
              (u j.succ : SobolevH10Vec Ω) v +
            ⟪(p j : l2ZeroMeanSubmodule Ω).1, sobolevDivH10L v⟫_ℝ = f j v := Iff.rfl

/-- Discretely divergence-free backward Euler Navier–Stokes forward trajectory
(`\label{NSeqnfordv}`). -/
def IsNSForwardDivFreeTrajectory (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (V_h : Submodule ℝ (SobolevH10Vec Ω))
    (Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (ν τ : ℝ) {n : ℕ} (u₀ : V_h)
    (f : Fin n → StrongDual ℝ (SobolevH10Vec Ω)) (u : Fin (n + 1) → V_h) : Prop :=
  u 0 = u₀ ∧ (∀ j : Fin n, (u j.succ : SobolevH10Vec Ω) ∈ divFreeFESubspace V_h Q_h) ∧
    ∀ j : Fin n, ∀ v ∈ divFreeFESubspace V_h Q_h,
      (1 / τ) * ⟪sobolevH10VecValueL
          ((u j.succ : SobolevH10Vec Ω) - (u j.castSucc : SobolevH10Vec Ω)),
          sobolevH10VecValueL v⟫_ℝ +
        nsViscousForm Ω ν (u j.succ : SobolevH10Vec Ω) v +
        temamTrilinearForm hb hd1 hd3 (u j.succ : SobolevH10Vec Ω) (u j.succ : SobolevH10Vec Ω) v =
        f j v

@[simp, grind =]
theorem isNSForwardDivFreeTrajectory_iff (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (V_h : Submodule ℝ (SobolevH10Vec Ω))
    (Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (ν τ : ℝ) {n : ℕ} (u₀ : V_h)
    (f : Fin n → StrongDual ℝ (SobolevH10Vec Ω)) (u : Fin (n + 1) → V_h) :
    IsNSForwardDivFreeTrajectory hb hd1 hd3 V_h Q_h ν τ u₀ f u ↔
      u 0 = u₀ ∧ (∀ j : Fin n, (u j.succ : SobolevH10Vec Ω) ∈ divFreeFESubspace V_h Q_h) ∧
        ∀ j : Fin n, ∀ v ∈ divFreeFESubspace V_h Q_h,
          (1 / τ) * ⟪sobolevH10VecValueL
              ((u j.succ : SobolevH10Vec Ω) - (u j.castSucc : SobolevH10Vec Ω)),
              sobolevH10VecValueL v⟫_ℝ + nsViscousForm Ω ν (u j.succ : SobolevH10Vec Ω) v +
            temamTrilinearForm hb hd1 hd3 (u j.succ : SobolevH10Vec Ω)
              (u j.succ : SobolevH10Vec Ω) v = f j v := Iff.rfl

/-- Every mixed forward trajectory solves the `V_h^{div}` forward system. -/
theorem IsNSForwardMixedTrajectory.to_divFree
    {hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))} {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {V_h : Submodule ℝ (SobolevH10Vec Ω)} {Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {ν τ : ℝ} {n : ℕ} {u₀ : V_h} {f : Fin n → StrongDual ℝ (SobolevH10Vec Ω)}
    {u : Fin (n + 1) → V_h} {p : Fin n → Q_h}
    (h : IsNSForwardMixedTrajectory hb hd1 hd3 V_h Q_h ν τ u₀ f u p) :
    IsNSForwardDivFreeTrajectory hb hd1 hd3 V_h Q_h ν τ u₀ f u := by
  refine ⟨h.1, h.2.1, fun j v hv ↦ ?_⟩
  have hmem := (mem_divFreeFESubspace_iff V_h Q_h v).mp hv
  exact eq_of_add_zero_eq (h.2.2 j v hmem.1) (hmem.2 (p j).1 (p j).2)

/-- On finite-dimensional `V_h`, `IsNSForwardDivFreeTrajectory` is equivalent to the existence of
a pressure trajectory solving `IsNSForwardMixedTrajectory`. -/
theorem isNSForwardDivFreeTrajectory_iff_exists_mixed
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (V_h : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ V_h]
    (Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (ν τ : ℝ) {n : ℕ} (u₀ : V_h)
    (f : Fin n → StrongDual ℝ (SobolevH10Vec Ω)) (u : Fin (n + 1) → V_h) :
    IsNSForwardDivFreeTrajectory hb hd1 hd3 V_h Q_h ν τ u₀ f u ↔
      ∃ p : Fin n → Q_h, IsNSForwardMixedTrajectory hb hd1 hd3 V_h Q_h ν τ u₀ f u p := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hp⟩ ↦ hp.to_divFree⟩
  have hstep (j : Fin n) : ∃ q : Q_h, ∀ v : V_h,
      ⟪(q : l2ZeroMeanSubmodule Ω).1, divLM Ω (v : SobolevH10Vec Ω)⟫_ℝ =
        f j (v : SobolevH10Vec Ω) - ((1 / τ) * ⟪valLM Ω
            ((u j.succ : SobolevH10Vec Ω) - (u j.castSucc : SobolevH10Vec Ω)),
            valLM Ω (v : SobolevH10Vec Ω)⟫_ℝ +
          nsViscousForm Ω ν (u j.succ : SobolevH10Vec Ω) (v : SobolevH10Vec Ω) +
          temamTrilinearForm hb hd1 hd3 (u j.succ : SobolevH10Vec Ω)
            (u j.succ : SobolevH10Vec Ω) (v : SobolevH10Vec Ω)) := by
    let ℓ0 : SobolevH10Vec Ω →ₗ[ℝ] ℝ := (f j).toLinearMap -
      ((1 / τ) • ((innerₗ _ (valLM Ω
          ((u j.succ : SobolevH10Vec Ω) - (u j.castSucc : SobolevH10Vec Ω)))).comp
          (valLM Ω)) +
        nsViscousForm Ω ν (u j.succ : SobolevH10Vec Ω) +
        temamTrilinearForm hb hd1 hd3 (u j.succ : SobolevH10Vec Ω) (u j.succ : SobolevH10Vec Ω))
    have hℓ0_apply (w : SobolevH10Vec Ω) : ℓ0 w = f j w -
        ((1 / τ) * ⟪valLM Ω
            ((u j.succ : SobolevH10Vec Ω) - (u j.castSucc : SobolevH10Vec Ω)),
            valLM Ω w⟫_ℝ +
          nsViscousForm Ω ν (u j.succ : SobolevH10Vec Ω) w +
          temamTrilinearForm hb hd1 hd3 (u j.succ : SobolevH10Vec Ω)
            (u j.succ : SobolevH10Vec Ω) w) := rfl
    refine exists_pressure_of_vanishes_on_divFree V_h Q_h (ℓ0.comp V_h.subtype) fun v hvQ ↦ ?_
    have h0 : (1 / τ) * ⟪valLM Ω ((u j.succ : SobolevH10Vec Ω) - (u j.castSucc : SobolevH10Vec Ω)),
          valLM Ω (v : SobolevH10Vec Ω)⟫_ℝ +
        nsViscousForm Ω ν (u j.succ : SobolevH10Vec Ω) (v : SobolevH10Vec Ω) +
        temamTrilinearForm hb hd1 hd3 (u j.succ : SobolevH10Vec Ω) (u j.succ : SobolevH10Vec Ω)
          (v : SobolevH10Vec Ω) = f j (v : SobolevH10Vec Ω) :=
      h.2.2 j v ((mem_divFreeFESubspace_iff V_h Q_h v).mpr ⟨v.2, hvQ⟩)
    exact (hℓ0_apply v).trans (sub_add3_eq_zero h0)
  refine ⟨fun j ↦ (hstep j).choose, h.1, h.2.1, fun j v hv ↦ ?_⟩
  exact eq_add_of_sub_eq ((hstep j).choose_spec ⟨v, hv⟩)

/-- Mixed backward Euler Navier–Stokes adjoint trajectory (`\label{NSeqnback}` / `\label{NSApp}`)
driven by forward data `uFwd : Fin n → SobolevH10Vec Ω` and target `uHat`. -/
def IsNSAdjointMixedTrajectory (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (V_h : Submodule ℝ (SobolevH10Vec Ω))
    (Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (ν τ : ℝ) {n : ℕ}
    (uFwd : Fin n → SobolevH10Vec Ω) (uHat : Fin n → VelocityL2 Ω)
    (uStar : Fin (n + 1) → V_h) (pStar : Fin n → Q_h) : Prop :=
  uStar (Fin.last n) = 0 ∧
    (∀ j : Fin n, (uStar j.castSucc : SobolevH10Vec Ω) ∈ divFreeFESubspace V_h Q_h) ∧
    ∀ j : Fin n, ∀ v ∈ V_h,
      (1 / τ) * ⟪sobolevH10VecValueL
          ((uStar j.castSucc : SobolevH10Vec Ω) - (uStar j.succ : SobolevH10Vec Ω)),
          sobolevH10VecValueL v⟫_ℝ +
        nsViscousForm Ω ν (uStar j.castSucc : SobolevH10Vec Ω) v +
        temamTrilinearForm hb hd1 hd3 v (uFwd j) (uStar j.castSucc : SobolevH10Vec Ω) +
        temamTrilinearForm hb hd1 hd3 (uFwd j) v (uStar j.castSucc : SobolevH10Vec Ω) +
        ⟪(pStar j : l2ZeroMeanSubmodule Ω).1, sobolevDivH10L v⟫_ℝ =
        ⟪uHat j - sobolevH10VecValueL (uFwd j), sobolevH10VecValueL v⟫_ℝ

@[simp, grind =]
theorem isNSAdjointMixedTrajectory_iff (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (V_h : Submodule ℝ (SobolevH10Vec Ω))
    (Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (ν τ : ℝ) {n : ℕ}
    (uFwd : Fin n → SobolevH10Vec Ω) (uHat : Fin n → VelocityL2 Ω)
    (uStar : Fin (n + 1) → V_h) (pStar : Fin n → Q_h) :
    IsNSAdjointMixedTrajectory hb hd1 hd3 V_h Q_h ν τ uFwd uHat uStar pStar ↔
      uStar (Fin.last n) = 0 ∧
        (∀ j : Fin n, (uStar j.castSucc : SobolevH10Vec Ω) ∈ divFreeFESubspace V_h Q_h) ∧
        ∀ j : Fin n, ∀ v ∈ V_h,
          (1 / τ) * ⟪sobolevH10VecValueL
              ((uStar j.castSucc : SobolevH10Vec Ω) - (uStar j.succ : SobolevH10Vec Ω)),
              sobolevH10VecValueL v⟫_ℝ + nsViscousForm Ω ν (uStar j.castSucc : SobolevH10Vec Ω) v +
            temamTrilinearForm hb hd1 hd3 v (uFwd j) (uStar j.castSucc : SobolevH10Vec Ω) +
            temamTrilinearForm hb hd1 hd3 (uFwd j) v (uStar j.castSucc : SobolevH10Vec Ω) +
            ⟪(pStar j : l2ZeroMeanSubmodule Ω).1, sobolevDivH10L v⟫_ℝ =
            ⟪uHat j - sobolevH10VecValueL (uFwd j), sobolevH10VecValueL v⟫_ℝ := Iff.rfl

/-- Discretely divergence-free backward Euler Navier–Stokes adjoint trajectory tested on
`V_h^{div}`. -/
def IsNSAdjointDivFreeTrajectory (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (V_h : Submodule ℝ (SobolevH10Vec Ω))
    (Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (ν τ : ℝ) {n : ℕ}
    (uFwd : Fin n → SobolevH10Vec Ω) (uHat : Fin n → VelocityL2 Ω)
    (uStar : Fin (n + 1) → V_h) : Prop :=
  uStar (Fin.last n) = 0 ∧
    (∀ j : Fin n, (uStar j.castSucc : SobolevH10Vec Ω) ∈ divFreeFESubspace V_h Q_h) ∧
    ∀ j : Fin n, ∀ v ∈ divFreeFESubspace V_h Q_h,
      (1 / τ) * ⟪sobolevH10VecValueL
          ((uStar j.castSucc : SobolevH10Vec Ω) - (uStar j.succ : SobolevH10Vec Ω)),
          sobolevH10VecValueL v⟫_ℝ +
        nsViscousForm Ω ν (uStar j.castSucc : SobolevH10Vec Ω) v +
        temamTrilinearForm hb hd1 hd3 v (uFwd j) (uStar j.castSucc : SobolevH10Vec Ω) +
        temamTrilinearForm hb hd1 hd3 (uFwd j) v (uStar j.castSucc : SobolevH10Vec Ω) =
        ⟪uHat j - sobolevH10VecValueL (uFwd j), sobolevH10VecValueL v⟫_ℝ

@[simp, grind =]
theorem isNSAdjointDivFreeTrajectory_iff (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (V_h : Submodule ℝ (SobolevH10Vec Ω))
    (Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (ν τ : ℝ) {n : ℕ}
    (uFwd : Fin n → SobolevH10Vec Ω) (uHat : Fin n → VelocityL2 Ω)
    (uStar : Fin (n + 1) → V_h) :
    IsNSAdjointDivFreeTrajectory hb hd1 hd3 V_h Q_h ν τ uFwd uHat uStar ↔
      uStar (Fin.last n) = 0 ∧
        (∀ j : Fin n, (uStar j.castSucc : SobolevH10Vec Ω) ∈ divFreeFESubspace V_h Q_h) ∧
        ∀ j : Fin n, ∀ v ∈ divFreeFESubspace V_h Q_h,
          (1 / τ) * ⟪sobolevH10VecValueL
              ((uStar j.castSucc : SobolevH10Vec Ω) - (uStar j.succ : SobolevH10Vec Ω)),
              sobolevH10VecValueL v⟫_ℝ + nsViscousForm Ω ν (uStar j.castSucc : SobolevH10Vec Ω) v +
            temamTrilinearForm hb hd1 hd3 v (uFwd j) (uStar j.castSucc : SobolevH10Vec Ω) +
            temamTrilinearForm hb hd1 hd3 (uFwd j) v (uStar j.castSucc : SobolevH10Vec Ω) =
            ⟪uHat j - sobolevH10VecValueL (uFwd j), sobolevH10VecValueL v⟫_ℝ := Iff.rfl

/-- Every mixed adjoint trajectory restricts to a `V_h^{div}` adjoint trajectory. -/
theorem IsNSAdjointMixedTrajectory.to_divFree
    {hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))} {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {V_h : Submodule ℝ (SobolevH10Vec Ω)} {Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {ν τ : ℝ} {n : ℕ} {uFwd : Fin n → SobolevH10Vec Ω} {uHat : Fin n → VelocityL2 Ω}
    {uStar : Fin (n + 1) → V_h} {pStar : Fin n → Q_h}
    (h : IsNSAdjointMixedTrajectory hb hd1 hd3 V_h Q_h ν τ uFwd uHat uStar pStar) :
    IsNSAdjointDivFreeTrajectory hb hd1 hd3 V_h Q_h ν τ uFwd uHat uStar := by
  refine ⟨h.1, h.2.1, fun j v hv ↦ ?_⟩
  have hmem := (mem_divFreeFESubspace_iff V_h Q_h v).mp hv
  exact eq_of_add_zero_eq (h.2.2 j v hmem.1) (hmem.2 (pStar j).1 (pStar j).2)

/-- On finite-dimensional `V_h`, `IsNSAdjointDivFreeTrajectory` is equivalent to the existence of
an adjoint pressure trajectory solving `IsNSAdjointMixedTrajectory`. -/
theorem isNSAdjointDivFreeTrajectory_iff_exists_mixed
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (V_h : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ V_h]
    (Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (ν τ : ℝ) {n : ℕ}
    (uFwd : Fin n → SobolevH10Vec Ω) (uHat : Fin n → VelocityL2 Ω)
    (uStar : Fin (n + 1) → V_h) :
    IsNSAdjointDivFreeTrajectory hb hd1 hd3 V_h Q_h ν τ uFwd uHat uStar ↔
      ∃ pStar : Fin n → Q_h,
        IsNSAdjointMixedTrajectory hb hd1 hd3 V_h Q_h ν τ uFwd uHat uStar pStar := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hp⟩ ↦ hp.to_divFree⟩
  have hstep (j : Fin n) : ∃ q : Q_h, ∀ v : V_h,
      ⟪(q : l2ZeroMeanSubmodule Ω).1, divLM Ω (v : SobolevH10Vec Ω)⟫_ℝ =
        ⟪uHat j - valLM Ω (uFwd j), valLM Ω (v : SobolevH10Vec Ω)⟫_ℝ -
          ((1 / τ) * ⟪valLM Ω
              ((uStar j.castSucc : SobolevH10Vec Ω) - (uStar j.succ : SobolevH10Vec Ω)),
              valLM Ω (v : SobolevH10Vec Ω)⟫_ℝ +
            nsViscousForm Ω ν (uStar j.castSucc : SobolevH10Vec Ω) (v : SobolevH10Vec Ω) +
            temamTrilinearForm hb hd1 hd3 (v : SobolevH10Vec Ω) (uFwd j)
              (uStar j.castSucc : SobolevH10Vec Ω) +
            temamTrilinearForm hb hd1 hd3 (uFwd j) (v : SobolevH10Vec Ω)
              (uStar j.castSucc : SobolevH10Vec Ω)) := by
    let tri1 : SobolevH10Vec Ω →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦
          temamTrilinearForm hb hd1 hd3 v (uFwd j) (uStar j.castSucc : SobolevH10Vec Ω)
        map_add' := fun v₁ v₂ ↦ by simp only [map_add, LinearMap.add_apply]
        map_smul' := fun c v ↦ by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] }
    let tri2 : SobolevH10Vec Ω →ₗ[ℝ] ℝ :=
      (temamTrilinearForm hb hd1 hd3 (uFwd j)).flip (uStar j.castSucc : SobolevH10Vec Ω)
    let ℓ0 : SobolevH10Vec Ω →ₗ[ℝ] ℝ :=
      ((innerₗ _ (uHat j - valLM Ω (uFwd j))).comp (valLM Ω)) -
      ((1 / τ) • ((innerₗ _ (valLM Ω
          ((uStar j.castSucc : SobolevH10Vec Ω) - (uStar j.succ : SobolevH10Vec Ω)))).comp
          (valLM Ω)) +
        nsViscousForm Ω ν (uStar j.castSucc : SobolevH10Vec Ω) + tri1 + tri2)
    have hℓ0_apply (w : SobolevH10Vec Ω) : ℓ0 w =
        ⟪uHat j - valLM Ω (uFwd j), valLM Ω w⟫_ℝ -
          ((1 / τ) * ⟪valLM Ω
              ((uStar j.castSucc : SobolevH10Vec Ω) - (uStar j.succ : SobolevH10Vec Ω)),
              valLM Ω w⟫_ℝ +
            nsViscousForm Ω ν (uStar j.castSucc : SobolevH10Vec Ω) w +
            temamTrilinearForm hb hd1 hd3 w (uFwd j) (uStar j.castSucc : SobolevH10Vec Ω) +
            temamTrilinearForm hb hd1 hd3 (uFwd j) w (uStar j.castSucc : SobolevH10Vec Ω)) :=
      rfl
    refine exists_pressure_of_vanishes_on_divFree V_h Q_h (ℓ0.comp V_h.subtype) fun v hvQ ↦ ?_
    exact (hℓ0_apply v).trans (sub_add4_eq_zero_left
      (h.2.2 j v ((mem_divFreeFESubspace_iff V_h Q_h v).mpr ⟨v.2, hvQ⟩)))
  refine ⟨fun j ↦ (hstep j).choose, h.1, h.2.1, fun j v hv ↦ ?_⟩
  exact eq_sub_add4_left ((hstep j).choose_spec ⟨v, hv⟩)

/-- Under discrete inf-sup non-degeneracy (`∀ q ∈ Q_h, (∀ v ∈ V_h, ⟪q, div v⟫ = 0) → q = 0`),
the adjoint pressure `pStar` in `IsNSAdjointMixedTrajectory` is uniquely determined by `uStar`. -/
theorem eq_of_isNSAdjointMixedTrajectory_infSup
    {hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))} {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {V_h : Submodule ℝ (SobolevH10Vec Ω)} {Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    (hInfSup : ∀ q ∈ Q_h,
      (∀ v ∈ V_h, ⟪(q : l2ZeroMeanSubmodule Ω).1, sobolevDivH10L v⟫_ℝ = 0) → q = 0)
    {ν τ : ℝ} {n : ℕ} {uFwd : Fin n → SobolevH10Vec Ω} {uHat : Fin n → VelocityL2 Ω}
    {uStar : Fin (n + 1) → V_h} {p₁ p₂ : Fin n → Q_h}
    (hp₁ : IsNSAdjointMixedTrajectory hb hd1 hd3 V_h Q_h ν τ uFwd uHat uStar p₁)
    (hp₂ : IsNSAdjointMixedTrajectory hb hd1 hd3 V_h Q_h ν τ uFwd uHat uStar p₂) :
    p₁ = p₂ := by
  funext j
  have hzero : ((p₁ j : l2ZeroMeanSubmodule Ω) - (p₂ j : l2ZeroMeanSubmodule Ω)) = 0 :=
    hInfSup _ (Q_h.sub_mem (p₁ j).2 (p₂ j).2) fun v hv ↦ by
      have h1 := hp₁.2.2 j v hv; have h2 := hp₂.2.2 j v hv
      rw [Submodule.coe_sub, inner_sub_left]
      exact sub_eq_zero_of_add_eq h1 h2
  exact Subtype.ext (sub_eq_zero.mp hzero)

/-- Discrete Navier–Stokes data-assimilation gradient `\nabla J(u_{0,h}) = -u_h^{*0} + γ u_{0,h}`
(`\label{NSeqngradient}`) represented in `L²(Ω; ℝ^d)`. -/
def discreteNSGrad (γ : ℝ) (u₀ : VelocityL2 Ω) (uStar0 : SobolevH10Vec Ω) : VelocityL2 Ω :=
  -sobolevH10VecValueL uStar0 + γ • u₀

theorem discreteNSGrad_def (γ : ℝ) (u₀ : VelocityL2 Ω) (uStar0 : SobolevH10Vec Ω) :
    discreteNSGrad γ u₀ uStar0 = -sobolevH10VecValueL uStar0 + γ • u₀ := rfl

/-- Difference of compressed and exact discrete gradients cancels the Tikhonov term `γ u₀`. -/
theorem discreteNSGrad_sub_discreteNSGrad (γ : ℝ) (u₀ : VelocityL2 Ω)
    (uStar0 uStarR0 : SobolevH10Vec Ω) :
    discreteNSGrad γ u₀ uStarR0 - discreteNSGrad γ u₀ uStar0 =
      sobolevH10VecValueL (uStar0 - uStarR0) := by
  rw [discreteNSGrad_def, discreteNSGrad_def]
  exact (neg_add_sub_neg_add _ _ _).trans
    (map_sub (sobolevH10VecValueL (Ω := Ω)) uStar0 uStarR0).symm

end DiscreteSchemes

/-! ### Section 2: `H¹(Ω)` Gram Matrix `M` and Snapshot Hilbert–Schmidt Bridge -/

section H1GramAndSnapshot
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Inner-product decomposition on `H¹₀(Ω; ℝ^d)`:
`⟪u, v⟫_{H¹} = ⟪u, v⟫_{L²} + ⟪∇u, ∇v⟫_{L²}` (Remark 8). -/
theorem inner_sobolevH10Vec_eq (u v : SobolevH10Vec Ω) :
    ⟪u, v⟫_ℝ =
      ⟪sobolevH10VecValueL u, sobolevH10VecValueL v⟫_ℝ +
        ⟪sobolevH10VecGradL u, sobolevH10VecGradL v⟫_ℝ :=
  inner_sum_eq_self_add_of_sq (valLM Ω) (gradLM Ω) norm_sobolevH10Vec_sq_eq u v

/-- The `H¹(Ω)` finite-element weight matrix `M` induced by a finite-element basis `φ`
(`M_{ij} = ⟪φ_i, φ_j⟫_{H¹(Ω)}`, Remark 8). -/
def h1GramMatrix {V_h : Submodule ℝ (SobolevH10Vec Ω)} {m : ℕ}
    (φ : Module.Basis (Fin m) ℝ V_h) : Matrix (Fin m) (Fin m) ℝ :=
  gramMatrix fun i ↦ (φ i : SobolevH10Vec Ω)

theorem h1GramMatrix_def {V_h : Submodule ℝ (SobolevH10Vec Ω)} {m : ℕ}
    (φ : Module.Basis (Fin m) ℝ V_h) :
    h1GramMatrix φ = gramMatrix fun i ↦ (φ i : SobolevH10Vec Ω) := rfl

@[simp, grind =]
theorem h1GramMatrix_apply {V_h : Submodule ℝ (SobolevH10Vec Ω)} {m : ℕ}
    (φ : Module.Basis (Fin m) ℝ V_h) (i j : Fin m) :
    h1GramMatrix φ i j =
      ⟪sobolevH10VecValueL (φ i : SobolevH10Vec Ω),
          sobolevH10VecValueL (φ j : SobolevH10Vec Ω)⟫_ℝ +
        ⟪sobolevH10VecGradL (φ i : SobolevH10Vec Ω),
          sobolevH10VecGradL (φ j : SobolevH10Vec Ω)⟫_ℝ :=
  (gramMatrix_apply (fun k ↦ (φ k : SobolevH10Vec Ω)) i j).trans
    (inner_sobolevH10Vec_eq (φ i : SobolevH10Vec Ω) (φ j : SobolevH10Vec Ω))

/-- The `H¹(Ω)` finite-element Gram matrix `h1GramMatrix φ` is positive definite. -/
theorem posDef_h1GramMatrix {V_h : Submodule ℝ (SobolevH10Vec Ω)} {m : ℕ}
    (φ : Module.Basis (Fin m) ℝ V_h) : (h1GramMatrix φ).PosDef :=
  posDef_gramMatrix (φ.linearIndependent.map' V_h.subtype (Submodule.ker_subtype V_h))

/-- Finite-element basis expansion `∑ i, c_i • φ_i` in `V_h`. -/
def feExpand {V_h : Submodule ℝ (SobolevH10Vec Ω)} {m : ℕ}
    (φ : Module.Basis (Fin m) ℝ V_h) (c : Fin m → ℝ) : V_h := ∑ i : Fin m, c i • φ i

theorem feExpand_def {V_h : Submodule ℝ (SobolevH10Vec Ω)} {m : ℕ}
    (φ : Module.Basis (Fin m) ℝ V_h) (c : Fin m → ℝ) :
    feExpand φ c = ∑ i : Fin m, c i • φ i := rfl

@[simp]
theorem feExpand_sub {V_h : Submodule ℝ (SobolevH10Vec Ω)} {m : ℕ}
    (φ : Module.Basis (Fin m) ℝ V_h) (c c' : Fin m → ℝ) :
    feExpand φ (c - c') = feExpand φ c - feExpand φ c' := by
  simp only [feExpand_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- Isometric correspondence between the `H¹(Ω)` norm on `V_h` and the `M`-weighted Euclidean
norm on coordinate vectors (`‖∑ c_i φ_i‖_{H¹} = ‖c‖_{ℝ^m_M}`). -/
private lemma abstract_inner_sum_eq_gram {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (ψ : Fin m → H) (hM_eq : M = gramMatrix ψ) (c c' : Fin m → ℝ) :
    ⟪∑ i : Fin m, c i • ψ i, ∑ j : Fin m, c' j • ψ j⟫_ℝ = c ⬝ᵥ M *ᵥ c' := by
  subst hM_eq
  rw [sum_inner]
  dsimp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, gramMatrix_apply]; ring

private lemma abstract_norm_sq_sum_eq_weighted {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : M.PosDef) (ψ : Fin m → H) (hM_eq : M = gramMatrix ψ) (c : Fin m → ℝ) :
    ‖∑ i : Fin m, c i • ψ i‖ ^ 2 =
      ‖(WeightedEuclidean.ofVec c : WeightedEuclidean M hM)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, abstract_inner_sum_eq_gram M ψ hM_eq c c,
    WeightedEuclidean.norm_sq_eq, WeightedEuclidean.toVec_ofVec]

/-- Isometric correspondence between the `H¹(Ω)` norm on `V_h` and the `M`-weighted Euclidean
norm on coordinate vectors (`‖∑ c_i φ_i‖_{H¹} = ‖c‖_{ℝ^m_M}`). -/
theorem norm_feExpand_h1_eq {V_h : Submodule ℝ (SobolevH10Vec Ω)} {m : ℕ}
    (φ : Module.Basis (Fin m) ℝ V_h) (c : Fin m → ℝ) :
    ‖(feExpand φ c : SobolevH10Vec Ω)‖ =
      ‖(WeightedEuclidean.ofVec c :
        WeightedEuclidean (h1GramMatrix φ) (posDef_h1GramMatrix φ))‖ := by
  have hsum : (feExpand φ c : SobolevH10Vec Ω) = ∑ i : Fin m, c i • (φ i : SobolevH10Vec Ω) :=
    map_sum V_h.subtype (fun i ↦ c i • φ i) Finset.univ
  have hsq : ‖(feExpand φ c : SobolevH10Vec Ω)‖ ^ 2 =
      ‖(WeightedEuclidean.ofVec c :
        WeightedEuclidean (h1GramMatrix φ) (posDef_h1GramMatrix φ))‖ ^ 2 :=
    (congrArg (fun x : SobolevH10Vec Ω ↦ ‖x‖ ^ 2) hsum).trans
      (abstract_norm_sq_sum_eq_weighted (h1GramMatrix φ) (posDef_h1GramMatrix φ)
        (fun i ↦ (φ i : SobolevH10Vec Ω)) rfl c)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Time-scaled snapshot matrix `U = [√τ v¹ ... √τ vⁿ] ∈ ℝ^{m × n}` (`\label{thm2}`). -/
def h1ScaledSnapshotMatrix {m n : ℕ} (τ : ℝ) (uVec : Fin n → Fin m → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.sqrt τ * uVec j i

theorem h1ScaledSnapshotMatrix_def {m n : ℕ} (τ : ℝ) (uVec : Fin n → Fin m → ℝ) :
    h1ScaledSnapshotMatrix τ uVec = Matrix.of fun i j ↦ Real.sqrt τ * uVec j i := rfl

/-- Exact Hilbert–Schmidt bridge: for `0 ≤ τ`,
`∑ j, τ ‖feExpand φ (uVec j) - feExpand φ (uApproxVec j)‖_{H¹}² = ‖U - \widetilde{U}‖_HS²`. -/
theorem sq_hilbertSchmidtNorm_h1ScaledSnapshotMatrix_sub
    {V_h : Submodule ℝ (SobolevH10Vec Ω)} {m n : ℕ} (φ : Module.Basis (Fin m) ℝ V_h)
    {τ : ℝ} (hτ : 0 ≤ τ) (uVec uApproxVec : Fin n → Fin m → ℝ) :
    ∑ j : Fin n, τ * ‖(feExpand φ (uVec j) : SobolevH10Vec Ω) -
        (feExpand φ (uApproxVec j) : SobolevH10Vec Ω)‖ ^ 2 =
      (weightedMatrixOp (posDef_h1GramMatrix φ)
        (h1ScaledSnapshotMatrix τ uVec -
          h1ScaledSnapshotMatrix τ uApproxVec)).hilbertSchmidtNorm ^ 2 := by
  let D := h1ScaledSnapshotMatrix τ uVec - h1ScaledSnapshotMatrix τ uApproxVec
  rw [sq_hilbertSchmidtNorm_weightedMatrixOp (posDef_h1GramMatrix φ) D]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : Dᵀ j = Real.sqrt τ • (uVec j - uApproxVec j) := by
    ext i; simp [D, h1ScaledSnapshotMatrix_def, mul_sub]
  have hvec : (WeightedEuclidean.ofVec (Dᵀ j) :
      WeightedEuclidean (h1GramMatrix φ) (posDef_h1GramMatrix φ)) =
      Real.sqrt τ • WeightedEuclidean.ofVec (uVec j - uApproxVec j) :=
    WeightedEuclidean.ext hcol
  have hfe : (feExpand φ (uVec j) : SobolevH10Vec Ω) -
      (feExpand φ (uApproxVec j) : SobolevH10Vec Ω) =
      (feExpand φ (uVec j - uApproxVec j) : SobolevH10Vec Ω) :=
    (V_h.subtype.map_sub _ _).symm.trans (congrArg Subtype.val (feExpand_sub φ _ _).symm)
  have hnorm : ‖(feExpand φ (uVec j) : SobolevH10Vec Ω) -
      (feExpand φ (uApproxVec j) : SobolevH10Vec Ω)‖ =
      ‖(WeightedEuclidean.ofVec (uVec j - uApproxVec j) :
        WeightedEuclidean (h1GramMatrix φ) (posDef_h1GramMatrix φ))‖ :=
    (congrArg norm hfe).trans (norm_feExpand_h1_eq φ (uVec j - uApproxVec j))
  calc τ * ‖(feExpand φ (uVec j) : SobolevH10Vec Ω) -
        (feExpand φ (uApproxVec j) : SobolevH10Vec Ω)‖ ^ 2
      = (Real.sqrt τ) ^ 2 *
          ‖(WeightedEuclidean.ofVec (uVec j - uApproxVec j) :
            WeightedEuclidean (h1GramMatrix φ) (posDef_h1GramMatrix φ))‖ ^ 2 := by
          rw [Real.sq_sqrt hτ, hnorm]
    _ = ‖Real.sqrt τ • (WeightedEuclidean.ofVec (uVec j - uApproxVec j) :
          WeightedEuclidean (h1GramMatrix φ) (posDef_h1GramMatrix φ))‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg τ), mul_pow]
    _ = ‖(WeightedEuclidean.ofVec (Dᵀ j) :
          WeightedEuclidean (h1GramMatrix φ) (posDef_h1GramMatrix φ))‖ ^ 2 := by
          rw [← hvec]
    _ = (Dᵀ j) ⬝ᵥ h1GramMatrix φ *ᵥ (Dᵀ j) := by
          rw [WeightedEuclidean.norm_sq_eq, WeightedEuclidean.toVec_ofVec]

end H1GramAndSnapshot

end Papers.arxiv_2404_09323.NavierStokesPDE

end
