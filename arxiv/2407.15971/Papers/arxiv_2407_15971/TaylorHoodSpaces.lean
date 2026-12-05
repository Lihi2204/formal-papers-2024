/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Tominec, Josefin Ahlkrona, Malte
   Braack, "Well-posedness of the Stokes problem under modified pressure Dirichlet boundary
   conditions", arXiv:2407.15971, https://arxiv.org/abs/2407.15971, DOI:
   https://doi.org/10.1007/s10543-025-01068-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SteadyNavierStokes.SobolevVelocity
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Papers.arxiv_2407_15971.PressureSpaces

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Taylor–Hood Finite Element Velocity and Pressure Spaces

Formalization of the Taylor–Hood $P_2/P_1$ velocity and pressure finite element spaces and
nontrivial unit-disk witnesses from Section 2.1 of Tominec--Ahlkrona--Braack
(`arXiv:2407.15971`).

## Main declarations

* `Papers.«arxiv-2407.15971».taylorHoodVelocitySpace`,
  `Papers.«arxiv-2407.15971».taylorHoodVelocitySpace_def`,
  `Papers.«arxiv-2407.15971».mem_taylorHoodVelocitySpace_iff`: quadratic Lagrange velocity finite
  element subspace $\bm V_h \subseteq H^1_0(\Omega)^d$.
* `Papers.«arxiv-2407.15971».taylorHoodPressureSpace`,
  `Papers.«arxiv-2407.15971».taylorHoodPressureSpace_def`,
  `Papers.«arxiv-2407.15971».mem_taylorHoodPressureSpace_iff`: linear Lagrange pressure finite
  element subspace $Q_h \subseteq L^2(\Omega)$.
* `Papers.«arxiv-2407.15971».taylorHoodPressureVanishingOn`,
  `Papers.«arxiv-2407.15971».taylorHoodPressureVanishingOn_def`,
  `Papers.«arxiv-2407.15971».mem_taylorHoodPressureVanishingOn_iff_mem`,
  `Papers.«arxiv-2407.15971».mem_taylorHoodPressureVanishingOn_iff`: Taylor–Hood pressure
  subspace $Q_h \cap L^2_\Delta(\Omega)$.
* `Papers.«arxiv-2407.15971».taylorHoodPressureZeroMean`,
  `Papers.«arxiv-2407.15971».taylorHoodPressureZeroMean_def`,
  `Papers.«arxiv-2407.15971».mem_taylorHoodPressureZeroMean_iff_mem`,
  `Papers.«arxiv-2407.15971».mem_taylorHoodPressureZeroMean_iff`: Taylor–Hood pressure subspace
  $Q_h \cap L^2_0(\Omega)$.
* `Papers.«arxiv-2407.15971».exists_ne_zero_mem_taylorHoodVelocitySpace_disk`,
  `Papers.«arxiv-2407.15971».exists_ne_zero_mem_taylorHoodPressureVanishingOn_disk`,
  `Papers.«arxiv-2407.15971».exists_ne_zero_mem_taylorHoodPressureZeroMean_disk`: nontrivial
  unit-disk witnesses.

## Source correspondence

* Section 2.1 (`\label{sec:preliminaries}`): `taylorHoodVelocitySpace`,
  `taylorHoodPressureSpace`, `taylorHoodPressureVanishingOn`, `taylorHoodPressureZeroMean`,
  `exists_ne_zero_mem_taylorHoodVelocitySpace_disk`,
  `exists_ne_zero_mem_taylorHoodPressureVanishingOn_disk`,
  `exists_ne_zero_mem_taylorHoodPressureZeroMean_disk`.

-/

public section

noncomputable section

namespace Papers.arxiv_2407_15971

open TauCeti.PDE Bornology MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace

attribute [local instance]
  TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Taylor–Hood Velocity and Pressure Spaces -/

section TaylorHoodSpaces

variable {d : ℕ}

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma w1pValue_coe_zero (Ω : Opens (Euc d)) (i : Fin d) :
    (TauCeti.W1p.value ((0 : SobolevH10Vec Ω) i : TauCeti.W1p volume Ω 2) : Euc d → ℝ) =ᵐ[
      volume.restrict (Ω : Set (Euc d))] 0 := by
  have hv0 :
      TauCeti.W1p.value ((0 : SobolevH10Vec Ω) i : TauCeti.W1p volume Ω 2) = 0 := by
    simp only [← TauCeti.W1p.valueL_apply, PiLp.zero_apply, ZeroMemClass.coe_zero, map_zero]
  rw [hv0]
  exact Lp.coeFn_zero ℝ 2 _

private lemma w1pValue_coe_add (Ω : Opens (Euc d)) (u v : SobolevH10Vec Ω) (i : Fin d) :
    (TauCeti.W1p.value ((u + v) i : TauCeti.W1p volume Ω 2) : Euc d → ℝ) =ᵐ[
      volume.restrict (Ω : Set (Euc d))]
      (TauCeti.W1p.value (u i : TauCeti.W1p volume Ω 2) : Euc d → ℝ) +
        (TauCeti.W1p.value (v i : TauCeti.W1p volume Ω 2) : Euc d → ℝ) := by
  have hva :
      TauCeti.W1p.value ((u + v) i : TauCeti.W1p volume Ω 2) =
        TauCeti.W1p.value (u i : TauCeti.W1p volume Ω 2) +
          TauCeti.W1p.value (v i : TauCeti.W1p volume Ω 2) := by
    simp only [← TauCeti.W1p.valueL_apply, PiLp.add_apply, Submodule.coe_add, map_add]
  rw [hva]
  exact Lp.coeFn_add _ _

private lemma w1pValue_coe_smul (Ω : Opens (Euc d)) (c : ℝ) (u : SobolevH10Vec Ω)
    (i : Fin d) :
    (TauCeti.W1p.value ((c • u) i : TauCeti.W1p volume Ω 2) : Euc d → ℝ) =ᵐ[
      volume.restrict (Ω : Set (Euc d))]
      c • (TauCeti.W1p.value (u i : TauCeti.W1p volume Ω 2) : Euc d → ℝ) := by
  have hvs :
      TauCeti.W1p.value ((c • u) i : TauCeti.W1p volume Ω 2) =
        c • TauCeti.W1p.value (u i : TauCeti.W1p volume Ω 2) := by
    simp only [← TauCeti.W1p.valueL_apply, PiLp.smul_apply, Submodule.coe_smul, map_smul]
  rw [hvs]
  exact Lp.coeFn_smul c _

/-- Taylor–Hood quadratic Lagrange velocity finite element subspace
$\bm V_h \subseteq H^1_0(\Omega)^d$, consisting of vector fields whose components agree a.e. on
each cell $\Omega \cap K$ ($K \in \mathcal{T}_h$) with polynomials of total degree at most `2`. -/
def taylorHoodVelocitySpace (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (T_h : Set (Set (EuclideanSpace ℝ (Fin d)))) : Submodule ℝ (SobolevH10Vec Ω) where
  carrier := {v : SobolevH10Vec Ω | ∀ K ∈ T_h, ∀ i : Fin d,
    ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2,
      (TauCeti.W1p.value (v i : TauCeti.W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ K)] p}
  add_mem' := fun {u v} hu hv K hK i ↦ by
    obtain ⟨p₁, hp₁, hup⟩ := hu K hK i
    obtain ⟨p₂, hp₂, hvp⟩ := hv K hK i
    refine ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, ?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
      (w1pValue_coe_add Ω u v i), hup, hvp] with x hadd hx₁ hx₂
    rw [hadd, Pi.add_apply, hx₁, hx₂, Pi.add_apply]
  zero_mem' := fun K _ i ↦ by
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    exact ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl) (w1pValue_coe_zero Ω i)
  smul_mem' := fun c {u} hu K hK i ↦ by
    obtain ⟨p, hp, hup⟩ := hu K hK i
    refine ⟨c • p, Submodule.smul_mem _ c hp, ?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
      (w1pValue_coe_smul Ω c u i), hup] with x hsm hx
    rw [hsm, Pi.smul_apply, hx, Pi.smul_apply]

/-- Definitional unfolding of `taylorHoodVelocitySpace`. -/
theorem taylorHoodVelocitySpace_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (T_h : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    (taylorHoodVelocitySpace Ω T_h : Set (SobolevH10Vec Ω)) =
      {v : SobolevH10Vec Ω | ∀ K ∈ T_h, ∀ i : Fin d,
        ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2,
          (TauCeti.W1p.value (v i : TauCeti.W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
            volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ K)] p} := by
  rfl

/-- Membership characterization for `taylorHoodVelocitySpace`. -/
@[simp, grind =]
theorem mem_taylorHoodVelocitySpace_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T_h : Set (Set (EuclideanSpace ℝ (Fin d)))} {v : SobolevH10Vec Ω} :
    v ∈ taylorHoodVelocitySpace Ω T_h ↔ ∀ K ∈ T_h, ∀ i : Fin d,
      ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 2,
        (TauCeti.W1p.value (v i : TauCeti.W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ K)] p := by
  rfl

/-- Taylor–Hood linear Lagrange pressure finite element subspace $Q_h \subseteq L^2(\Omega)$,
consisting of functions agreeing a.e. on each cell $\Omega \cap K$ ($K \in \mathcal{T}_h$) with
polynomials of total degree at most `1`. -/
def taylorHoodPressureSpace (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (T_h : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) where
  carrier := {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) | ∀ K ∈ T_h,
    ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1,
      (q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ K)] p}
  add_mem' := fun {q₁ q₂} h₁ h₂ K hK ↦ by
    obtain ⟨p₁, hp₁, hqp₁⟩ := h₁ K hK
    obtain ⟨p₂, hp₂, hqp₂⟩ := h₂ K hK
    refine ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, ?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
      (Lp.coeFn_add q₁ q₂), hqp₁, hqp₂] with x hadd hx₁ hx₂
    rw [hadd, Pi.add_apply, hx₁, hx₂, Pi.add_apply]
  zero_mem' := fun K _ ↦ by
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    exact ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl) (Lp.coeFn_zero ℝ 2 _)
  smul_mem' := fun c {q} hq K hK ↦ by
    obtain ⟨p, hp, hqp⟩ := hq K hK
    refine ⟨c • p, Submodule.smul_mem _ c hp, ?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
      (Lp.coeFn_smul c q), hqp] with x hsm hx
    rw [hsm, Pi.smul_apply, hx, Pi.smul_apply]

/-- Definitional unfolding of `taylorHoodPressureSpace`. -/
theorem taylorHoodPressureSpace_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (T_h : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    (taylorHoodPressureSpace Ω T_h :
        Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) =
      {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) | ∀ K ∈ T_h,
        ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1,
          (q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
            volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ K)] p} := by
  rfl

/-- Membership characterization for `taylorHoodPressureSpace`. -/
@[simp, grind =]
theorem mem_taylorHoodPressureSpace_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T_h : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    q ∈ taylorHoodPressureSpace Ω T_h ↔ ∀ K ∈ T_h,
      ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1,
        (q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ K)] p := by
  rfl

/-- Taylor–Hood pressure subspace intersected with the vanishing-band condition on $\Delta$:
$Q_h \cap L^2_\Delta(\Omega)$. -/
def taylorHoodPressureVanishingOn (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (T_h : Set (Set (EuclideanSpace ℝ (Fin d)))) (Δ : Set (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  taylorHoodPressureSpace Ω T_h ⊓ l2VanishingOnSubmodule Ω Δ

/-- Definitional unfolding of `taylorHoodPressureVanishingOn`. -/
theorem taylorHoodPressureVanishingOn_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (T_h : Set (Set (EuclideanSpace ℝ (Fin d)))) (Δ : Set (EuclideanSpace ℝ (Fin d))) :
    taylorHoodPressureVanishingOn Ω T_h Δ =
      taylorHoodPressureSpace Ω T_h ⊓ l2VanishingOnSubmodule Ω Δ := by
  rfl

/-- Subspace-intersection membership characterization for `taylorHoodPressureVanishingOn`. -/
theorem mem_taylorHoodPressureVanishingOn_iff_mem {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T_h : Set (Set (EuclideanSpace ℝ (Fin d)))} {Δ : Set (EuclideanSpace ℝ (Fin d))}
    {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    q ∈ taylorHoodPressureVanishingOn Ω T_h Δ ↔
      q ∈ taylorHoodPressureSpace Ω T_h ∧ q ∈ l2VanishingOnSubmodule Ω Δ :=
  Submodule.mem_inf

/-- Membership characterization for `taylorHoodPressureVanishingOn`. -/
@[simp, grind =]
theorem mem_taylorHoodPressureVanishingOn_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T_h : Set (Set (EuclideanSpace ℝ (Fin d)))} {Δ : Set (EuclideanSpace ℝ (Fin d))}
    {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    q ∈ taylorHoodPressureVanishingOn Ω T_h Δ ↔
      (∀ K ∈ T_h, ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1,
        (q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ K)] p) ∧
      (q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ Δ)] 0 := by
  rw [mem_taylorHoodPressureVanishingOn_iff_mem, mem_taylorHoodPressureSpace_iff,
    mem_l2VanishingOnSubmodule_iff]

/-- Taylor–Hood pressure subspace intersected with the zero-mean condition:
$Q_h \cap L^2_0(\Omega)$. -/
def taylorHoodPressureZeroMean (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (T_h : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  taylorHoodPressureSpace Ω T_h ⊓ l2ZeroMeanSubmodule Ω

/-- Definitional unfolding of `taylorHoodPressureZeroMean`. -/
theorem taylorHoodPressureZeroMean_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (T_h : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    taylorHoodPressureZeroMean Ω T_h = taylorHoodPressureSpace Ω T_h ⊓ l2ZeroMeanSubmodule Ω := by
  rfl

/-- Subspace-intersection membership characterization for `taylorHoodPressureZeroMean`. -/
theorem mem_taylorHoodPressureZeroMean_iff_mem {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T_h : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    q ∈ taylorHoodPressureZeroMean Ω T_h ↔
      q ∈ taylorHoodPressureSpace Ω T_h ∧ q ∈ l2ZeroMeanSubmodule Ω :=
  Submodule.mem_inf

/-- Membership characterization for `taylorHoodPressureZeroMean`. -/
@[simp, grind =]
theorem mem_taylorHoodPressureZeroMean_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T_h : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    q ∈ taylorHoodPressureZeroMean Ω T_h ↔
      (∀ K ∈ T_h, ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1,
        (q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ K)] p) ∧
      Integrable (q : EuclideanSpace ℝ (Fin d) → ℝ)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  rw [mem_taylorHoodPressureZeroMean_iff_mem, mem_taylorHoodPressureSpace_iff,
    mem_l2ZeroMeanSubmodule_iff]

end TaylorHoodSpaces

/-! ### 2. Unit-Disk Nontriviality Witnesses -/

section TaylorHoodWitnesses

private abbrev DiskEuc := EuclideanSpace ℝ (Fin 2)

private lemma quadBubble_mem_polyFunSubmodule :
    (fun x : DiskEuc ↦ 1 - ‖x‖ ^ 2) ∈ Module.polyFunSubmodule DiskEuc 2 := by
  let P : MvPolynomial (Fin 2) ℝ :=
    1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2
  have hdeg : P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2 := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    have hX0 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_pow _ _).trans
        (by have h := MvPolynomial.totalDegree_X (R := ℝ) (0 : Fin 2); omega)
    have hX1 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_pow _ _).trans
        (by have h := MvPolynomial.totalDegree_X (R := ℝ) (1 : Fin 2); omega)
    have hP_eq : P = (1 + -(MvPolynomial.X 0 ^ 2)) + -(MvPolynomial.X 1 ^ 2) := by
      dsimp only [P]; ring
    rw [hP_eq]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le 2
      · rw [← neg_one_smul ℝ]
        exact (MvPolynomial.totalDegree_smul_le (-1 : ℝ) _).trans hX0
    · rw [← neg_one_smul ℝ]
      exact (MvPolynomial.totalDegree_smul_le (-1 : ℝ) _).trans hX1
  refine (Module.mem_polyFunSubmodule_euclidean_iff).mpr ⟨P, hdeg, fun x ↦ ?_⟩
  have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  simp only [P, map_sub, map_one, map_pow, MvPolynomial.eval_X, hnorm]
  ring

/-- Nontrivial Taylor–Hood velocity witness on the unit disk
$\Omega = B(0, 1) \subseteq \mathbb{R}^2$: for every mesh $\mathcal{T}_h$, $(1 - \|x\|^2, 0)$
yields a nonzero element of `taylorHoodVelocitySpace Ω T_h`. -/
theorem exists_ne_zero_mem_taylorHoodVelocitySpace_disk :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∀ T_h : Set (Set (EuclideanSpace ℝ (Fin 2))),
      ∃ v : SobolevH10Vec Ω, v ≠ 0 ∧ v ∈ taylorHoodVelocitySpace Ω T_h := by
  intro Ω T_h
  let g : DiskEuc → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  have hg_eq : g = fun x : DiskEuc ↦ 1 - ⟪x, x⟫_ℝ := by
    ext x
    simp only [g, real_inner_self_eq_norm_sq]
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [hg_eq]
    exact contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)
  have hg_cont : Continuous g := hg_smooth.continuous
  have instFin : IsFiniteMeasure (volume.restrict (Ω : Set DiskEuc)) :=
    ⟨by simpa [Ω] using (measure_ball_lt_top : volume (Metric.ball (0 : DiskEuc) 1) < ⊤)⟩
  have hg_memLp : MemLp g 2 (volume.restrict (Ω : Set DiskEuc)) :=
    hg_cont.continuousOn.memLp_restrict_of_subset_isCompact
      (isCompact_closedBall (0 : DiskEuc) 1) Ω.isOpen.measurableSet
      Metric.ball_subset_closedBall 2
  obtain ⟨w_w1p, hw_val, -⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := 2) isOpen_univ (hg_smooth.of_le (by simp)).contDiffOn
      (isCompact_closedBall (0 : DiskEuc) 1) Metric.ball_subset_closedBall (Set.subset_univ _)
  have hg_frontier : ∀ x ∈ frontier (Ω : Set DiskEuc), g x = 0 := by
    intro x hx
    have hsph := frontier_ball_subset_sphere hx
    rw [Metric.mem_sphere, dist_zero_right] at hsph
    simp [g, hsph]
  have hw0 : w_w1p ∈ TauCeti.w1p0Submodule volume Ω 2 :=
    TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
      Metric.isBounded_ball hg_cont.continuousOn hg_frontier hw_val
  let w : TauCeti.W1p0 volume Ω 2 :=
    ⟨w_w1p, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hw0⟩
  let v : SobolevH10Vec Ω := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then w else 0)
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    have hw_zero : w = 0 := by simpa [v] using congrArg (fun u : SobolevH10Vec Ω ↦ u 0) hv0
    have hval0 : TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) = 0 := by
      have hw1 : (w : TauCeti.W1p volume Ω 2) = 0 := by rw [hw_zero]; rfl
      rw [hw1]
      simp [← TauCeti.W1p.valueL_apply]
    have hae0 : g =ᵐ[volume.restrict (Ω : Set DiskEuc)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hw_val,
        Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set DiskEuc))] with x hx1 hx2
      rw [← hx1, hval0, hx2, Pi.zero_apply]
    let B : Set DiskEuc := Metric.ball (0 : DiskEuc) (1 / 2)
    have hB_sub : B ⊆ (Ω : Set DiskEuc) := Metric.ball_subset_ball (by norm_num)
    have hint0 : ∫ x in B, g x = 0 := by
      rw [integral_congr_ae (ae_mono (Measure.restrict_mono hB_sub le_rfl) hae0), integral_zero]
    have hB_pos : 0 < volume.real B :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : DiskEuc) (by norm_num)).ne'
        measure_ball_lt_top.ne
    have hbound : ∫ x in B, (3 / 4 : ℝ) ≤ ∫ x in B, g x := by
      have : IsFiniteMeasure (volume.restrict B) :=
        ⟨by
          simpa [B] using
            (measure_ball_lt_top : volume (Metric.ball (0 : DiskEuc) (1 / 2)) < ⊤)⟩
      refine integral_mono_ae (integrable_const _)
        ((hg_memLp.integrable one_le_two).mono_measure
          (Measure.restrict_mono hB_sub le_rfl)) ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have hxlt : ‖x‖ < 1 / 2 := by simpa [B, Metric.mem_ball, dist_zero_right] using hx
      have hsq : ‖x‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg x]
      dsimp [g]
      linarith
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hint0] at hbound
    rw [Measure.real_def] at hB_pos
    linarith
  · rw [mem_taylorHoodVelocitySpace_iff]
    intro K _ i
    fin_cases i <;> dsimp only
    · refine ⟨g, quadBubble_mem_polyFunSubmodule, ?_⟩
      exact ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl) hw_val
    · refine ⟨0, Submodule.zero_mem _, ?_⟩
      have hv1 : (v 1 : TauCeti.W1p volume Ω 2) = 0 := by simp [v]
      change (TauCeti.W1p.value (v 1 : TauCeti.W1p volume Ω 2) : DiskEuc → ℝ) =ᵐ[
        volume.restrict ((Ω : Set DiskEuc) ∩ K)] 0
      rw [hv1]
      exact ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
        (by
          have h0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) = 0 := by
            simp [← TauCeti.W1p.valueL_apply]
          rw [h0]
          exact Lp.coeFn_zero ℝ 2 _)

/-- Nontrivial Taylor–Hood vanishing-band pressure witness on the unit disk
$\Omega = B(0, 1) \subseteq \mathbb{R}^2$ with $\Delta = B(0, 1) \setminus \overline{B}(0, 1/2)$:
the indicator of $\overline{B}(0, 1/2)$ is nonzero in `taylorHoodPressureVanishingOn Ω T_h Δ`. -/
theorem exists_ne_zero_mem_taylorHoodPressureVanishingOn_disk :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let T_h : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
      {Metric.closedBall 0 (1 / 2), Metric.ball 0 1 \ Metric.closedBall 0 (1 / 2)}
    let Δ : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.ball 0 1 \ Metric.closedBall 0 (1 / 2)
    ∃ q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))),
      q ≠ 0 ∧ q ∈ taylorHoodPressureVanishingOn Ω T_h Δ := by
  intro Ω T_h Δ
  let B₁ : Set DiskEuc := Metric.closedBall (0 : DiskEuc) (1 / 2)
  have hB₁_sub : B₁ ⊆ (Ω : Set DiskEuc) := Metric.closedBall_subset_ball (by norm_num)
  have hB₁_fin : (volume.restrict (Ω : Set DiskEuc)) B₁ ≠ ⊤ :=
    ((Measure.restrict_apply_le _ _).trans_lt measure_closedBall_lt_top).ne
  let q : Lp ℝ 2 (volume.restrict (Ω : Set DiskEuc)) :=
    indicatorConstLp 2 Metric.isClosed_closedBall.measurableSet hB₁_fin (1 : ℝ)
  have hq_B₁ : (q : DiskEuc → ℝ) =ᵐ[volume.restrict B₁] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_mono (Measure.restrict_mono hB₁_sub le_rfl)
        (indicatorConstLp_coeFn : (q : DiskEuc → ℝ) =ᵐ[_] _),
      ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hx1 hxB₁
    exact hx1.trans (Set.indicator_of_mem hxB₁ _)
  have hΔ_sub : Δ ⊆ (Ω : Set DiskEuc) := Set.sdiff_subset
  have hΔ_meas : MeasurableSet Δ := Metric.isOpen_ball.measurableSet.diff
    Metric.isClosed_closedBall.measurableSet
  have hq_Δ : (q : DiskEuc → ℝ) =ᵐ[volume.restrict Δ] (0 : DiskEuc → ℝ) := by
    filter_upwards [ae_mono (Measure.restrict_mono hΔ_sub le_rfl)
        (indicatorConstLp_coeFn : (q : DiskEuc → ℝ) =ᵐ[_] _),
      ae_restrict_mem hΔ_meas] with x hx1 hxΔ
    exact hx1.trans (Set.indicator_of_notMem hxΔ.2 _)
  refine ⟨q, ?_, ?_⟩
  · intro hq0
    have hint0 : ∫ x in B₁, (q : DiskEuc → ℝ) x = 0 := by
      have hae : (q : DiskEuc → ℝ) =ᵐ[volume.restrict B₁] fun _ ↦ (0 : ℝ) := by
        rw [hq0]
        exact ae_mono (Measure.restrict_mono hB₁_sub le_rfl)
          ((Lp.coeFn_zero ℝ 2 _).mono fun _ h ↦ h)
      rw [integral_congr_ae hae, integral_zero]
    have hint1 : ∫ x in B₁, (q : DiskEuc → ℝ) x = volume.real B₁ := by
      rw [integral_congr_ae hq_B₁, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    have hB₁_pos : 0 < volume.real B₁ :=
      ENNReal.toReal_pos
        ((measure_ball_pos volume (0 : DiskEuc) (by norm_num)).trans_le
          (measure_mono Metric.ball_subset_closedBall)).ne'
        measure_closedBall_lt_top.ne
    linarith
  · rw [mem_taylorHoodPressureVanishingOn_iff]
    refine ⟨fun K hK ↦ ?_, ?_⟩
    · rcases hK with rfl | rfl
      · have h1deg : (1 : MvPolynomial (Fin 2) ℝ) ∈
            MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
          rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_one]
          exact Nat.zero_le 1
        have hconst : (fun _ : DiskEuc ↦ (1 : ℝ)) ∈ Module.polyFunSubmodule DiskEuc 1 :=
          (Module.mem_polyFunSubmodule_euclidean_iff).mpr ⟨1, h1deg, fun _ ↦ by simp⟩
        refine ⟨fun _ ↦ (1 : ℝ), hconst, ?_⟩
        rw [Set.inter_eq_right.mpr hB₁_sub]
        exact hq_B₁
      · refine ⟨0, Submodule.zero_mem _, ?_⟩
        rw [Set.inter_eq_right.mpr hΔ_sub]
        exact hq_Δ
    · rw [Set.inter_eq_right.mpr hΔ_sub]
      exact hq_Δ

/-- Nontrivial Taylor–Hood zero-mean pressure witness on the unit disk
$\Omega = B(0, 1) \subseteq \mathbb{R}^2$: the linear coordinate function $x \mapsto x_0$ is
nonzero in `taylorHoodPressureZeroMean Ω {Metric.ball 0 1}`. -/
theorem exists_ne_zero_mem_taylorHoodPressureZeroMean_disk :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))),
      q ≠ 0 ∧ q ∈ taylorHoodPressureZeroMean Ω {Metric.ball 0 1} := by
  intro Ω
  let f : DiskEuc → ℝ := fun x ↦ x 0
  have hf_cont : Continuous f := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hfin : volume (Ω : Set DiskEuc) < ⊤ := measure_ball_lt_top
  have instFin : IsFiniteMeasure (volume.restrict (Ω : Set DiskEuc)) := ⟨by simpa using hfin⟩
  have hf_memLp : MemLp f 2 (volume.restrict (Ω : Set DiskEuc)) := by
    refine MemLp.of_bound hf_cont.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hlt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
    exact ((PiLp.norm_apply_le x 0).trans hlt.le)
  let q : Lp ℝ 2 (volume.restrict (Ω : Set DiskEuc)) := hf_memLp.toLp f
  have hq_ae : (q : DiskEuc → ℝ) =ᵐ[volume.restrict (Ω : Set DiskEuc)] f := hf_memLp.coeFn_toLp
  refine ⟨q, ?_, ?_⟩
  · intro hq0
    have hae0 : f =ᵐ[volume.restrict (Ω : Set DiskEuc)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hq_ae,
        Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set DiskEuc))] with x hx1 hx2
      rw [← hx1, hq0, hx2, Pi.zero_apply]
    let c : DiskEuc := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let B : Set DiskEuc := Metric.ball c (1 / 4)
    have hB_sub : B ⊆ (Ω : Set DiskEuc) := fun x hx ↦ by
      rw [Opens.coe_mk, Metric.mem_ball, dist_zero_right]
      have hdx : dist x c < 1 / 4 := Metric.mem_ball.mp hx
      have hc : ‖c‖ = 1 / 2 := by
        simp [c, PiLp.norm_single]
      have htri : ‖x‖ ≤ dist x c + ‖c‖ := by simpa [dist_zero_right] using dist_triangle x c 0
      linarith
    have hint0 : ∫ x in B, f x = 0 := by
      rw [integral_congr_ae (ae_mono (Measure.restrict_mono hB_sub le_rfl) hae0), integral_zero]
    have hB_pos : 0 < volume.real B :=
      ENNReal.toReal_pos (measure_ball_pos volume c (by norm_num)).ne' measure_ball_lt_top.ne
    have hbound : ∫ x in B, (1 / 4 : ℝ) ≤ ∫ x in B, f x := by
      have : IsFiniteMeasure (volume.restrict B) :=
        ⟨by simpa [B] using (measure_ball_lt_top : volume (Metric.ball c (1 / 4)) < ⊤)⟩
      refine integral_mono_ae (integrable_const _)
        ((hf_memLp.integrable one_le_two).mono_measure
          (Measure.restrict_mono hB_sub le_rfl)) ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have hdx : dist x c < 1 / 4 := Metric.mem_ball.mp hx
      have hcoord : |f x - 1 / 2| < 1 / 4 := by
        have hle : ‖(x - c) 0‖ ≤ ‖x - c‖ := PiLp.norm_apply_le (x - c) 0
        have hxc : (x - c) 0 = f x - 1 / 2 := by simp [c, f]
        rw [hxc, Real.norm_eq_abs, ← dist_eq_norm] at hle
        exact hle.trans_lt hdx
      linarith [(abs_lt.mp hcoord).1]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hint0] at hbound
    rw [Measure.real_def] at hB_pos
    linarith
  · rw [mem_taylorHoodPressureZeroMean_iff]
    refine ⟨fun K hK ↦ ?_, (Lp.memLp q).integrable one_le_two, ?_⟩
    · rw [Set.mem_singleton_iff] at hK
      subst hK
      have hX0deg : MvPolynomial.X (R := ℝ) (0 : Fin 2) ∈
          MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
        rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_X]
      have hf_poly : f ∈ Module.polyFunSubmodule DiskEuc 1 :=
        (Module.mem_polyFunSubmodule_euclidean_iff).mpr ⟨MvPolynomial.X 0, hX0deg,
          fun x ↦ by simp [f]⟩
      refine ⟨f, hf_poly, ?_⟩
      simpa [Ω] using hq_ae
    · rw [integral_congr_ae hq_ae]
      have hmp := (Measure.measurePreserving_neg (volume : Measure DiskEuc))
      have hneg_pre : (fun x : DiskEuc ↦ -x) ⁻¹' (Ω : Set DiskEuc) = (Ω : Set DiskEuc) := by
        ext x
        simp [Ω, Metric.mem_ball, dist_zero_right]
      have hsymm : ∫ x in (Ω : Set DiskEuc), f (-x) = ∫ x in (Ω : Set DiskEuc), f x := by
        have hcomp :=
          hmp.setIntegral_preimage_emb (Homeomorph.neg DiskEuc).measurableEmbedding f
            (Ω : Set DiskEuc)
        simpa [hneg_pre] using hcomp
      have hfn : (fun x : DiskEuc ↦ f (-x)) = fun x : DiskEuc ↦ -(f x) := by
        ext x
        simp [f]
      rw [hfn, integral_neg] at hsymm
      linarith

end TaylorHoodWitnesses

end Papers.arxiv_2407_15971

end
