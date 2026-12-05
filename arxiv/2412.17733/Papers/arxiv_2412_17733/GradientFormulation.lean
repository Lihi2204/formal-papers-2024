module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17733.LinearAnalysis
public import PaperLib.Analysis.Sobolev.CircleReal.Nemytskii
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.Analysis.Calculus.ContinuousMap.Local

/-!
# Periodic Traveling-Wave Formulation and Joint Regularity for Dimer FPUT Lattices

This module formalizes Newton's equations of motion for heterogeneous dimer Fermi–Pasta–Ulam–Tsingou
lattices, the position traveling-wave reduction, the `2π`-periodic Sobolev profile operator `Phib`
and its factored difference-operator form, linearization at the trivial state, the classical
advance-delay ODE bridge, and joint `C¹` regularity of `Phib` and its partial Fréchet derivative on
`SobolevPair 2 × ℝ`.

## Main declarations

* `Papers.arxiv_2412_17733.IsDimerLatticeSolution`, `IsPositionTravelingWave`,
  `travelingWaveAnsatz`, `isDimerLatticeSolution_travelingWaveAnsatz`, `evalSobolevPair`:
  Newton's dimer lattice equations, traveling-wave reduction, and `2π`-periodic evaluation.
* `Papers.arxiv_2412_17733.DeltaPlus`, `DeltaMinus`, `pairMul`, `oneb`, `potentialMap`,
  `forceMap`, `PhibAt`, `Phib`, `Phib_eq_sub_DeltaMinus`, `PhibFDerivFst`,
  `hasFDerivAt_Phib_fst`, `hasFDerivAt_Phib_zero`: difference operators, Nemytskii potential and
  force maps, periodic wave operator, and partial Fréchet derivatives.
* `Papers.arxiv_2412_17733.contDiff_evalSobolevPair`, `contDiff_infty_evalSobolevPair`,
  `isPositionTravelingWave_evalSobolevPair`: Sobolev-to-classical smoothness and advance-delay ODE
  bridge.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Sobolev Topology TauCeti
open scoped InnerProductSpace NNReal Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

/-! ### Lattice equations of motion, traveling-wave ansatz, and pointwise evaluation -/

section LatticeAndAnsatz

/-- A family of particle displacements `u : ℤ → ℝ → ℝ` solves Newton's equations of motion for a
general heterogeneous dimer lattice with alternating masses `(1, m)` and spring potentials
`(V₁, V₂)`. -/
def IsDimerLatticeSolution (V₁ V₂ : ℝ → ℝ) (m : ℝ) (u : ℤ → ℝ → ℝ) : Prop :=
  (∀ j : ℤ, Differentiable ℝ (u j) ∧ Differentiable ℝ (deriv (u j))) ∧
    ∀ (j : ℤ) (t : ℝ),
      (if Odd j then 1 else m) * deriv (deriv (u j)) t =
        deriv (if Odd j then V₁ else V₂) (u (j + 1) t - u j t) -
          deriv (if Odd (j - 1) then V₁ else V₂) (u j t - u (j - 1) t)

@[simp]
theorem isDimerLatticeSolution_iff (V₁ V₂ : ℝ → ℝ) (m : ℝ) (u : ℤ → ℝ → ℝ) :
    IsDimerLatticeSolution V₁ V₂ m u ↔
      (∀ j : ℤ, Differentiable ℝ (u j) ∧ Differentiable ℝ (deriv (u j))) ∧
        ∀ (j : ℤ) (t : ℝ),
          (if Odd j then 1 else m) * deriv (deriv (u j)) t =
            deriv (if Odd j then V₁ else V₂) (u (j + 1) t - u j t) -
              deriv (if Odd (j - 1) then V₁ else V₂) (u j t - u (j - 1) t) := by
  rfl

/-- A `C²` pair profile `p : ℝ → ℝ × ℝ` solves the dimer position traveling-wave advance-delay
system with mass `m`, wave speed `c`, and spring potentials `(V₁, V₂)`. -/
def IsPositionTravelingWave (V₁ V₂ : ℝ → ℝ) (m c : ℝ) (p : ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ 2 p ∧
    ∀ X : ℝ,
      c ^ 2 * deriv (deriv (Prod.fst ∘ p)) X =
          deriv V₁ ((p (X + 1)).2 - (p X).1) - deriv V₂ ((p X).1 - (p (X - 1)).2) ∧
        c ^ 2 * m * deriv (deriv (Prod.snd ∘ p)) X =
          deriv V₂ ((p (X + 1)).1 - (p X).2) - deriv V₁ ((p X).2 - (p (X - 1)).1)

@[simp]
theorem isPositionTravelingWave_iff (V₁ V₂ : ℝ → ℝ) (m c : ℝ) (p : ℝ → ℝ × ℝ) :
    IsPositionTravelingWave V₁ V₂ m c p ↔
      ContDiff ℝ 2 p ∧
        ∀ X : ℝ,
          c ^ 2 * deriv (deriv (Prod.fst ∘ p)) X =
              deriv V₁ ((p (X + 1)).2 - (p X).1) - deriv V₂ ((p X).1 - (p (X - 1)).2) ∧
            c ^ 2 * m * deriv (deriv (Prod.snd ∘ p)) X =
              deriv V₂ ((p (X + 1)).1 - (p X).2) - deriv V₁ ((p X).2 - (p (X - 1)).1) := by
  rfl

/-- The dimer position traveling-wave displacement ansatz
`u_j(t) = p_1(j - c t)` for odd `j` and `p_2(j - c t)` for even `j`. -/
def travelingWaveAnsatz (c : ℝ) (p : ℝ → ℝ × ℝ) (j : ℤ) (t : ℝ) : ℝ :=
  if Odd j then (p (j - c * t)).1 else (p (j - c * t)).2

theorem travelingWaveAnsatz_def (c : ℝ) (p : ℝ → ℝ × ℝ) :
    travelingWaveAnsatz c p =
      fun (j : ℤ) (t : ℝ) ↦ if Odd j then (p (j - c * t)).1 else (p (j - c * t)).2 := by
  rfl

@[simp]
theorem travelingWaveAnsatz_apply (c : ℝ) (p : ℝ → ℝ × ℝ) (j : ℤ) (t : ℝ) :
    travelingWaveAnsatz c p j t =
      if Odd j then (p (j - c * t)).1 else (p (j - c * t)).2 := by
  rfl

private theorem second_deriv_comp_linear {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (j : ℤ) (c : ℝ) :
    (Differentiable ℝ fun t : ℝ ↦ g (j - c * t)) ∧
      (Differentiable ℝ (deriv fun t : ℝ ↦ g (j - c * t))) ∧
      ∀ t : ℝ, deriv (deriv fun s : ℝ ↦ g (j - c * s)) t = c ^ 2 * deriv (deriv g) (j - c * t) := by
  have hg_diff : Differentiable ℝ g := hg.differentiable (by decide)
  have hdg_cont : ContDiff ℝ 1 (deriv g) :=
    (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) g from hg).deriv'
  have hdg_diff : Differentiable ℝ (deriv g) := hdg_cont.differentiable one_ne_zero
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (j : ℝ) - c * s) (-c) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub (j : ℝ)
  have hf1 : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ g (j - c * s)) (-c * deriv g (j - c * t)) t := fun t ↦ by
    have hc := (hg_diff (j - c * t)).hasDerivAt.comp t (hlin t)
    exact hc.congr_deriv (by ring)
  have hdf1_eq : (deriv fun s : ℝ ↦ g (j - c * s)) = fun t ↦ -c * deriv g (j - c * t) :=
    funext fun t ↦ (hf1 t).deriv
  have hf2 : ∀ t : ℝ,
      HasDerivAt (deriv fun s : ℝ ↦ g (j - c * s))
        (c ^ 2 * deriv (deriv g) (j - c * t)) t := fun t ↦ by
    rw [hdf1_eq]
    have hc := ((hdg_diff (j - c * t)).hasDerivAt.comp t (hlin t)).const_mul (-c)
    exact hc.congr_deriv (by ring)
  exact ⟨fun t ↦ (hf1 t).differentiableAt, fun t ↦ (hf2 t).differentiableAt,
    fun t ↦ (hf2 t).deriv⟩

private theorem odd_add_one_iff_not_odd (j : ℤ) : Odd (j + 1) ↔ ¬Odd j := by
  simp

private theorem odd_sub_one_iff_not_odd (j : ℤ) : Odd (j - 1) ↔ ¬Odd j := by
  simp

/-- Every solution of the advance-delay traveling-wave system `IsPositionTravelingWave` yields a
solution of Newton's dimer lattice equations `IsDimerLatticeSolution` via `travelingWaveAnsatz`. -/
theorem isDimerLatticeSolution_travelingWaveAnsatz {V₁ V₂ : ℝ → ℝ} {m c : ℝ} {p : ℝ → ℝ × ℝ}
    (hp : IsPositionTravelingWave V₁ V₂ m c p) :
    IsDimerLatticeSolution V₁ V₂ m (travelingWaveAnsatz c p) := by
  rcases hp with ⟨hp_smooth, hp_eq⟩
  have hp1 : ContDiff ℝ 2 (Prod.fst ∘ p) := contDiff_fst.comp hp_smooth
  have hp2 : ContDiff ℝ 2 (Prod.snd ∘ p) := contDiff_snd.comp hp_smooth
  refine ⟨fun j ↦ ?_, fun j t ↦ ?_⟩
  · by_cases hj : Odd j
    · have h := second_deriv_comp_linear hp1 j c
      have heq : travelingWaveAnsatz c p j = fun t ↦ (Prod.fst ∘ p) (j - c * t) := by
        ext t; simp [hj]
      rw [heq]; exact ⟨h.1, h.2.1⟩
    · have h := second_deriv_comp_linear hp2 j c
      have heq : travelingWaveAnsatz c p j = fun t ↦ (Prod.snd ∘ p) (j - c * t) := by
        ext t; simp [hj]
      rw [heq]; exact ⟨h.1, h.2.1⟩
  · have hadd : ((j + 1 : ℤ) : ℝ) - c * t = (j - c * t) + 1 := by push_cast; ring
    have hsub : ((j - 1 : ℤ) : ℝ) - c * t = (j - c * t) - 1 := by push_cast; ring
    by_cases hj : Odd j
    · have hj_add : ¬Odd (j + 1) := (odd_add_one_iff_not_odd j).not.mpr (not_not.mpr hj)
      have hj_sub : ¬Odd (j - 1) := (odd_sub_one_iff_not_odd j).not.mpr (not_not.mpr hj)
      have heq : travelingWaveAnsatz c p j = fun s ↦ (Prod.fst ∘ p) (j - c * s) := by
        ext s; simp [hj]
      have h2 := (second_deriv_comp_linear hp1 j c).2.2 t
      simp only [travelingWaveAnsatz_apply, hj, hj_add, hj_sub, ↓reduceIte, one_mul, hadd, hsub]
      rw [heq, h2]
      exact (hp_eq (j - c * t)).1
    · have hj_add : Odd (j + 1) := (odd_add_one_iff_not_odd j).mpr hj
      have hj_sub : Odd (j - 1) := (odd_sub_one_iff_not_odd j).mpr hj
      have heq : travelingWaveAnsatz c p j = fun s ↦ (Prod.snd ∘ p) (j - c * s) := by
        ext s; simp [hj]
      have h2 := (second_deriv_comp_linear hp2 j c).2.2 t
      simp only [travelingWaveAnsatz_apply, hj, hj_add, hj_sub, ↓reduceIte, hadd, hsub]
      rw [heq, h2, show m * (c ^ 2 * deriv (deriv (Prod.snd ∘ p)) (j - c * t)) =
          c ^ 2 * m * deriv (deriv (Prod.snd ∘ p)) (j - c * t) by ring]
      exact (hp_eq (j - c * t)).2

/-- Pointwise evaluation of a periodic Sobolev pair `φ : SobolevPair s` (`s > 1 / 2`) as a
continuous `2π`-periodic map `ℝ → ℝ × ℝ`. -/
def evalSobolevPair {s : ℝ} (hs : 1 / 2 < s) (φ : SobolevPair s) (x : ℝ) : ℝ × ℝ :=
  (CircleRealSobolev.toRealContinuousMap hs φ.fst (x : AddCircle (2 * π)),
   CircleRealSobolev.toRealContinuousMap hs φ.snd (x : AddCircle (2 * π)))

theorem evalSobolevPair_def {s : ℝ} (hs : 1 / 2 < s) (φ : SobolevPair s) :
    evalSobolevPair hs φ = fun x : ℝ ↦
      (CircleRealSobolev.toRealContinuousMap hs φ.fst (x : AddCircle (2 * π)),
       CircleRealSobolev.toRealContinuousMap hs φ.snd (x : AddCircle (2 * π))) := by
  rfl

theorem evalSobolevPair_apply {s : ℝ} (hs : 1 / 2 < s) (φ : SobolevPair s) (x : ℝ) :
    evalSobolevPair hs φ x =
      (CircleRealSobolev.toRealContinuousMap hs φ.fst (x : AddCircle (2 * π)),
       CircleRealSobolev.toRealContinuousMap hs φ.snd (x : AddCircle (2 * π))) := by
  rfl

theorem evalSobolevPair_periodic {s : ℝ} (hs : 1 / 2 < s) (φ : SobolevPair s) (x : ℝ) :
    evalSobolevPair hs φ (x + 2 * π) = evalSobolevPair hs φ x := by
  simp only [evalSobolevPair_apply, AddCircle.coe_add_period]

@[simp]
theorem evalSobolevPair_zero {s : ℝ} (hs : 1 / 2 < s) (x : ℝ) :
    evalSobolevPair hs (0 : SobolevPair s) x = 0 := by
  simp [evalSobolevPair_apply]

@[simp]
theorem evalSobolevPair_add {s : ℝ} (hs : 1 / 2 < s) (φ ψ : SobolevPair s) (x : ℝ) :
    evalSobolevPair hs (φ + ψ) x = evalSobolevPair hs φ x + evalSobolevPair hs ψ x := by
  simp [evalSobolevPair_apply]

@[simp]
theorem evalSobolevPair_sub {s : ℝ} (hs : 1 / 2 < s) (φ ψ : SobolevPair s) (x : ℝ) :
    evalSobolevPair hs (φ - ψ) x = evalSobolevPair hs φ x - evalSobolevPair hs ψ x := by
  simp [evalSobolevPair_apply]

@[simp]
theorem evalSobolevPair_smul {s : ℝ} (hs : 1 / 2 < s) (a : ℝ) (φ : SobolevPair s) (x : ℝ) :
    evalSobolevPair hs (a • φ) x = a • evalSobolevPair hs φ x := by
  simp [evalSobolevPair_apply]

@[simp]
theorem evalSobolevPair_pairInclusion {t s : ℝ} (ht : 1 / 2 < t) (h : t ≤ s)
    (φ : SobolevPair s) (x : ℝ) :
    evalSobolevPair ht (pairInclusion h φ) x = evalSobolevPair (ht.trans_le h) φ x := by
  simp [evalSobolevPair_apply, pairInclusion_apply,
    CircleRealSobolev.toRealContinuousMap_inclusion]

@[simp]
theorem evalSobolevPair_pairShift {s : ℝ} (hs : 1 / 2 < s) (θ : ℝ) (φ : SobolevPair s) (x : ℝ) :
    evalSobolevPair hs (pairShift θ φ) x = evalSobolevPair hs φ (x + θ) := by
  simp [evalSobolevPair_apply, pairShift_apply, CircleRealSobolev.toRealContinuousMap_shift]

end LatticeAndAnsatz

/-! ### Difference operators, componentwise multiplication, potentials, and `Phib` -/

section DifferenceAndPotentials

/-- Forward dimer difference operator `Δ_+(ω)(φ₁, φ₂) = (-φ₁ + S^ω φ₂, φ₁ - S^{-ω} φ₂)` on
`SobolevPair s`. -/
def DeltaPlus {s : ℝ} (ω : ℝ) : SobolevPair s →L[ℝ] SobolevPair s :=
  pairDiagCLM (-ContinuousLinearMap.id ℝ _) (-CircleRealSobolev.shiftCLM s (-ω)) +
    pairOffDiagCLM (CircleRealSobolev.shiftCLM s ω) (ContinuousLinearMap.id ℝ _)

theorem DeltaPlus_def {s : ℝ} (ω : ℝ) :
    DeltaPlus (s := s) ω =
      pairDiagCLM (-ContinuousLinearMap.id ℝ _) (-CircleRealSobolev.shiftCLM s (-ω)) +
        pairOffDiagCLM (CircleRealSobolev.shiftCLM s ω) (ContinuousLinearMap.id ℝ _) := by
  rfl

/-- Backward dimer difference operator `Δ_-(ω)(η₁, η₂) = (η₁ - η₂, -S^{-ω} η₁ + S^ω η₂)` on
`SobolevPair s`. -/
def DeltaMinus {s : ℝ} (ω : ℝ) : SobolevPair s →L[ℝ] SobolevPair s :=
  pairDiagCLM (ContinuousLinearMap.id ℝ _) (CircleRealSobolev.shiftCLM s ω) +
    pairOffDiagCLM (-ContinuousLinearMap.id ℝ _) (-CircleRealSobolev.shiftCLM s (-ω))

theorem DeltaMinus_def {s : ℝ} (ω : ℝ) :
    DeltaMinus (s := s) ω =
      pairDiagCLM (ContinuousLinearMap.id ℝ _) (CircleRealSobolev.shiftCLM s ω) +
        pairOffDiagCLM (-ContinuousLinearMap.id ℝ _) (-CircleRealSobolev.shiftCLM s (-ω)) := by
  rfl

theorem DeltaPlus_apply {s : ℝ} (ω : ℝ) (φ : SobolevPair s) :
    DeltaPlus ω φ =
      WithLp.toLp 2 (-φ.fst + CircleRealSobolev.shift ω φ.snd,
        φ.fst - CircleRealSobolev.shift (-ω) φ.snd) := by
  refine WithLp.ofLp_injective 2 ?_
  ext1 <;> simp [DeltaPlus_def, pairDiagCLM_apply, pairOffDiagCLM_apply, sub_eq_add_neg, add_comm]

@[simp]
theorem DeltaPlus_fst {s : ℝ} (ω : ℝ) (φ : SobolevPair s) :
    (DeltaPlus ω φ).fst = -φ.fst + CircleRealSobolev.shift ω φ.snd := by
  rw [DeltaPlus_apply]; rfl

@[simp]
theorem DeltaPlus_snd {s : ℝ} (ω : ℝ) (φ : SobolevPair s) :
    (DeltaPlus ω φ).snd = φ.fst - CircleRealSobolev.shift (-ω) φ.snd := by
  rw [DeltaPlus_apply]; rfl

theorem DeltaMinus_apply {s : ℝ} (ω : ℝ) (η : SobolevPair s) :
    DeltaMinus ω η =
      WithLp.toLp 2 (η.fst - η.snd,
        -CircleRealSobolev.shift (-ω) η.fst + CircleRealSobolev.shift ω η.snd) := by
  refine WithLp.ofLp_injective 2 ?_
  ext1 <;> simp [DeltaMinus_def, pairDiagCLM_apply, pairOffDiagCLM_apply, sub_eq_add_neg, add_comm]

@[simp]
theorem DeltaMinus_fst {s : ℝ} (ω : ℝ) (η : SobolevPair s) :
    (DeltaMinus ω η).fst = η.fst - η.snd := by
  rw [DeltaMinus_apply]; rfl

@[simp]
theorem DeltaMinus_snd {s : ℝ} (ω : ℝ) (η : SobolevPair s) :
    (DeltaMinus ω η).snd =
      -CircleRealSobolev.shift (-ω) η.fst + CircleRealSobolev.shift ω η.snd := by
  rw [DeltaMinus_apply]; rfl

@[simp]
theorem pairInclusion_DeltaPlus {r s : ℝ} (h : r ≤ s) (ω : ℝ) (φ : SobolevPair s) :
    pairInclusion h (DeltaPlus ω φ) = DeltaPlus ω (pairInclusion h φ) := by
  refine WithLp.ofLp_injective 2 ?_
  ext1 <;> simp [pairInclusion_apply, CircleRealSobolev.inclusion_shift]

@[simp]
theorem pairInclusion_DeltaMinus {r s : ℝ} (h : r ≤ s) (ω : ℝ) (η : SobolevPair s) :
    pairInclusion h (DeltaMinus ω η) = DeltaMinus ω (pairInclusion h η) := by
  refine WithLp.ofLp_injective 2 ?_
  ext1 <;> simp [pairInclusion_apply, CircleRealSobolev.inclusion_shift]

theorem DeltaPlus_pairShift {s : ℝ} (ω θ : ℝ) (φ : SobolevPair s) :
    DeltaPlus ω (pairShift θ φ) = pairShift θ (DeltaPlus ω φ) := by
  refine WithLp.ofLp_injective 2 ?_
  ext1 <;> simp [pairShift_apply, ← CircleRealSobolev.shift_add, add_comm]

theorem DeltaMinus_pairShift {s : ℝ} (ω θ : ℝ) (η : SobolevPair s) :
    DeltaMinus ω (pairShift θ η) = pairShift θ (DeltaMinus ω η) := by
  refine WithLp.ofLp_injective 2 ?_
  ext1 <;> simp [pairShift_apply, ← CircleRealSobolev.shift_add, add_comm]

@[simp]
theorem DeltaPlus_nub0 {s : ℝ} (ω : ℝ) : DeltaPlus ω (nub0 (s := s)) = 0 := by
  refine WithLp.ofLp_injective 2 ?_
  ext1 <;> simp [CircleRealSobolev.shift_constMode]

theorem norm_DeltaPlus_le {s : ℝ} (ω : ℝ) (φ : SobolevPair s) :
    ‖DeltaPlus ω φ‖ ≤ 2 * ‖φ‖ := by
  have h0 : 0 ≤ 2 * ‖φ‖ := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 ?_
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  have h1 : ‖(DeltaPlus ω φ).fst‖ ≤ ‖φ.fst‖ + ‖φ.snd‖ := by
    rw [DeltaPlus_fst]
    exact (norm_add_le _ _).trans (by simp [(CircleRealSobolev.shift ω).norm_map])
  have h2 : ‖(DeltaPlus ω φ).snd‖ ≤ ‖φ.fst‖ + ‖φ.snd‖ := by
    rw [DeltaPlus_snd]
    exact (norm_sub_le _ _).trans (by simp [(CircleRealSobolev.shift (-ω)).norm_map])
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  nlinarith [sq_nonneg (‖φ.fst‖ - ‖φ.snd‖)]

theorem norm_DeltaMinus_le {s : ℝ} (ω : ℝ) (η : SobolevPair s) :
    ‖DeltaMinus ω η‖ ≤ 2 * ‖η‖ := by
  have h0 : 0 ≤ 2 * ‖η‖ := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 ?_
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  have h1 : ‖(DeltaMinus ω η).fst‖ ≤ ‖η.fst‖ + ‖η.snd‖ := by
    rw [DeltaMinus_fst]; exact norm_sub_le _ _
  have h2 : ‖(DeltaMinus ω η).snd‖ ≤ ‖η.fst‖ + ‖η.snd‖ := by
    rw [DeltaMinus_snd]
    exact (norm_add_le _ _).trans (by
      simp [(CircleRealSobolev.shift (-ω)).norm_map, (CircleRealSobolev.shift ω).norm_map])
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  nlinarith [sq_nonneg (‖η.fst‖ - ‖η.snd‖)]

/-- Skew-adjointness relation `⟨Δ_+(ω) φ, η⟩ = -⟨φ, Δ_-(ω) η⟩` on `SobolevPair 0`. -/
theorem inner_DeltaPlus_eq_neg_inner_DeltaMinus (ω : ℝ) (φ η : SobolevPair 0) :
    inner ℝ (DeltaPlus ω φ) η = -inner ℝ φ (DeltaMinus ω η) := by
  change inner ℝ (DeltaPlus ω φ).fst η.fst + inner ℝ (DeltaPlus ω φ).snd η.snd =
    -(inner ℝ φ.fst (DeltaMinus ω η).fst + inner ℝ φ.snd (DeltaMinus ω η).snd)
  simp only [DeltaPlus_fst, DeltaPlus_snd, DeltaMinus_fst, DeltaMinus_snd, inner_add_left,
    inner_sub_left, inner_neg_left, inner_add_right, inner_sub_right, inner_neg_right,
    CircleRealSobolev.inner_shift, neg_neg]
  ring

/-- Componentwise Banach-algebra multiplication on `SobolevPair s` for `s > 1 / 2`. -/
def pairMul {s : ℝ} (hs : 1 / 2 < s) (u v : SobolevPair s) : SobolevPair s :=
  WithLp.toLp 2 (CircleRealSobolev.mul hs u.fst v.fst, CircleRealSobolev.mul hs u.snd v.snd)

theorem pairMul_def {s : ℝ} (hs : 1 / 2 < s) :
    pairMul hs = fun u v : SobolevPair s ↦
      WithLp.toLp 2 (CircleRealSobolev.mul hs u.fst v.fst,
        CircleRealSobolev.mul hs u.snd v.snd) := by
  rfl

@[simp]
theorem pairMul_fst {s : ℝ} (hs : 1 / 2 < s) (u v : SobolevPair s) :
    (pairMul hs u v).fst = CircleRealSobolev.mul hs u.fst v.fst := by
  rfl

@[simp]
theorem pairMul_snd {s : ℝ} (hs : 1 / 2 < s) (u v : SobolevPair s) :
    (pairMul hs u v).snd = CircleRealSobolev.mul hs u.snd v.snd := by
  rfl

/-- Constant pair `(1, 1)` in `SobolevPair s`. -/
def oneb {s : ℝ} : SobolevPair s :=
  pairConstMode 1 1

theorem oneb_def {s : ℝ} : (oneb : SobolevPair s) = pairConstMode 1 1 := by
  rfl

@[simp]
theorem pairInclusion_oneb {r s : ℝ} (h : r ≤ s) :
    pairInclusion h (oneb (s := s)) = oneb (s := r) :=
  pairInclusion_pairConstMode h 1 1

/-- Componentwise product inner-product identity `⟨u · v, oneb⟩ = ⟨u, v⟩` in `L²_per(ℝ²)`. -/
theorem inner_pairMul_oneb {s : ℝ} (hs : 1 / 2 < s) (u v : SobolevPair s) :
    inner ℝ (pairInclusion (by linarith : (0 : ℝ) ≤ s) (pairMul hs u v)) (oneb (s := 0)) =
      inner ℝ (pairInclusion (by linarith : (0 : ℝ) ≤ s) u)
        (pairInclusion (by linarith : (0 : ℝ) ≤ s) v) := by
  have hcomp (a b : CircleRealSobolev s) :
      inner ℝ (CircleRealSobolev.inclusion (by linarith : (0 : ℝ) ≤ s)
          (CircleRealSobolev.mul hs a b)) (CircleRealSobolev.constMode 1) =
        inner ℝ (CircleRealSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) a)
          (CircleRealSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) b) := by
    have hc : CircleRealSobolev.constMode (s := 0) 1 =
        CircleRealSobolev.inclusion (by linarith : (0 : ℝ) ≤ s)
          (CircleRealSobolev.constMode 1) :=
      (CircleRealSobolev.inclusion_constMode _ 1).symm
    rw [hc, CircleRealSobolev.inner_zero_eq_integral_haarAddCircle hs hs,
      CircleRealSobolev.inner_zero_eq_integral_haarAddCircle hs hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [CircleRealSobolev.toRealContinuousMap_mul]
    simp only [ContinuousMap.coe_mul, Pi.mul_apply,
      CircleRealSobolev.toRealContinuousMap_constMode hs 1 x, mul_one]
  rw [oneb_def]
  simp only [pairInclusion_apply, WithLp.prod_inner_apply, pairMul_fst, pairMul_snd]
  change inner ℝ (CircleRealSobolev.inclusion (by linarith : (0 : ℝ) ≤ s)
      (CircleRealSobolev.mul hs u.fst v.fst)) (CircleRealSobolev.constMode 1) +
    inner ℝ (CircleRealSobolev.inclusion (by linarith : (0 : ℝ) ≤ s)
      (CircleRealSobolev.mul hs u.snd v.snd)) (CircleRealSobolev.constMode 1) = _
  rw [hcomp u.fst v.fst, hcomp u.snd v.snd]

/-- Componentwise Nemytskii potential map `Vb(p₁, p₂) = (V₁ ∘ p₁, V₂ ∘ p₂)` on `SobolevPair s`. -/
def potentialMap {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (p : SobolevPair s) : SobolevPair s :=
  WithLp.toLp 2 (CircleRealSobolev.nemytskii hs V₁ p.fst, CircleRealSobolev.nemytskii hs V₂ p.snd)

theorem potentialMap_def {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) :
    potentialMap hs V₁ V₂ = fun p : SobolevPair s ↦
      WithLp.toLp 2 (CircleRealSobolev.nemytskii hs V₁ p.fst,
        CircleRealSobolev.nemytskii hs V₂ p.snd) := by
  rfl

@[simp]
theorem potentialMap_fst {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (p : SobolevPair s) :
    (potentialMap hs V₁ V₂ p).fst = CircleRealSobolev.nemytskii hs V₁ p.fst := by
  rfl

@[simp]
theorem potentialMap_snd {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (p : SobolevPair s) :
    (potentialMap hs V₁ V₂ p).snd = CircleRealSobolev.nemytskii hs V₂ p.snd := by
  rfl

/-- Componentwise Nemytskii force map `Vb'(p₁, p₂) = (V₁' ∘ p₁, V₂' ∘ p₂)` on `SobolevPair s`. -/
def forceMap {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (p : SobolevPair s) : SobolevPair s :=
  WithLp.toLp 2 (CircleRealSobolev.nemytskii hs (deriv V₁) p.fst,
    CircleRealSobolev.nemytskii hs (deriv V₂) p.snd)

theorem forceMap_def {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) :
    forceMap hs V₁ V₂ = fun p : SobolevPair s ↦
      WithLp.toLp 2 (CircleRealSobolev.nemytskii hs (deriv V₁) p.fst,
        CircleRealSobolev.nemytskii hs (deriv V₂) p.snd) := by
  rfl

@[simp]
theorem forceMap_fst {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (p : SobolevPair s) :
    (forceMap hs V₁ V₂ p).fst = CircleRealSobolev.nemytskii hs (deriv V₁) p.fst := by
  rfl

@[simp]
theorem forceMap_snd {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (p : SobolevPair s) :
    (forceMap hs V₁ V₂ p).snd = CircleRealSobolev.nemytskii hs (deriv V₂) p.snd := by
  rfl

theorem potentialMap_pairShift {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (θ : ℝ)
    (p : SobolevPair s) :
    potentialMap hs V₁ V₂ (pairShift θ p) = pairShift θ (potentialMap hs V₁ V₂ p) := by
  refine WithLp.ofLp_injective 2 ?_
  ext1 <;> simp [pairShift_apply, CircleRealSobolev.shift_nemytskii]

theorem forceMap_pairShift {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (θ : ℝ)
    (p : SobolevPair s) :
    forceMap hs V₁ V₂ (pairShift θ p) = pairShift θ (forceMap hs V₁ V₂ p) := by
  refine WithLp.ofLp_injective 2 ?_
  ext1 <;> simp [pairShift_apply, CircleRealSobolev.shift_nemytskii]

/-- Fréchet derivative operator of `potentialMap`, acting by `q ↦ forceMap p · q`. -/
def potentialMapFDeriv {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (p : SobolevPair s) :
    SobolevPair s →L[ℝ] SobolevPair s :=
  pairDiagCLM (CircleRealSobolev.nemytskiiFDeriv hs V₁ p.fst)
    (CircleRealSobolev.nemytskiiFDeriv hs V₂ p.snd)

theorem potentialMapFDeriv_def {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ) (p : SobolevPair s) :
    potentialMapFDeriv hs V₁ V₂ p =
      pairDiagCLM (CircleRealSobolev.nemytskiiFDeriv hs V₁ p.fst)
        (CircleRealSobolev.nemytskiiFDeriv hs V₂ p.snd) := by
  rfl

@[simp]
theorem potentialMapFDeriv_apply {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ)
    (p q : SobolevPair s) :
    potentialMapFDeriv hs V₁ V₂ p q = pairMul hs (forceMap hs V₁ V₂ p) q := by
  refine WithLp.ofLp_injective 2 ?_
  ext1 <;> simp [potentialMapFDeriv_def, pairDiagCLM_apply, CircleRealSobolev.nemytskiiFDeriv_apply]

/-- Fréchet differentiability of `potentialMap` on `SobolevPair s` (`s ≥ 2`), with derivative
`q ↦ pairMul (forceMap V₁ V₂ p) q`. -/
theorem hasFDerivAt_potentialMap {s : ℝ} (hs2 : 2 ≤ s) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⌈s⌉₊ + 1 : ℕ) V₁) (hV₂ : ContDiff ℝ (⌈s⌉₊ + 1 : ℕ) V₂)
    (p : SobolevPair s) :
    HasFDerivAt (potentialMap (by linarith : 1 / 2 < s) V₁ V₂)
      (potentialMapFDeriv (by linarith : 1 / 2 < s) V₁ V₂ p) p := by
  let E := WithLp.prodContinuousLinearEquiv 2 ℝ (CircleRealSobolev s) (CircleRealSobolev s)
  have h1 := (CircleRealSobolev.hasFDerivAt_nemytskii hs2 hV₁ p.fst).comp p
    ((ContinuousLinearMap.fst ℝ (CircleRealSobolev s) (CircleRealSobolev s)).comp
      E.toContinuousLinearMap).hasFDerivAt
  have h2 := (CircleRealSobolev.hasFDerivAt_nemytskii hs2 hV₂ p.snd).comp p
    ((ContinuousLinearMap.snd ℝ (CircleRealSobolev s) (CircleRealSobolev s)).comp
      E.toContinuousLinearMap).hasFDerivAt
  exact (E.symm.toContinuousLinearMap.hasFDerivAt.comp p (h1.prodMk h2)).congr_fderiv (by
    ext q; refine WithLp.ofLp_injective 2 ?_; ext1 <;> rfl)

/-- The nonlinear periodic traveling-wave operator `Φ_c(φ, ω)` mapping `SobolevPair s × ℝ` into
`SobolevPair r` for `2 ≤ s` and `r + 2 ≤ s`. -/
def PhibAt {r s : ℝ} (hs2 : 2 ≤ s) (hrs : r + 2 ≤ s) (V₁ V₂ : ℝ → ℝ) (m c : ℝ)
    (φ : SobolevPair s) (ω : ℝ) : SobolevPair r :=
  (c ^ 2 * ω ^ 2) • mulMassMatrix m (pairSecondDeriv hrs φ) +
    pairInclusion (by linarith : r ≤ s)
      (WithLp.toLp 2
        (CircleRealSobolev.nemytskii (by linarith : 1 / 2 < s) (deriv V₂)
            (φ.fst - CircleRealSobolev.shift (-ω) φ.snd) -
          CircleRealSobolev.nemytskii (by linarith : 1 / 2 < s) (deriv V₁)
            (CircleRealSobolev.shift ω φ.snd - φ.fst),
         CircleRealSobolev.nemytskii (by linarith : 1 / 2 < s) (deriv V₁)
            (φ.snd - CircleRealSobolev.shift (-ω) φ.fst) -
          CircleRealSobolev.nemytskii (by linarith : 1 / 2 < s) (deriv V₂)
            (CircleRealSobolev.shift ω φ.fst - φ.snd)))

/-- The periodic traveling-wave operator `Φ_c : SobolevPair 2 × ℝ → SobolevPair 0`. -/
abbrev Phib (V₁ V₂ : ℝ → ℝ) (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) : SobolevPair 0 :=
  PhibAt (r := 0) (s := 2) le_rfl (by norm_num) V₁ V₂ m c φ ω

theorem PhibAt_apply {r s : ℝ} (hs2 : 2 ≤ s) (hrs : r + 2 ≤ s) (V₁ V₂ : ℝ → ℝ) (m c : ℝ)
    (φ : SobolevPair s) (ω : ℝ) :
    PhibAt hs2 hrs V₁ V₂ m c φ ω =
      (c ^ 2 * ω ^ 2) • mulMassMatrix m (pairSecondDeriv hrs φ) +
        pairInclusion (by linarith : r ≤ s)
          (WithLp.toLp 2
            (CircleRealSobolev.nemytskii (by linarith : 1 / 2 < s) (deriv V₂)
                (φ.fst - CircleRealSobolev.shift (-ω) φ.snd) -
              CircleRealSobolev.nemytskii (by linarith : 1 / 2 < s) (deriv V₁)
                (CircleRealSobolev.shift ω φ.snd - φ.fst),
             CircleRealSobolev.nemytskii (by linarith : 1 / 2 < s) (deriv V₁)
                (φ.snd - CircleRealSobolev.shift (-ω) φ.fst) -
              CircleRealSobolev.nemytskii (by linarith : 1 / 2 < s) (deriv V₂)
                (CircleRealSobolev.shift ω φ.fst - φ.snd))) := by
  rfl

/-- Factored difference-operator form `Φ_c(φ, ω) = c² ω² M φ'' - Δ_-(ω) Vb'(Δ_+(ω) φ)`. -/
theorem PhibAt_eq_sub_DeltaMinus {r s : ℝ} (hs2 : 2 ≤ s) (hrs : r + 2 ≤ s) (V₁ V₂ : ℝ → ℝ)
    (m c : ℝ) (φ : SobolevPair s) (ω : ℝ) :
    PhibAt hs2 hrs V₁ V₂ m c φ ω =
      (c ^ 2 * ω ^ 2) • mulMassMatrix m (pairSecondDeriv hrs φ) -
        DeltaMinus ω (pairInclusion (by linarith : r ≤ s)
          (forceMap (by linarith : 1 / 2 < s) V₁ V₂ (DeltaPlus ω φ))) := by
  rw [PhibAt_apply, ← pairInclusion_DeltaMinus]
  conv_rhs => rw [sub_eq_add_neg]
  congr 1
  have hs : (1 / 2 : ℝ) < s := by linarith
  have h1 : -φ.fst + CircleRealSobolev.shift ω φ.snd =
      CircleRealSobolev.shift ω φ.snd - φ.fst := by abel
  have hshift1 :
      CircleRealSobolev.shift (-ω) (CircleRealSobolev.nemytskii hs (deriv V₁)
          (CircleRealSobolev.shift ω φ.snd - φ.fst)) =
        CircleRealSobolev.nemytskii hs (deriv V₁)
          (φ.snd - CircleRealSobolev.shift (-ω) φ.fst) := by
    rw [CircleRealSobolev.shift_nemytskii, map_sub, ← CircleRealSobolev.shift_add,
      neg_add_cancel, CircleRealSobolev.shift_zero]
  have hshift2 :
      CircleRealSobolev.shift ω (CircleRealSobolev.nemytskii hs (deriv V₂)
          (φ.fst - CircleRealSobolev.shift (-ω) φ.snd)) =
        CircleRealSobolev.nemytskii hs (deriv V₂)
          (CircleRealSobolev.shift ω φ.fst - φ.snd) := by
    rw [CircleRealSobolev.shift_nemytskii, map_sub, ← CircleRealSobolev.shift_add,
      add_neg_cancel, CircleRealSobolev.shift_zero]
  have hpair :
      WithLp.toLp 2
          (CircleRealSobolev.nemytskii hs (deriv V₂)
              (φ.fst - CircleRealSobolev.shift (-ω) φ.snd) -
            CircleRealSobolev.nemytskii hs (deriv V₁)
              (CircleRealSobolev.shift ω φ.snd - φ.fst),
           CircleRealSobolev.nemytskii hs (deriv V₁)
              (φ.snd - CircleRealSobolev.shift (-ω) φ.fst) -
            CircleRealSobolev.nemytskii hs (deriv V₂)
              (CircleRealSobolev.shift ω φ.fst - φ.snd)) =
        -(DeltaMinus ω (forceMap hs V₁ V₂ (DeltaPlus ω φ))) := by
    refine WithLp.ofLp_injective 2 ?_
    ext1
    · change CircleRealSobolev.nemytskii hs (deriv V₂)
          (φ.fst - CircleRealSobolev.shift (-ω) φ.snd) -
        CircleRealSobolev.nemytskii hs (deriv V₁)
          (CircleRealSobolev.shift ω φ.snd - φ.fst) =
        -(DeltaMinus ω (forceMap hs V₁ V₂ (DeltaPlus ω φ))).fst
      simp only [DeltaMinus_fst, forceMap_fst, forceMap_snd, DeltaPlus_fst, DeltaPlus_snd, h1]
      abel
    · change CircleRealSobolev.nemytskii hs (deriv V₁)
          (φ.snd - CircleRealSobolev.shift (-ω) φ.fst) -
        CircleRealSobolev.nemytskii hs (deriv V₂)
          (CircleRealSobolev.shift ω φ.fst - φ.snd) =
        -(DeltaMinus ω (forceMap hs V₁ V₂ (DeltaPlus ω φ))).snd
      simp only [DeltaMinus_snd, forceMap_fst, forceMap_snd, DeltaPlus_fst, DeltaPlus_snd, h1,
        hshift1, hshift2]
      abel
  rw [hpair, map_neg]

/-- Rewritten formula `Phib V₁ V₂ m c φ ω = c² ω² M φ'' - Δ_-(ω) Vb'(Δ_+(ω) φ)`. -/
theorem Phib_eq_sub_DeltaMinus (V₁ V₂ : ℝ → ℝ) (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    Phib V₁ V₂ m c φ ω =
      (c ^ 2 * ω ^ 2) • mulMassMatrix m (pairSecondDeriv (by norm_num) φ) -
        DeltaMinus ω (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
          (forceMap (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂ (DeltaPlus ω φ))) :=
  PhibAt_eq_sub_DeltaMinus le_rfl (by norm_num) V₁ V₂ m c φ ω

theorem PhibAt_zero {r s : ℝ} (hs2 : 2 ≤ s) (hrs : r + 2 ≤ s) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : deriv V₁ 0 = 0) (hV₂ : deriv V₂ 0 = 0) (m c ω : ℝ) :
    PhibAt hs2 hrs V₁ V₂ m c 0 ω = 0 := by
  rw [PhibAt_eq_sub_DeltaMinus, map_zero, map_zero, smul_zero, zero_sub]
  have hf0 : forceMap (by linarith : 1 / 2 < s) V₁ V₂ 0 = 0 := by
    refine WithLp.ofLp_injective 2 ?_
    ext1 <;> simp [CircleRealSobolev.nemytskii_zero, hV₁, hV₂]
  rw [map_zero, hf0, map_zero, map_zero, neg_zero]

theorem Phib_zero {V₁ V₂ : ℝ → ℝ} (hV₁ : deriv V₁ 0 = 0) (hV₂ : deriv V₂ 0 = 0)
    (m c ω : ℝ) :
    Phib V₁ V₂ m c 0 ω = 0 :=
  PhibAt_zero le_rfl (by norm_num) hV₁ hV₂ m c ω

theorem PhibAt_pairInclusion {r s t : ℝ} (hs2 : 2 ≤ s) (hst : s ≤ t) (hrs : r + 2 ≤ s)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⌈t⌉₊ + 1 : ℕ) V₁) (hV₂ : ContDiff ℝ (⌈t⌉₊ + 1 : ℕ) V₂)
    (m c : ℝ) (φ : SobolevPair t) (ω : ℝ) :
    PhibAt hs2 hrs V₁ V₂ m c (pairInclusion hst φ) ω =
      PhibAt (hs2.trans hst) (by linarith) V₁ V₂ m c φ ω := by
  have ht2 : 2 ≤ t := hs2.trans hst
  have hs : (1 / 2 : ℝ) < s := by linarith
  have ht : (1 / 2 : ℝ) < t := by linarith
  have hdV₁ : ContDiff ℝ ⌈t⌉₊ (deriv V₁) :=
    (show ContDiff ℝ (((⌈t⌉₊ : ℕ) : WithTop ℕ∞) + 1) V₁ by exact_mod_cast hV₁).deriv'
  have hdV₂ : ContDiff ℝ ⌈t⌉₊ (deriv V₂) :=
    (show ContDiff ℝ (((⌈t⌉₊ : ℕ) : WithTop ℕ∞) + 1) V₂ by exact_mod_cast hV₂).deriv'
  rw [PhibAt_eq_sub_DeltaMinus, PhibAt_eq_sub_DeltaMinus]
  have h2nd : pairSecondDeriv hrs (pairInclusion hst φ) = pairSecondDeriv (by linarith) φ :=
    ext_coeffPair fun n ↦ by simp
  have hf : pairInclusion (by linarith : r ≤ s)
        (forceMap hs V₁ V₂ (DeltaPlus ω (pairInclusion hst φ))) =
      pairInclusion (by linarith : r ≤ t)
        (forceMap ht V₁ V₂ (DeltaPlus ω φ)) := by
    rw [← pairInclusion_DeltaPlus, ← pairInclusion_pairInclusion (by linarith : r ≤ s) hst]
    congr 1
    refine WithLp.ofLp_injective 2 ?_
    ext1
    · change (forceMap hs V₁ V₂ (pairInclusion hst (DeltaPlus ω φ))).fst =
        (pairInclusion hst (forceMap ht V₁ V₂ (DeltaPlus ω φ))).fst
      simp only [forceMap_fst, pairInclusion_apply]
      exact (CircleRealSobolev.inclusion_nemytskii ht2 hs hst hdV₁ (DeltaPlus ω φ).fst).symm
    · change (forceMap hs V₁ V₂ (pairInclusion hst (DeltaPlus ω φ))).snd =
        (pairInclusion hst (forceMap ht V₁ V₂ (DeltaPlus ω φ))).snd
      simp only [forceMap_snd, pairInclusion_apply]
      exact (CircleRealSobolev.inclusion_nemytskii ht2 hs hst hdV₂ (DeltaPlus ω φ).snd).symm
  rw [h2nd, hf]

/-- Partial Fréchet derivative operator `D_φ Φ_c(φ, ω) : SobolevPair 2 →L[ℝ] SobolevPair 0`. -/
def PhibFDerivFst (V₁ V₂ : ℝ → ℝ) (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    SobolevPair 2 →L[ℝ] SobolevPair 0 :=
  (c ^ 2 * ω ^ 2) • (mulMassMatrix m).comp (pairSecondDeriv (by norm_num)) -
    (DeltaMinus ω).comp ((pairInclusion (by norm_num : (0 : ℝ) ≤ 2)).comp
      ((potentialMapFDeriv (by norm_num : (1 / 2 : ℝ) < 2) (deriv V₁) (deriv V₂)
        (DeltaPlus ω φ)).comp (DeltaPlus ω)))

theorem PhibFDerivFst_def (V₁ V₂ : ℝ → ℝ) (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    PhibFDerivFst V₁ V₂ m c φ ω =
      (c ^ 2 * ω ^ 2) • (mulMassMatrix m).comp (pairSecondDeriv (by norm_num)) -
        (DeltaMinus ω).comp ((pairInclusion (by norm_num : (0 : ℝ) ≤ 2)).comp
          ((potentialMapFDeriv (by norm_num : (1 / 2 : ℝ) < 2) (deriv V₁) (deriv V₂)
            (DeltaPlus ω φ)).comp (DeltaPlus ω))) := by
  rfl

@[simp]
theorem PhibFDerivFst_apply (V₁ V₂ : ℝ → ℝ) (m c : ℝ) (φ η : SobolevPair 2) (ω : ℝ) :
    PhibFDerivFst V₁ V₂ m c φ ω η =
      (c ^ 2 * ω ^ 2) • mulMassMatrix m (pairSecondDeriv (by norm_num) η) -
        DeltaMinus ω (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
          (pairMul (by norm_num : (1 / 2 : ℝ) < 2)
            (forceMap (by norm_num : (1 / 2 : ℝ) < 2) (deriv V₁) (deriv V₂) (DeltaPlus ω φ))
            (DeltaPlus ω η))) := by
  simp [PhibFDerivFst_def]

/-- Partial Fréchet differentiability of `Phib` with respect to `φ` at every `(φ, ω)`. -/
theorem hasFDerivAt_Phib_fst {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁) (hV₂ : ContDiff ℝ 4 V₂)
    (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    HasFDerivAt (fun ψ ↦ Phib V₁ V₂ m c ψ ω) (PhibFDerivFst V₁ V₂ m c φ ω) φ := by
  have hdV₁ : ContDiff ℝ (⌈(2 : ℝ)⌉₊ + 1 : ℕ) (deriv V₁) := by
    have hceil : (⌈(2 : ℝ)⌉₊ + 1 : ℕ) = 3 := by norm_num
    rw [hceil]
    exact (show ContDiff ℝ ((3 : WithTop ℕ∞) + 1) V₁ from hV₁).deriv'
  have hdV₂ : ContDiff ℝ (⌈(2 : ℝ)⌉₊ + 1 : ℕ) (deriv V₂) := by
    have hceil : (⌈(2 : ℝ)⌉₊ + 1 : ℕ) = 3 := by norm_num
    rw [hceil]
    exact (show ContDiff ℝ ((3 : WithTop ℕ∞) + 1) V₂ from hV₂).deriv'
  have hlin : HasFDerivAt
      (fun ψ : SobolevPair 2 ↦
        (c ^ 2 * ω ^ 2) • mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) ψ))
      ((c ^ 2 * ω ^ 2) •
        (mulMassMatrix m).comp (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2))) φ :=
    ((c ^ 2 * ω ^ 2) •
      (mulMassMatrix m).comp (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2))).hasFDerivAt
  have hforce : HasFDerivAt (forceMap (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂)
      (potentialMapFDeriv (by norm_num : (1 / 2 : ℝ) < 2) (deriv V₁) (deriv V₂) (DeltaPlus ω φ))
      (DeltaPlus ω φ) :=
    hasFDerivAt_potentialMap le_rfl hdV₁ hdV₂ (DeltaPlus ω φ)
  have hnl := ((DeltaMinus (s := 0) ω).comp (pairInclusion (by norm_num : (0 : ℝ) ≤ 2))).hasFDerivAt
    |>.comp φ (hforce.comp φ (DeltaPlus ω).hasFDerivAt)
  refine ((hlin.sub hnl).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ψ ↦ Phib_eq_sub_DeltaMinus V₁ V₂ m c ψ ω)).congr_fderiv
    ?_
  rfl

theorem fderiv_Phib_fst {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁) (hV₂ : ContDiff ℝ 4 V₂)
    (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    fderiv ℝ (fun ψ ↦ Phib V₁ V₂ m c ψ ω) φ = PhibFDerivFst V₁ V₂ m c φ ω :=
  (hasFDerivAt_Phib_fst hV₁ hV₂ m c φ ω).fderiv

/-- Linearization of `Phib` at `φ = 0`: `D_φ Φ_c(0, ω) = L_c[ω]`. -/
theorem hasFDerivAt_Phib_zero {V₁ V₂ : ℝ → ℝ} {κ : ℝ} (hV₁ : ContDiff ℝ 4 V₁)
    (hV₂ : ContDiff ℝ 4 V₂) (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (m c ω : ℝ) :
    HasFDerivAt (fun φ ↦ Phib V₁ V₂ m c φ ω) (linL 0 2 (by norm_num) κ m c ω) 0 := by
  refine (hasFDerivAt_Phib_fst hV₁ hV₂ m c 0 ω).congr_fderiv ?_
  ext η
  rw [PhibFDerivFst_apply, map_zero]
  have hs : (1 / 2 : ℝ) < 2 := by norm_num
  have hf0 : forceMap hs (deriv V₁) (deriv V₂) 0 = pairConstMode 1 κ := by
    refine WithLp.ofLp_injective 2 ?_
    ext1 <;> simp [CircleRealSobolev.nemytskii_zero, hV₁'', hV₂'']
  have hmul : pairMul hs (pairConstMode 1 κ) (DeltaPlus ω η) =
      WithLp.toLp 2 ((DeltaPlus ω η).fst, κ • (DeltaPlus ω η).snd) := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change CircleRealSobolev.mul hs (CircleRealSobolev.constMode 1) (DeltaPlus ω η).fst =
        (DeltaPlus ω η).fst
      exact CircleRealSobolev.one_mul hs _
    · change CircleRealSobolev.mul hs (CircleRealSobolev.constMode κ) (DeltaPlus ω η).snd =
        κ • (DeltaPlus ω η).snd
      refine CircleRealSobolev.toRealContinuousMap_injective hs (ContinuousMap.ext fun x ↦ ?_)
      simp; ring
  rw [hf0, hmul]
  apply ext_coeffPair
  intro n
  have h1 : Complex.exp (I * n * ω) = Complex.exp (I * (ω : ℂ) * n) := by
    congr 1; ring
  have h2 : Complex.exp (I * n * -ω) = Complex.exp (-I * (ω : ℂ) * n) := by
    congr 1; ring
  have hexp1 : Complex.exp (I * n * -ω) * Complex.exp (I * n * ω) = 1 := by
    rw [← Complex.exp_add, show I * (n : ℂ) * (-ω : ℂ) + I * n * ω = 0 by ring, Complex.exp_zero]
  have hexp2 : Complex.exp (I * n * ω) * Complex.exp (I * n * -ω) = 1 := by
    rw [mul_comm, hexp1]
  have hinc0 (a b : CircleRealSobolev 2) :
      (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (WithLp.toLp 2 (a, b))).fst.coeff n =
        a.coeff n := by
    simp only [pairInclusion_apply, WithLp.toLp_fst, CircleRealSobolev.coeff_inclusion]
  have hinc1 (a b : CircleRealSobolev 2) :
      (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (WithLp.toLp 2 (a, b))).snd.coeff n =
        b.coeff n := by
    simp only [pairInclusion_apply, WithLp.toLp_snd, CircleRealSobolev.coeff_inclusion]
  ext i
  fin_cases i
  · simp only [coeffPair_sub, coeffPair_smul, coeffPair_mulMassMatrix, coeffPair_pairSecondDeriv,
      coeffPair_linL, coeffPair_zero_coord, coeffPair_one_coord, PiLp.sub_apply, PiLp.smul_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
      Fin.isValue, dimerMassMatrix_zero_zero, dimerMassMatrix_zero_one, symbolL_zero_zero,
      symbolL_zero_one, Matrix.map_apply, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast,
      Complex.real_smul, smul_eq_mul, DeltaMinus_fst, DeltaPlus_fst, DeltaPlus_snd,
      CircleRealSobolev.coeff_add, CircleRealSobolev.coeff_neg_apply, CircleRealSobolev.coeff_sub,
      CircleRealSobolev.coeff_smul, CircleRealSobolev.coeff_shift, Complex.ofReal_neg,
      hinc0, hinc1]
    rw [h1, h2, show -I * ((ω : ℂ) * n) = -I * (ω : ℂ) * n by ring,
      show I * ((ω : ℂ) * n) = I * (ω : ℂ) * n by ring]
    ring
  · simp only [coeffPair_sub, coeffPair_smul, coeffPair_mulMassMatrix, coeffPair_pairSecondDeriv,
      coeffPair_linL, coeffPair_zero_coord, coeffPair_one_coord, PiLp.sub_apply, PiLp.smul_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one, Fin.isValue,
      dimerMassMatrix_one_zero, dimerMassMatrix_one_one, symbolL_one_zero, symbolL_one_one,
      Matrix.map_apply, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_zero,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast, Complex.real_smul,
      smul_eq_mul, DeltaMinus_snd, DeltaPlus_fst, DeltaPlus_snd, CircleRealSobolev.coeff_add,
      CircleRealSobolev.coeff_neg_apply, CircleRealSobolev.coeff_sub, CircleRealSobolev.coeff_smul,
      CircleRealSobolev.coeff_shift, Complex.ofReal_neg, hinc0, hinc1]
    rw [h1, h2, show -I * ((ω : ℂ) * n) = -I * (ω : ℂ) * n by ring,
      show I * ((ω : ℂ) * n) = I * (ω : ℂ) * n by ring]
    have hexp1' : Complex.exp (-I * (ω : ℂ) * n) * Complex.exp (I * (ω : ℂ) * n) = 1 := by
      rw [← Complex.exp_add, show -I * (ω : ℂ) * n + I * (ω : ℂ) * n = 0 by ring, Complex.exp_zero]
    have hexp2' : Complex.exp (I * (ω : ℂ) * n) * Complex.exp (-I * (ω : ℂ) * n) = 1 := by
      rw [mul_comm, hexp1']
    rw [show -I * (ω : ℂ) * n = -(I * (ω : ℂ) * n) by ring] at hexp1' hexp2' ⊢
    linear_combination (η.snd.coeff n) * hexp1' + (κ : ℂ) * (η.snd.coeff n) * hexp2'

theorem fderiv_Phib_zero {V₁ V₂ : ℝ → ℝ} {κ : ℝ} (hV₁ : ContDiff ℝ 4 V₁)
    (hV₂ : ContDiff ℝ 4 V₂) (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (m c ω : ℝ) :
    fderiv ℝ (fun φ ↦ Phib V₁ V₂ m c φ ω) 0 = linL 0 2 (by norm_num) κ m c ω :=
  (hasFDerivAt_Phib_zero hV₁ hV₂ hV₁'' hV₂'' m c ω).fderiv

end DifferenceAndPotentials

/-! ### Classical advance-delay ODE bridge and smooth periodic profiles -/

section ClassicalODEBridge

private theorem contDiff_toRealContinuousMap_comp_coe :
    ∀ (k : ℕ) {s : ℝ} (hs : 1 / 2 + (k : ℝ) < s) (u : CircleRealSobolev s),
      ContDiff ℝ k (fun x : ℝ ↦
        CircleRealSobolev.toRealContinuousMap (by linarith : 1 / 2 < s) u (x : AddCircle (2 * π)))
  | 0, s, hs, u => by
      rw [Nat.cast_zero, contDiff_zero]
      exact (CircleRealSobolev.toRealContinuousMap (by linarith) u).continuous.comp
        continuous_quotient_mk'
  | k + 1, s, hs, u => by
      push_cast at hs ⊢
      have hs1 : 1 / 2 < s - 1 := by linarith
      have hd : ∀ x : ℝ,
          HasDerivAt (fun y : ℝ ↦
              CircleRealSobolev.toRealContinuousMap (by linarith : 1 / 2 < s) u
                (y : AddCircle (2 * π)))
            (CircleRealSobolev.toRealContinuousMap hs1
              (CircleRealSobolev.derivative (by linarith : (s - 1) + 1 ≤ s) u)
              (x : AddCircle (2 * π))) x :=
        CircleRealSobolev.hasDerivAt_toRealContinuousMap hs1 (by linarith) u
      have hderiv_eq :
          (deriv fun y : ℝ ↦
              CircleRealSobolev.toRealContinuousMap (by linarith : 1 / 2 < s) u
                (y : AddCircle (2 * π))) =
            fun x : ℝ ↦ CircleRealSobolev.toRealContinuousMap hs1
              (CircleRealSobolev.derivative (by linarith : (s - 1) + 1 ≤ s) u)
              (x : AddCircle (2 * π)) :=
        funext fun x ↦ (hd x).deriv
      refine contDiff_succ_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt, by simp, ?_⟩
      rw [hderiv_eq]
      exact contDiff_toRealContinuousMap_comp_coe k (s := s - 1) (by linarith) _

/-- Sobolev regularity `1 / 2 + k < s` yields `C^k(ℝ, ℝ × ℝ)` regularity of `evalSobolevPair`. -/
theorem contDiff_evalSobolevPair (k : ℕ) {s : ℝ} (hs : 1 / 2 + (k : ℝ) < s)
    (φ : SobolevPair s) :
    ContDiff ℝ k (evalSobolevPair (by linarith : 1 / 2 < s) φ) :=
  (contDiff_toRealContinuousMap_comp_coe k hs φ.fst).prodMk
    (contDiff_toRealContinuousMap_comp_coe k hs φ.snd)

/-- If `φ : SobolevPair 2` lifts to `SobolevPair (n + 2)` for every `n : ℕ`, then
`evalSobolevPair _ φ` is smooth (`C^∞(ℝ, ℝ × ℝ)`). -/
theorem contDiff_infty_evalSobolevPair (φ : SobolevPair 2)
    (hlift : ∀ n : ℕ, ∃ φ_n : SobolevPair ((n : ℝ) + 2),
      pairInclusion (by linarith : (2 : ℝ) ≤ (n : ℝ) + 2) φ_n = φ) :
    ContDiff ℝ (⊤ : ℕ∞) (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) φ) := by
  refine contDiff_infty.mpr fun n ↦ ?_
  obtain ⟨φ_n, hφ_n⟩ := hlift n
  have heq : evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) φ =
      evalSobolevPair (by linarith : 1 / 2 < (n : ℝ) + 2) φ_n := by
    ext1 x; rw [← hφ_n, evalSobolevPair_pairInclusion]
  rw [heq]
  exact contDiff_evalSobolevPair n (by linarith) φ_n

/-- Classical ODE bridge: if `φ : SobolevPair s` (`s ≥ 3`) satisfies
`Phib V₁ V₂ m c (pairInclusion _ φ) ω = 0` with `V₁, V₂ ∈ C³(ℝ)`, then
`X ↦ evalSobolevPair _ φ (ω * X)` is a `C²` solution of `IsPositionTravelingWave V₁ V₂ m c`. -/
theorem isPositionTravelingWave_evalSobolevPair {s : ℝ} (hs3 : 3 ≤ s) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ 3 V₁) (hV₂ : ContDiff ℝ 3 V₂) {m c ω : ℝ} {φ : SobolevPair s}
    (hPhib : Phib V₁ V₂ m c (pairInclusion (by linarith : (2 : ℝ) ≤ s) φ) ω = 0) :
    IsPositionTravelingWave V₁ V₂ m c
      (fun X : ℝ ↦ evalSobolevPair (by linarith : 1 / 2 < s) φ (ω * X)) := by
  have hs : 1 / 2 < s := by linarith
  have hs1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hs2 : (1 / 2 : ℝ) < 2 := by norm_num
  set p : ℝ → ℝ × ℝ := fun X ↦ evalSobolevPair hs φ (ω * X)
  have hp_smooth : ContDiff ℝ 2 p :=
    (contDiff_evalSobolevPair 2 (by push_cast; linarith) φ).comp
      (contDiff_const.mul contDiff_id)
  set φ₂ : SobolevPair 2 := pairInclusion (by linarith : (2 : ℝ) ≤ s) φ
  set w₁ : SobolevPair 1 :=
    (c ^ 2 * ω ^ 2) • mulMassMatrix m (pairSecondDeriv (by linarith : (1 : ℝ) + 2 ≤ s) φ) +
      pairInclusion (by norm_num : (1 : ℝ) ≤ 2)
        (WithLp.toLp 2
          (CircleRealSobolev.nemytskii hs2 (deriv V₂)
              (φ₂.fst - CircleRealSobolev.shift (-ω) φ₂.snd) -
            CircleRealSobolev.nemytskii hs2 (deriv V₁)
              (CircleRealSobolev.shift ω φ₂.snd - φ₂.fst),
           CircleRealSobolev.nemytskii hs2 (deriv V₁)
              (φ₂.snd - CircleRealSobolev.shift (-ω) φ₂.fst) -
            CircleRealSobolev.nemytskii hs2 (deriv V₂)
              (CircleRealSobolev.shift ω φ₂.fst - φ₂.snd)))
  have hw₁_inc : pairInclusion (by norm_num : (0 : ℝ) ≤ 1) w₁ = Phib V₁ V₂ m c φ₂ ω := by
    apply ext_coeffPair; intro n
    simp only [w₁, PhibAt, coeffPair_pairInclusion, coeffPair_add, coeffPair_smul,
      coeffPair_mulMassMatrix, coeffPair_pairSecondDeriv, φ₂]
  have hw₁_zero : w₁ = 0 :=
    pairInclusion_injective (by norm_num : (0 : ℝ) ≤ 1) (by rw [hw₁_inc, hPhib, map_zero])
  have hdV₁ : ContDiff ℝ ⌈(2 : ℝ)⌉₊ (deriv V₁) := by
    have hc : ⌈(2 : ℝ)⌉₊ = 2 := by norm_num
    rw [hc]; exact (show ContDiff ℝ ((2 : WithTop ℕ∞) + 1) V₁ from hV₁).deriv'
  have hdV₂ : ContDiff ℝ ⌈(2 : ℝ)⌉₊ (deriv V₂) := by
    have hc : ⌈(2 : ℝ)⌉₊ = 2 := by norm_num
    rw [hc]; exact (show ContDiff ℝ ((2 : WithTop ℕ∞) + 1) V₂ from hV₂).deriv'
  have h2nd_comp (u : CircleRealSobolev s) (X : ℝ) :
      deriv (deriv fun Y : ℝ ↦ CircleRealSobolev.toRealContinuousMap hs u
          ((ω * Y : ℝ) : AddCircle (2 * π))) X =
        ω ^ 2 * CircleRealSobolev.toRealContinuousMap hs1
          (CircleRealSobolev.derivative (by norm_num : (1 : ℝ) + 1 ≤ 2)
            (CircleRealSobolev.derivative (by linarith : (2 : ℝ) + 1 ≤ s) u))
          ((ω * X : ℝ) : AddCircle (2 * π)) := by
    have hlin : ∀ Y : ℝ, HasDerivAt (fun Z : ℝ ↦ ω * Z) ω Y := fun Y ↦ by
      simpa using (hasDerivAt_id Y).const_mul ω
    have hd1 : ∀ Y : ℝ,
        HasDerivAt (fun Z : ℝ ↦ CircleRealSobolev.toRealContinuousMap hs u
            ((ω * Z : ℝ) : AddCircle (2 * π)))
          (ω * CircleRealSobolev.toRealContinuousMap hs2
            (CircleRealSobolev.derivative (by linarith : (2 : ℝ) + 1 ≤ s) u)
            ((ω * Y : ℝ) : AddCircle (2 * π))) Y := fun Y ↦ by
      have hc := (CircleRealSobolev.hasDerivAt_toRealContinuousMap hs2
        (by linarith : (2 : ℝ) + 1 ≤ s) u (ω * Y)).comp Y (hlin Y)
      exact hc.congr_deriv (by ring)
    have hdeq : (deriv fun Z : ℝ ↦ CircleRealSobolev.toRealContinuousMap hs u
          ((ω * Z : ℝ) : AddCircle (2 * π))) =
        fun Y ↦ ω * CircleRealSobolev.toRealContinuousMap hs2
          (CircleRealSobolev.derivative (by linarith : (2 : ℝ) + 1 ≤ s) u)
          ((ω * Y : ℝ) : AddCircle (2 * π)) := funext fun Y ↦ (hd1 Y).deriv
    rw [hdeq]
    have hd2 := ((CircleRealSobolev.hasDerivAt_toRealContinuousMap hs1
      (by norm_num : (1 : ℝ) + 1 ≤ 2)
      (CircleRealSobolev.derivative (by linarith : (2 : ℝ) + 1 ≤ s) u)
      (ω * X)).comp X (hlin X)).const_mul ω
    exact (hd2.congr_deriv (by ring)).deriv
  refine ⟨hp_smooth, fun X ↦ ?_⟩
  have hfst0 : CircleRealSobolev.toRealContinuousMap hs1 w₁.fst
      ((ω * X : ℝ) : AddCircle (2 * π)) = 0 := by rw [hw₁_zero]; simp
  have hsnd0 : CircleRealSobolev.toRealContinuousMap hs1 w₁.snd
      ((ω * X : ℝ) : AddCircle (2 * π)) = 0 := by rw [hw₁_zero]; simp
  have hp1_eq : Prod.fst ∘ p = fun Y : ℝ ↦
      CircleRealSobolev.toRealContinuousMap hs φ.fst ((ω * Y : ℝ) : AddCircle (2 * π)) := rfl
  have hp2_eq : Prod.snd ∘ p = fun Y : ℝ ↦
      CircleRealSobolev.toRealContinuousMap hs φ.snd ((ω * Y : ℝ) : AddCircle (2 * π)) := rfl
  have hinc_eval1 (y : ℝ) : CircleRealSobolev.toRealContinuousMap hs2 φ₂.fst
      (y : AddCircle (2 * π)) =
      CircleRealSobolev.toRealContinuousMap hs φ.fst (y : AddCircle (2 * π)) := by
    simp [φ₂, pairInclusion_apply, CircleRealSobolev.toRealContinuousMap_inclusion]
  have hinc_eval2 (y : ℝ) : CircleRealSobolev.toRealContinuousMap hs2 φ₂.snd
      (y : AddCircle (2 * π)) =
      CircleRealSobolev.toRealContinuousMap hs φ.snd (y : AddCircle (2 * π)) := by
    simp [φ₂, pairInclusion_apply, CircleRealSobolev.toRealContinuousMap_inclusion]
  have haddX : ((ω * X : ℝ) : AddCircle (2 * π)) + (ω : AddCircle (2 * π)) =
      ((ω * (X + 1) : ℝ) : AddCircle (2 * π)) := by
    rw [← AddCircle.coe_add]; congr 1; ring
  have hsubX : ((ω * X : ℝ) : AddCircle (2 * π)) + ((-ω : ℝ) : AddCircle (2 * π)) =
      ((ω * (X - 1) : ℝ) : AddCircle (2 * π)) := by
    rw [← AddCircle.coe_add]; congr 1; ring
  have h2eq1 : CircleRealSobolev.derivative (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (CircleRealSobolev.derivative (by linarith : (2 : ℝ) + 1 ≤ s) φ.fst) =
      CircleRealSobolev.derivative (by norm_num : (1 : ℝ) + 1 ≤ 1 + 1)
        (CircleRealSobolev.derivative (by linarith : (1 : ℝ) + 1 + 1 ≤ s) φ.fst) :=
    CircleRealSobolev.ext_coeff fun n ↦ by simp
  have h2eq2 : CircleRealSobolev.derivative (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (CircleRealSobolev.derivative (by linarith : (2 : ℝ) + 1 ≤ s) φ.snd) =
      CircleRealSobolev.derivative (by norm_num : (1 : ℝ) + 1 ≤ 1 + 1)
        (CircleRealSobolev.derivative (by linarith : (1 : ℝ) + 1 + 1 ≤ s) φ.snd) :=
    CircleRealSobolev.ext_coeff fun n ↦ by simp
  constructor
  · rw [hp1_eq, h2nd_comp φ.fst X, h2eq1]
    simp only [w₁, pairSecondDeriv_fst, mulMassMatrix_fst, pairInclusion_apply, WithLp.add_fst,
      WithLp.smul_fst, WithLp.toLp_fst, map_add, map_sub, map_smul, ContinuousMap.add_apply,
      ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      CircleRealSobolev.toRealContinuousMap_inclusion hs1 (by norm_num : (1 : ℝ) ≤ 2),
      CircleRealSobolev.toRealContinuousMap_nemytskii le_rfl hdV₁,
      CircleRealSobolev.toRealContinuousMap_nemytskii le_rfl hdV₂,
      CircleRealSobolev.toRealContinuousMap_shift, haddX, hsubX, hinc_eval1, hinc_eval2] at hfst0
    have hp_X : (p X).1 = CircleRealSobolev.toRealContinuousMap hs φ.fst
        ((ω * X : ℝ) : AddCircle (2 * π)) := rfl
    have hp_Xp : (p (X + 1)).2 = CircleRealSobolev.toRealContinuousMap hs φ.snd
        ((ω * (X + 1) : ℝ) : AddCircle (2 * π)) := rfl
    have hp_Xm : (p (X - 1)).2 = CircleRealSobolev.toRealContinuousMap hs φ.snd
        ((ω * (X - 1) : ℝ) : AddCircle (2 * π)) := rfl
    rw [hp_X, hp_Xp, hp_Xm]
    linarith [hfst0]
  · rw [hp2_eq, h2nd_comp φ.snd X, h2eq2]
    simp only [w₁, pairSecondDeriv_snd, mulMassMatrix_snd, pairInclusion_apply, WithLp.add_snd,
      WithLp.smul_snd, WithLp.toLp_snd, map_add, map_sub, map_smul, ContinuousMap.add_apply,
      ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      CircleRealSobolev.toRealContinuousMap_inclusion hs1 (by norm_num : (1 : ℝ) ≤ 2),
      CircleRealSobolev.toRealContinuousMap_nemytskii le_rfl hdV₁,
      CircleRealSobolev.toRealContinuousMap_nemytskii le_rfl hdV₂,
      CircleRealSobolev.toRealContinuousMap_shift, haddX, hsubX, hinc_eval1, hinc_eval2] at hsnd0
    have hp_X : (p X).2 = CircleRealSobolev.toRealContinuousMap hs φ.snd
        ((ω * X : ℝ) : AddCircle (2 * π)) := rfl
    have hp_Xp : (p (X + 1)).1 = CircleRealSobolev.toRealContinuousMap hs φ.fst
        ((ω * (X + 1) : ℝ) : AddCircle (2 * π)) := rfl
    have hp_Xm : (p (X - 1)).1 = CircleRealSobolev.toRealContinuousMap hs φ.fst
        ((ω * (X - 1) : ℝ) : AddCircle (2 * π)) := rfl
    rw [hp_X, hp_Xp, hp_Xm]
    linarith [hsnd0]

end ClassicalODEBridge

end Papers.arxiv_2412_17733
