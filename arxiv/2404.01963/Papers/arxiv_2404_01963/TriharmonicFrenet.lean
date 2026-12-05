module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Montaldo, Andrea Ratto,
   "Triharmonic curves in the 3-dimensional Sol space", arXiv:2404.01963,
   https://arxiv.org/abs/2404.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.PolyharmonicCurve
public import Papers.arxiv_2404_01963.FrenetSol
public import Papers.arxiv_2404_01963.SolIsometries

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Iterated Frenet Covariant Derivatives and Explicit Tritension Equations in Sol

This module formalizes the iterated covariant derivatives $\nabla_T^k T$ ($k \le 5$) along a
Frenet curve in $\mathrm{Sol}$ and Proposition `\ref{Proptau3-explicit}` of Montaldo and Ratto,
`arXiv:2404.01963` (v1), decomposing the $3$-tension field $\tau_3(\gamma)$ along the Frenet
frame $\{T, N, B\}$.

## Main declarations

* **Frenet covariant differentiation & iterated derivatives (`\label{NablaiT}`)**:
  `alongCurveWithin_frenet_linComb`, `iteratedAlongCurveWithin_zero_solUnitTangent`,
  `iteratedAlongCurveWithin_one_solUnitTangent`, `iteratedAlongCurveWithin_two_solUnitTangent`,
  `iteratedAlongCurveWithin_three_solUnitTangent`, `iteratedAlongCurveWithin_four_solUnitTangent`,
  and `iteratedAlongCurveWithin_five_solUnitTangent`.
* **Explicit tritension components & Proposition `\ref{Proptau3-explicit}`**:
  `triharmonicEqT` (`\label{Tau3-EqT}`), `triharmonicEqN` (`\label{Tau3-EqN}`),
  `triharmonicEqB` (`\label{Tau3-EqB}`), `curveTritensionWithin_eq_frenet`,
  `isProperTriharmonicCurveWithin_iff_frenet`, and `isProperTriharmonicCurve_iff_frenet`.

## Source correspondence

* `\label{sec-preliminaries}` & `\label{Sec-proofs}` (`main.tex`,
  Sections 2 and 4):
  - `\label{3-harmonicity-curves}`: `curveTritensionWithin` at `r = 3`.
  - `\label{NablaiT}`: `iteratedAlongCurveWithin_{one,two,three,five}_solUnitTangent`.
  - `\label{curv-3}` & `\label{Proptau3-explicit}` (`\label{Tau3-EqT}`, `\label{Tau3-EqN}`,
    `\label{Tau3-EqB}`): `curveTritensionWithin_eq_frenet`,
    `isProperTriharmonicCurveWithin_iff_frenet`, and `isProperTriharmonicCurve_iff_frenet`.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold TauCeti.Sol
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2404_01963

private lemma contDiffOn_iteratedDeriv_on_open {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv k f) U := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (ih.derivWithin hU.uniqueDiffOn (m := ∞) (by simp)).congr
      fun s hs ↦ (derivWithin_of_mem_nhds (hU.mem_nhds hs)).symm

private lemma differentiableAt_of_contDiffOn_open {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {s : ℝ} (hs : s ∈ U) : DifferentiableAt ℝ f s :=
  (hf.differentiableOn (by simp) s hs).differentiableAt (hU.mem_nhds hs)

/-! ### 1. Covariant differentiation of Frenet frame combinations -/

/-- Covariant derivative along a Frenet curve $\gamma$ in `Sol` of a smooth linear combination
$f_1(s) T(s) + f_2(s) N(s) + f_3(s) B(s)$ on an open parameter set $U$. -/
theorem IsSolFrenetCurveOn.alongCurveWithin_frenet_linComb {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U)
    {f₁ f₂ f₃ : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ ∞ f₁ U) (hf₂ : ContDiffOn ℝ ∞ f₂ U) (hf₃ : ContDiffOn ℝ ∞ f₃ U) :
    alongCurveWithin solLeviCivita γ
        (fun r ↦ f₁ r • solUnitTangent γ U r + f₂ r • solPrincipalNormal γ U r +
          f₃ r • solBinormal γ U r) U s =
      (deriv f₁ s - solGeodesicCurvature γ U s * f₂ s) • solUnitTangent γ U s +
        (deriv f₂ s + solGeodesicCurvature γ U s * f₁ s -
          solTorsion γ U s * f₃ s) • solPrincipalNormal γ U s +
        (deriv f₃ s + solTorsion γ U s * f₂ s) • solBinormal γ U s := by
  obtain ⟨_, hN1, hN2, hN3, hB1, hB2, hB3, _⟩ := hγ.contDiffOn_frenet_invariants
  obtain ⟨hx, hy, hz⟩ := hγ.contDiffOn_coords
  have hx1 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hx 1
  have hy1 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hy 1
  have hz1 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hz 1
  simp only [iteratedDeriv_succ', iteratedDeriv_zero] at hx1 hy1 hz1
  let T1 : ℝ → ℝ := fun r ↦ deriv (fun q ↦ (γ q).x) r * Real.exp (γ r).z
  let T2 : ℝ → ℝ := fun r ↦ deriv (fun q ↦ (γ q).y) r * Real.exp (-(γ r).z)
  let T3 : ℝ → ℝ := fun r ↦ deriv (fun q ↦ (γ q).z) r
  have hT1 : ContDiffOn ℝ ∞ T1 U := hx1.mul hz.exp
  have hT2 : ContDiffOn ℝ ∞ T2 U := hy1.mul hz.neg.exp
  have hT3 : ContDiffOn ℝ ∞ T3 U := hz1
  let V : ∀ r, TangentSpace solModelWithCorners (γ r) := fun r ↦
    f₁ r • solUnitTangent γ U r + f₂ r • solPrincipalNormal γ U r + f₃ r • solBinormal γ U r
  let V1 : ℝ → ℝ := fun r ↦
    f₁ r * T1 r + f₂ r * frameCoord1 (γ r) (solPrincipalNormal γ U r) +
      f₃ r * frameCoord1 (γ r) (solBinormal γ U r)
  let V2 : ℝ → ℝ := fun r ↦
    f₁ r * T2 r + f₂ r * frameCoord2 (γ r) (solPrincipalNormal γ U r) +
      f₃ r * frameCoord2 (γ r) (solBinormal γ U r)
  let V3 : ℝ → ℝ := fun r ↦
    f₁ r * T3 r + f₂ r * frameCoord3 (γ r) (solPrincipalNormal γ U r) +
      f₃ r * frameCoord3 (γ r) (solBinormal γ U r)
  have hV1_cd : ContDiffOn ℝ ∞ V1 U := ((hf₁.mul hT1).add (hf₂.mul hN1)).add (hf₃.mul hB1)
  have hV2_cd : ContDiffOn ℝ ∞ V2 U := ((hf₁.mul hT2).add (hf₂.mul hN2)).add (hf₃.mul hB2)
  have hV3_cd : ContDiffOn ℝ ∞ V3 U := ((hf₁.mul hT3).add (hf₂.mul hN3)).add (hf₃.mul hB3)
  have hV1_eq : EqOn (fun r ↦ frameCoord1 (γ r) (V r)) V1 U := fun r hr ↦ by
    simp only [V, V1, T1, frameCoord1_add, frameCoord1_smul,
      frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hr]
  have hV2_eq : EqOn (fun r ↦ frameCoord2 (γ r) (V r)) V2 U := fun r hr ↦ by
    simp only [V, V2, T2, frameCoord2_add, frameCoord2_smul,
      frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hr]
  have hV3_eq : EqOn (fun r ↦ frameCoord3 (γ r) (V r)) V3 U := fun r hr ↦ by
    simp only [V, V3, T3, frameCoord3_add, frameCoord3_smul,
      frameCoord3_solUnitTangent hγ.isOpen hγ.contMDiffOn hr]
  have hev := hγ.isOpen.mem_nhds hs
  have hV1_d : DifferentiableWithinAt ℝ (fun r ↦ frameCoord1 (γ r) (V r)) U s :=
    (hV1_cd.differentiableOn (by simp) s hs).congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds hev) hV1_eq) (hV1_eq hs)
  have hV2_d : DifferentiableWithinAt ℝ (fun r ↦ frameCoord2 (γ r) (V r)) U s :=
    (hV2_cd.differentiableOn (by simp) s hs).congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds hev) hV2_eq) (hV2_eq hs)
  have hV3_d : DifferentiableWithinAt ℝ (fun r ↦ frameCoord3 (γ r) (V r)) U s :=
    (hV3_cd.differentiableOn (by simp) s hs).congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds hev) hV3_eq) (hV3_eq hs)
  have hder1 : deriv (fun r ↦ frameCoord1 (γ r) (V r)) s = deriv V1 s :=
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hev hV1_eq)
  have hder2 : deriv (fun r ↦ frameCoord2 (γ r) (V r)) s = deriv V2 s :=
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hev hV2_eq)
  have hder3 : deriv (fun r ↦ frameCoord3 (γ r) (V r)) s = deriv V3 s :=
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hev hV3_eq)
  have hdf1 := (differentiableAt_of_contDiffOn_open hγ.isOpen hf₁ hs).hasDerivAt
  have hdf2 := (differentiableAt_of_contDiffOn_open hγ.isOpen hf₂ hs).hasDerivAt
  have hdf3 := (differentiableAt_of_contDiffOn_open hγ.isOpen hf₃ hs).hasDerivAt
  have hdT1 := (differentiableAt_of_contDiffOn_open hγ.isOpen hT1 hs).hasDerivAt
  have hdT2 := (differentiableAt_of_contDiffOn_open hγ.isOpen hT2 hs).hasDerivAt
  have hdT3 := (differentiableAt_of_contDiffOn_open hγ.isOpen hT3 hs).hasDerivAt
  have hdN1 := (differentiableAt_of_contDiffOn_open hγ.isOpen hN1 hs).hasDerivAt
  have hdN2 := (differentiableAt_of_contDiffOn_open hγ.isOpen hN2 hs).hasDerivAt
  have hdN3 := (differentiableAt_of_contDiffOn_open hγ.isOpen hN3 hs).hasDerivAt
  have hdB1 := (differentiableAt_of_contDiffOn_open hγ.isOpen hB1 hs).hasDerivAt
  have hdB2 := (differentiableAt_of_contDiffOn_open hγ.isOpen hB2 hs).hasDerivAt
  have hdB3 := (differentiableAt_of_contDiffOn_open hγ.isOpen hB3 hs).hasDerivAt
  have hV1_deriv : deriv V1 s =
      (deriv f₁ s * T1 s + f₁ s * deriv T1 s) +
        (deriv f₂ s * frameCoord1 (γ s) (solPrincipalNormal γ U s) +
          f₂ s * deriv (fun r ↦ frameCoord1 (γ r) (solPrincipalNormal γ U r)) s) +
        (deriv f₃ s * frameCoord1 (γ s) (solBinormal γ U s) +
          f₃ s * deriv (fun r ↦ frameCoord1 (γ r) (solBinormal γ U r)) s) :=
    (((hdf1.mul hdT1).add (hdf2.mul hdN1)).add (hdf3.mul hdB1)).deriv
  have hV2_deriv : deriv V2 s =
      (deriv f₁ s * T2 s + f₁ s * deriv T2 s) +
        (deriv f₂ s * frameCoord2 (γ s) (solPrincipalNormal γ U s) +
          f₂ s * deriv (fun r ↦ frameCoord2 (γ r) (solPrincipalNormal γ U r)) s) +
        (deriv f₃ s * frameCoord2 (γ s) (solBinormal γ U s) +
          f₃ s * deriv (fun r ↦ frameCoord2 (γ r) (solBinormal γ U r)) s) :=
    (((hdf1.mul hdT2).add (hdf2.mul hdN2)).add (hdf3.mul hdB2)).deriv
  have hV3_deriv : deriv V3 s =
      (deriv f₁ s * T3 s + f₁ s * deriv T3 s) +
        (deriv f₂ s * frameCoord3 (γ s) (solPrincipalNormal γ U s) +
          f₂ s * deriv (fun r ↦ frameCoord3 (γ r) (solPrincipalNormal γ U r)) s) +
        (deriv f₃ s * frameCoord3 (γ s) (solBinormal γ U s) +
          f₃ s * deriv (fun r ↦ frameCoord3 (γ r) (solBinormal γ U r)) s) :=
    (((hdf1.mul hdT3).add (hdf2.mul hdN3)).add (hdf3.mul hdB3)).deriv
  have hT_eq : alongCurveWithin solLeviCivita γ (solUnitTangent γ U) U s =
      solGeodesicCurvature γ U s • solPrincipalNormal γ U s :=
    hγ.alongCurveWithin_solUnitTangent hs
  have hN_eq : alongCurveWithin solLeviCivita γ (solPrincipalNormal γ U) U s =
      -(solGeodesicCurvature γ U s) • solUnitTangent γ U s +
        solTorsion γ U s • solBinormal γ U s :=
    hγ.alongCurveWithin_solPrincipalNormal hs
  have hB_eq : alongCurveWithin solLeviCivita γ (solBinormal γ U) U s =
      -(solTorsion γ U s) • solPrincipalNormal γ U s :=
    hγ.alongCurveWithin_solBinormal hs
  have hT1_d := hdT1.differentiableAt.differentiableWithinAt (s := U)
  have hT2_d := hdT2.differentiableAt.differentiableWithinAt (s := U)
  have hT3_d := hdT3.differentiableAt.differentiableWithinAt (s := U)
  have hT1_ev : EqOn (fun r ↦ frameCoord1 (γ r) (solUnitTangent γ U r)) T1 U := fun r hr ↦
    frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hr
  have hT2_ev : EqOn (fun r ↦ frameCoord2 (γ r) (solUnitTangent γ U r)) T2 U := fun r hr ↦
    frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hr
  have hT3_ev : EqOn (fun r ↦ frameCoord3 (γ r) (solUnitTangent γ U r)) T3 U := fun r hr ↦
    frameCoord3_solUnitTangent hγ.isOpen hγ.contMDiffOn hr
  rw [alongCurveWithin_sol_eq_of_isOpen hγ.isOpen hs
        ((hγ.contMDiffOn s hs).mdifferentiableWithinAt (by simp))
        (hT1_d.congr_of_eventuallyEq (Filter.eventually_of_mem (nhdsWithin_le_nhds hev) hT1_ev)
          (hT1_ev hs))
        (hT2_d.congr_of_eventuallyEq (Filter.eventually_of_mem (nhdsWithin_le_nhds hev) hT2_ev)
          (hT2_ev hs))
        (hT3_d.congr_of_eventuallyEq (Filter.eventually_of_mem (nhdsWithin_le_nhds hev) hT3_ev)
          (hT3_ev hs)),
      ← solUnitTangent_def,
      frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
      frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hs] at hT_eq
  simp only [derivWithin_of_isOpen hγ.isOpen hs,
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hev hT1_ev),
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hev hT2_ev),
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hev hT3_ev)] at hT_eq
  rw [alongCurveWithin_sol_eq_of_isOpen hγ.isOpen hs
        ((hγ.contMDiffOn s hs).mdifferentiableWithinAt (by simp))
        (hN1.differentiableOn (by simp) s hs) (hN2.differentiableOn (by simp) s hs)
        (hN3.differentiableOn (by simp) s hs),
      ← solUnitTangent_def,
      frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
      frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hs] at hN_eq
  simp only [derivWithin_of_isOpen hγ.isOpen hs] at hN_eq
  rw [alongCurveWithin_sol_eq_of_isOpen hγ.isOpen hs
        ((hγ.contMDiffOn s hs).mdifferentiableWithinAt (by simp))
        (hB1.differentiableOn (by simp) s hs) (hB2.differentiableOn (by simp) s hs)
        (hB3.differentiableOn (by simp) s hs),
      ← solUnitTangent_def,
      frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
      frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hs] at hB_eq
  simp only [derivWithin_of_isOpen hγ.isOpen hs] at hB_eq
  have hT_c1 := congr_arg (frameCoord1 (γ s)) hT_eq
  have hT_c2 := congr_arg (frameCoord2 (γ s)) hT_eq
  have hT_c3 := congr_arg (frameCoord3 (γ s)) hT_eq
  have hN_c1 := congr_arg (frameCoord1 (γ s)) hN_eq
  have hN_c2 := congr_arg (frameCoord2 (γ s)) hN_eq
  have hN_c3 := congr_arg (frameCoord3 (γ s)) hN_eq
  have hB_c1 := congr_arg (frameCoord1 (γ s)) hB_eq
  have hB_c2 := congr_arg (frameCoord2 (γ s)) hB_eq
  have hB_c3 := congr_arg (frameCoord3 (γ s)) hB_eq
  simp only [frameCoord1_add, frameCoord2_add, frameCoord3_add, frameCoord1_smul,
    frameCoord2_smul, frameCoord3_smul, frameCoord1_e1, frameCoord1_e2, frameCoord1_e3,
    frameCoord2_e1, frameCoord2_e2, frameCoord2_e3, frameCoord3_e1, frameCoord3_e2,
    frameCoord3_e3, mul_one, mul_zero, add_zero, zero_add,
    frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
    frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
    frameCoord3_solUnitTangent hγ.isOpen hγ.contMDiffOn hs]
    at hT_c1 hT_c2 hT_c3 hN_c1 hN_c2 hN_c3 hB_c1 hB_c2 hB_c3
  change alongCurveWithin solLeviCivita γ V U s = _
  rw [alongCurveWithin_sol_eq_of_isOpen hγ.isOpen hs
    ((hγ.contMDiffOn s hs).mdifferentiableWithinAt (by simp)) hV1_d hV2_d hV3_d]
  apply ext_frameCoord
  · simp only [frameCoord1_add, frameCoord1_smul,
      frameCoord1_e1, frameCoord1_e2, frameCoord1_e3,
      mul_one, mul_zero, add_zero, derivWithin_of_isOpen hγ.isOpen hs, hder1, hV1_deriv,
      ← solUnitTangent_def, frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hs]
    rw [show frameCoord3 (γ s) (V s) = V3 s from hV3_eq hs]
    dsimp only [T1, T3, V3]
    linear_combination f₁ s * hT_c1 + f₂ s * hN_c1 + f₃ s * hB_c1
  · simp only [frameCoord2_add, frameCoord2_smul,
      frameCoord2_e1, frameCoord2_e2, frameCoord2_e3,
      mul_one, mul_zero, add_zero, zero_add, derivWithin_of_isOpen hγ.isOpen hs, hder2, hV2_deriv,
      ← solUnitTangent_def, frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hs]
    rw [show frameCoord3 (γ s) (V s) = V3 s from hV3_eq hs]
    dsimp only [T2, T3, V3]
    linear_combination f₁ s * hT_c2 + f₂ s * hN_c2 + f₃ s * hB_c2
  · simp only [frameCoord3_add, frameCoord3_smul,
      frameCoord3_e1, frameCoord3_e2, frameCoord3_e3,
      mul_one, mul_zero, add_zero, zero_add, derivWithin_of_isOpen hγ.isOpen hs, hder3, hV3_deriv,
      ← solUnitTangent_def, frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
      frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
      frameCoord3_solUnitTangent hγ.isOpen hγ.contMDiffOn hs]
    rw [show frameCoord1 (γ s) (V s) = V1 s from hV1_eq hs,
      show frameCoord2 (γ s) (V s) = V2 s from hV2_eq hs]
    dsimp only [T1, T2, T3, V1, V2]
    linear_combination f₁ s * hT_c3 + f₂ s * hN_c3 + f₃ s * hB_c3

/-! ### 2. Iterated covariant derivatives $\nabla_T^k T$ (`\label{NablaiT}`) -/

/-- $\nabla_T^0 T(s) = T(s)$. -/
theorem iteratedAlongCurveWithin_zero_solUnitTangent (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) :
    iteratedAlongCurveWithin solLeviCivita γ (solUnitTangent γ U) U 0 s =
      solUnitTangent γ U s := iteratedAlongCurveWithin_zero _ _ _ _ _

/-- $\nabla_T^1 T(s) = \kappa(s) N(s)$ (`\label{NablaiT}`). -/
theorem IsSolFrenetCurveOn.iteratedAlongCurveWithin_one_solUnitTangent {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    iteratedAlongCurveWithin solLeviCivita γ (solUnitTangent γ U) U 1 s =
      solGeodesicCurvature γ U s • solPrincipalNormal γ U s := by
  rw [iteratedAlongCurveWithin_one]
  exact hγ.alongCurveWithin_solUnitTangent hs

/-- $\nabla_T^2 T(s) = -\kappa(s)^2 T(s) + \kappa'(s) N(s) + \kappa(s)\tau(s) B(s)$
(`\label{NablaiT}`). -/
theorem IsSolFrenetCurveOn.iteratedAlongCurveWithin_two_solUnitTangent {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    iteratedAlongCurveWithin solLeviCivita γ (solUnitTangent γ U) U 2 s =
      (-(solGeodesicCurvature γ U s ^ 2)) • solUnitTangent γ U s +
        deriv (solGeodesicCurvature γ U) s • solPrincipalNormal γ U s +
        (solGeodesicCurvature γ U s * solTorsion γ U s) • solBinormal γ U s := by
  rw [iteratedAlongCurveWithin_succ]
  have heq : EqOn (iteratedAlongCurveWithin solLeviCivita γ (solUnitTangent γ U) U 1)
      (fun r ↦ (0 : ℝ) • solUnitTangent γ U r +
        solGeodesicCurvature γ U r • solPrincipalNormal γ U r +
        (0 : ℝ) • solBinormal γ U r) U := fun r hr ↦ by
    rw [hγ.iteratedAlongCurveWithin_one_solUnitTangent hr]
    simp only [zero_smul, zero_add, add_zero]
    rfl
  rw [alongCurveWithin_congr solLeviCivita γ _
        (Filter.eventually_of_mem (nhdsWithin_le_nhds (hγ.isOpen.mem_nhds hs)) heq) (heq hs),
      hγ.alongCurveWithin_frenet_linComb hs contDiffOn_const
        hγ.contDiffOn_frenet_invariants.1 contDiffOn_const]
  simp only [deriv_const', zero_sub]
  module

/-- $\nabla_T^3 T(s) = -3\kappa\kappa' T + (-\kappa^3 - \kappa\tau^2 + \kappa'') N +
(2\kappa'\tau + \kappa\tau') B$ (`\label{NablaiT}`). -/
theorem IsSolFrenetCurveOn.iteratedAlongCurveWithin_three_solUnitTangent {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    let κ := solGeodesicCurvature γ U
    let τ := solTorsion γ U
    iteratedAlongCurveWithin solLeviCivita γ (solUnitTangent γ U) U 3 s =
      (-3 * κ s * deriv κ s) • solUnitTangent γ U s +
        (-(κ s ^ 3) - κ s * τ s ^ 2 + iteratedDeriv 2 κ s) • solPrincipalNormal γ U s +
        (2 * deriv κ s * τ s + κ s * deriv τ s) • solBinormal γ U s := by
  intro κ τ
  obtain ⟨hκ, _, _, _, _, _, _, hτ⟩ := hγ.contDiffOn_frenet_invariants
  have hκ1 : ContDiffOn ℝ ∞ (deriv κ) U := by
    simpa only [iteratedDeriv_succ', iteratedDeriv_zero] using
      contDiffOn_iteratedDeriv_on_open hγ.isOpen hκ 1
  rw [iteratedAlongCurveWithin_succ]
  have heq : EqOn (iteratedAlongCurveWithin solLeviCivita γ (solUnitTangent γ U) U 2)
      (fun r ↦ (-(κ r ^ 2)) • solUnitTangent γ U r + deriv κ r • solPrincipalNormal γ U r +
        (κ r * τ r) • solBinormal γ U r) U := fun r hr ↦
    hγ.iteratedAlongCurveWithin_two_solUnitTangent hr
  rw [alongCurveWithin_congr solLeviCivita γ _
        (Filter.eventually_of_mem (nhdsWithin_le_nhds (hγ.isOpen.mem_nhds hs)) heq) (heq hs),
      hγ.alongCurveWithin_frenet_linComb hs (hκ.pow 2).neg hκ1 (hκ.mul hτ)]
  have hdκ := (differentiableAt_of_contDiffOn_open hγ.isOpen hκ hs).hasDerivAt
  have hdκ1 := (differentiableAt_of_contDiffOn_open hγ.isOpen hκ1 hs).hasDerivAt
  have hdτ := (differentiableAt_of_contDiffOn_open hγ.isOpen hτ hs).hasDerivAt
  have hd1 : deriv (fun r ↦ -(κ r ^ 2)) s = -(2 * κ s * deriv κ s) := by
    have h1 := (hdκ.mul hdκ).neg
    have heq1 : (fun r ↦ -(κ r ^ 2)) =
        -(solGeodesicCurvature γ U * solGeodesicCurvature γ U) := by
      funext r
      dsimp only [Pi.neg_apply, Pi.mul_apply]
      ring
    rw [heq1, h1.deriv]
    ring
  have hd2 : deriv (deriv κ) s = iteratedDeriv 2 κ s := by
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero]
  have hd3 : deriv (fun r ↦ κ r * τ r) s = deriv κ s * τ s + κ s * deriv τ s :=
    (hdκ.mul hdτ).deriv
  rw [hd1, hd2, hd3]
  congr 1
  · congr 1
    · congr 1; ring
    · congr 1; ring
  · congr 1; ring

/-- $\nabla_T^4 T(s)$ expressed in the Frenet frame $\{T(s), N(s), B(s)\}$. -/
theorem IsSolFrenetCurveOn.iteratedAlongCurveWithin_four_solUnitTangent {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    let κ := solGeodesicCurvature γ U
    let τ := solTorsion γ U
    iteratedAlongCurveWithin solLeviCivita γ (solUnitTangent γ U) U 4 s =
      (κ s ^ 4 + κ s ^ 2 * τ s ^ 2 - 4 * κ s * iteratedDeriv 2 κ s - 3 * deriv κ s ^ 2) •
          solUnitTangent γ U s +
        (-6 * κ s ^ 2 * deriv κ s - 3 * deriv κ s * τ s ^ 2 - 3 * κ s * τ s * deriv τ s +
          iteratedDeriv 3 κ s) • solPrincipalNormal γ U s +
        (-(κ s ^ 3 * τ s) - κ s * τ s ^ 3 + 3 * iteratedDeriv 2 κ s * τ s +
          3 * deriv κ s * deriv τ s + κ s * iteratedDeriv 2 τ s) • solBinormal γ U s := by
  intro κ τ
  obtain ⟨hκ, _, _, _, _, _, _, hτ⟩ := hγ.contDiffOn_frenet_invariants
  have hκ1 : ContDiffOn ℝ ∞ (deriv κ) U := by
    simpa only [iteratedDeriv_succ', iteratedDeriv_zero] using
      contDiffOn_iteratedDeriv_on_open hγ.isOpen hκ 1
  have hτ1 : ContDiffOn ℝ ∞ (deriv τ) U := by
    simpa only [iteratedDeriv_succ', iteratedDeriv_zero] using
      contDiffOn_iteratedDeriv_on_open hγ.isOpen hτ 1
  have hκ2 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hκ 2
  rw [iteratedAlongCurveWithin_succ]
  have heq : EqOn (iteratedAlongCurveWithin solLeviCivita γ (solUnitTangent γ U) U 3)
      (fun r ↦ (-3 * κ r * deriv κ r) • solUnitTangent γ U r +
        (-(κ r ^ 3) - κ r * τ r ^ 2 + iteratedDeriv 2 κ r) • solPrincipalNormal γ U r +
        (2 * deriv κ r * τ r + κ r * deriv τ r) • solBinormal γ U r) U := fun r hr ↦
    hγ.iteratedAlongCurveWithin_three_solUnitTangent hr
  rw [alongCurveWithin_congr solLeviCivita γ _
        (Filter.eventually_of_mem (nhdsWithin_le_nhds (hγ.isOpen.mem_nhds hs)) heq) (heq hs),
      hγ.alongCurveWithin_frenet_linComb hs
        (((contDiffOn_const (c := (-3 : ℝ))).mul hκ).mul hκ1)
        (((hκ.pow 3).neg.sub (hκ.mul (hτ.pow 2))).add hκ2)
        ((((contDiffOn_const (c := (2 : ℝ))).mul hκ1).mul hτ).add (hκ.mul hτ1))]
  have hdκ := (differentiableAt_of_contDiffOn_open hγ.isOpen hκ hs).hasDerivAt
  have hdκ1 := (differentiableAt_of_contDiffOn_open hγ.isOpen hκ1 hs).hasDerivAt
  have hdκ2 := (differentiableAt_of_contDiffOn_open hγ.isOpen hκ2 hs).hasDerivAt
  have hdτ := (differentiableAt_of_contDiffOn_open hγ.isOpen hτ hs).hasDerivAt
  have hdτ1 := (differentiableAt_of_contDiffOn_open hγ.isOpen hτ1 hs).hasDerivAt
  have hk2 : deriv (deriv κ) s = iteratedDeriv 2 κ s := by
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero]
  have hk3 : deriv (iteratedDeriv 2 κ) s = iteratedDeriv 3 κ s := by
    rw [← iteratedDeriv_succ]
  have ht2 : deriv (deriv τ) s = iteratedDeriv 2 τ s := by
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero]
  have hd1 : deriv (fun r ↦ -3 * κ r * deriv κ r) s =
      -3 * deriv κ s ^ 2 - 3 * κ s * iteratedDeriv 2 κ s := by
    have h1 := (hdκ.const_mul (-3)).mul hdκ1
    have heq1 : (fun r ↦ -3 * κ r * deriv κ r) =
        (fun y ↦ -3 * solGeodesicCurvature γ U y) * deriv κ := by
      funext r
      dsimp only [Pi.mul_apply]
    rw [heq1, h1.deriv, ← hk2]
    ring
  have hd2 : deriv (fun r ↦ -(κ r ^ 3) - κ r * τ r ^ 2 + iteratedDeriv 2 κ r) s =
      -3 * κ s ^ 2 * deriv κ s - deriv κ s * τ s ^ 2 - 2 * κ s * τ s * deriv τ s +
        iteratedDeriv 3 κ s := by
    have h2 := (((hdκ.mul (hdκ.mul hdκ)).neg.sub
      (hdκ.mul (hdτ.mul hdτ))).add hdκ2)
    have heq2 : (fun r ↦ -(κ r ^ 3) - κ r * τ r ^ 2 + iteratedDeriv 2 κ r) =
        (-(solGeodesicCurvature γ U * (solGeodesicCurvature γ U * solGeodesicCurvature γ U)) -
          solGeodesicCurvature γ U * (solTorsion γ U * solTorsion γ U) +
          iteratedDeriv 2 (solGeodesicCurvature γ U)) := by
      funext r
      dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
      ring
    rw [heq2, h2.deriv, ← hk3]
    dsimp only [Pi.mul_apply]
    ring
  have hd3 : deriv (fun r ↦ 2 * deriv κ r * τ r + κ r * deriv τ r) s =
      2 * iteratedDeriv 2 κ s * τ s + 3 * deriv κ s * deriv τ s + κ s * iteratedDeriv 2 τ s := by
    have h3 := ((hdκ1.const_mul 2).mul hdτ).add (hdκ.mul hdτ1)
    have heq3 : (fun r ↦ 2 * deriv κ r * τ r + κ r * deriv τ r) =
        (fun y ↦ 2 * deriv κ y) * solTorsion γ U + solGeodesicCurvature γ U * deriv τ := by
      funext r
      dsimp only [Pi.mul_apply, Pi.add_apply]
    rw [heq3, h3.deriv, ← hk2, ← ht2]
    ring
  rw [hd1, hd2, hd3]
  congr 1
  · congr 1
    · congr 1; ring
    · congr 1; ring
  · congr 1; ring

/-- $\nabla_T^5 T(s)$ expressed in the Frenet frame $\{T(s), N(s), B(s)\}$ (`\label{NablaiT}`). -/
theorem IsSolFrenetCurveOn.iteratedAlongCurveWithin_five_solUnitTangent {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    let κ := solGeodesicCurvature γ U
    let τ := solTorsion γ U
    iteratedAlongCurveWithin solLeviCivita γ (solUnitTangent γ U) U 5 s =
      (5 * (2 * κ s ^ 3 * deriv κ s + κ s * (τ s ^ 2 * deriv κ s - iteratedDeriv 3 κ s) -
        2 * deriv κ s * iteratedDeriv 2 κ s + κ s ^ 2 * τ s * deriv τ s)) •
          solUnitTangent γ U s +
        (iteratedDeriv 4 κ s - 6 * τ s ^ 2 * iteratedDeriv 2 κ s -
          10 * κ s ^ 2 * iteratedDeriv 2 κ s - 12 * τ s * deriv κ s * deriv τ s +
          κ s * (τ s ^ 4 - 3 * (5 * deriv κ s ^ 2 + deriv τ s ^ 2) -
            4 * τ s * iteratedDeriv 2 τ s) +
          2 * κ s ^ 3 * τ s ^ 2 + κ s ^ 5) • solPrincipalNormal γ U s +
        (4 * iteratedDeriv 3 κ s * τ s + 6 * iteratedDeriv 2 κ s * deriv τ s +
          4 * deriv κ s * iteratedDeriv 2 τ s - 9 * κ s ^ 2 * τ s * deriv κ s -
          4 * τ s ^ 3 * deriv κ s - κ s ^ 3 * deriv τ s +
          κ s * (iteratedDeriv 3 τ s - 6 * τ s ^ 2 * deriv τ s)) • solBinormal γ U s := by
  intro κ τ
  obtain ⟨hκ, _, _, _, _, _, _, hτ⟩ := hγ.contDiffOn_frenet_invariants
  have hκ1 : ContDiffOn ℝ ∞ (deriv κ) U := by
    simpa only [iteratedDeriv_succ', iteratedDeriv_zero] using
      contDiffOn_iteratedDeriv_on_open hγ.isOpen hκ 1
  have hτ1 : ContDiffOn ℝ ∞ (deriv τ) U := by
    simpa only [iteratedDeriv_succ', iteratedDeriv_zero] using
      contDiffOn_iteratedDeriv_on_open hγ.isOpen hτ 1
  have hκ2 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hκ 2
  have hτ2 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hτ 2
  have hκ3 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hκ 3
  rw [iteratedAlongCurveWithin_succ]
  have heq : EqOn (iteratedAlongCurveWithin solLeviCivita γ (solUnitTangent γ U) U 4)
      (fun r ↦ (κ r ^ 4 + κ r ^ 2 * τ r ^ 2 - 4 * κ r * iteratedDeriv 2 κ r -
          3 * deriv κ r ^ 2) • solUnitTangent γ U r +
        (-6 * κ r ^ 2 * deriv κ r - 3 * deriv κ r * τ r ^ 2 - 3 * κ r * τ r * deriv τ r +
          iteratedDeriv 3 κ r) • solPrincipalNormal γ U r +
        (-(κ r ^ 3 * τ r) - κ r * τ r ^ 3 + 3 * iteratedDeriv 2 κ r * τ r +
          3 * deriv κ r * deriv τ r + κ r * iteratedDeriv 2 τ r) • solBinormal γ U r) U :=
    fun r hr ↦ hγ.iteratedAlongCurveWithin_four_solUnitTangent hr
  have heq' : EqOn (iteratedAlongCurveWithin solLeviCivita γ (solUnitTangent γ U) U 4)
      (fun r ↦ (solGeodesicCurvature γ U r ^ 4 +
          solGeodesicCurvature γ U r ^ 2 * solTorsion γ U r ^ 2 -
          4 * solGeodesicCurvature γ U r * iteratedDeriv 2 (solGeodesicCurvature γ U) r -
          3 * deriv κ r ^ 2) • solUnitTangent γ U r +
        (-6 * solGeodesicCurvature γ U r ^ 2 * deriv κ r -
          3 * deriv κ r * solTorsion γ U r ^ 2 -
          3 * solGeodesicCurvature γ U r * solTorsion γ U r * deriv τ r +
          iteratedDeriv 3 (solGeodesicCurvature γ U) r) • solPrincipalNormal γ U r +
        (-(solGeodesicCurvature γ U r ^ 3 * solTorsion γ U r) -
          solGeodesicCurvature γ U r * solTorsion γ U r ^ 3 +
          3 * iteratedDeriv 2 (solGeodesicCurvature γ U) r * solTorsion γ U r +
          3 * deriv κ r * deriv τ r +
          solGeodesicCurvature γ U r * iteratedDeriv 2 (solTorsion γ U) r) • solBinormal γ U r) U :=
    heq
  have hlin := hγ.alongCurveWithin_frenet_linComb hs
    ((((hκ.pow 4).add ((hκ.pow 2).mul (hτ.pow 2))).sub
      (((contDiffOn_const (c := (4 : ℝ))).mul hκ).mul hκ2)).sub
      ((contDiffOn_const (c := (3 : ℝ))).mul (hκ1.pow 2)))
    ((((((contDiffOn_const (c := (-6 : ℝ))).mul (hκ.pow 2)).mul hκ1).sub
      (((contDiffOn_const (c := (3 : ℝ))).mul hκ1).mul (hτ.pow 2))).sub
      ((((contDiffOn_const (c := (3 : ℝ))).mul hκ).mul hτ).mul hτ1)).add hκ3)
    ((((((hκ.pow 3).mul hτ).neg.sub (hκ.mul (hτ.pow 3))).add
      (((contDiffOn_const (c := (3 : ℝ))).mul hκ2).mul hτ)).add
      (((contDiffOn_const (c := (3 : ℝ))).mul hκ1).mul hτ1)).add (hκ.mul hτ2))
  refine (alongCurveWithin_congr solLeviCivita γ _
    (Filter.eventually_of_mem (nhdsWithin_le_nhds (hγ.isOpen.mem_nhds hs)) heq')
    (heq' hs)).trans (hlin.trans ?_)
  have hdκ := (differentiableAt_of_contDiffOn_open hγ.isOpen hκ hs).hasDerivAt
  have hdκ1 := (differentiableAt_of_contDiffOn_open hγ.isOpen hκ1 hs).hasDerivAt
  have hdκ2 := (differentiableAt_of_contDiffOn_open hγ.isOpen hκ2 hs).hasDerivAt
  have hdκ3 := (differentiableAt_of_contDiffOn_open hγ.isOpen hκ3 hs).hasDerivAt
  have hdτ := (differentiableAt_of_contDiffOn_open hγ.isOpen hτ hs).hasDerivAt
  have hdτ1 := (differentiableAt_of_contDiffOn_open hγ.isOpen hτ1 hs).hasDerivAt
  have hdτ2 := (differentiableAt_of_contDiffOn_open hγ.isOpen hτ2 hs).hasDerivAt
  have hk2 : deriv (deriv κ) s = iteratedDeriv 2 κ s := by
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero]
  have hk3 : deriv (iteratedDeriv 2 κ) s = iteratedDeriv 3 κ s := by rw [← iteratedDeriv_succ]
  have hk4 : deriv (iteratedDeriv 3 κ) s = iteratedDeriv 4 κ s := by rw [← iteratedDeriv_succ]
  have ht2 : deriv (deriv τ) s = iteratedDeriv 2 τ s := by
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero]
  have ht3 : deriv (iteratedDeriv 2 τ) s = iteratedDeriv 3 τ s := by rw [← iteratedDeriv_succ]
  have hdκ2_d := hdκ.mul hdκ
  have hdτ2_d := hdτ.mul hdτ
  have hd1 : deriv (fun r ↦ κ r ^ 4 + κ r ^ 2 * τ r ^ 2 - 4 * κ r * iteratedDeriv 2 κ r -
        3 * deriv κ r ^ 2) s =
      4 * κ s ^ 3 * deriv κ s + 2 * κ s * deriv κ s * τ s ^ 2 +
        2 * κ s ^ 2 * τ s * deriv τ s - 4 * deriv κ s * iteratedDeriv 2 κ s -
        4 * κ s * iteratedDeriv 3 κ s - 6 * deriv κ s * iteratedDeriv 2 κ s := by
    have h1 := (((hdκ2_d.mul hdκ2_d).add (hdκ2_d.mul hdτ2_d)).sub
      ((hdκ.const_mul 4).mul hdκ2)).sub
      ((hdκ1.mul hdκ1).const_mul 3)
    have heq1 : (fun r ↦ κ r ^ 4 + κ r ^ 2 * τ r ^ 2 - 4 * κ r * iteratedDeriv 2 κ r -
        3 * deriv κ r ^ 2) =
        (solGeodesicCurvature γ U * solGeodesicCurvature γ U *
            (solGeodesicCurvature γ U * solGeodesicCurvature γ U) +
          solGeodesicCurvature γ U * solGeodesicCurvature γ U * (solTorsion γ U * solTorsion γ U) -
          (fun y ↦ 4 * solGeodesicCurvature γ U y) * iteratedDeriv 2 (solGeodesicCurvature γ U) -
          fun y ↦ 3 * (deriv κ * deriv κ) y) := by
      funext r
      dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
      ring
    rw [heq1, h1.deriv, ← hk2, ← hk3]
    dsimp only [Pi.mul_apply]
    ring
  have hd2 : deriv (fun r ↦ -6 * κ r ^ 2 * deriv κ r - 3 * deriv κ r * τ r ^ 2 -
        3 * κ r * τ r * deriv τ r + iteratedDeriv 3 κ r) s =
      -12 * κ s * deriv κ s ^ 2 - 6 * κ s ^ 2 * iteratedDeriv 2 κ s -
        3 * iteratedDeriv 2 κ s * τ s ^ 2 - 9 * deriv κ s * τ s * deriv τ s -
        3 * κ s * deriv τ s ^ 2 - 3 * κ s * τ s * iteratedDeriv 2 τ s +
        iteratedDeriv 4 κ s := by
    rw [← hk2, ← hk4, ← ht2]
    have h2 := (((hdκ2_d.const_mul (-6)).mul hdκ1).sub
      ((hdκ1.const_mul 3).mul hdτ2_d)).sub
      (((hdκ.const_mul 3).mul hdτ).mul hdτ1) |>.add hdκ3
    have heq2 : (fun r ↦ -6 * κ r ^ 2 * deriv κ r - 3 * deriv κ r * τ r ^ 2 -
        3 * κ r * τ r * deriv τ r + iteratedDeriv 3 κ r) =
        ((fun y ↦ -6 * (solGeodesicCurvature γ U * solGeodesicCurvature γ U) y) * deriv κ -
          (fun y ↦ 3 * deriv κ y) * (solTorsion γ U * solTorsion γ U) -
          (fun y ↦ 3 * solGeodesicCurvature γ U y) * solTorsion γ U * deriv τ +
          iteratedDeriv 3 (solGeodesicCurvature γ U)) := by
      funext r
      dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
      ring
    rw [heq2, h2.deriv]
    dsimp only [Pi.mul_apply]
    ring
  have hd3 : deriv (fun r ↦ -(κ r ^ 3 * τ r) - κ r * τ r ^ 3 +
        3 * iteratedDeriv 2 κ r * τ r + 3 * deriv κ r * deriv τ r +
        κ r * iteratedDeriv 2 τ r) s =
      -3 * κ s ^ 2 * deriv κ s * τ s - κ s ^ 3 * deriv τ s - deriv κ s * τ s ^ 3 -
        3 * κ s * τ s ^ 2 * deriv τ s + 3 * iteratedDeriv 3 κ s * τ s +
        6 * iteratedDeriv 2 κ s * deriv τ s + 4 * deriv κ s * iteratedDeriv 2 τ s +
        κ s * iteratedDeriv 3 τ s := by
    rw [← hk2, ← hk3, ← ht2, ← ht3]
    have h3 := (((((hdκ2_d.mul hdκ).mul hdτ).neg.sub
      (hdκ.mul (hdτ2_d.mul hdτ))).add
      ((hdκ2.const_mul 3).mul hdτ)).add
      ((hdκ1.const_mul 3).mul hdτ1)).add (hdκ.mul hdτ2)
    have heq3 : (fun r ↦ -(κ r ^ 3 * τ r) - κ r * τ r ^ 3 +
        3 * iteratedDeriv 2 κ r * τ r + 3 * deriv κ r * deriv τ r +
        κ r * iteratedDeriv 2 τ r) =
        (-(solGeodesicCurvature γ U * solGeodesicCurvature γ U *
            solGeodesicCurvature γ U * solTorsion γ U) -
          solGeodesicCurvature γ U * (solTorsion γ U * solTorsion γ U * solTorsion γ U) +
          (fun y ↦ 3 * iteratedDeriv 2 (solGeodesicCurvature γ U) y) * solTorsion γ U +
          (fun y ↦ 3 * deriv κ y) * deriv τ +
          solGeodesicCurvature γ U * iteratedDeriv 2 (solTorsion γ U)) := by
      funext r
      dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
      ring
    rw [heq3, h3.deriv, ← hk2, ← ht2]
    dsimp only [Pi.mul_apply]
    ring
  rw [hd1, hd2, hd3]
  congr 1
  · congr 1
    · congr 1; ring
    · congr 1; ring
  · congr 1; ring

/-! ### 3. Explicit tritension components & Proposition `\ref{Proptau3-explicit}` -/

/-- Tangential component (`\label{Tau3-EqT}`) of the $3$-tension field along a Frenet curve
$\gamma$ in `Sol`. -/
@[expose] def triharmonicEqT (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) : ℝ :=
  let κ := solGeodesicCurvature γ U
  let τ := solTorsion γ U
  5 * (2 * κ s ^ 3 * deriv κ s + κ s * (τ s ^ 2 * deriv κ s - iteratedDeriv 3 κ s) -
    2 * deriv κ s * iteratedDeriv 2 κ s + κ s ^ 2 * τ s * deriv τ s)

/-- Principal-normal component (`\label{Tau3-EqN}`) of the $3$-tension field along a Frenet
curve $\gamma$ in `Sol`. -/
@[expose] def triharmonicEqN (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) : ℝ :=
  let κ := solGeodesicCurvature γ U
  let τ := solTorsion γ U
  let T3 := frameCoord3 (γ s) (solUnitTangent γ U s)
  let N3 := frameCoord3 (γ s) (solPrincipalNormal γ U s)
  let B3 := frameCoord3 (γ s) (solBinormal γ U s);
  -2 * κ s ^ 2 * (B3 * T3 * τ s + 5 * iteratedDeriv 2 κ s) +
    κ s * (-2 * B3 * N3 * deriv τ s - 15 * deriv κ s ^ 2 + (1 - 2 * B3 ^ 2) * τ s ^ 2 -
      4 * τ s * iteratedDeriv 2 τ s - 3 * deriv τ s ^ 2 + τ s ^ 4) -
    4 * τ s * deriv κ s * (B3 * N3 + 3 * deriv τ s) + iteratedDeriv 4 κ s -
    2 * iteratedDeriv 2 κ s * (1 - B3 ^ 2 + 3 * τ s ^ 2) + iteratedDeriv 2 κ s +
    2 * κ s ^ 3 * (1 - 2 * B3 ^ 2 + τ s ^ 2) + κ s ^ 5

/-- Binormal component (`\label{Tau3-EqB}`) of the $3$-tension field along a Frenet curve
$\gamma$ in `Sol`. -/
@[expose] def triharmonicEqB (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) : ℝ :=
  let κ := solGeodesicCurvature γ U
  let τ := solTorsion γ U
  let T3 := frameCoord3 (γ s) (solUnitTangent γ U s)
  let N3 := frameCoord3 (γ s) (solPrincipalNormal γ U s)
  let B3 := frameCoord3 (γ s) (solBinormal γ U s);
  -2 * iteratedDeriv 2 κ s * (B3 * N3 - 3 * deriv τ s) +
    κ s * (2 * τ s ^ 2 * (B3 * N3 - 3 * deriv τ s) + (2 * N3 ^ 2 - 1) * deriv τ s +
      iteratedDeriv 3 τ s) +
    κ s ^ 3 * (4 * B3 * N3 - deriv τ s) +
    κ s ^ 2 * τ s * (2 * N3 * T3 - 9 * deriv κ s) +
    4 * deriv κ s * iteratedDeriv 2 τ s - 4 * τ s ^ 3 * deriv κ s +
    2 * τ s * (2 * iteratedDeriv 3 κ s + (2 * N3 ^ 2 - 1) * deriv κ s)

/-- Unfolding lemma for `triharmonicEqT`. -/
theorem triharmonicEqT_def (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) :
    triharmonicEqT γ U s =
      let κ := solGeodesicCurvature γ U
      let τ := solTorsion γ U
      5 * (2 * κ s ^ 3 * deriv κ s + κ s * (τ s ^ 2 * deriv κ s - iteratedDeriv 3 κ s) -
        2 * deriv κ s * iteratedDeriv 2 κ s + κ s ^ 2 * τ s * deriv τ s) :=
  rfl

/-- Unfolding lemma for `triharmonicEqN`. -/
theorem triharmonicEqN_def (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) :
    triharmonicEqN γ U s =
      let κ := solGeodesicCurvature γ U
      let τ := solTorsion γ U
      let T3 := frameCoord3 (γ s) (solUnitTangent γ U s)
      let N3 := frameCoord3 (γ s) (solPrincipalNormal γ U s)
      let B3 := frameCoord3 (γ s) (solBinormal γ U s);
      -2 * κ s ^ 2 * (B3 * T3 * τ s + 5 * iteratedDeriv 2 κ s) +
        κ s * (-2 * B3 * N3 * deriv τ s - 15 * deriv κ s ^ 2 + (1 - 2 * B3 ^ 2) * τ s ^ 2 -
          4 * τ s * iteratedDeriv 2 τ s - 3 * deriv τ s ^ 2 + τ s ^ 4) -
        4 * τ s * deriv κ s * (B3 * N3 + 3 * deriv τ s) + iteratedDeriv 4 κ s -
        2 * iteratedDeriv 2 κ s * (1 - B3 ^ 2 + 3 * τ s ^ 2) + iteratedDeriv 2 κ s +
        2 * κ s ^ 3 * (1 - 2 * B3 ^ 2 + τ s ^ 2) + κ s ^ 5 :=
  rfl

/-- Unfolding lemma for `triharmonicEqB`. -/
theorem triharmonicEqB_def (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) :
    triharmonicEqB γ U s =
      let κ := solGeodesicCurvature γ U
      let τ := solTorsion γ U
      let T3 := frameCoord3 (γ s) (solUnitTangent γ U s)
      let N3 := frameCoord3 (γ s) (solPrincipalNormal γ U s)
      let B3 := frameCoord3 (γ s) (solBinormal γ U s);
      -2 * iteratedDeriv 2 κ s * (B3 * N3 - 3 * deriv τ s) +
        κ s * (2 * τ s ^ 2 * (B3 * N3 - 3 * deriv τ s) + (2 * N3 ^ 2 - 1) * deriv τ s +
          iteratedDeriv 3 τ s) +
        κ s ^ 3 * (4 * B3 * N3 - deriv τ s) +
        κ s ^ 2 * τ s * (2 * N3 * T3 - 9 * deriv κ s) +
        4 * deriv κ s * iteratedDeriv 2 τ s - 4 * τ s ^ 3 * deriv κ s +
        2 * τ s * (2 * iteratedDeriv 3 κ s + (2 * N3 ^ 2 - 1) * deriv κ s) :=
  rfl

/-- Explicit Frenet-frame decomposition of the $3$-tension field $\tau_3(\gamma)$ along a
Frenet curve in `Sol` (`\label{Proptau3-explicit}`). -/
theorem IsSolFrenetCurveOn.curveTritensionWithin_eq_frenet {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    curveTritensionWithin solModelWithCorners solLeviCivita γ U s =
      triharmonicEqT γ U s • solUnitTangent γ U s +
        triharmonicEqN γ U s • solPrincipalNormal γ U s +
        triharmonicEqB γ U s • solBinormal γ U s := by
  have horth := hγ.orthonormal_solFrenetFrame hs
  set T := solUnitTangent γ U s
  set N := solPrincipalNormal γ U s
  set B := solBinormal γ U s
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace solModelWithCorners (γ s)) :=
    OrthonormalBasis.mk horth (horth.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, finrank_tangentSpace_sol (γ s)])).ge
  have hdecomp : ∀ v : TangentSpace solModelWithCorners (γ s),
      v = ⟪v, T⟫ • T + ⟪v, N⟫ • N + ⟪v, B⟫ • B := fun v ↦ by
    have h := b.sum_repr' v
    rw [Fin.sum_univ_three] at h
    simp only [b, OrthonormalBasis.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, real_inner_comm] at h
    exact h.symm
  have hTT : ⟪T, T⟫ = 1 := by
    have h1 : ‖T‖ = 1 := horth.1 0
    exact (real_inner_self_eq_norm_sq _).trans (by rw [h1, one_pow])
  have hNN : ⟪N, N⟫ = 1 := by
    have h1 : ‖N‖ = 1 := horth.1 1
    exact (real_inner_self_eq_norm_sq _).trans (by rw [h1, one_pow])
  have hBB : ⟪B, B⟫ = 1 := by
    have h1 : ‖B‖ = 1 := horth.1 2
    exact (real_inner_self_eq_norm_sq _).trans (by rw [h1, one_pow])
  have hTN : ⟪T, N⟫ = 0 := horth.2 (by decide : (0 : Fin 3) ≠ 1)
  have hNT : ⟪N, T⟫ = 0 := horth.2 (by decide : (1 : Fin 3) ≠ 0)
  have hTB : ⟪T, B⟫ = 0 := horth.2 (by decide : (0 : Fin 3) ≠ 2)
  have hBT : ⟪B, T⟫ = 0 := horth.2 (by decide : (2 : Fin 3) ≠ 0)
  have hNB : ⟪N, B⟫ = 0 := horth.2 (by decide : (1 : Fin 3) ≠ 2)
  have hBN : ⟪B, N⟫ = 0 := horth.2 (by decide : (2 : Fin 3) ≠ 1)
  have hR_TNTN := riemannFour_T_N_T_N (γ s) horth
  have hR_TNTB := riemannFour_T_N_T_B (γ s) horth
  have hR_BTBT := riemannFour_B_T_B_T (γ s) horth
  have hR_BNNT := riemannFour_B_N_N_T (γ s) horth
  have hR_BNBT := riemannFour_B_N_B_T (γ s) horth
  have hR_NTNT : riemannFour (γ s) N T N T = riemannFour (γ s) T N T N := by
    simp only [riemannFour_sol_eq, hNT, hTN, hTT, hNN]; ring
  have hR_NTTB : riemannFour (γ s) N T B T = riemannFour (γ s) T N T B := by
    simp only [riemannFour_sol_eq, hNT, hTB, hNB, hTT]; ring
  have hR_BTTN : riemannFour (γ s) B T N T = riemannFour (γ s) T N T B := by
    simp only [riemannFour_sol_eq, hBT, hTN, hBN, hNB, hTB, hNT, hTT]; ring
  have hR_BTTB : riemannFour (γ s) B T B T = riemannFour (γ s) B T B T := rfl
  have hR_BNTN : riemannFour (γ s) B N N T = riemannFour (γ s) B N N T := rfl
  have hR_BNTB : riemannFour (γ s) B N B T = riemannFour (γ s) B N B T := rfl
  have hvel : curveVelocityWithin solModelWithCorners γ U = solUnitTangent γ U :=
    funext fun r ↦ (solUnitTangent_def γ U r).symm
  rw [curveTritensionWithin_def, curvePolyTensionWithin_of_ne_zero _ _ _ (by decide : (3 : ℕ) ≠ 0),
    Fin.sum_univ_two, hvel]
  simp only [Nat.reduceMul, Nat.reduceSub, Nat.sub_zero, Fin.val_zero, Fin.val_one,
    pow_zero, one_smul, pow_one, neg_smul,
    iteratedAlongCurveWithin_zero_solUnitTangent,
    hγ.iteratedAlongCurveWithin_one_solUnitTangent hs,
    hγ.iteratedAlongCurveWithin_two_solUnitTangent hs,
    hγ.iteratedAlongCurveWithin_three_solUnitTangent hs,
    hγ.iteratedAlongCurveWithin_five_solUnitTangent hs]
  set κ := solGeodesicCurvature γ U
  set τ := solTorsion γ U
  set V :=
    (5 * (2 * κ s ^ 3 * deriv κ s + κ s * (τ s ^ 2 * deriv κ s - iteratedDeriv 3 κ s) -
        2 * deriv κ s * iteratedDeriv 2 κ s + κ s ^ 2 * τ s * deriv τ s)) • T +
      (iteratedDeriv 4 κ s - 6 * τ s ^ 2 * iteratedDeriv 2 κ s -
        10 * κ s ^ 2 * iteratedDeriv 2 κ s - 12 * τ s * deriv κ s * deriv τ s +
        κ s * (τ s ^ 4 - 3 * (5 * deriv κ s ^ 2 + deriv τ s ^ 2) - 4 * τ s * iteratedDeriv 2 τ s) +
        2 * κ s ^ 3 * τ s ^ 2 + κ s ^ 5) • N +
      (4 * iteratedDeriv 3 κ s * τ s + 6 * iteratedDeriv 2 κ s * deriv τ s +
        4 * deriv κ s * iteratedDeriv 2 τ s - 9 * κ s ^ 2 * τ s * deriv κ s -
        4 * τ s ^ 3 * deriv κ s - κ s ^ 3 * deriv τ s +
        κ s * (iteratedDeriv 3 τ s - 6 * τ s ^ 2 * deriv τ s)) • B +
    (solLeviCivita.curvatureTensor (γ s)
        ((-3 * κ s * deriv κ s) • T +
          (-(κ s ^ 3) - κ s * τ s ^ 2 + iteratedDeriv 2 κ s) • N +
          (2 * deriv κ s * τ s + κ s * deriv τ s) • B) T T +
      -(solLeviCivita.curvatureTensor (γ s)
          ((-(κ s ^ 2)) • T + deriv κ s • N + (κ s * τ s) • B) (κ s • N) T))
  rw [← neg_smul]
  change V = _
  rw [hdecomp V]
  have hlinR : ∀ (c1 c2 c3 : ℝ) (u v w : TangentSpace solModelWithCorners (γ s)),
      ⟪solLeviCivita.curvatureTensor (γ s) (c1 • T + c2 • N + c3 • B) u v, w⟫ =
        c1 * riemannFour (γ s) T u w v + c2 * riemannFour (γ s) N u w v +
          c3 * riemannFour (γ s) B u w v := fun c1 c2 c3 u v w ↦ by
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, riemannFour_def]
  have hR_smul : ∀ (a : ℝ) (x u v w : TangentSpace solModelWithCorners (γ s)),
      riemannFour (γ s) x (a • u) v w = a * riemannFour (γ s) x u v w := fun a x u v w ↦ by
    simp only [riemannFour_def, map_smul, LinearMap.smul_apply, inner_smul_left,
      RCLike.conj_to_real]
  have hR_self : ∀ x y z : TangentSpace solModelWithCorners (γ s),
      riemannFour (γ s) x x y z = 0 := fun x y z ↦ by
    simp only [riemannFour_sol_eq]; ring
  have hR_pair : ∀ x y z : TangentSpace solModelWithCorners (γ s),
      riemannFour (γ s) x y z z = 0 := fun x y z ↦ by
    simp only [riemannFour_sol_eq]; ring
  have hR_TNNT : riemannFour (γ s) T N N T = -riemannFour (γ s) T N T N := by
    simp only [riemannFour_sol_eq, hNT, hTN, hTT, hNN]; ring
  have hR_TNBT : riemannFour (γ s) T N B T = -riemannFour (γ s) T N T B := by
    simp only [riemannFour_sol_eq, hNT, hTB, hNB, hTT]; ring
  congr 1
  · congr 1
    · congr 1
      dsimp only [V]
      rw [inner_add_left, inner_add_left, inner_add_left, inner_add_left,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_neg_left,
        hlinR, hlinR, hR_smul, hR_smul, hR_smul]
      simp only [RCLike.conj_to_real, hTT, hNT, hBT, hR_self, hR_pair,
        mul_one, mul_zero, add_zero, triharmonicEqT]
      ring
    · congr 1
      dsimp only [V]
      rw [inner_add_left, inner_add_left, inner_add_left, inner_add_left,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_neg_left,
        hlinR, hlinR, hR_smul, hR_smul, hR_smul]
      simp only [RCLike.conj_to_real, hTN, hNN, hBN, hR_self, hR_TNNT,
        hR_NTNT, hR_BTTN, hR_TNTN, hR_TNTB, hR_BNNT,
        mul_one, mul_zero, add_zero, zero_add, triharmonicEqN]
      ring
  · congr 1
    dsimp only [V]
    rw [inner_add_left, inner_add_left, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_neg_left,
      hlinR, hlinR, hR_smul, hR_smul, hR_smul]
    simp only [RCLike.conj_to_real, hTB, hNB, hBB, hR_self, hR_TNBT,
      hR_NTTB, hR_TNTB, hR_BTBT, hR_BNBT,
      mul_one, mul_zero, add_zero, zero_add, triharmonicEqB]
    ring

/-- **Proposition `\ref{Proptau3-explicit}`**: A Frenet curve $\gamma$ on an open interval
$U \subseteq \mathbb{R}$ in `Sol` is proper triharmonic if and only if the three scalar ODEs
`triharmonicEqT` (`\label{Tau3-EqT}`), `triharmonicEqN` (`\label{Tau3-EqN}`), and
`triharmonicEqB` (`\label{Tau3-EqB}`) vanish identically on $U$. -/
theorem IsSolFrenetCurveOn.isProperTriharmonicCurveWithin_iff_frenet {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) (hU : U.Nonempty) :
    IsProperTriharmonicCurveWithin solModelWithCorners solLeviCivita γ U ↔
      ∀ s ∈ U, triharmonicEqT γ U s = 0 ∧ triharmonicEqN γ U s = 0 ∧ triharmonicEqB γ U s = 0 := by
  rw [isProperTriharmonicCurveWithin_iff, isTriharmonicCurveWithin_iff]
  constructor
  · intro ⟨htri, _⟩ s hs
    have hzero : curveTritensionWithin solModelWithCorners solLeviCivita γ U s = 0 :=
      htri s hs
    rw [hγ.curveTritensionWithin_eq_frenet hs] at hzero
    have horth := hγ.orthonormal_solFrenetFrame hs
    have h1 := congr_arg (fun v ↦ ⟪v, solUnitTangent γ U s⟫) hzero
    have h2 := congr_arg (fun v ↦ ⟪v, solPrincipalNormal γ U s⟫) hzero
    have h3 := congr_arg (fun v ↦ ⟪v, solBinormal γ U s⟫) hzero
    have hTT : ⟪solUnitTangent γ U s, solUnitTangent γ U s⟫ = 1 :=
      (real_inner_self_eq_norm_sq _).trans (by rw [hγ.unitSpeed s hs, one_pow])
    have hNN : ⟪solPrincipalNormal γ U s, solPrincipalNormal γ U s⟫ = 1 :=
      (real_inner_self_eq_norm_sq _).trans (by rw [hγ.norm_solPrincipalNormal hs, one_pow])
    have hBB : ⟪solBinormal γ U s, solBinormal γ U s⟫ = 1 := by
      have hB1 : ‖solBinormal γ U s‖ = 1 := horth.1 2
      exact (real_inner_self_eq_norm_sq _).trans (by rw [hB1, one_pow])
    have hTN : ⟪solUnitTangent γ U s, solPrincipalNormal γ U s⟫ = 0 :=
      horth.2 (by decide : (0 : Fin 3) ≠ 1)
    have hNT : ⟪solPrincipalNormal γ U s, solUnitTangent γ U s⟫ = 0 :=
      horth.2 (by decide : (1 : Fin 3) ≠ 0)
    have hTB : ⟪solUnitTangent γ U s, solBinormal γ U s⟫ = 0 :=
      horth.2 (by decide : (0 : Fin 3) ≠ 2)
    have hBT : ⟪solBinormal γ U s, solUnitTangent γ U s⟫ = 0 :=
      horth.2 (by decide : (2 : Fin 3) ≠ 0)
    have hNB : ⟪solPrincipalNormal γ U s, solBinormal γ U s⟫ = 0 :=
      horth.2 (by decide : (1 : Fin 3) ≠ 2)
    have hBN : ⟪solBinormal γ U s, solPrincipalNormal γ U s⟫ = 0 :=
      horth.2 (by decide : (2 : Fin 3) ≠ 1)
    simp only [inner_add_left, inner_smul_left, inner_zero_left, RCLike.conj_to_real,
      hTT, hNN, hBB, hTN, hNT, hTB, hBT, hNB, hBN, mul_one, mul_zero, add_zero,
      zero_add] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · intro heq
    refine ⟨fun s hs ↦ ?_, fun hharm ↦ ?_⟩
    · obtain ⟨h1, h2, h3⟩ := heq s hs
      rw [hγ.curveTritensionWithin_eq_frenet hs, h1, h2, h3]
      simp
    · obtain ⟨s₀, hs₀⟩ := hU
      have h0 : curveTensionWithin solModelWithCorners solLeviCivita γ U s₀ = 0 :=
        (isHarmonicCurveWithin_iff solModelWithCorners solLeviCivita γ U).1 hharm s₀ hs₀
      have hvel : curveVelocityWithin solModelWithCorners γ U = solUnitTangent γ U :=
        funext fun r ↦ (solUnitTangent_def γ U r).symm
      rw [curveTensionWithin_def, accelerationWithin_def, hvel, ← solCovAccel_def] at h0
      have hk : solGeodesicCurvature γ U s₀ = 0 := by
        rw [solGeodesicCurvature_def, h0, norm_zero]
      linarith [hγ.curvature_pos s₀ hs₀]

/-- Global specialization of Proposition `\ref{Proptau3-explicit}` to curves defined on all of
$\mathbb{R}$. -/
theorem IsSolFrenetCurveOn.isProperTriharmonicCurve_iff_frenet {γ : ℝ → Sol}
    (hγ : IsSolFrenetCurveOn γ Set.univ) :
    IsProperTriharmonicCurve solModelWithCorners solLeviCivita γ ↔
      ∀ s : ℝ, triharmonicEqT γ Set.univ s = 0 ∧ triharmonicEqN γ Set.univ s = 0 ∧
        triharmonicEqB γ Set.univ s = 0 := by
  rw [← isProperTriharmonicCurveWithin_univ,
    hγ.isProperTriharmonicCurveWithin_iff_frenet Set.univ_nonempty]
  simp

end Papers.arxiv_2404_01963
