module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Grekas, Charalambos G. Makridakis,
   "Deep Ritz-Finite Element methods: Neural Network Methods trained with Finite Elements",
   arXiv:2409.08362 (v4), https://arxiv.org/abs/2409.08362, DOI:
   https://doi.org/10.1016/j.cma.2025.117798. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.Duality.Basic
public import Papers.arxiv_2409_08362.ConvergenceSetting
public import TauCeti.Analysis.Sobolev.RellichKondrachov

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Finite Element Nodal Stability, Product Quadrature Error, and Equicoercivity

Formalization of Proposition 2.1 (`\label{Prop:EquicoercivityofE(2)}`), `[S1]`/`[S2]` stability of
the finite-element Deep Ritz functional `\mathcal{E}_\ell`, and the nodal-to-`L^2` stability and
product quadrature convergence estimate `\eqref{Th_eq1}` (Section 2.2, lines 1015–1130) from
`DeepRitz_FE.tex` (`arXiv:2409.08362v4`):

- Nodal `L^1`-to-`L^2` stability `HasNodalL1ToL2Bound` (`L1100–L1121`) and nodal support patches
  `NodalSupportFamily`.
- Quantitative nodal product bounds `abs_setIntegral_interp_mul_le`,
  `abs_setIntegral_interp_mul_sub_mul_interp_le`, and `\eqref{Th_eq1}`
  (`tendsto_feProduct_sub_interp_mul_zero`).
- Pointwise `H^1_0(\Omega)` coercivity (`norm_interpW1p_le_of_feDeepRitzEnergy_le`), Proposition 2.1
  (`prop_equicoercivity_of_fe_energy`), `[S1]`/`[S2]` stability in `L^2(\Omega)` (via
  Rellich–Kondrachov) and weak `H^1_0(\Omega)` (via Hilbert reflexivity), and `isMethodStable`.

## Main declarations

- Nodal stability & product error (`\eqref{Th_eq1}`): `HasNodalL1ToL2Bound`,
  `hasNodalL1ToL2Bound_iff`, `NodalSupportFamily`, `abs_setIntegral_interp_mul_le`,
  `abs_setIntegral_interp_mul_sub_mul_interp_le`, `tendsto_feProduct_sub_interp_mul_zero`.
- Proposition 2.1 (`\label{Prop:EquicoercivityofE(2)}`):
  `norm_interpW1p_le_of_feDeepRitzEnergy_le`, `prop_equicoercivity_of_fe_energy`,
  `isStabilityS1_feDeepRitz`, `isStabilityS2_feDeepRitz_L2`,
  `isStabilityS2_feDeepRitz_weakH1`, `isMethodStable_feDeepRitz`.

## Source correspondence

- Proposition 2.1 (`\label{Prop:EquicoercivityofE(2)}`, `\eqref{EquicoercivityofEdelta1(2)}`,
  `\eqref{EquicoercivityofEdelta2(2)}`): `prop_equicoercivity_of_fe_energy`,
  `isMethodStable_feDeepRitz`.
- Section 2.2 nodal product estimate (`\eqref{Th_eq1}`, lines 1075–1130):
  `HasNodalL1ToL2Bound`, `tendsto_feProduct_sub_interp_mul_zero`.

## Formalization notes

See `Papers/arxiv-2409.08362/Errata.lean` for the unit-constant omission in line 1028 of the
proof of Proposition 2.1; `prop_equicoercivity_of_fe_energy` tracks the true finite-element
nodal constant `C_nodal` from `HasNodalL1ToL2Bound`.
-/

public section

namespace Papers.arxiv_2409_08362

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Finite Element Nodal-to-L² Stability and Product Convergence (Section 2.2) -/

section NodalStability

/-- Shape-regularity nodal-to-`L^2` stability bound on `S`:
`\sum_{z \in \mathcal{Z}} |g(z)| \int_\Omega |\Phi_z(x)| dx \le C_{\mathrm{nodal}} |\Omega|^{1/2}`
`\|I_{\S} g\|_{L^2(\Omega)}`. -/
def HasNodalL1ToL2Bound {d numDof : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (S : LagrangeFESpace d numDof)
    (hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (C_nodal : ℝ) : Prop :=
  0 < C_nodal ∧ ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
    ∑ i : Fin numDof,
        |g (S.dofNode i)| * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), |S.basis i x| ≤
      C_nodal * (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) *
        ‖TauCeti.W1p.value (S.interpW1p hOmega hLip g)‖

/-- Characterization of `HasNodalL1ToL2Bound`. -/
lemma hasNodalL1ToL2Bound_iff {d numDof : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (S : LagrangeFESpace d numDof)
    (hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (C_nodal : ℝ) :
    HasNodalL1ToL2Bound hOmega S hLip C_nodal ↔
      0 < C_nodal ∧ ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
        ∑ i : Fin numDof,
            |g (S.dofNode i)| *
              ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), |S.basis i x| ≤
          C_nodal * (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) *
            ‖TauCeti.W1p.value (S.interpW1p hOmega hLip g)‖ := Iff.rfl

/-- Localized nodal support family `{K_z}_{z \in \mathcal{Z}}` of a Lagrange FE basis. -/
@[ext]
structure NodalSupportFamily {d numDof : ℕ} (S : LagrangeFESpace d numDof)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) where
  /-- Support patch `K_z` attached to nodal basis function `\Phi_z`. -/
  supp : Fin numDof → Set (EuclideanSpace ℝ (Fin d))
  /-- Nodal point `z` lies in `K_z`. -/
  dof_mem : ∀ i, S.dofNode i ∈ supp i
  /-- Each support patch lies in `\overline{\Omega}`. -/
  supp_subset : ∀ i, supp i ⊆ closure (Omega : Set (EuclideanSpace ℝ (Fin d)))
  /-- Each basis function vanishes on `\Omega \setminus K_z`. -/
  eq_zero_of_not_mem : ∀ i x, x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))) →
    x ∉ supp i → S.basis i x = 0

private lemma integrableOn_of_continuousOn_closure {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn g (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    IntegrableOn g (Omega : Set (EuclideanSpace ℝ (Fin d))) volume :=
  memLp_one_iff_integrable.mp <| ContinuousOn.memLp_restrict_of_subset_isCompact
    hg hOmega.isCompact_closure Omega.isOpen.measurableSet subset_closure 1

private lemma integrableOn_basis {d numDof : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (S : LagrangeFESpace d numDof)
    (hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (i : Fin numDof) :
    IntegrableOn (S.basis i) (Omega : Set (EuclideanSpace ℝ (Fin d))) volume :=
  integrableOn_of_continuousOn_closure hOmega (hLip i).choose_spec.continuousOn

/-- Finite element nodal product bound with the mesh-independent constant `C_nodal`:
`|\int_\Omega I_{\S}(f v) dx| \le C_{\mathrm{nodal}} M_f |\Omega|^{1/2} \|I_{\S} v\|_{L^2}`. -/
theorem abs_setIntegral_interp_mul_le {d numDof : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {S : LagrangeFESpace d numDof}
    {hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {C_nodal : ℝ} (hNodal : HasNodalL1ToL2Bound hOmega S hLip C_nodal)
    (hdof : ∀ i, S.dofNode i ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M_f : ℝ}
    (hf : ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))), |f x| ≤ M_f)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), S.interp (fun y ↦ f y * v y) x| ≤
      C_nodal * M_f * (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) *
        ‖TauCeti.W1p.value (S.interpW1p hOmega hLip v)‖ := by
  have hint_eq : (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        S.interp (fun y ↦ f y * v y) x) =
      ∑ i : Fin numDof, f (S.dofNode i) * v (S.dofNode i) *
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), S.basis i x := by
    simp_rw [LagrangeFESpace.interp_def]
    rw [integral_finsetSum (f := fun i x ↦ f (S.dofNode i) * v (S.dofNode i) * S.basis i x)
      Finset.univ fun i _ ↦ integrableOn_of_continuousOn_closure hOmega
        (continuousOn_const.mul (hLip i).choose_spec.continuousOn)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
  have habs : |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        S.interp (fun y ↦ f y * v y) x| ≤
      M_f * ∑ i : Fin numDof,
        |v (S.dofNode i)| * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), |S.basis i x| := by
    rw [hint_eq, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_mul]
    have hf_le : |f (S.dofNode i)| ≤ M_f := hf (S.dofNode i) (hdof i)
    have hbasis_le : |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), S.basis i x| ≤
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), |S.basis i x| :=
      abs_integral_le_integral_abs
    have h1 : |f (S.dofNode i)| * |v (S.dofNode i)| ≤ M_f * |v (S.dofNode i)| :=
      mul_le_mul_of_nonneg_right hf_le (abs_nonneg _)
    have hM_nn : 0 ≤ M_f := (abs_nonneg _).trans hf_le
    calc |f (S.dofNode i)| * |v (S.dofNode i)| *
          |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), S.basis i x|
        ≤ (M_f * |v (S.dofNode i)|) *
            ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), |S.basis i x| :=
          mul_le_mul h1 hbasis_le (abs_nonneg _) (mul_nonneg hM_nn (abs_nonneg _))
      _ = M_f * (|v (S.dofNode i)| *
            ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), |S.basis i x|) := by ring
  have hnod := hNodal.2 v
  have hM_nonneg : 0 ≤ M_f ∨ numDof = 0 := by
    rcases Nat.eq_zero_or_pos numDof with h0 | hpos
    · exact Or.inr h0
    · exact Or.inl ((abs_nonneg _).trans (hf (S.dofNode ⟨0, hpos⟩) (hdof ⟨0, hpos⟩)))
  rcases hM_nonneg with hMn | h0
  · refine habs.trans ?_
    calc M_f * ∑ i : Fin numDof,
          |v (S.dofNode i)| * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), |S.basis i x|
        ≤ M_f * (C_nodal * (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) *
            ‖TauCeti.W1p.value (S.interpW1p hOmega hLip v)‖) :=
          mul_le_mul_of_nonneg_left hnod hMn
      _ = C_nodal * M_f * (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) *
            ‖TauCeti.W1p.value (S.interpW1p hOmega hLip v)‖ := by ring
  · subst h0
    have hL : |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        S.interp (fun y ↦ f y * v y) x| = 0 := by simp [hint_eq]
    have hR : ‖TauCeti.W1p.value (S.interpW1p hOmega hLip v)‖ = 0 := by
      have : S.interpW1p hOmega hLip v = 0 := by simp [LagrangeFESpace.interpW1p_def]
      rw [this, ← TauCeti.W1p.valueL_apply, map_zero, norm_zero]
    simp [hL, hR]

/-- Quantitative quadrature-product commutant estimate: if `|f(z) - f(x)| \le \varepsilon` on
every nodal support `K_z`, then
`|\int_\Omega I_{\S}(f v) dx - \int_\Omega f I_{\S}(v) dx| \le`
`\varepsilon C_{\mathrm{nodal}} |\Omega|^{1/2} \|I_{\S} v\|_{L^2}`. -/
theorem abs_setIntegral_interp_mul_sub_mul_interp_le {d numDof : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {S : LagrangeFESpace d numDof}
    {hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {C_nodal : ℝ} (hNodal : HasNodalL1ToL2Bound hOmega S hLip C_nodal)
    (hSupp : NodalSupportFamily S Omega)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hOsc : ∀ (i : Fin numDof) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ hSupp.supp i → |f (S.dofNode i) - f x| ≤ ε)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    |(∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), S.interp (fun y ↦ f y * v y) x) -
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), f x * S.interp v x)| ≤
      ε * C_nodal * (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) *
        ‖TauCeti.W1p.value (S.interpW1p hOmega hLip v)‖ := by
  have hint1 : (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        S.interp (fun y ↦ f y * v y) x) =
      ∑ i : Fin numDof, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        f (S.dofNode i) * (v (S.dofNode i) * S.basis i x) := by
    simp_rw [LagrangeFESpace.interp_def]
    rw [integral_finsetSum (f := fun i x ↦ f (S.dofNode i) * v (S.dofNode i) * S.basis i x)
      Finset.univ fun i _ ↦ integrableOn_of_continuousOn_closure hOmega
        (continuousOn_const.mul (hLip i).choose_spec.continuousOn)]
    refine Finset.sum_congr rfl fun i _ ↦ by
      simp_rw [mul_assoc]
  have hint2 : (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), f x * S.interp v x) =
      ∑ i : Fin numDof, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        f x * (v (S.dofNode i) * S.basis i x) := by
    simp_rw [LagrangeFESpace.interp_def, Finset.mul_sum]
    rw [integral_finsetSum (f := fun i x ↦ f x * (v (S.dofNode i) * S.basis i x))
      Finset.univ fun i _ ↦ integrableOn_of_continuousOn_closure hOmega
        (hf.mul (continuousOn_const.mul (hLip i).choose_spec.continuousOn))]
  have hsub : (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), S.interp (fun y ↦ f y * v y) x) -
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), f x * S.interp v x) =
      ∑ i : Fin numDof, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        (f (S.dofNode i) - f x) * (v (S.dofNode i) * S.basis i x) := by
    rw [hint1, hint2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : IntegrableOn (fun x ↦ f (S.dofNode i) * (v (S.dofNode i) * S.basis i x))
        (Omega : Set (EuclideanSpace ℝ (Fin d))) volume :=
      integrableOn_of_continuousOn_closure hOmega
        (continuousOn_const.mul (continuousOn_const.mul (hLip i).choose_spec.continuousOn))
    have hi2 : IntegrableOn (fun x ↦ f x * (v (S.dofNode i) * S.basis i x))
        (Omega : Set (EuclideanSpace ℝ (Fin d))) volume :=
      integrableOn_of_continuousOn_closure hOmega
        (hf.mul (continuousOn_const.mul (hLip i).choose_spec.continuousOn))
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun Omega.isOpen.measurableSet fun x _ ↦ by ring
  have hsum_le : |(∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        S.interp (fun y ↦ f y * v y) x) -
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), f x * S.interp v x)| ≤
      ε * ∑ i : Fin numDof,
        |v (S.dofNode i)| * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), |S.basis i x| := by
    rw [hsub, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hpt : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))),
        |(f (S.dofNode i) - f x) * (v (S.dofNode i) * S.basis i x)| ≤
          (ε * |v (S.dofNode i)|) * |S.basis i x| := fun x hxO ↦ by
      by_cases hxS : x ∈ hSupp.supp i
      · rw [abs_mul, abs_mul, mul_assoc]
        have hf_le := hOsc i x hxS
        have := mul_le_mul_of_nonneg_right hf_le
          (mul_nonneg (abs_nonneg (v (S.dofNode i))) (abs_nonneg (S.basis i x)))
        linarith [this]
      · simp [hSupp.eq_zero_of_not_mem i x hxO hxS]
    have hIntLHS : IntegrableOn
        (fun x ↦ |(f (S.dofNode i) - f x) * (v (S.dofNode i) * S.basis i x)|)
        (Omega : Set (EuclideanSpace ℝ (Fin d))) volume :=
      integrableOn_of_continuousOn_closure hOmega
        (((continuousOn_const.sub hf).mul
          (continuousOn_const.mul (hLip i).choose_spec.continuousOn)).abs)
    have hIntRHS : IntegrableOn (fun x ↦ (ε * |v (S.dofNode i)|) * |S.basis i x|)
        (Omega : Set (EuclideanSpace ℝ (Fin d))) volume :=
      integrableOn_of_continuousOn_closure hOmega
        (continuousOn_const.mul (hLip i).choose_spec.continuousOn.abs)
    calc |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          (f (S.dofNode i) - f x) * (v (S.dofNode i) * S.basis i x)|
        ≤ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
            |(f (S.dofNode i) - f x) * (v (S.dofNode i) * S.basis i x)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
            (ε * |v (S.dofNode i)|) * |S.basis i x| :=
          setIntegral_mono_on hIntLHS hIntRHS Omega.isOpen.measurableSet hpt
      _ = ε * (|v (S.dofNode i)| *
            ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), |S.basis i x|) := by
          rw [integral_const_mul, mul_assoc]
  refine hsum_le.trans ?_
  calc ε * ∑ i : Fin numDof,
        |v (S.dofNode i)| * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), |S.basis i x|
      ≤ ε * (C_nodal * (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) *
          ‖TauCeti.W1p.value (S.interpW1p hOmega hLip v)‖) :=
        mul_le_mul_of_nonneg_left (hNodal.2 v) hε
    _ = ε * C_nodal * (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) *
          ‖TauCeti.W1p.value (S.interpW1p hOmega hLip v)‖ := by ring

/-- Nodal product quadrature convergence: for continuous `f` on `\overline{\Omega}`, uniformly
`L^2`-bounded interpolants `(I_{\S_{h(\ell)}} v_\ell)`, uniform nodal stability `C_nodal`,
and shrinking support diameters `\sup_z \mathrm{diam}(K_z) \to 0`,
`|\int_\Omega I_{\S_{h(\ell)}}(f v_\ell) - \int_\Omega f I_{\S_{h(\ell)}}(v_\ell)| \to 0`. -/
theorem tendsto_feProduct_sub_interp_mul_zero {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ)}
    {hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Filter.Tendsto diamBound Filter.atTop (nhds 0))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {M_L2 : ℝ}
    (hvBound : ∀ ℓ, ‖TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (v ℓ))‖ ≤ M_L2) :
    Filter.Tendsto (fun ℓ ↦
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          (S ℓ).interp (fun y ↦ f y * v ℓ y) x) -
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), f x * (S ℓ).interp (v ℓ) x))
      Filter.atTop (nhds 0) := by
  have hUC : UniformContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    hOmega.isCompact_closure.uniformContinuousOn_of_continuous hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hCpos : 0 < C_nodal := (hNodal 0).1
  have hVolNN : 0 ≤ (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  let K : ℝ := C_nodal * (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) *
    max M_L2 1 + 1
  have hKpos : 0 < K := by positivity
  have hδ : ∃ δ > 0, ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))),
      ∀ y ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))),
        dist x y < δ → |f x - f y| < ε / K := by
    rw [Metric.uniformContinuousOn_iff] at hUC
    exact hUC (ε / K) (div_pos hε hKpos)
  obtain ⟨δ, hδpos, hδProp⟩ := hδ
  rw [Metric.tendsto_atTop] at hDiamTend
  obtain ⟨N, hN⟩ := hDiamTend δ hδpos
  refine ⟨N, fun ℓ hℓ ↦ ?_⟩
  have hdb : diamBound ℓ < δ := by
    have hd := hN ℓ hℓ
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have hOsc : ∀ (i : Fin (numDof ℓ)) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ (hSupp ℓ).supp i → |f ((S ℓ).dofNode i) - f x| ≤ ε / K := fun i x hxS ↦ by
    have hdist_le : dist ((S ℓ).dofNode i) x ≤ Metric.diam ((hSupp ℓ).supp i) :=
      Metric.dist_le_diam_of_mem
        (hOmega.isCompact_closure.isBounded.subset ((hSupp ℓ).supp_subset i))
        ((hSupp ℓ).dof_mem i) hxS
    exact (hδProp ((S ℓ).dofNode i) ((hSupp ℓ).supp_subset i ((hSupp ℓ).dof_mem i))
      x ((hSupp ℓ).supp_subset i hxS) (hdist_le.trans_lt ((hDiam ℓ i).trans_lt hdb))).le
  have hEst := abs_setIntegral_interp_mul_sub_mul_interp_le hOmega (hNodal ℓ) (hSupp ℓ) hf
    (div_nonneg hε.le hKpos.le) hOsc (v ℓ)
  rw [Real.dist_eq, sub_zero]
  have hMle : ‖TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (v ℓ))‖ ≤ max M_L2 1 :=
    (hvBound ℓ).trans (le_max_left _ _)
  have hfac : (ε / K) * C_nodal *
        (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) *
        ‖TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (v ℓ))‖ ≤
      (ε / K) * (C_nodal *
        (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) *
          max M_L2 1) := by
    have hcoeff : 0 ≤ (ε / K) * C_nodal *
        (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) := by positivity
    calc (ε / K) * C_nodal *
          (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) *
          ‖TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (v ℓ))‖
        ≤ (ε / K) * C_nodal *
            (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) *
            max M_L2 1 :=
          mul_le_mul_of_nonneg_left hMle hcoeff
      _ = (ε / K) * (C_nodal *
            (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) *
              max M_L2 1) := by
          ring
  have hltK : C_nodal * (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) *
      max M_L2 1 < K := by dsimp only [K]; linarith
  calc |(∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), (S ℓ).interp (fun y ↦ f y * v ℓ y) x) -
          (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), f x * (S ℓ).interp (v ℓ) x)|
      ≤ (ε / K) * (C_nodal *
          (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) * max M_L2 1) :=
        hEst.trans hfac
    _ < (ε / K) * K := mul_lt_mul_of_pos_left hltK (div_pos hε hKpos)
    _ = ε := div_mul_cancel₀ ε hKpos.ne'

end NodalStability

/-! ### 2. Proposition 2.1 (Equicoercivity and [S1] / [S2] Stability) -/

section Equicoercivity

/-- Pointwise `H^1_0(\Omega)` coercivity bound for `feDeepRitzEnergy`:
if `\E_{\S_h}(v) \le C` on bounded `\Omega \subseteq B(z, R)` with nodal constant `C_nodal`, then
`\|I_{\S_h} v\|_{H^1(\Omega)} \le C_1`. -/
theorem norm_interpW1p_le_of_feDeepRitzEnergy_le {n numDof : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {S : LagrangeFESpace (n + 1) numDof}
    {hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hzero : S.VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C_nodal : ℝ} (hNodal : HasNodalL1ToL2Bound hOmega S hLip C_nodal)
    (hdof : ∀ i, S.dofNode i ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), |f x| ≤ M_f)
    {C : ℝ} {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hE : feDeepRitzEnergy hOmega S hLip f v ≤ C) :
    ‖S.interpW1p hOmega hLip v‖ ≤
      Real.sqrt (((2 * max R 0) ^ 2 + 1) *
        (4 * (max C 0 + (2 * max R 0 * C_nodal * M_f *
          (volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))).toReal ^ (1 / 2 : ℝ)) ^ 2))) := by
  let R' := max R 0
  have hball' : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R' :=
    hball.trans (Metric.ball_subset_ball (le_max_left R 0))
  let u : TauCeti.W1p volume Omega 2 := S.interpW1p hOmega hLip v
  have hu0 : u ∈ TauCeti.w1p0Submodule volume Omega 2 :=
    S.interpW1p_mem_w1p0Submodule hOmega hLip hzero v
  have hpoinc : ‖TauCeti.W1p.value u‖ ≤ 2 * R' * ‖TauCeti.W1p.gradient u‖ :=
    TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball' hu0
  have hprod : |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        S.interp (fun y ↦ f y * v y) x| ≤
      (2 * R' * C_nodal * M_f *
        (volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))).toReal ^ (1 / 2 : ℝ)) *
        ‖TauCeti.W1p.gradient u‖ := by
    have h1 := abs_setIntegral_interp_mul_le hOmega hNodal hdof hf v
    have hcoeff : 0 ≤ C_nodal * M_f *
        (volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))).toReal ^ (1 / 2 : ℝ) :=
      mul_nonneg (mul_nonneg hNodal.1.le hM_f) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    calc |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          S.interp (fun y ↦ f y * v y) x|
        ≤ C_nodal * M_f *
            (volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))).toReal ^ (1 / 2 : ℝ) *
            ‖TauCeti.W1p.value u‖ := h1
      _ ≤ C_nodal * M_f *
            (volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))).toReal ^ (1 / 2 : ℝ) *
            (2 * R' * ‖TauCeti.W1p.gradient u‖) := mul_le_mul_of_nonneg_left hpoinc hcoeff
      _ = (2 * R' * C_nodal * M_f *
            (volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))).toReal ^ (1 / 2 : ℝ)) *
            ‖TauCeti.W1p.gradient u‖ := by ring
  let A : ℝ := 2 * R' * C_nodal * M_f *
    (volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))).toReal ^ (1 / 2 : ℝ)
  have hgradSq : ‖TauCeti.W1p.gradient u‖ ^ 2 ≤ 4 * (max C 0 + A ^ 2) := by
    rw [feDeepRitzEnergy_def] at hE
    have hIntLe : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        S.interp (fun y ↦ f y * v y) x ≤ A * ‖TauCeti.W1p.gradient u‖ :=
      (le_abs_self _).trans hprod
    have hsq0 : 0 ≤ ((1 / 2 : ℝ) * ‖TauCeti.W1p.gradient u‖ - A) ^ 2 := sq_nonneg _
    have hC_le : C ≤ max C 0 := le_max_left _ _
    linarith [hE, hIntLe, hsq0, hC_le]
  have hvalSq : ‖TauCeti.W1p.value u‖ ^ 2 ≤ (2 * R') ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    have hR'nn : 0 ≤ 2 * R' := mul_nonneg two_pos.le (le_max_right R 0)
    calc ‖TauCeti.W1p.value u‖ ^ 2
        ≤ (2 * R' * ‖TauCeti.W1p.gradient u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hpoinc 2
      _ = (2 * R') ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 := by ring
  have huSq : ‖u‖ ^ 2 ≤ ((2 * R') ^ 2 + 1) * (4 * (max C 0 + A ^ 2)) := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    have hpow : ((2 * R') ^ 2 + 1) * ‖TauCeti.W1p.gradient u‖ ^ 2 ≤
        ((2 * R') ^ 2 + 1) * (4 * (max C 0 + A ^ 2)) :=
      mul_le_mul_of_nonneg_left hgradSq (by positivity)
    linarith [hvalSq, hpow]
  exact Real.le_sqrt_of_sq_le huSq

/-- Equicoercivity of the finite element Deep Ritz energy: if the discrete energies
`\mathcal{E}_\ell(v_\ell)` are uniformly bounded by `C`, then there exists `C_1 > 0` independent
of `\ell` such that `\|I_{\S_{h(\ell)}} v_\ell\|_{H^1(\Omega)} \le C_1`. -/
theorem prop_equicoercivity_of_fe_energy {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ)}
    {hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hdof : ∀ ℓ i, (S ℓ).dofNode i ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), |f x| ≤ M_f)
    {v : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {C : ℝ}
    (hE : ∀ ℓ, feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (v ℓ) ≤ C) :
    ∃ C₁ > 0, ∀ ℓ, ‖(S ℓ).interpW1p hOmega (hLip ℓ) (v ℓ)‖ ≤ C₁ := by
  obtain ⟨R, _, hball⟩ := hOmega.subset_ball_lt 0 0
  let B : ℝ := Real.sqrt (((2 * max R 0) ^ 2 + 1) *
    (4 * (max C 0 + (2 * max R 0 * C_nodal * M_f *
      (volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))).toReal ^ (1 / 2 : ℝ)) ^ 2)))
  refine ⟨B + 1, by positivity, fun ℓ ↦ ?_⟩
  exact (norm_interpW1p_le_of_feDeepRitzEnergy_le hball hOmega (hzero ℓ) (hNodal ℓ) (hdof ℓ)
    hM_f hf (hE ℓ)).trans (by linarith)

/-- `[S1]` stability of `feDeepRitzEnergy` with `H^1(\Omega)` interpolant norm
`\|I_{\S_{h(\ell)}} v\|_{H^1}`. -/
theorem isStabilityS1_feDeepRitz {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ))
    (hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hdof : ∀ ℓ i, (S ℓ).dofNode i ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), |f x| ≤ M_f) :
    IsStabilityS1 (fun ℓ v ↦ feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f v)
      (fun ℓ v ↦ ‖(S ℓ).interpW1p hOmega (hLip ℓ) v‖) :=
  (isStabilityS1_iff _ _).mpr fun _C _u hu ↦
    prop_equicoercivity_of_fe_energy hOmega hzero hNodal hdof hM_f hf hu

/-- `[S2]` stability of `feDeepRitzEnergy` into `L^2(\Omega)` via Rellich–Kondrachov compactness. -/
theorem isStabilityS2_feDeepRitz_L2 {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ))
    (hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    IsStabilityS2 (fun ℓ v ↦ ‖(S ℓ).interpW1p hOmega (hLip ℓ) v‖)
      (fun ℓ v ↦ TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) v)) := by
  rw [isStabilityS2_iff]
  intro u C₁ hu
  let u0 (ℓ : ℕ) : TauCeti.W1p0 volume Omega 2 :=
    ⟨(S ℓ).interpW1p hOmega (hLip ℓ) (u ℓ),
      (S ℓ).interpW1p_mem_w1p0Submodule hOmega (hLip ℓ) (hzero ℓ) (u ℓ)⟩
  have hbdd : Bornology.IsBounded (Set.range u0) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C₁, ?_⟩
    rintro _ ⟨ℓ, rfl⟩
    exact hu ℓ
  have hComp : IsCompactOperator
      (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)) :=
    TauCeti.W1p0.isCompactOperator_valueL (by norm_num) hOmega
  obtain ⟨K, hK, hSub⟩ := hComp.image_subset_compact_of_bounded hbdd
  obtain ⟨h, -, φ, hφ, hTend⟩ := hK.tendsto_subseq fun ℓ ↦
    hSub ⟨u0 ℓ, mem_range_self ℓ, rfl⟩
  refine ⟨h, φ, hφ, ?_⟩
  have hEq : (fun k ↦ TauCeti.W1p.value ((S (φ k)).interpW1p hOmega (hLip (φ k)) (u (φ k)))) =
      fun x ↦ TauCeti.W1p0.valueL (u0 (φ x)) :=
    funext fun k ↦ (TauCeti.W1p0.valueL_apply (u0 (φ k))).symm
  rw [hEq]
  exact hTend

/-- `[S2]` stability of `feDeepRitzEnergy` into weak `H^1(\Omega)` via Hilbert reflexivity. -/
theorem isStabilityS2_feDeepRitz_weakH1 {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ))
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    IsStabilityS2 (H := WeakSpace ℝ (TauCeti.W1p volume Omega 2))
      (fun ℓ v ↦ ‖(S ℓ).interpW1p hOmega (hLip ℓ) v‖)
      (fun ℓ v ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
        ((S ℓ).interpW1p hOmega (hLip ℓ) v)) := by
  rw [isStabilityS2_iff]
  intro u C₁ hu
  let u1 (ℓ : ℕ) : TauCeti.W1p volume Omega 2 := (S ℓ).interpW1p hOmega (hLip ℓ) (u ℓ)
  have hbdd : Bornology.IsBounded (Set.range u1) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C₁, ?_⟩
    rintro _ ⟨ℓ, rfl⟩
    exact hu ℓ
  obtain ⟨x, φ, hφ, hTend⟩ :=
    TauCeti.W1p.exists_subseq_tendsto_toWeakSpace (p := 2) (by norm_num) (by norm_num) hbdd
  exact ⟨toWeakSpace ℝ (TauCeti.W1p volume Omega 2) x, φ, hφ, hTend⟩

/-- Combined `[S1]` and `[S2]` method stability of `feDeepRitzEnergy` into `L^2(\Omega)`. -/
theorem isMethodStable_feDeepRitz {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ))
    (hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hdof : ∀ ℓ i, (S ℓ).dofNode i ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), |f x| ≤ M_f) :
    IsMethodStable (fun ℓ v ↦ feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f v)
      (fun ℓ v ↦ ‖(S ℓ).interpW1p hOmega (hLip ℓ) v‖)
      (fun ℓ v ↦ TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) v)) :=
  (isMethodStable_iff _ _ _).mpr ⟨isStabilityS1_feDeepRitz hOmega S hLip hzero hNodal hdof hM_f hf,
    isStabilityS2_feDeepRitz_L2 hOmega S hLip hzero⟩

end Equicoercivity

end Papers.arxiv_2409_08362
