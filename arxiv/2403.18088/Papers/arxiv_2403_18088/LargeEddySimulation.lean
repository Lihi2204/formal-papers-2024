module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syver Døving Agdestein, Benjamin Sanderse,
   "Discretize first, filter next: learning divergence-consistent closure models for large-eddy
   simulation", arXiv:2403.18088, https://arxiv.org/abs/2403.18088, DOI:
   https://doi.org/10.1016/j.jcp.2024.113577. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18088.ClosureModels
public import Papers.arxiv_2403_18088.DiscreteFiltering
public import Papers.arxiv_2403_18088.PressureProjection
public import Papers.arxiv_2403_18088.StaggeredCNN

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Filtered DNS Dynamics, Discrete LES Formulations, Compatibility, and Energy Evolution

This module formalizes the filtered pressure-free and constrained differential-algebraic DNS
equations, the implied coarse pressure, the projected volume-averaging filter
$\tilde{\Phi}^{\mathrm{VA}} = \bar{P}\Phi^{\mathrm{VA}}$, the divergence-inconsistent
($\mathcal{M}_{\mathrm{DIF}}$) and divergence-consistent ($\mathcal{M}_{\mathrm{DCF}}$) discrete
large-eddy simulation models, all four rows of the model-filter divergence compatibility chart, and
unforced LES kinetic energy dissipation under standard Lean axioms from Syver Døving Agdestein and
Benjamin Sanderse, *Discretize first, filter next: learning divergence-consistent closure models for
large-eddy simulation* (`arXiv:2403.18088v2`).

## Main declarations

- **Filtered DNS equations and implied coarse pressure**:
  `filteredDnsCommutator`, `filteredDnsCommutator_eq_projectedMomentumCommutator`,
  `filter_chorinProj_eq_add_filteredDnsCommutator`, `hasDerivAt_filtered_pressureFree_dns`,
  `divOp_filteredDnsCommutator_eq_zero`, `chorinProj_filteredDnsCommutator_eq_self`,
  `filtered_rhs_eq_chorinProj_add`, `hasDerivAt_filtered_dns_divfree`, `impliedFilteredPressure`,
  `laplaceOp_impliedFilteredPressure`, `sum_impliedFilteredPressure`,
  `filtered_dns_constrained_dae`.
- **Projected volume-averaging filter**:
  `projectedVolAvgFilter`, `isDivergenceConsistent_projectedVolAvgFilter`,
  `exists_projectedVolAvgFilter_ne_volAvgFilter`.
- **Discrete LES formulations $\mathcal{M}_{\mathrm{DIF}}$ and $\mathcal{M}_{\mathrm{DCF}}$ and
  compatibility**:
  `lesRhsDIF`, `lesRhsDCF`, `lesPressureDCF`, `laplaceOp_lesPressureDCF`,
  `hasDerivAt_lesDCF_iff_exists_dae`, `lesRhsDIF_eq_lesRhsDCF_iff_chorinProj`,
  `lesRhsDIF_eq_lesRhsDCF_iff_divOp`, `explicitRollout_lesRhsDCF_eq_lesRhsDIF`,
  `lesRhsDIF_noClosure_eq_lesRhsDCF`, `explicitRollout_lesRhsDIF_noClosure_eq_lesRhsDCF`,
  `lesRhs_eq_filtered_rhs_of_eq_commutator`, `table1_row4_lesDCF_faceAvgFilter`,
  `table1_row2_lesDIF_faceAvgFilter_of_divFree`, `divOp_forwardEuler_lesRhsDIF_eq_zero_iff`,
  `coarsening2D8to4`, `exists_table1_row2_smagorinsky_divOp_ne_zero`,
  `exists_table1_row2_convNet_divOp_ne_zero`, `velOmegaNormSq_sub_ge_of_divOp_eq_zero`,
  `velOmegaNormSq_sub_pos_of_divOp_eq_zero`, `divOp_explicitRollout_lesRhsDCF_volAvgFilter_eq`,
  `exists_table1_row3_lesDCF_volAvgFilter`, `exists_table1_row1_lesDIF_volAvgFilter`.
- **Unforced LES kinetic energy evolution**:
  `hasDerivAt_kineticEnergy_lesDCF_unforced`, `deriv_kineticEnergy_lesDCF_nonpos`,
  `deriv_kineticEnergy_lesDCF_noClosure_nonpos`,
  `deriv_kineticEnergy_lesDCF_discSmagorinsky_nonpos`.

## Source correspondence

- `main.tex` (`arXiv:2403.18088v2`):
  - Sections 3.2–3.3 (`\label{eq:filtered_dns}`, `\label{eq:commutator_error}`,
    `\label{eq:filtered_dns_divfree}`):
    `filteredDnsCommutator`, `hasDerivAt_filtered_pressureFree_dns`,
    `divOp_filteredDnsCommutator_eq_zero`, `chorinProj_filteredDnsCommutator_eq_self`,
    `filtered_rhs_eq_chorinProj_add`, `hasDerivAt_filtered_dns_divfree`,
    `impliedFilteredPressure`, `laplaceOp_impliedFilteredPressure`,
    `filtered_dns_constrained_dae`.
  - Section 3.4.3 (lines 1341–1350):
    `projectedVolAvgFilter`, `isDivergenceConsistent_projectedVolAvgFilter`,
    `exists_projectedVolAvgFilter_ne_volAvgFilter`.
  - Sections 4.1–4.2 (`\label{sec:discrete_les}`, `\label{eq:les}`, `\label{eq:les_divfree}`,
    `\label{eqn:LES_cons}`, `\label{tab:compatibility}`):
    `lesRhsDIF`, `lesRhsDCF`, `lesPressureDCF`, `hasDerivAt_lesDCF_iff_exists_dae`,
    `lesRhsDIF_eq_lesRhsDCF_iff_chorinProj`, `lesRhsDIF_eq_lesRhsDCF_iff_divOp`,
    `table1_row4_lesDCF_faceAvgFilter`, `table1_row2_lesDIF_faceAvgFilter_of_divFree`,
    `exists_table1_row2_smagorinsky_divOp_ne_zero`, `exists_table1_row2_convNet_divOp_ne_zero`,
    `velOmegaNormSq_sub_ge_of_divOp_eq_zero`, `divOp_explicitRollout_lesRhsDCF_volAvgFilter_eq`,
    `exists_table1_row3_lesDCF_volAvgFilter`, `exists_table1_row1_lesDIF_volAvgFilter`.
  - Section 5.2 (`\label{sec:decaying}`):
    `explicitRollout_lesRhsDIF_noClosure_eq_lesRhsDCF`,
    `hasDerivAt_kineticEnergy_lesDCF_unforced`, `deriv_kineticEnergy_lesDCF_nonpos`,
    `deriv_kineticEnergy_lesDCF_noClosure_nonpos`,
    `deriv_kineticEnergy_lesDCF_discSmagorinsky_nonpos`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2403_18088
open scoped BigOperators

/-! ### Filtered Pressure-Free DNS Equation and Implied Coarse Pressure -/

section FilteredDNS

variable {d : ℕ}

private def velUnitBasis (G : StaggeredGrid d) (β : Fin d) (I : G.CellIdx) : G.VelocityField :=
  by classical exact fun γ K ↦ if γ = β ∧ K = I then 1 else 0

private lemma velField_eq_sum_unitBasis (G : StaggeredGrid d) (v : G.VelocityField) :
    v = ∑ β : Fin d, ∑ I : G.CellIdx, v β I • velUnitBasis G β I := by
  classical
  ext γ K
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, velUnitBasis]
  rw [Finset.sum_eq_single γ (fun β _ hβ ↦ by simp [hβ.symm])
    (fun h ↦ absurd (Finset.mem_univ γ) h)]
  rw [Finset.sum_eq_single K (fun I _ hI ↦ by simp [hI.symm])
    (fun h ↦ absurd (Finset.mem_univ K) h)]
  simp

private lemma hasDerivAt_linearFilter {G_bar G : StaggeredGrid d}
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    {u : ℝ → G.VelocityField} {w : G.VelocityField} {t : ℝ}
    (hderiv : ∀ (β : Fin d) (I : G.CellIdx), HasDerivAt (fun s ↦ u s β I) (w β I) t)
    (α : Fin d) (J : G_bar.CellIdx) :
    HasDerivAt (fun s ↦ Φ (u s) α J) (Φ w α J) t := by
  have hdecomp : ∀ v : G.VelocityField,
      Φ v α J = ∑ β : Fin d, ∑ I : G.CellIdx, v β I * Φ (velUnitBasis G β I) α J := fun v ↦ by
    conv_lhs => rw [velField_eq_sum_unitBasis G v]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : HasDerivAt
      (fun s ↦ ∑ β : Fin d, ∑ I : G.CellIdx, u s β I * Φ (velUnitBasis G β I) α J)
      (∑ β : Fin d, ∑ I : G.CellIdx, w β I * Φ (velUnitBasis G β I) α J) t :=
    HasDerivAt.fun_sum fun β _ ↦ HasDerivAt.fun_sum fun I _ ↦
      (hderiv β I).mul_const (Φ (velUnitBasis G β I) α J)
  have hfn : (fun s ↦ Φ (u s) α J) =
      fun s ↦ ∑ β : Fin d, ∑ I : G.CellIdx, u s β I * Φ (velUnitBasis G β I) α J :=
    funext fun s ↦ hdecomp (u s)
  rwa [← hdecomp w, ← hfn] at hsum

/-- Unclosed filtered-DNS momentum commutator error
$c(u) = \Phi(P F(u)) - \bar{P}(\bar{F}(\Phi u))$ comparing filtered pressure-projected fine-grid
forcing against coarse-grid pressure-projected forcing on $\bar{u} = \Phi u$. -/
def filteredDnsCommutator (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) : G_bar.VelocityField :=
  Φ (G.chorinProj (F u)) - G_bar.chorinProj (F_bar (Φ u))

lemma filteredDnsCommutator_def (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) :
    filteredDnsCommutator G_bar G Φ F F_bar u =
      Φ (G.chorinProj (F u)) - G_bar.chorinProj (F_bar (Φ u)) := rfl

@[simp, grind =]
lemma filteredDnsCommutator_apply (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) (α : Fin d) (J : G_bar.CellIdx) :
    filteredDnsCommutator G_bar G Φ F F_bar u α J =
      Φ (G.chorinProj (F u)) α J - G_bar.chorinProj (F_bar (Φ u)) α J := rfl

/-- Bridge identifying `filteredDnsCommutator` with `projectedMomentumCommutator` instantiated on
the fine and coarse Chorin projections `G.chorinProj` and `G_bar.chorinProj`. -/
theorem filteredDnsCommutator_eq_projectedMomentumCommutator (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) :
    filteredDnsCommutator G_bar G Φ F F_bar u =
      projectedMomentumCommutator Φ G.chorinProj G_bar.chorinProj F F_bar u := by
  rw [filteredDnsCommutator_def, projectedMomentumCommutator_def]

/-- Exact algebraic decomposition $\Phi(P F(u)) = \bar{P}\bar{F}(\Phi u) + c(u)$ of the filtered
pressure-free DNS right-hand side. -/
theorem filter_chorinProj_eq_add_filteredDnsCommutator (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) :
    Φ (G.chorinProj (F u)) =
      G_bar.chorinProj (F_bar (Φ u)) + filteredDnsCommutator G_bar G Φ F F_bar u := by
  rw [filteredDnsCommutator_def, add_sub_cancel]

/-- Filtered pressure-free DNS evolution equation: if $u$ satisfies $\mathrm{d}u/\mathrm{d}t =
P F(u)$ componentwise at time $t$, then $\bar{u}(s) = \Phi(u(s))$ satisfies
$\mathrm{d}\bar{u}/\mathrm{d}t = \bar{P}\bar{F}(\bar{u}(t)) + c(u(t))$ componentwise at $t$. -/
theorem hasDerivAt_filtered_pressureFree_dns {G_bar G : StaggeredGrid d}
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    {u : ℝ → G.VelocityField} {t : ℝ}
    (hderiv : ∀ (β : Fin d) (I : G.CellIdx),
      HasDerivAt (fun s ↦ u s β I) (G.chorinProj (F (u t)) β I) t)
    (α : Fin d) (J : G_bar.CellIdx) :
    HasDerivAt (fun s ↦ Φ (u s) α J)
      ((G_bar.chorinProj (F_bar (Φ (u t))) +
        filteredDnsCommutator G_bar G Φ F F_bar (u t)) α J) t := by
  rw [← filter_chorinProj_eq_add_filteredDnsCommutator]
  exact hasDerivAt_linearFilter Φ hderiv α J

/-- Whenever the velocity filter $\Phi$ is divergence-consistent, the filtered-DNS commutator error
is identically discretely divergence-free: $\bar{D} c(u) = 0$. -/
theorem divOp_filteredDnsCommutator_eq_zero {G_bar G : StaggeredGrid d}
    {Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField}
    (hΦ : IsDivergenceConsistent G_bar G Φ)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) :
    G_bar.divOp (filteredDnsCommutator G_bar G Φ F F_bar u) = 0 := by
  rw [filteredDnsCommutator_eq_projectedMomentumCommutator]
  exact divOp_projectedMomentumCommutator_eq_zero hΦ G.chorinProj G.divOp_chorinProj
    G_bar.chorinProj G_bar.divOp_chorinProj F F_bar u

/-- Whenever $\Phi$ is divergence-consistent, `filteredDnsCommutator` is a fixed point of the
coarse Chorin projection: $\bar{P} c(u) = c(u)$. -/
theorem chorinProj_filteredDnsCommutator_eq_self {G_bar G : StaggeredGrid d}
    {Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField}
    (hΦ : IsDivergenceConsistent G_bar G Φ)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) :
    G_bar.chorinProj (filteredDnsCommutator G_bar G Φ F F_bar u) =
      filteredDnsCommutator G_bar G Φ F F_bar u :=
  (G_bar.chorinProj_eq_self_iff _).mpr (divOp_filteredDnsCommutator_eq_zero hΦ F F_bar u)

/-- Projected filtered-DNS right-hand side identity under divergence-consistency:
$\Phi(P F(u)) = \bar{P}(\bar{F}(\Phi u) + c(u))$. -/
theorem filtered_rhs_eq_chorinProj_add {G_bar G : StaggeredGrid d}
    {Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField}
    (hΦ : IsDivergenceConsistent G_bar G Φ)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) :
    Φ (G.chorinProj (F u)) =
      G_bar.chorinProj (F_bar (Φ u) + filteredDnsCommutator G_bar G Φ F F_bar u) := by
  rw [map_add, chorinProj_filteredDnsCommutator_eq_self hΦ,
    ← filter_chorinProj_eq_add_filteredDnsCommutator]

/-- Divergence-consistent projected filtered-DNS evolution equation: if $\Phi$ is
divergence-consistent and $u$ solves $\mathrm{d}u/\mathrm{d}t = P F(u)$ at time $t$, then
$\bar{u}(s) = \Phi(u(s))$ satisfies $\mathrm{d}\bar{u}/\mathrm{d}t =
\bar{P}(\bar{F}(\bar{u}(t)) + c(u(t)))$ at $t$. -/
theorem hasDerivAt_filtered_dns_divfree {G_bar G : StaggeredGrid d}
    {Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField}
    (hΦ : IsDivergenceConsistent G_bar G Φ)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    {u : ℝ → G.VelocityField} {t : ℝ}
    (hderiv : ∀ (β : Fin d) (I : G.CellIdx),
      HasDerivAt (fun s ↦ u s β I) (G.chorinProj (F (u t)) β I) t)
    (α : Fin d) (J : G_bar.CellIdx) :
    HasDerivAt (fun s ↦ Φ (u s) α J)
      (G_bar.chorinProj
        (F_bar (Φ (u t)) + filteredDnsCommutator G_bar G Φ F F_bar (u t)) α J) t := by
  rw [← filtered_rhs_eq_chorinProj_add hΦ]
  exact hasDerivAt_linearFilter Φ hderiv α J

/-- Implied coarse-grid filtered pressure
$\bar{p}(u) = \bar{L}^\dagger \bar{\Omega}_p \bar{D}(\bar{F}(\Phi u) + c(u))$ arising as the
Lagrange multiplier enforcing the coarse divergence-free constraint without an explicit pressure
filter. -/
def impliedFilteredPressure (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) : G_bar.PressureField :=
  G_bar.poissonPressure (F_bar (Φ u) + filteredDnsCommutator G_bar G Φ F F_bar u)

lemma impliedFilteredPressure_def (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) :
    impliedFilteredPressure G_bar G Φ F F_bar u =
      G_bar.poissonPressure (F_bar (Φ u) + filteredDnsCommutator G_bar G Φ F F_bar u) := rfl

/-- Discrete pressure Poisson equation satisfied by the implied filtered pressure:
$\bar{L}\bar{p} = \bar{\Omega}_p \bar{D}(\bar{F}(\Phi u) + c(u))$. -/
theorem laplaceOp_impliedFilteredPressure (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) :
    G_bar.laplaceOp (impliedFilteredPressure G_bar G Φ F F_bar u) =
      G_bar.omegaP (G_bar.divOp (F_bar (Φ u) + filteredDnsCommutator G_bar G Φ F F_bar u)) := by
  rw [impliedFilteredPressure_def]
  exact G_bar.laplaceOp_poissonPressure _

/-- Zero-mean property $\sum_J \bar{p}(u)_J = 0$ of `impliedFilteredPressure`. -/
theorem sum_impliedFilteredPressure (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (u : G.VelocityField) :
    (∑ J : G_bar.CellIdx, impliedFilteredPressure G_bar G Φ F F_bar u J) = 0 := by
  rw [impliedFilteredPressure_def]
  exact G_bar.sum_poissonPressure _

/-- Constrained differential-algebraic form of the filtered DNS equations under a
divergence-consistent filter: if $D u(0) = 0$ and $u$ solves $\mathrm{d}u/\mathrm{d}t = P F(u)$ on
$\mathbb{R}$, then $\bar{u}(t) = \Phi(u(t))$ satisfies $\bar{D}\bar{u}(t) = 0$ and
$\mathrm{d}\bar{u}/\mathrm{d}t = \bar{F}(\bar{u}(t)) + c(u(t)) - \bar{G}\bar{p}(u(t))$ for all
$t \in \mathbb{R}$. -/
theorem filtered_dns_constrained_dae {G_bar G : StaggeredGrid d}
    {Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField}
    (hΦ : IsDivergenceConsistent G_bar G Φ)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    {u : ℝ → G.VelocityField}
    (h0 : G.divOp (u 0) = 0)
    (hderiv : ∀ (t : ℝ) (β : Fin d) (I : G.CellIdx),
      HasDerivAt (fun s ↦ u s β I) (G.chorinProj (F (u t)) β I) t) :
    (∀ t : ℝ, G_bar.divOp (Φ (u t)) = 0) ∧
      ∀ (t : ℝ) (α : Fin d) (J : G_bar.CellIdx),
        HasDerivAt (fun s ↦ Φ (u s) α J)
          ((F_bar (Φ (u t)) + filteredDnsCommutator G_bar G Φ F F_bar (u t) -
            G_bar.gradOp (impliedFilteredPressure G_bar G Φ F F_bar (u t))) α J) t := by
  refine ⟨fun t ↦ hΦ (u t) (G.divOp_eq_zero_of_hasDerivAt_chorinProj h0 hderiv t),
    fun t α J ↦ ?_⟩
  have hd := hasDerivAt_filtered_dns_divfree hΦ F F_bar (hderiv t) α J
  rwa [G_bar.chorinProj_apply, ← impliedFilteredPressure_def] at hd

end FilteredDNS

/-! ### Discrete LES Formulations `M_{DIF}` and `M_{DCF}` and Model Coincidence -/

section DiscreteLESModels

variable {d : ℕ} {Θ : Type*}

/-- Right-hand side $\bar{P}\bar{F}(\bar{v}) + m(\bar{v}, \theta)$ of the divergence-inconsistent
discrete LES model $\mathcal{M}_{\mathrm{DIF}}$ with unprojected closure term. -/
def lesRhsDIF (G_bar : StaggeredGrid d)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (v : G_bar.VelocityField) : G_bar.VelocityField :=
  G_bar.chorinProj (F_bar v) + m v θ

lemma lesRhsDIF_def (G_bar : StaggeredGrid d)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (v : G_bar.VelocityField) :
    lesRhsDIF G_bar F_bar m θ v = G_bar.chorinProj (F_bar v) + m v θ := rfl

@[simp, grind =]
lemma lesRhsDIF_apply (G_bar : StaggeredGrid d)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (v : G_bar.VelocityField) (α : Fin d) (J : G_bar.CellIdx) :
    lesRhsDIF G_bar F_bar m θ v α J = G_bar.chorinProj (F_bar v) α J + m v θ α J := rfl

@[simp, grind =]
theorem divOp_lesRhsDIF (G_bar : StaggeredGrid d)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (v : G_bar.VelocityField) :
    G_bar.divOp (lesRhsDIF G_bar F_bar m θ v) = G_bar.divOp (m v θ) := by
  rw [lesRhsDIF_def, map_add, G_bar.divOp_chorinProj, zero_add]

/-- Right-hand side $\bar{P}(\bar{F}(\bar{v}) + m(\bar{v}, \theta))$ of the pressure-free
divergence-consistent discrete LES model $\mathcal{M}_{\mathrm{DCF}}$. -/
def lesRhsDCF (G_bar : StaggeredGrid d)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (v : G_bar.VelocityField) : G_bar.VelocityField :=
  G_bar.chorinProj (F_bar v + m v θ)

lemma lesRhsDCF_def (G_bar : StaggeredGrid d)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (v : G_bar.VelocityField) :
    lesRhsDCF G_bar F_bar m θ v = G_bar.chorinProj (F_bar v + m v θ) := rfl

@[simp, grind =]
lemma lesRhsDCF_apply (G_bar : StaggeredGrid d)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (v : G_bar.VelocityField) (α : Fin d) (J : G_bar.CellIdx) :
    lesRhsDCF G_bar F_bar m θ v α J = G_bar.chorinProj (F_bar v + m v θ) α J := rfl

@[simp, grind =]
theorem divOp_lesRhsDCF (G_bar : StaggeredGrid d)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (v : G_bar.VelocityField) :
    G_bar.divOp (lesRhsDCF G_bar F_bar m θ v) = 0 := by
  rw [lesRhsDCF_def, G_bar.divOp_chorinProj]

/-- Coarse-grid LES pressure field
$\bar{q}(\bar{v}, \theta) = \bar{L}^\dagger \bar{\Omega}_p \bar{D}(\bar{F}(\bar{v}) +
m(\bar{v}, \theta))$ associated with the divergence-consistent model $\mathcal{M}_{\mathrm{DCF}}$.
-/
def lesPressureDCF (G_bar : StaggeredGrid d)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (v : G_bar.VelocityField) : G_bar.PressureField :=
  G_bar.poissonPressure (F_bar v + m v θ)

lemma lesPressureDCF_def (G_bar : StaggeredGrid d)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (v : G_bar.VelocityField) :
    lesPressureDCF G_bar F_bar m θ v = G_bar.poissonPressure (F_bar v + m v θ) := rfl

/-- `lesPressureDCF` solves the coarse pressure Poisson equation with closure forcing
$\bar{L}\bar{q} = \bar{\Omega}_p \bar{D}(\bar{F}(\bar{v}) + m(\bar{v}, \theta))$ and has zero
mean. -/
theorem laplaceOp_lesPressureDCF (G_bar : StaggeredGrid d)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (v : G_bar.VelocityField) :
    G_bar.laplaceOp (lesPressureDCF G_bar F_bar m θ v) =
      G_bar.omegaP (G_bar.divOp (F_bar v + m v θ)) ∧
    (∑ J : G_bar.CellIdx, lesPressureDCF G_bar F_bar m θ v J) = 0 := by
  rw [lesPressureDCF_def]
  exact ⟨G_bar.laplaceOp_poissonPressure _, G_bar.sum_poissonPressure _⟩

theorem lesRhsDCF_eq_sub_gradOp_lesPressureDCF (G_bar : StaggeredGrid d)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (v : G_bar.VelocityField) :
    lesRhsDCF G_bar F_bar m θ v =
      F_bar v + m v θ - G_bar.gradOp (lesPressureDCF G_bar F_bar m θ v) := by
  rw [lesRhsDCF_def, G_bar.chorinProj_apply, lesPressureDCF_def]

/-- Exact equivalence between the pressure-free $\mathcal{M}_{\mathrm{DCF}}$ ODE
$\mathrm{d}\bar{v}/\mathrm{d}t = \bar{P}(\bar{F}(\bar{v}) + m(\bar{v}, \theta))$ from a
divergence-free initial condition $\bar{D}\bar{v}(0) = 0$ and the constrained differential-algebraic
formulation $\bar{D}\bar{v}(t) = 0$, $\mathrm{d}\bar{v}/\mathrm{d}t = \bar{F}(\bar{v}) +
m(\bar{v}, \theta) - \bar{G}\bar{q}(t)$. -/
theorem hasDerivAt_lesDCF_iff_exists_dae (G_bar : StaggeredGrid d)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (v : ℝ → G_bar.VelocityField) :
    (G_bar.divOp (v 0) = 0 ∧ ∀ (t : ℝ) (α : Fin d) (J : G_bar.CellIdx),
        HasDerivAt (fun s ↦ v s α J) (lesRhsDCF G_bar F_bar m θ (v t) α J) t) ↔
      ∃ q : ℝ → G_bar.PressureField, (∀ t, G_bar.divOp (v t) = 0) ∧
        ∀ (t : ℝ) (α : Fin d) (J : G_bar.CellIdx),
          HasDerivAt (fun s ↦ v s α J)
            ((F_bar (v t) + m (v t) θ - G_bar.gradOp (q t)) α J) t :=
  G_bar.hasDerivAt_chorinProj_iff_exists_dae v (fun w ↦ F_bar w + m w θ)

/-- Projection fixed-point characterization of model coincidence: $\mathcal{M}_{\mathrm{DIF}}$ and
$\mathcal{M}_{\mathrm{DCF}}$ have equal right-hand sides at $(\bar{v}, \theta)$ if and only if
$\bar{P}(m(\bar{v}, \theta)) = m(\bar{v}, \theta)$. -/
theorem lesRhsDIF_eq_lesRhsDCF_iff_chorinProj (G_bar : StaggeredGrid d)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (v : G_bar.VelocityField) :
    lesRhsDIF G_bar F_bar m θ v = lesRhsDCF G_bar F_bar m θ v ↔
      G_bar.chorinProj (m v θ) = m v θ := by
  rw [lesRhsDIF_def, lesRhsDCF_def, map_add, add_right_inj, eq_comm]

/-- Divergence characterization of model coincidence: $\mathcal{M}_{\mathrm{DIF}}$ and
$\mathcal{M}_{\mathrm{DCF}}$ have equal right-hand sides at $(\bar{v}, \theta)$ if and only if
$\bar{D}(m(\bar{v}, \theta)) = 0$. -/
theorem lesRhsDIF_eq_lesRhsDCF_iff_divOp (G_bar : StaggeredGrid d)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (v : G_bar.VelocityField) :
    lesRhsDIF G_bar F_bar m θ v = lesRhsDCF G_bar F_bar m θ v ↔
      G_bar.divOp (m v θ) = 0 := by
  rw [lesRhsDIF_eq_lesRhsDCF_iff_chorinProj, G_bar.chorinProj_eq_self_iff]

/-- Multi-step explicit Runge–Kutta rollout coincidence of $\mathcal{M}_{\mathrm{DCF}}$ and
$\mathcal{M}_{\mathrm{DIF}}$ whenever the closure model is discretely divergence-free. -/
theorem explicitRollout_lesRhsDCF_eq_lesRhsDIF {s : ℕ} (T : ButcherTableau s)
    (G_bar : StaggeredGrid d) (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    {m : G_bar.VelocityField → Θ → G_bar.VelocityField} {θ : Θ}
    (hm : ∀ w : G_bar.VelocityField, G_bar.divOp (m w θ) = 0)
    (Δts : ℕ → ℝ) (v₀ : G_bar.VelocityField) (n : ℕ) :
    T.explicitRollout (lesRhsDCF G_bar F_bar m θ) Δts v₀ n =
      T.explicitRollout (lesRhsDIF G_bar F_bar m θ) Δts v₀ n :=
  explicitRollout_proj_add_eq T G_bar.chorinProj F_bar
    (fun w ↦ (G_bar.chorinProj_eq_self_iff _).mpr (hm w)) Δts v₀ n

/-- For the zero baseline closure `noClosure`, the $\mathcal{M}_{\mathrm{DIF}}$ and
$\mathcal{M}_{\mathrm{DCF}}$ right-hand sides are identical. -/
@[simp, grind =]
theorem lesRhsDIF_noClosure_eq_lesRhsDCF (G_bar : StaggeredGrid d)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField) (θ : PUnit)
    (v : G_bar.VelocityField) :
    lesRhsDIF G_bar F_bar (noClosure G_bar) θ v =
      lesRhsDCF G_bar F_bar (noClosure G_bar) θ v :=
  (lesRhsDIF_eq_lesRhsDCF_iff_divOp G_bar F_bar (noClosure G_bar) θ v).mpr
    (divOp_noClosure G_bar v θ)

/-- Exact trajectory agreement between $\mathcal{M}_{\mathrm{DIF}}$ and $\mathcal{M}_{\mathrm{DCF}}$
for the zero baseline `noClosure` across arbitrary explicit Runge–Kutta tableaux, step-size
schedules, initial conditions, and rollout horizons. -/
theorem explicitRollout_lesRhsDIF_noClosure_eq_lesRhsDCF {s : ℕ} (T : ButcherTableau s)
    (G_bar : StaggeredGrid d) (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (θ : PUnit) (Δts : ℕ → ℝ) (v₀ : G_bar.VelocityField) (n : ℕ) :
    T.explicitRollout (lesRhsDIF G_bar F_bar (noClosure G_bar) θ) Δts v₀ n =
      T.explicitRollout (lesRhsDCF G_bar F_bar (noClosure G_bar) θ) Δts v₀ n :=
  (explicitRollout_lesRhsDCF_eq_lesRhsDIF T G_bar F_bar
    (fun w ↦ divOp_noClosure G_bar w θ) Δts v₀ n).symm

/-- Exact closure recovery: when $\Phi$ is divergence-consistent and $m(\Phi u, \theta) = c(u)$,
both $\mathcal{M}_{\mathrm{DIF}}$ and $\mathcal{M}_{\mathrm{DCF}}$ evaluated at $\Phi u$ recover
the exact filtered DNS right-hand side $\Phi(P F(u))$. -/
theorem lesRhs_eq_filtered_rhs_of_eq_commutator {G_bar G : StaggeredGrid d}
    {Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField}
    (hΦ : IsDivergenceConsistent G_bar G Φ)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    {u : G.VelocityField}
    (hm : m (Φ u) θ = filteredDnsCommutator G_bar G Φ F F_bar u) :
    lesRhsDIF G_bar F_bar m θ (Φ u) = Φ (G.chorinProj (F u)) ∧
      lesRhsDCF G_bar F_bar m θ (Φ u) = Φ (G.chorinProj (F u)) := by
  refine ⟨?_, ?_⟩
  · rw [lesRhsDIF_def, hm, ← filter_chorinProj_eq_add_filteredDnsCommutator]
  · rw [lesRhsDCF_def, hm, ← filtered_rhs_eq_chorinProj_add hΦ]

end DiscreteLESModels

/-! ### Table 1 Model–Filter Divergence Compatibility Analysis -/

section CompatibilityChart

/-- **Table 1, Row 4 ($\mathcal{M}_{\mathrm{DCF}}$ + $\Phi^{\mathrm{FA}}$)**: for any nested grid
coarsening `C : GridCoarsening G`, any divergence-free fine initial field $D u_0 = 0$, any explicit
Runge–Kutta tableaux, and any closure $m$ and parameters $\theta$, both the face-averaged DNS
rollout $\bar{u}_n = \Phi^{\mathrm{FA}} u_n$ and the $\mathcal{M}_{\mathrm{DCF}}$ rollout
$\bar{v}_n$ from $\bar{v}_0 = \Phi^{\mathrm{FA}} u_0$ satisfy $\bar{D}\bar{u}_n = 0$ and
$\bar{D}\bar{v}_n = 0$ for every step $n$. -/
theorem table1_row4_lesDCF_faceAvgFilter {d s₁ s₂ : ℕ} {Θ : Type*}
    {G : StaggeredGrid d} (C : GridCoarsening G)
    (T_dns : ButcherTableau s₁) (T_les : ButcherTableau s₂)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : C.coarseGrid.VelocityField → C.coarseGrid.VelocityField)
    (m : C.coarseGrid.VelocityField → Θ → C.coarseGrid.VelocityField) (θ : Θ)
    (Δts_dns Δts_les : ℕ → ℝ) {u₀ : G.VelocityField} (hu₀ : G.divOp u₀ = 0) (n : ℕ) :
    C.coarseGrid.divOp
        (C.faceAvgFilter
          (T_dns.explicitRollout (fun u ↦ G.chorinProj (F u)) Δts_dns u₀ n)) = 0 ∧
      C.coarseGrid.divOp
        (T_les.explicitRollout (lesRhsDCF C.coarseGrid F_bar m θ) Δts_les
          (C.faceAvgFilter u₀) n) = 0 := by
  have hun : G.divOp (T_dns.explicitRollout (fun u ↦ G.chorinProj (F u)) Δts_dns u₀ n) = 0 :=
    G.divOp_explicitRollout_chorinProj_eq_zero T_dns F Δts_dns hu₀ n
  have hv₀ : C.coarseGrid.divOp (C.faceAvgFilter u₀) = 0 :=
    C.isDivergenceConsistent_faceAvgFilter u₀ hu₀
  exact ⟨C.isDivergenceConsistent_faceAvgFilter _ hun,
    C.coarseGrid.divOp_explicitRollout_chorinProj_eq_zero T_les (fun w ↦ F_bar w + m w θ)
      Δts_les hv₀ n⟩

/-- **Table 1, Row 2 ($\mathcal{M}_{\mathrm{DIF}}$ + $\Phi^{\mathrm{FA}}$, positive part)**:
$\bar{D}(\Phi^{\mathrm{FA}} u_n) = 0$ holds unconditionally from $D u_0 = 0$, and
$\bar{D}\bar{v}_n = 0$ holds along the $\mathcal{M}_{\mathrm{DIF}}$ rollout whenever
$\forall w,\, \bar{D}(m(w, \theta)) = 0$. -/
theorem table1_row2_lesDIF_faceAvgFilter_of_divFree {d s₁ s₂ : ℕ} {Θ : Type*}
    {G : StaggeredGrid d} (C : GridCoarsening G)
    (T_dns : ButcherTableau s₁) (T_les : ButcherTableau s₂)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : C.coarseGrid.VelocityField → C.coarseGrid.VelocityField)
    {m : C.coarseGrid.VelocityField → Θ → C.coarseGrid.VelocityField} {θ : Θ}
    (hm : ∀ w : C.coarseGrid.VelocityField, C.coarseGrid.divOp (m w θ) = 0)
    (Δts_dns Δts_les : ℕ → ℝ) {u₀ : G.VelocityField} (hu₀ : G.divOp u₀ = 0) (n : ℕ) :
    C.coarseGrid.divOp
        (C.faceAvgFilter
          (T_dns.explicitRollout (fun u ↦ G.chorinProj (F u)) Δts_dns u₀ n)) = 0 ∧
      C.coarseGrid.divOp
        (T_les.explicitRollout (lesRhsDIF C.coarseGrid F_bar m θ) Δts_les
          (C.faceAvgFilter u₀) n) = 0 := by
  rw [← explicitRollout_lesRhsDCF_eq_lesRhsDIF T_les C.coarseGrid F_bar hm Δts_les
    (C.faceAvgFilter u₀) n]
  exact table1_row4_lesDCF_faceAvgFilter C T_dns T_les F F_bar m θ Δts_dns Δts_les hu₀ n

/-- Exact one-step Forward Euler characterization for $\mathcal{M}_{\mathrm{DIF}}$: starting from
$\bar{D}\bar{v}_0 = 0$ with step size $\Delta t \neq 0$, the stepped state $\bar{v}_1$ satisfies
$\bar{D}\bar{v}_1 = 0$ if and only if $\bar{D}(m(\bar{v}_0, \theta)) = 0$. -/
theorem divOp_forwardEuler_lesRhsDIF_eq_zero_iff {d : ℕ} {Θ : Type*}
    (G_bar : StaggeredGrid d) (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    {Δt : ℝ} (hΔt : Δt ≠ 0) {v₀ : G_bar.VelocityField} (hv₀ : G_bar.divOp v₀ = 0) :
    G_bar.divOp (forwardEulerTableau.explicitStep (lesRhsDIF G_bar F_bar m θ) Δt v₀) = 0 ↔
      G_bar.divOp (m v₀ θ) = 0 := by
  have hstep := map_forwardEuler_unprojected_closure_step G_bar.divOp_chorinProj F_bar
    (fun w ↦ m w θ) Δt v₀
  change G_bar.divOp (forwardEulerTableau.explicitStep (lesRhsDIF G_bar F_bar m θ) Δt v₀) =
    G_bar.divOp v₀ + Δt • G_bar.divOp (m v₀ θ) at hstep
  rw [hstep, hv₀, zero_add, smul_eq_zero]
  exact or_iff_right hΔt

private abbrev grid8_2D : StaggeredGrid 2 := unitUniformGrid2D 8 (by decide)

/-- Concrete $8 \times 8 \to 4 \times 4$ coarsening (`2 × 2` subcells) on `unitUniformGrid2D 8`. -/
@[reducible] def coarsening2D8to4 : GridCoarsening (unitUniformGrid2D 8 (by decide)) where
  coarseSize _ := 4
  coarseSize_pos _ := by decide
  ratio _ := 2
  ratio_pos _ := by decide
  size_eq _ := rfl

private lemma coarseGrid_2D8to4_cellWidth (α : Fin 2)
    (i : ZMod (coarsening2D8to4.coarseGrid.size α)) :
    coarsening2D8to4.coarseGrid.cellWidth α i = 1 / (4 : ℝ) := by
  rw [coarsening2D8to4.coarseGrid_cellWidth]
  have hcw : ∀ k : Fin (coarsening2D8to4.ratio α),
      grid8_2D.cellWidth α (coarsening2D8to4.fineAxisIdx α i k) = 1 / 8 := fun _ ↦ rfl
  simp_rw [hcw]
  change ∑ _ : Fin 2, (1 / 8 : ℝ) = 1 / 4
  rw [Fin.sum_univ_two]; norm_num

private lemma coarseGrid_2D8to4_eq :
    coarsening2D8to4.coarseGrid = unitUniformGrid2D 4 (by decide) := by
  refine StaggeredGrid.ext rfl (heq_of_eq (funext fun α ↦ funext fun i ↦ ?_))
  exact coarseGrid_2D8to4_cellWidth α i

private def prolong2D8to4 (v : coarsening2D8to4.coarseGrid.VelocityField) :
    grid8_2D.VelocityField :=
  fun α I ↦
    let p := coarsening2D8to4.subcellEquiv.symm I
    if (p.2 α).val = 0 then
      (v α (coarsening2D8to4.coarseGrid.shiftNeg α p.1) + v α p.1) / 2
    else
      v α p.1

private lemma faceAvgFilter_prolong2D8to4 (v : coarsening2D8to4.coarseGrid.VelocityField) :
    coarsening2D8to4.faceAvgFilter (prolong2D8to4 v) = v := by
  ext α J
  have hface : ∀ τ : coarsening2D8to4.FaceOffset α,
      coarsening2D8to4.faceCellIdx α J τ =
        coarsening2D8to4.subcellEquiv
          (J, (coarsening2D8to4.subcellEquivProdFace α).symm
            (coarsening2D8to4.lastIdx α, τ)) := fun τ ↦ by
    ext β
    by_cases hβα : β = α
    · subst hβα; simp [coarsening2D8to4.subcellEquivProdFace_symm_apply]
    · simp [coarsening2D8to4.subcellEquivProdFace_symm_apply, hβα]
  have hval : ∀ τ : coarsening2D8to4.FaceOffset α,
      prolong2D8to4 v α (coarsening2D8to4.faceCellIdx α J τ) = v α J := fun τ ↦ by
    simp only [prolong2D8to4, hface τ, Equiv.symm_apply_apply,
      coarsening2D8to4.subcellEquivProdFace_symm_apply, ↓reduceDIte,
      coarsening2D8to4.lastIdx_val]
    simp
  rw [coarsening2D8to4.faceAvgFilter_apply]
  simp_rw [hval, ← Finset.sum_mul, coarsening2D8to4.sum_faceWeight, one_mul]

private lemma divOp_prolong2D8to4_eq_zero {v : coarsening2D8to4.coarseGrid.VelocityField}
    (hv : coarsening2D8to4.coarseGrid.divOp v = 0) :
    grid8_2D.divOp (prolong2D8to4 v) = 0 := by
  ext I
  obtain ⟨⟨J, sub⟩, rfl⟩ := coarsening2D8to4.subcellEquiv.surjective I
  change grid8_2D.divOp (prolong2D8to4 v) (coarsening2D8to4.subcellIdx J sub) = 0
  have hterm : ∀ α : Fin 2,
      (prolong2D8to4 v α (coarsening2D8to4.subcellIdx J sub) -
          prolong2D8to4 v α (grid8_2D.shiftNeg α (coarsening2D8to4.subcellIdx J sub))) /
        grid8_2D.cellWidth α (coarsening2D8to4.subcellIdx J sub α) =
      (v α J - v α (coarsening2D8to4.coarseGrid.shiftNeg α J)) /
        coarsening2D8to4.coarseGrid.cellWidth α (J α) := fun α ↦ by
    have hcw8 : grid8_2D.cellWidth α (coarsening2D8to4.subcellIdx J sub α) = 1 / 8 := rfl
    have hcw4 : coarsening2D8to4.coarseGrid.cellWidth α (J α) = 1 / 4 :=
      coarseGrid_2D8to4_cellWidth α (J α)
    rw [hcw8, hcw4]
    have hself : coarsening2D8to4.subcellEquiv.symm (coarsening2D8to4.subcellIdx J sub) =
        (J, sub) := coarsening2D8to4.subcellEquiv.symm_apply_apply (J, sub)
    have hsub_cases : (sub α).val = 0 ∨ (sub α).val = 1 := by
      have hlt : (sub α).val < 2 := (sub α).isLt; omega
    rcases hsub_cases with h0 | h1
    · let J' := coarsening2D8to4.coarseGrid.shiftNeg α J
      let sub' : coarsening2D8to4.SubcellOffset :=
        Function.update sub α (coarsening2D8to4.lastIdx α)
      have hneg_eq : grid8_2D.shiftNeg α (coarsening2D8to4.subcellIdx J sub) =
          coarsening2D8to4.subcellIdx J' sub' := by
        ext β; by_cases hβα : β = α
        · subst hβα
          have hs0 : sub β = coarsening2D8to4.firstIdx β := Fin.ext h0
          simp only [grid8_2D.shiftNeg_apply_self, coarsening2D8to4.subcellIdx_apply, hs0, J', sub',
            Function.update_self, coarsening2D8to4.coarseGrid.shiftNeg_apply_self,
            coarsening2D8to4.fineAxisIdx_firstIdx_sub_one]
        · simp [hβα, J', sub']
      have hneg_symm : coarsening2D8to4.subcellEquiv.symm
          (grid8_2D.shiftNeg α (coarsening2D8to4.subcellIdx J sub)) = (J', sub') := by
        rw [hneg_eq]; exact coarsening2D8to4.subcellEquiv.symm_apply_apply (J', sub')
      have hs' : (sub' α).val = 1 := by simp [sub']
      simp only [prolong2D8to4, hself, hneg_symm, h0, hs', ↓reduceIte, Nat.one_ne_zero, J']
      ring
    · let sub' : coarsening2D8to4.SubcellOffset :=
        Function.update sub α (coarsening2D8to4.firstIdx α)
      have hneg_eq : grid8_2D.shiftNeg α (coarsening2D8to4.subcellIdx J sub) =
          coarsening2D8to4.subcellIdx J sub' := by
        ext β; by_cases hβα : β = α
        · subst hβα
          simp only [grid8_2D.shiftNeg_apply_self, coarsening2D8to4.subcellIdx_apply,
            coarsening2D8to4.fineAxisIdx_def, h1, sub', Function.update_self,
            coarsening2D8to4.firstIdx_val]
          push_cast; ring
        · simp [hβα, sub']
      have hneg_symm : coarsening2D8to4.subcellEquiv.symm
          (grid8_2D.shiftNeg α (coarsening2D8to4.subcellIdx J sub)) = (J, sub') := by
        rw [hneg_eq]; exact coarsening2D8to4.subcellEquiv.symm_apply_apply (J, sub')
      have hs' : (sub' α).val = 0 := by simp [sub']
      simp only [prolong2D8to4, hself, hneg_symm, h1, hs', ↓reduceIte, Nat.one_ne_zero]
      ring
  rw [grid8_2D.divOp_apply, Finset.sum_congr rfl fun α _ ↦ hterm α,
    ← coarsening2D8to4.coarseGrid.divOp_apply, hv, Pi.zero_apply]

/-- **Table 1, Row 2 witness (Smagorinsky closure)**: on an $8 \times 8 \to 4 \times 4$ nested
staggered coarsening, there exist a divergence-free fine initial field $u_0$ and Smagorinsky
parameter $\theta$ such that $\bar{D}(\Phi^{\mathrm{FA}} u_1) = 0$ after a fine DNS step while the
1-step Forward Euler $\mathcal{M}_{\mathrm{DIF}}$ rollout $\bar{v}_1$ from
$\bar{v}_0 = \Phi^{\mathrm{FA}} u_0$ with `discSmagorinskyClosure` ($\Delta \neq 0$,
$\Delta t \neq 0$) violates discrete divergence-freeness ($\bar{D}\bar{v}_1 \neq 0$). -/
theorem exists_table1_row2_smagorinsky_divOp_ne_zero {Δ Δt : ℝ} (hΔ : Δ ≠ 0) (hΔt : Δt ≠ 0)
    (F : (unitUniformGrid2D 8 (by decide)).VelocityField →
      (unitUniformGrid2D 8 (by decide)).VelocityField)
    (F_bar : coarsening2D8to4.coarseGrid.VelocityField →
      coarsening2D8to4.coarseGrid.VelocityField) :
    ∃ (u₀ : (unitUniformGrid2D 8 (by decide)).VelocityField) (θ : ℝ),
      (unitUniformGrid2D 8 (by decide)).divOp u₀ = 0 ∧
      coarsening2D8to4.coarseGrid.divOp
        (coarsening2D8to4.faceAvgFilter
          (forwardEulerTableau.explicitRollout
            (fun u ↦ (unitUniformGrid2D 8 (by decide)).chorinProj (F u))
            (fun _ ↦ Δt) u₀ 1)) = 0 ∧
      coarsening2D8to4.coarseGrid.divOp
        (forwardEulerTableau.explicitRollout
          (lesRhsDIF coarsening2D8to4.coarseGrid F_bar
            (discSmagorinskyClosure coarsening2D8to4.coarseGrid Δ) θ)
          (fun _ ↦ Δt) (coarsening2D8to4.faceAvgFilter u₀) 1) ≠ 0 := by
  have hw_coarse : ∃ v : coarsening2D8to4.coarseGrid.VelocityField, ∃ θ : ℝ,
      coarsening2D8to4.coarseGrid.divOp v = 0 ∧
      coarsening2D8to4.coarseGrid.divOp
        (discSmagorinskyClosure coarsening2D8to4.coarseGrid Δ v θ) ≠ 0 := by
    rw [coarseGrid_2D8to4_eq]
    exact exists_divOp_discSmagorinskyClosure_ne_zero hΔ
  rcases hw_coarse with ⟨v, θ, hv0, hsmag_ne⟩
  refine ⟨prolong2D8to4 v, θ, divOp_prolong2D8to4_eq_zero hv0, ?_, ?_⟩
  · exact (table1_row4_lesDCF_faceAvgFilter coarsening2D8to4 forwardEulerTableau
      forwardEulerTableau F F_bar (noClosure coarsening2D8to4.coarseGrid) ()
      (fun _ ↦ Δt) (fun _ ↦ Δt) (divOp_prolong2D8to4_eq_zero hv0) 1).1
  · rw [ButcherTableau.explicitRollout_succ, ButcherTableau.explicitRollout_zero,
      faceAvgFilter_prolong2D8to4 v]
    exact mt (divOp_forwardEuler_lesRhsDIF_eq_zero_iff coarsening2D8to4.coarseGrid F_bar
      (discSmagorinskyClosure coarsening2D8to4.coarseGrid Δ) θ hΔt hv0).mp hsmag_ne

/-- **Table 1, Row 2 witness (staggered CNN closure)**: on an $8 \times 8 \to 4 \times 4$ nested
staggered coarsening, there exist a divergence-free fine initial field $u_0$ and a five-layer
`StaggeredConvNet 2` closure `net` such that $\bar{D}(\Phi^{\mathrm{FA}} u_1) = 0$ while the 1-step
Forward Euler $\mathcal{M}_{\mathrm{DIF}}$ rollout $\bar{v}_1$ from
$\bar{v}_0 = \Phi^{\mathrm{FA}} u_0$ ($\Delta t \neq 0$) satisfies $\bar{D}\bar{v}_1 \neq 0$. -/
theorem exists_table1_row2_convNet_divOp_ne_zero {Δt : ℝ} (hΔt : Δt ≠ 0)
    (F : (unitUniformGrid2D 8 (by decide)).VelocityField →
      (unitUniformGrid2D 8 (by decide)).VelocityField)
    (F_bar : coarsening2D8to4.coarseGrid.VelocityField →
      coarsening2D8to4.coarseGrid.VelocityField) :
    ∃ (u₀ : (unitUniformGrid2D 8 (by decide)).VelocityField) (net : StaggeredConvNet 2),
      (unitUniformGrid2D 8 (by decide)).divOp u₀ = 0 ∧
      coarsening2D8to4.coarseGrid.divOp
        (coarsening2D8to4.faceAvgFilter
          (forwardEulerTableau.explicitRollout
            (fun u ↦ (unitUniformGrid2D 8 (by decide)).chorinProj (F u))
            (fun _ ↦ Δt) u₀ 1)) = 0 ∧
      coarsening2D8to4.coarseGrid.divOp
        (forwardEulerTableau.explicitRollout
          (lesRhsDIF coarsening2D8to4.coarseGrid F_bar
            (fun w (θ : StaggeredConvNet 2) ↦ θ.eval coarsening2D8to4.coarseGrid w) net)
          (fun _ ↦ Δt) (coarsening2D8to4.faceAvgFilter u₀) 1) ≠ 0 := by
  have hw_coarse : ∃ (net : StaggeredConvNet 2) (v : coarsening2D8to4.coarseGrid.VelocityField),
      coarsening2D8to4.coarseGrid.divOp v = 0 ∧
      coarsening2D8to4.coarseGrid.divOp (net.eval coarsening2D8to4.coarseGrid v) ≠ 0 := by
    rw [coarseGrid_2D8to4_eq]
    exact exists_divOp_staggeredConvNet_ne_zero
  rcases hw_coarse with ⟨net, v, hv0, hcnn_ne⟩
  refine ⟨prolong2D8to4 v, net, divOp_prolong2D8to4_eq_zero hv0, ?_, ?_⟩
  · exact (table1_row4_lesDCF_faceAvgFilter coarsening2D8to4 forwardEulerTableau
      forwardEulerTableau F F_bar (noClosure coarsening2D8to4.coarseGrid) ()
      (fun _ ↦ Δt) (fun _ ↦ Δt) (divOp_prolong2D8to4_eq_zero hv0) 1).1
  · rw [ButcherTableau.explicitRollout_succ, ButcherTableau.explicitRollout_zero,
      faceAvgFilter_prolong2D8to4 v]
    exact mt (divOp_forwardEuler_lesRhsDIF_eq_zero_iff coarsening2D8to4.coarseGrid F_bar
      (fun w (θ : StaggeredConvNet 2) ↦ θ.eval coarsening2D8to4.coarseGrid w) net hΔt hv0).mp
      hcnn_ne

private lemma velOmegaNormSq_neg_self {d : ℕ} (G : StaggeredGrid d) (w : G.VelocityField) :
    G.velOmegaNormSq (-w) = G.velOmegaNormSq w := by
  simp only [G.velOmegaNormSq_def, G.velInner_def, Pi.neg_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Orthogonal projection error lower bound for constrained $\mathcal{M}_{\mathrm{DCF}}$ against a
non-divergence-free target $\bar{u}$: for every coarse state $\bar{v}$ with $\bar{D}\bar{v} = 0$,
$\|\bar{v} - \bar{u}\|_{\bar{\Omega}}^2 \ge \|\bar{u} - \bar{P}\bar{u}\|_{\bar{\Omega}}^2$. -/
theorem velOmegaNormSq_sub_ge_of_divOp_eq_zero {d : ℕ} (G_bar : StaggeredGrid d)
    {v_bar : G_bar.VelocityField} (hv : G_bar.divOp v_bar = 0) (u_bar : G_bar.VelocityField) :
    G_bar.velOmegaNormSq (u_bar - G_bar.chorinProj u_bar) ≤
      G_bar.velOmegaNormSq (v_bar - u_bar) := by
  have hPv : G_bar.chorinProj v_bar = v_bar := (G_bar.chorinProj_eq_self_iff v_bar).mpr hv
  have hsub : (v_bar - u_bar) - G_bar.chorinProj (v_bar - u_bar) =
      -(u_bar - G_bar.chorinProj u_bar) := by
    rw [map_sub, hPv]; abel
  rw [G_bar.velOmegaNormSq_eq_chorinProj_add_sub (v_bar - u_bar), hsub, velOmegaNormSq_neg_self]
  linarith [G_bar.velOmegaNormSq_nonneg (G_bar.chorinProj (v_bar - u_bar))]

/-- Strict positivity of the model–data mismatch lower bound when $\bar{D}\bar{v} = 0$ (enforced by
constrained $\mathcal{M}_{\mathrm{DCF}}$) while $\bar{D}\bar{u} \neq 0$ (as produced by
$\Phi^{\mathrm{VA}}$): $\|\bar{v} - \bar{u}\|_{\bar{\Omega}}^2 \ge
\|\bar{u} - \bar{P}\bar{u}\|_{\bar{\Omega}}^2 > 0$. -/
theorem velOmegaNormSq_sub_pos_of_divOp_eq_zero {d : ℕ} (G_bar : StaggeredGrid d)
    {v_bar u_bar : G_bar.VelocityField} (hv : G_bar.divOp v_bar = 0)
    (hu : G_bar.divOp u_bar ≠ 0) :
    0 < G_bar.velOmegaNormSq (u_bar - G_bar.chorinProj u_bar) ∧
      G_bar.velOmegaNormSq (u_bar - G_bar.chorinProj u_bar) ≤
        G_bar.velOmegaNormSq (v_bar - u_bar) := by
  have hne : u_bar - G_bar.chorinProj u_bar ≠ 0 := fun h0 ↦
    hu ((G_bar.chorinProj_eq_self_iff u_bar).mp (sub_eq_zero.mp h0).symm)
  have hpos : 0 < G_bar.velOmegaNormSq (u_bar - G_bar.chorinProj u_bar) :=
    lt_of_le_of_ne (G_bar.velOmegaNormSq_nonneg _)
      (Ne.symm ((G_bar.velOmegaNormSq_eq_zero_iff _).not.mpr hne))
  exact ⟨hpos, velOmegaNormSq_sub_ge_of_divOp_eq_zero G_bar hv u_bar⟩

/-- Unprojected initial-condition defect persistence under pressure-free
$\mathcal{M}_{\mathrm{DCF}}$ with $\Phi^{\mathrm{VA}}$: rolling out `lesRhsDCF` from
$\bar{v}_0 = \Phi^{\mathrm{VA}} u_0$ preserves the initial coarse divergence
$\bar{D}\bar{v}_n = \bar{D}(\Phi^{\mathrm{VA}} u_0)$ for every step $n$. -/
theorem divOp_explicitRollout_lesRhsDCF_volAvgFilter_eq {d s : ℕ} {Θ : Type*}
    {G : StaggeredGrid d} (C : GridCoarsening G) (T : ButcherTableau s)
    (F_bar : C.coarseGrid.VelocityField → C.coarseGrid.VelocityField)
    (m : C.coarseGrid.VelocityField → Θ → C.coarseGrid.VelocityField) (θ : Θ)
    (Δts : ℕ → ℝ) (u₀ : G.VelocityField) (n : ℕ) :
    C.coarseGrid.divOp
        (T.explicitRollout (lesRhsDCF C.coarseGrid F_bar m θ) Δts (C.volAvgFilter u₀) n) =
      C.coarseGrid.divOp (C.volAvgFilter u₀) :=
  C.coarseGrid.divOp_explicitRollout_chorinProj_eq T (fun w ↦ F_bar w + m w θ) Δts
    (C.volAvgFilter u₀) n

/-- **Table 1, Row 3 ($\mathcal{M}_{\mathrm{DCF}}$ + $\Phi^{\mathrm{VA}}$)**: there exists a
divergence-free fine state $u_0$ on $6 \times 6 \to 2 \times 2$ such that
$\bar{D}(\Phi^{\mathrm{VA}} u_0) \neq 0$, while any constrained $\mathcal{M}_{\mathrm{DCF}}$
rollout $\bar{v}_n$ starting from the projected state $\bar{P}(\Phi^{\mathrm{VA}} u_0)$ satisfies
$\bar{D}\bar{v}_n = 0$ and incurs the strictly positive error floor
$\|\bar{v}_n - \Phi^{\mathrm{VA}} u_0\|_{\bar{\Omega}}^2 \ge
\|\Phi^{\mathrm{VA}} u_0 - \bar{P}(\Phi^{\mathrm{VA}} u_0)\|_{\bar{\Omega}}^2 > 0$. -/
theorem exists_table1_row3_lesDCF_volAvgFilter {s : ℕ} {Θ : Type*}
    (T : ButcherTableau s)
    (F_bar : coarsening2D6to2.coarseGrid.VelocityField →
      coarsening2D6to2.coarseGrid.VelocityField)
    (m : coarsening2D6to2.coarseGrid.VelocityField → Θ →
      coarsening2D6to2.coarseGrid.VelocityField) (θ : Θ) (Δts : ℕ → ℝ) :
    ∃ u₀ : (unitUniformGrid2D 6 (by decide)).VelocityField,
      (unitUniformGrid2D 6 (by decide)).divOp u₀ = 0 ∧
      coarsening2D6to2.coarseGrid.divOp (coarsening2D6to2.volAvgFilter u₀) ≠ 0 ∧
      ∀ n : ℕ,
        let v_n := T.explicitRollout (lesRhsDCF coarsening2D6to2.coarseGrid F_bar m θ) Δts
          (coarsening2D6to2.coarseGrid.chorinProj (coarsening2D6to2.volAvgFilter u₀)) n
        let u_bar := coarsening2D6to2.volAvgFilter u₀
        coarsening2D6to2.coarseGrid.divOp v_n = 0 ∧
          0 < coarsening2D6to2.coarseGrid.velOmegaNormSq
            (u_bar - coarsening2D6to2.coarseGrid.chorinProj u_bar) ∧
          coarsening2D6to2.coarseGrid.velOmegaNormSq
              (u_bar - coarsening2D6to2.coarseGrid.chorinProj u_bar) ≤
            coarsening2D6to2.coarseGrid.velOmegaNormSq (v_n - u_bar) := by
  rcases exists_divOp_eq_zero_volAvgFilter_ne_zero with ⟨u₀, hu₀, hne⟩
  refine ⟨u₀, hu₀, hne, fun n ↦ ?_⟩
  have hvn : coarsening2D6to2.coarseGrid.divOp
      (T.explicitRollout (lesRhsDCF coarsening2D6to2.coarseGrid F_bar m θ) Δts
        (coarsening2D6to2.coarseGrid.chorinProj (coarsening2D6to2.volAvgFilter u₀)) n) = 0 :=
    coarsening2D6to2.coarseGrid.divOp_explicitRollout_chorinProj_eq_zero T
      (fun w ↦ F_bar w + m w θ) Δts (coarsening2D6to2.coarseGrid.divOp_chorinProj _) n
  exact ⟨hvn, velOmegaNormSq_sub_pos_of_divOp_eq_zero coarsening2D6to2.coarseGrid hvn hne⟩

/-- **Table 1, Row 1 ($\mathcal{M}_{\mathrm{DIF}}$ + $\Phi^{\mathrm{VA}}$)**: on $6 \times 6 \to
2 \times 2$, there exists a divergence-free fine state $u_0$ for which both the volume-averaged
fine state $\bar{u}_0 = \Phi^{\mathrm{VA}} u_0$ and every step $\bar{v}_n$ of the
$\mathcal{M}_{\mathrm{DIF}}$ rollout (already for `noClosure` under arbitrary `F_bar`, `T`, and
`Δts`) violate discrete divergence-freeness ($\bar{D}\bar{u}_0 \neq 0$ and
$\bar{D}\bar{v}_n \neq 0$). -/
theorem exists_table1_row1_lesDIF_volAvgFilter {s : ℕ} (T : ButcherTableau s)
    (F_bar : coarsening2D6to2.coarseGrid.VelocityField →
      coarsening2D6to2.coarseGrid.VelocityField) (Δts : ℕ → ℝ) :
    ∃ u₀ : (unitUniformGrid2D 6 (by decide)).VelocityField,
      (unitUniformGrid2D 6 (by decide)).divOp u₀ = 0 ∧
      coarsening2D6to2.coarseGrid.divOp (coarsening2D6to2.volAvgFilter u₀) ≠ 0 ∧
      ∀ n : ℕ, coarsening2D6to2.coarseGrid.divOp
        (T.explicitRollout
          (lesRhsDIF coarsening2D6to2.coarseGrid F_bar
            (noClosure coarsening2D6to2.coarseGrid) ())
          Δts (coarsening2D6to2.volAvgFilter u₀) n) ≠ 0 := by
  rcases exists_divOp_eq_zero_volAvgFilter_ne_zero with ⟨u₀, hu₀, hne⟩
  refine ⟨u₀, hu₀, hne, fun n ↦ ?_⟩
  rw [explicitRollout_lesRhsDIF_noClosure_eq_lesRhsDCF,
    divOp_explicitRollout_lesRhsDCF_volAvgFilter_eq]
  exact hne

end CompatibilityChart

/-! ### Unforced LES Kinetic Energy Evolution -/

section LESKineticEnergy

variable {d : ℕ} {Θ : Type*}

/-- Exact kinetic energy evolution along an unforced ($f = 0$) trajectory of the
divergence-consistent LES model $\mathcal{M}_{\mathrm{DCF}}$ with $\bar{D}\bar{v}(t) = 0$:
$\frac{\mathrm{d}}{\mathrm{d}t} E(\bar{v}(t)) = \langle \bar{v}(t), D_2(\nu)\bar{v}(t)
\rangle_{\bar{\Omega}} + \langle \bar{v}(t), m(\bar{v}(t), \theta) \rangle_{\bar{\Omega}}$, with
convective and pressure-gradient power contributions cancelling identically. -/
theorem hasDerivAt_kineticEnergy_lesDCF_unforced (G_bar : StaggeredGrid d) (ν : ℝ)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    {v : ℝ → G_bar.VelocityField} {t : ℝ}
    (hderiv : ∀ (α : Fin d) (J : G_bar.CellIdx),
      HasDerivAt (fun s ↦ v s α J)
        (lesRhsDCF G_bar (G_bar.momentumRhs ν 0) m θ (v t) α J) t)
    (hdiv : G_bar.divOp (v t) = 0) :
    HasDerivAt (fun s ↦ G_bar.kineticEnergy (v s))
      (G_bar.velInner (v t) (G_bar.diffOp ν (v t)) +
        G_bar.velInner (v t) (m (v t) θ)) t := by
  let rhs := lesRhsDCF G_bar (G_bar.momentumRhs ν 0) m θ (v t)
  have hterm : ∀ (α : Fin d) (J : G_bar.CellIdx),
      HasDerivAt (fun s ↦ G_bar.velVol α J * v s α J * v s α J)
        (2 * (G_bar.velVol α J * v t α J * rhs α J)) t := fun α J ↦ by
    convert ((hderiv α J).fun_mul (hderiv α J)).const_mul (G_bar.velVol α J) using 1
    · ext s; ring
    · ring
  have hke : HasDerivAt (fun s ↦ G_bar.kineticEnergy (v s))
      ((1 / 2) * ∑ α : Fin d, ∑ J : G_bar.CellIdx,
        2 * (G_bar.velVol α J * v t α J * rhs α J)) t := by
    simpa only [G_bar.kineticEnergy_def, G_bar.velInner_def] using
      (HasDerivAt.fun_sum fun α _ ↦ HasDerivAt.fun_sum fun J _ ↦ hterm α J).const_mul (1 / 2)
  have hrhs : ((1 / 2) * ∑ α : Fin d, ∑ J : G_bar.CellIdx,
      2 * (G_bar.velVol α J * v t α J * rhs α J)) =
      G_bar.velInner (v t) (G_bar.diffOp ν (v t)) + G_bar.velInner (v t) (m (v t) θ) := by
    have hhalf : ((1 / 2) * ∑ α : Fin d, ∑ J : G_bar.CellIdx,
        2 * (G_bar.velVol α J * v t α J * rhs α J)) = G_bar.velInner (v t) rhs := by
      simp only [G_bar.velInner_def, ← Finset.mul_sum]; ring
    rw [hhalf]
    change G_bar.velInner (v t)
      (lesRhsDCF G_bar (G_bar.momentumRhs ν 0) m θ (v t)) = _
    rw [lesRhsDCF_eq_sub_gradOp_lesPressureDCF, G_bar.momentumRhs_def, add_zero,
      G_bar.velInner_sub_right, G_bar.velInner_add_right, G_bar.velInner_add_right,
      G_bar.velInner_convOp_self hdiv, G_bar.velInner_gradOp_eq_neg_pressureInner_divOp, hdiv,
      G_bar.pressureInner_zero_left]
    ring
  rwa [hrhs] at hke

/-- Monotone kinetic-energy decay along unforced $\mathcal{M}_{\mathrm{DCF}}$ trajectories whenever
$\nu \ge 0$ and the closure is dissipative ($\langle \bar{v}(t), m(\bar{v}(t), \theta)
\rangle_{\bar{\Omega}} \le 0$). -/
theorem deriv_kineticEnergy_lesDCF_nonpos (G_bar : StaggeredGrid d) {ν : ℝ} (hν : 0 ≤ ν)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    {v : ℝ → G_bar.VelocityField} {t : ℝ}
    (hderiv : ∀ (α : Fin d) (J : G_bar.CellIdx),
      HasDerivAt (fun s ↦ v s α J)
        (lesRhsDCF G_bar (G_bar.momentumRhs ν 0) m θ (v t) α J) t)
    (hdiv : G_bar.divOp (v t) = 0)
    (hm : G_bar.velInner (v t) (m (v t) θ) ≤ 0) :
    deriv (fun s ↦ G_bar.kineticEnergy (v s)) t ≤ 0 := by
  rw [(hasDerivAt_kineticEnergy_lesDCF_unforced G_bar ν m θ hderiv hdiv).deriv]
  exact add_nonpos (G_bar.velInner_diffOp_nonpos hν (v t)) hm

/-- Unforced $\mathcal{M}_{\mathrm{DCF}}$ kinetic energy is non-increasing for the `noClosure`
baseline whenever $\nu \ge 0$. -/
theorem deriv_kineticEnergy_lesDCF_noClosure_nonpos (G_bar : StaggeredGrid d) {ν : ℝ} (hν : 0 ≤ ν)
    (θ : PUnit) {v : ℝ → G_bar.VelocityField} {t : ℝ}
    (hderiv : ∀ (α : Fin d) (J : G_bar.CellIdx),
      HasDerivAt (fun s ↦ v s α J)
        (lesRhsDCF G_bar (G_bar.momentumRhs ν 0) (noClosure G_bar) θ (v t) α J) t)
    (hdiv : G_bar.divOp (v t) = 0) :
    deriv (fun s ↦ G_bar.kineticEnergy (v s)) t ≤ 0 :=
  deriv_kineticEnergy_lesDCF_nonpos G_bar hν (noClosure G_bar) θ hderiv hdiv
    (by rw [velInner_noClosure])

/-- Unforced $\mathcal{M}_{\mathrm{DCF}}$ kinetic energy is non-increasing for the discrete
staggered-grid Smagorinsky closure `discSmagorinskyClosure` for all $\nu \ge 0$, $\Delta$, and
$\theta$. -/
theorem deriv_kineticEnergy_lesDCF_discSmagorinsky_nonpos (G_bar : StaggeredGrid d) {ν : ℝ}
    (hν : 0 ≤ ν) (Δ θ : ℝ) {v : ℝ → G_bar.VelocityField} {t : ℝ}
    (hderiv : ∀ (α : Fin d) (J : G_bar.CellIdx),
      HasDerivAt (fun s ↦ v s α J)
        (lesRhsDCF G_bar (G_bar.momentumRhs ν 0)
          (discSmagorinskyClosure G_bar Δ) θ (v t) α J) t)
    (hdiv : G_bar.divOp (v t) = 0) :
    deriv (fun s ↦ G_bar.kineticEnergy (v s)) t ≤ 0 :=
  deriv_kineticEnergy_lesDCF_nonpos G_bar hν (discSmagorinskyClosure G_bar Δ) θ hderiv hdiv
    (velInner_discSmagorinskyClosure_nonpos G_bar Δ (v t) θ)

end LESKineticEnergy

/-! ### Projected Volume-Averaging Filter (Section 3.4.3) -/

section ProjectedFilter

variable {d : ℕ}

/-- Projected volume-averaging velocity filter
$\tilde{\Phi}^{\mathrm{VA}} = \bar{P} \circ \Phi^{\mathrm{VA}}$, restoring discrete
divergence-consistency by post-composing $\Phi^{\mathrm{VA}}$ with the coarse Chorin projection
$\bar{P}$. -/
def projectedVolAvgFilter {G : StaggeredGrid d} (C : GridCoarsening G) :
    G.VelocityField →ₗ[ℝ] C.coarseGrid.VelocityField :=
  C.coarseGrid.chorinProj.comp C.volAvgFilter

lemma projectedVolAvgFilter_def {G : StaggeredGrid d} (C : GridCoarsening G) :
    projectedVolAvgFilter C = C.coarseGrid.chorinProj.comp C.volAvgFilter := rfl

@[simp, grind =]
lemma projectedVolAvgFilter_apply {G : StaggeredGrid d} (C : GridCoarsening G)
    (u : G.VelocityField) :
    projectedVolAvgFilter C u = C.coarseGrid.chorinProj (C.volAvgFilter u) := rfl

/-- The projected volume-averaging filter $\tilde{\Phi}^{\mathrm{VA}} = \bar{P} \Phi^{\mathrm{VA}}$
is identically divergence-consistent on any nested coarsening `C`. -/
theorem isDivergenceConsistent_projectedVolAvgFilter {G : StaggeredGrid d}
    (C : GridCoarsening G) :
    IsDivergenceConsistent C.coarseGrid G (projectedVolAvgFilter C) :=
  isDivergenceConsistent_proj_comp C.coarseGrid.chorinProj C.coarseGrid.divOp_comp_chorinProj
    C.volAvgFilter

/-- Pointwise agreement $\tilde{\Phi}^{\mathrm{VA}} u = \Phi^{\mathrm{VA}} u$ holds if and only
if $\Phi^{\mathrm{VA}} u$ is already discretely divergence-free. -/
theorem projectedVolAvgFilter_eq_volAvgFilter_iff {G : StaggeredGrid d} (C : GridCoarsening G)
    (u : G.VelocityField) :
    projectedVolAvgFilter C u = C.volAvgFilter u ↔ C.coarseGrid.divOp (C.volAvgFilter u) = 0 := by
  rw [projectedVolAvgFilter_apply, C.coarseGrid.chorinProj_eq_self_iff]

/-- Unlike the local face-averaging filter $\Phi^{\mathrm{FA}}$, the projected volume-averaging
filter strictly alters divergence-free fine fields where $\Phi^{\mathrm{VA}}$ fails discrete
divergence-freeness (witnessed on $6 \times 6 \to 2 \times 2$). -/
theorem exists_projectedVolAvgFilter_ne_volAvgFilter :
    ∃ u₀ : (unitUniformGrid2D 6 (by decide)).VelocityField,
      (unitUniformGrid2D 6 (by decide)).divOp u₀ = 0 ∧
      projectedVolAvgFilter coarsening2D6to2 u₀ ≠ coarsening2D6to2.volAvgFilter u₀ := by
  rcases exists_divOp_eq_zero_volAvgFilter_ne_zero with ⟨u₀, hu₀, hne⟩
  exact ⟨u₀, hu₀, (projectedVolAvgFilter_eq_volAvgFilter_iff coarsening2D6to2 u₀).not.mpr hne⟩

end ProjectedFilter

end Papers.arxiv_2403_18088
