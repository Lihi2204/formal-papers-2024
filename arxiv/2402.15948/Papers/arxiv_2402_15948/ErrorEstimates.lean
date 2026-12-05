module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danlin Li, Johannes Milz, "Criticality
   measure-based error estimates for infinite dimensional optimization", arXiv:2402.15948,
   https://arxiv.org/abs/2402.15948, DOI: https://doi.org/10.1137/24M1647023. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Danlin Li and Johannes Milz,
"Criticality measure-based error estimates for infinite dimensional optimization",
arXiv:2402.15948 (v1, February 23, 2024), https://arxiv.org/abs/2402.15948
(published in SIAM Journal on Numerical Analysis, https://doi.org/10.1137/24m1647023).
Original paper copyright (c) 2024 Danlin Li and Johannes Milz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See Papers/arxiv-2402.15948/README.md for full attribution details.
-/

public import Papers.arxiv_2402_15948.Discretization

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Normal-Map and Canonical Criticality Measure Error Estimates

This module formalizes quantitative discretization error estimates for infinite-dimensional
nonsmooth composite optimization in terms of the normal map-based criticality measure and the
canonical criticality measure.

Given the infinite-dimensional reduced composite problem $\min_{u \in U} \widehat{J}(u) + \psi(u)$
on a real Hilbert space $U$ and its subspace approximations $\min_{u_h \in U_h} \widehat{j}_h(u_h)
+ \psi_h(u_h)$ indexed by $h > 0$, we establish:

1. **Ambient-norm representation of the discretized normal map**: expressing
   $\chi_{\mathrm{nor}}(\widehat{j}_h, \psi_h, \tau, v_h)$ directly as a norm in the ambient
   Hilbert space $U$ via the isometric inclusion $U_h \hookrightarrow U$.
2. **Proximity operator approximation**: `IsProxApproximation`, quantifying the uniform
   discrepancy $\|\mathrm{prox}_{\psi / \tau}(v_h) - \mathrm{prox}_{\psi_h / \tau}(v_h)\|_U \le
   \rho_{\mathrm{prox}}(h)$ for $v_h \in U_h$ and $h > 0$.
3. **Exact subspace restriction and projection monotonicity**: proving that when $\psi_h = \psi$ on
   $U_h$ and orthogonal projection onto $U_h$ does not increase $\psi$ ($\psi(\Pi_h u) \le
   \psi(u)$), $\psi_h$ is proper, closed, and convex, $\mathrm{prox}_{\psi / \tau}(v_h) =
   \mathrm{prox}_{\psi_h / \tau}(v_h)$ for every $v_h \in U_h$, and vanishing discrete normal-map
   criticality reduces $\chi_{\mathrm{nor}}(v_h; \tau)$ to the gradient error at
   $\mathrm{prox}_{\psi / \tau}(v_h)$, alongside an infinite-dimensional counterexample on
   $\ell^2(\mathbb{N})$ when $\psi(\Pi_h u) \le \psi(u)$ is omitted.
4. **Normal map-based error estimates**: the five-term basic residual decomposition for arbitrary
   $v_h \in U_h$ and the resulting a posteriori / discretization error bound combining proximity,
   state-gradient, and Gelfand-projection rates.
5. **Canonical criticality measure-based error estimates**: the ambient-norm representation of the
   discrete canonical measure, the postprocessed control bound at
   $\bar u_h = \mathrm{prox}_{\psi / \tau}(\bar v_h)$, and the direct error estimate for
   $\chi_{\mathrm{can}}(u_h; \tau)$ over $u_h \in W_U \cap U_h$.

## Main declarations

* `chiNor_discSubspaceObj_eq_ambient_norm`: ambient-norm formula for the discrete
  normal map-based criticality measure on $U_h$.
* `IsProxApproximation`, `isProxApproximation_def`,
  `isProxApproximation_iff`, `IsProxApproximation.isErrorRate`,
  `IsProxApproximation.norm_proxHilbert_sub_le`,
  `IsProxApproximation.norm_coe_proxHilbert_sub_le`: proximity-operator approximation
  hypothesis with error-rate function $\rho_{\mathrm{prox}}$.
* `isProperClosedConvex_of_eq_of_starProjection_le`,
  `proxHilbert_coe_eq_of_starProjection_le`,
  `isProxApproximation_zero_of_eq_of_starProjection_le`,
  `chiNor_eq_norm_gateauxGrad_sub_of_chiNor_disc_eq_zero`,
  `chiNor_eq_norm_gateauxGrad_sub_of_eq_of_starProjection_le`: exact subspace
  proximity invariance under $\psi(\Pi_h u) \le \psi(u)$ and the resulting normal-map gradient
  discrepancy identity at discrete critical points.
* `eq_on_lpSingleZeroSubmodule_not_isProxApproximation_zero`,
  `exists_eq_on_subspace_not_isProxApproximation_zero`: infinite-dimensional
  $\ell^2(\mathbb{N})$ counterexample showing that $\psi_h = \psi$ on $U_h$ alone implies neither
  $\rho_{\mathrm{prox}} = 0$ nor the gradient-difference formula when $\psi(\Pi_h u) \le \psi(u)$
  fails.
* `norm_normalMap_le_basic_estimate`, `chiNor_le_basic_estimate`,
  `chiNor_le_of_isProxApproximation`: basic five-term normal-map decomposition and
  quantitative normal map-based discretization error estimate.
* `chiCan_discSubspaceObj_eq_ambient_norm`,
  `chiCan_proxHilbert_le_of_isProxApproximation`,
  `chiCan_le_of_isProxApproximation`,
  `chiCan_sub_chiCan_disc_le_of_isProxApproximation`: ambient-norm representation of
  the discrete canonical criticality measure, postprocessed control bound, and direct canonical
  criticality measure error estimate.

## Source correspondence

Read against `ErrorEstimates4PDE-arXiv.tex` (`arXiv:2402.15948v1`),
Section 4.1 (lines 812–955) and Section 4.2 (lines 1026–1121; Examples 1 and 2 on lines 957–1021
and 1123–1154 are formalized in `Papers/arxiv-2402.15948/ExamplesAndWitness.lean`):

* `\label{eq:normap}` and `\label{eq:normaph}` (lines 816–829):
  `chiNor` (applied to `reducedObj` and `discSubspaceObj`),
  `chiNor_discSubspaceObj_eq_ambient_norm`.
* Unlabelled normal-map comparison at $\chi_{\mathrm{nor}, h}(v_h; \tau) = 0$ (lines 830–840) and
  zero proximity-error remark for $\psi_h = \psi$ on $U_h$ (lines 859–861):
  `isProperClosedConvex_of_eq_of_starProjection_le`,
  `proxHilbert_coe_eq_of_starProjection_le`,
  `isProxApproximation_zero_of_eq_of_starProjection_le`,
  `chiNor_eq_norm_gateauxGrad_sub_of_chiNor_disc_eq_zero`,
  `chiNor_eq_norm_gateauxGrad_sub_of_eq_of_starProjection_le`,
  `eq_on_lpSingleZeroSubmodule_not_isProxApproximation_zero`,
  `exists_eq_on_subspace_not_isProxApproximation_zero`.
* `\label{assumption:prox}` (Assumption 6, lines 845–857):
  `IsProxApproximation`, `isProxApproximation_def`,
  `isProxApproximation_iff`, `IsProxApproximation.isErrorRate`,
  `IsProxApproximation.norm_proxHilbert_sub_le`,
  `IsProxApproximation.norm_coe_proxHilbert_sub_le`.
* `\label{prop:normbasedbasicestimate}` (Lemma 6, lines 885–943):
  `norm_normalMap_le_basic_estimate`, `chiNor_le_basic_estimate`.
* `\label{thm:normbased}` (Theorem 1, lines 868–881 and 945–950):
  `chiNor_le_of_isProxApproximation`.
* Canonical criticality measure and discrete approximation (lines 1029–1038):
  `chiCan` (applied to `reducedObj` and `discSubspaceObj`),
  `chiCan_discSubspaceObj_eq_ambient_norm`.
* Postprocessed control corollary for $\bar u_h = \mathrm{prox}_{\psi / \tau}(\bar v_h)$
  (lines 1040–1048): `chiCan_proxHilbert_le_of_isProxApproximation`.
* `\label{thm:canbased}` (Theorem 2, lines 1050–1119):
  `chiCan_le_of_isProxApproximation`,
  `chiCan_sub_chiCan_disc_le_of_isProxApproximation`.

## Formalization notes

* **Subspace restriction remarks (`arXiv:2402.15948v1`, Section 4.1, lines 833–840 and
  lines 859–861)**:
  Lines 859–861 state that if $\psi_h = \psi$ on $U_h$ for each $h > 0$, then
  `\label{assumption:prox}` holds with $\rho_{\mathrm{prox}} = 0$ (so that
  $\mathrm{prox}_{\psi / \tau}(v_h) = \mathrm{prox}_{\psi_h / \tau}(v_h)$ for all $v_h \in U_h$),
  and lines 833–840 similarly conclude from $\chi_{\mathrm{nor}, h}(v_h; \tau) = 0$ and
  $\psi_h = \psi$ on $U_h$ that $\chi_{\mathrm{nor}}(v_h; \tau) =
  \|\nabla \widehat{J}(\mathrm{prox}_{\psi / \tau}(v_h)) -
  \nabla \widehat{j}_h(\mathrm{prox}_{\psi / \tau}(v_h))\|_U$. Restricting $\psi$ to $U_h$ without
  projection monotonicity $\psi(\Pi_h u) \le \psi(u)$ (or subspace invariance of
  $\mathrm{prox}_{\psi / \tau}$) does not keep $\mathrm{prox}_{\psi / \tau}(v_h)$ in $U_h$: on
  $U = \widehat{U} = \ell^2(\mathbb{N})$ with $U_h = \mathrm{span}\{e_0\}$, oblique segment
  $H_0 = \{t(e_0 + e_1) \mid t \in [0, 1]\}$, $\psi = \delta_{H_0}$, $\psi_h = \psi|_{U_h} =
  \delta_{\{0\}}$, and $\widehat{J}(u) = -\langle e_0, u \rangle$, every standing hypothesis holds
  and $v_h = e_0$ satisfies $\chi_{\mathrm{nor}, h}(v_h; 1) = 0$, yet
  $\mathrm{prox}_{\psi_h}(v_h) = 0$ while $\mathrm{prox}_\psi(v_h) = \frac{1}{2}(e_0 + e_1) \notin
  U_h$, giving $\chi_{\mathrm{nor}}(v_h; 1) > 0$ whereas $\|\nabla \widehat{J}(\mathrm{prox}_\psi
  (v_h)) - \nabla \widehat{j}_h(u_h)\|_U = 0$ for every $u_h \in U_h$
  (`eq_on_lpSingleZeroSubmodule_not_isProxApproximation_zero`,
  `exists_eq_on_subspace_not_isProxApproximation_zero`). Adding projection monotonicity
  $\forall u \in U,\; \psi(\Pi_h u) \le \psi(u)$ (which holds for radial norms and projection-closed
  constraint sets) ensures $\mathrm{prox}_{\psi / \tau}(v_h) = \mathrm{prox}_{\psi_h / \tau}(v_h)$
  and restores both claims (`proxHilbert_coe_eq_of_starProjection_le`,
  `isProxApproximation_zero_of_eq_of_starProjection_le`,
  `chiNor_eq_norm_gateauxGrad_sub_of_chiNor_disc_eq_zero`,
  `chiNor_eq_norm_gateauxGrad_sub_of_eq_of_starProjection_le`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2402_15948

/-! ### 1. Ambient-norm characterization of the discrete normal map -/

section DiscreteNormalMap
variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]

/-- Ambient-norm representation of the discrete normal map-based criticality measure on $U_h$:
because the inclusion $U_h \hookrightarrow U$ is an isometry, $\chi_{\mathrm{nor}}(\widehat{j}_h,
\psi_h, \tau, v_h)$ equals the ambient $U$-norm of
$\tau (v_h - \mathrm{prox}_{\psi_h / \tau}(v_h)) +
\nabla \widehat{j}_h(\mathrm{prox}_{\psi_h / \tau}(v_h))$. -/
theorem chiNor_discSubspaceObj_eq_ambient_norm
    (J : Y × U → ℝ) (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)]
    (Y_h : ℝ → Submodule ℝ Y) (S_h : (h : ℝ) → U → Y_h h) (ψ_h : (h : ℝ) → U_h h → EReal)
    (h τ : ℝ) (v_h : U_h h) :
    chiNor (discSubspaceObj J U_h Y_h S_h h) (ψ_h h) τ v_h =
      ‖τ • ((v_h : U) - Subtype.val (proxHilbert (erealScaleInv (ψ_h h) τ) v_h)) +
        ((gateauxGrad (discSubspaceObj J U_h Y_h S_h h)
          (proxHilbert (erealScaleInv (ψ_h h) τ) v_h) : U_h h) : U)‖ := by
  rw [chiNor_apply, ← Submodule.norm_coe]
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_sub]

end DiscreteNormalMap

/-! ### 2. Proximity operator approximation -/

section ProxApproximation
variable {U : Type*} [NormedAddCommGroup U] [Module ℝ U]

/-- Quantitative proximity-operator approximation hypothesis between $\psi / \tau$ on $U$ and
$\psi_h / \tau$ on $U_h$: $\rho_{\mathrm{prox}}$ is an error-rate function on $[0, \infty)$ and
$\|\mathrm{prox}_{\psi / \tau}(v_h) - \mathrm{prox}_{\psi_h / \tau}(v_h)\|_U \le
\rho_{\mathrm{prox}}(h)$ for all $h > 0$ and $v_h \in U_h$. -/
def IsProxApproximation (U_h : ℝ → Submodule ℝ U) (ψ : U → EReal)
    (ψ_h : (h : ℝ) → U_h h → EReal) (τ : ℝ) (ρ_prox : ℝ → ℝ) : Prop :=
  IsErrorRate ρ_prox ∧
    ∀ h > 0, ∀ v_h : U_h h,
      ‖proxHilbert (erealScaleInv ψ τ) (v_h : U) -
        Subtype.val (proxHilbert (erealScaleInv (ψ_h h) τ) v_h)‖ ≤ ρ_prox h

/-- Definitional unfolding of `IsProxApproximation`. -/
theorem isProxApproximation_def (U_h : ℝ → Submodule ℝ U) (ψ : U → EReal)
    (ψ_h : (h : ℝ) → U_h h → EReal) (τ : ℝ) (ρ_prox : ℝ → ℝ) :
    IsProxApproximation U_h ψ ψ_h τ ρ_prox =
      (IsErrorRate ρ_prox ∧
        ∀ h > 0, ∀ v_h : U_h h,
          ‖proxHilbert (erealScaleInv ψ τ) (v_h : U) -
            Subtype.val (proxHilbert (erealScaleInv (ψ_h h) τ) v_h)‖ ≤ ρ_prox h) := by
  rfl

@[simp, grind =]
theorem isProxApproximation_iff {U_h : ℝ → Submodule ℝ U} {ψ : U → EReal}
    {ψ_h : (h : ℝ) → U_h h → EReal} {τ : ℝ} {ρ_prox : ℝ → ℝ} :
    IsProxApproximation U_h ψ ψ_h τ ρ_prox ↔
      IsErrorRate ρ_prox ∧
        ∀ h > 0, ∀ v_h : U_h h,
          ‖proxHilbert (erealScaleInv ψ τ) (v_h : U) -
            Subtype.val (proxHilbert (erealScaleInv (ψ_h h) τ) v_h)‖ ≤ ρ_prox h := by
  rfl

/-- Extract `IsErrorRate ρ_prox` from `IsProxApproximation`. -/
theorem IsProxApproximation.isErrorRate {U_h : ℝ → Submodule ℝ U} {ψ : U → EReal}
    {ψ_h : (h : ℝ) → U_h h → EReal} {τ : ℝ} {ρ_prox : ℝ → ℝ}
    (hProx : IsProxApproximation U_h ψ ψ_h τ ρ_prox) : IsErrorRate ρ_prox := hProx.1

/-- Extract $\|\mathrm{prox}_{\psi / \tau}(v_h) - \mathrm{prox}_{\psi_h / \tau}(v_h)\|_U \le
\rho_{\mathrm{prox}}(h)$ for $h > 0$ and $v_h \in U_h$. -/
theorem IsProxApproximation.norm_proxHilbert_sub_le {U_h : ℝ → Submodule ℝ U} {ψ : U → EReal}
    {ψ_h : (h : ℝ) → U_h h → EReal} {τ : ℝ} {ρ_prox : ℝ → ℝ}
    (hProx : IsProxApproximation U_h ψ ψ_h τ ρ_prox) {h : ℝ} (hh : 0 < h) (v_h : U_h h) :
    ‖proxHilbert (erealScaleInv ψ τ) (v_h : U) -
        Subtype.val (proxHilbert (erealScaleInv (ψ_h h) τ) v_h)‖ ≤ ρ_prox h :=
  hProx.2 h hh v_h

/-- Symmetric subtraction variant of `IsProxApproximation.norm_proxHilbert_sub_le`:
$\|\mathrm{prox}_{\psi_h / \tau}(v_h) - \mathrm{prox}_{\psi / \tau}(v_h)\|_U \le
\rho_{\mathrm{prox}}(h)$ for $h > 0$ and $v_h \in U_h$. -/
theorem IsProxApproximation.norm_coe_proxHilbert_sub_le {U_h : ℝ → Submodule ℝ U} {ψ : U → EReal}
    {ψ_h : (h : ℝ) → U_h h → EReal} {τ : ℝ} {ρ_prox : ℝ → ℝ}
    (hProx : IsProxApproximation U_h ψ ψ_h τ ρ_prox) {h : ℝ} (hh : 0 < h) (v_h : U_h h) :
    ‖Subtype.val (proxHilbert (erealScaleInv (ψ_h h) τ) v_h) -
        proxHilbert (erealScaleInv ψ τ) (v_h : U)‖ ≤ ρ_prox h := by
  rw [norm_sub_rev]
  exact hProx.norm_proxHilbert_sub_le hh v_h

end ProxApproximation

/-! ### 3. Subspace restriction under projection monotonicity and $\ell^2(\mathbb{N})$
counterexample -/

section SubspaceRestriction
variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]

omit [CompleteSpace U] in
/-- If $\psi : U \to \overline{\mathbb{R}}$ is proper, closed, and convex, $\psi_h = \psi$ on a
complete subspace $U_h \subseteq U$, and orthogonal projection onto $U_h$ does not increase $\psi$
($\psi(\Pi_h u) \le \psi(u)$ for all $u \in U$), then $\psi_h$ is proper, closed, and convex on
$U_h$. -/
theorem isProperClosedConvex_of_eq_of_starProjection_le
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {ψ : U → EReal} {ψ_h : (h : ℝ) → U_h h → EReal} {h : ℝ}
    (hψ : IsProperClosedConvex ψ)
    (heq : ∀ u_h : U_h h, ψ_h h u_h = ψ (u_h : U))
    (hproj : ∀ u : U, ψ ((U_h h).starProjection u) ≤ ψ u) :
    IsProperClosedConvex (ψ_h h) := by
  have hfun : ψ_h h = fun u_h : U_h h ↦ ψ (u_h : U) := funext heq
  obtain ⟨u₀, hu₀⟩ := hψ.nonempty_effectiveDom
  let u_h₀ : U_h h := (U_h h).orthogonalProjectionOnto u₀
  have hu_h₀ : ψ_h h u_h₀ ≠ ⊤ := by
    rw [heq u_h₀, Submodule.coe_orthogonalProjectionOnto_apply]
    exact ne_top_of_le_ne_top (mem_effectiveDom_iff.mp hu₀) (hproj u₀)
  have hprop : TauCeti.IsProper (ψ_h h) :=
    TauCeti.isProper_iff.mpr ⟨fun u_h ↦ heq u_h ▸ hψ.ne_bot (u_h : U), u_h₀, hu_h₀⟩
  have hlsc : LowerSemicontinuous (ψ_h h) := by
    rw [hfun]
    exact hψ.lowerSemicontinuous.comp continuous_subtype_val
  let L : U_h h × ℝ →ₗ[ℝ] U × ℝ := (U_h h).subtype.prodMap LinearMap.id
  have hepi : {p : U_h h × ℝ | ψ_h h p.1 ≤ p.2} = L ⁻¹' {q : U × ℝ | ψ q.1 ≤ q.2} := by
    ext ⟨u_h, r⟩
    simp [L, heq u_h]
  exact isProperClosedConvex_iff.mpr ⟨hprop, hlsc, hepi ▸ hψ.convex_epigraph.linear_preimage L⟩

/-- **Exact proximity-operator invariance under projection monotonicity**: if $\psi$ is proper,
closed, and convex, $\tau > 0$, $\psi_h = \psi$ on $U_h$, and $\psi(\Pi_h u) \le \psi(u)$ for all
$u \in U$, then $\mathrm{prox}_{\psi / \tau}(v_h) = \mathrm{prox}_{\psi_h / \tau}(v_h)$ in $U$ for
every $v_h \in U_h$. -/
theorem proxHilbert_coe_eq_of_starProjection_le
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {ψ : U → EReal} {ψ_h : (h : ℝ) → U_h h → EReal} {h τ : ℝ}
    (hψ : IsProperClosedConvex ψ) (hτ : 0 < τ)
    (heq : ∀ u_h : U_h h, ψ_h h u_h = ψ (u_h : U))
    (hproj : ∀ u : U, ψ ((U_h h).starProjection u) ≤ ψ u) (v_h : U_h h) :
    proxHilbert (erealScaleInv ψ τ) (v_h : U) =
      ((proxHilbert (erealScaleInv (ψ_h h) τ) v_h : U_h h) : U) := by
  have hψ_h : IsProperClosedConvex (ψ_h h) :=
    isProperClosedConvex_of_eq_of_starProjection_le hψ heq hproj
  set p : U := proxHilbert (erealScaleInv ψ τ) (v_h : U)
  set p_h : U_h h := (U_h h).orthogonalProjectionOnto p
  have hp_dom : p ∈ effectiveDom ψ :=
    proxHilbert_erealScaleInv_mem_effectiveDom hψ hτ (v_h : U)
  have hp_top : ψ p ≠ ⊤ := mem_effectiveDom_iff.mp hp_dom
  have hp_h_le : ψ (p_h : U) ≤ ψ p := by
    simpa only [p_h, Submodule.coe_orthogonalProjectionOnto_apply] using hproj p
  have hp_h_dom : (p_h : U) ∈ effectiveDom ψ :=
    mem_effectiveDom_iff.mpr (ne_top_of_le_ne_top hp_top hp_h_le)
  have hdiv_le : (ψ (p_h : U)).toReal / τ ≤ (ψ p).toReal / τ :=
    div_le_div_of_nonneg_right (EReal.toReal_le_toReal hp_h_le (hψ.ne_bot _) hp_top) hτ.le
  have hvi := inner_sub_proxHilbert_erealScaleInv_add_div_le hψ hτ (v_h : U) hp_h_dom
  have hinner_nonpos : ⟪(p_h : U) - p, (v_h : U) - p⟫_ℝ ≤ 0 := by linarith
  have horth : ⟪(p_h : U) - p, (v_h : U) - (p_h : U)⟫_ℝ = 0 := by
    have h0 := (U_h h).starProjection_inner_eq_zero p ((v_h : U) - (p_h : U))
      (by simpa only [Submodule.coe_sub] using (v_h - p_h).2)
    have hsub : (p_h : U) - p = -(p - (U_h h).starProjection p) := by
      simp [p_h, Submodule.coe_orthogonalProjectionOnto_apply]
    rw [hsub, inner_neg_left, h0, neg_zero]
  have hnorm_sq : ‖(p_h : U) - p‖ ^ 2 = ⟪(p_h : U) - p, (v_h : U) - p⟫_ℝ := by
    have hsplit : (v_h : U) - p = ((v_h : U) - (p_h : U)) + ((p_h : U) - p) := by abel
    rw [hsplit, inner_add_right, horth, zero_add, real_inner_self_eq_norm_sq]
  have hp_eq : (p_h : U) = p := by
    have hsq_le : ‖(p_h : U) - p‖ ^ 2 ≤ 0 := hnorm_sq.trans_le hinner_nonpos
    have hsq_zero : ‖(p_h : U) - p‖ ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))
  have hp_h_prox : p_h = proxHilbert (erealScaleInv (ψ_h h) τ) v_h := by
    rw [eq_proxHilbert_erealScaleInv_iff_mem_subdifferential hψ_h hτ]
    have hp_h_top : ψ_h h p_h ≠ ⊤ := by rwa [heq p_h, hp_eq]
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ (U_h h))
      hψ_h.ne_bot hp_h_top]
    intro z_h hz_h
    have hz_top : ψ (z_h : U) ≠ ⊤ := by rwa [← heq z_h]
    have hsub := smul_sub_proxHilbert_erealScaleInv_mem_subdifferential hψ hτ (v_h : U)
    have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ U) hsub hz_top
    rw [innerₗ_apply_apply, Submodule.coe_inner, Submodule.coe_smul_of_tower, Submodule.coe_sub,
      Submodule.coe_sub, heq p_h, heq z_h, hp_eq]
    simpa only [innerₗ_apply_apply] using hineq
  rw [← hp_eq, hp_h_prox]

/-- **Zero proximity-approximation error under subspace restriction and projection monotonicity**:
if $\psi$ is proper, closed, and convex, $\tau > 0$, $\psi_h = \psi$ on $U_h$ for all $h > 0$, and
$\psi(\Pi_h u) \le \psi(u)$ for all $h > 0$ and $u \in U$, then `IsProxApproximation` holds with
$\rho_{\mathrm{prox}} = 0$. -/
theorem isProxApproximation_zero_of_eq_of_starProjection_le
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {ψ : U → EReal} {ψ_h : (h : ℝ) → U_h h → EReal} {τ : ℝ}
    (hψ : IsProperClosedConvex ψ) (hτ : 0 < τ)
    (heq : ∀ h > 0, ∀ u_h : U_h h, ψ_h h u_h = ψ (u_h : U))
    (hproj : ∀ h > 0, ∀ u : U, ψ ((U_h h).starProjection u) ≤ ψ u) :
    IsProxApproximation U_h ψ ψ_h τ (fun _ ↦ 0) := by
  refine ⟨isErrorRate_zero, fun h hh v_h ↦ ?_⟩
  rw [proxHilbert_coe_eq_of_starProjection_le hψ hτ (heq h hh) (hproj h hh) v_h,
    sub_self, norm_zero]

/-- If $\mathrm{prox}_{\psi / \tau}(v_h) = \mathrm{prox}_{\psi_h / \tau}(v_h)$ in $U$ and
$\chi_{\mathrm{nor}}(\widehat{j}_h, \psi_h, \tau, v_h) = 0$, then with
$u_h = \mathrm{prox}_{\psi_h / \tau}(v_h)$ the continuous normal map-based criticality measure at
$v_h$ reduces to $\|\nabla \widehat{J}(u_h) - \nabla \widehat{j}_h(u_h)\|_U$. -/
theorem chiNor_eq_norm_gateauxGrad_sub_of_chiNor_disc_eq_zero
    {J : Y × U → ℝ} {S : U → Y} {ψ : U → EReal}
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {Y_h : ℝ → Submodule ℝ Y} {S_h : (h : ℝ) → U → Y_h h}
    {ψ_h : (h : ℝ) → U_h h → EReal} {h τ : ℝ} {v_h : U_h h}
    (hprox : proxHilbert (erealScaleInv ψ τ) (v_h : U) =
      ((proxHilbert (erealScaleInv (ψ_h h) τ) v_h : U_h h) : U))
    (hchi : chiNor (discSubspaceObj J U_h Y_h S_h h) (ψ_h h) τ v_h = 0) :
    chiNor (reducedObj J S) ψ τ (v_h : U) =
      ‖gateauxGrad (reducedObj J S)
          ((proxHilbert (erealScaleInv (ψ_h h) τ) v_h : U_h h) : U) -
        ((gateauxGrad (discSubspaceObj J U_h Y_h S_h h)
          (proxHilbert (erealScaleInv (ψ_h h) τ) v_h) : U_h h) : U)‖ := by
  rw [chiNor_discSubspaceObj_eq_ambient_norm, norm_eq_zero, add_eq_zero_iff_eq_neg] at hchi
  rw [chiNor_apply, hprox, hchi, neg_add_eq_sub]

/-- Corollary of `proxHilbert_coe_eq_of_starProjection_le` and
`chiNor_eq_norm_gateauxGrad_sub_of_chiNor_disc_eq_zero`: when $\psi$ is proper, closed, and convex,
$\tau > 0$, $\psi_h = \psi$ on $U_h$, $\psi(\Pi_h u) \le \psi(u)$ on $U$, and
$\chi_{\mathrm{nor}}(\widehat{j}_h, \psi_h, \tau, v_h) = 0$, the continuous normal map-based
criticality measure at $v_h$ equals $\|\nabla \widehat{J}(u_h) - \nabla \widehat{j}_h(u_h)\|_U$ at
$u_h = \mathrm{prox}_{\psi_h / \tau}(v_h)$. -/
theorem chiNor_eq_norm_gateauxGrad_sub_of_eq_of_starProjection_le
    {J : Y × U → ℝ} {S : U → Y} {ψ : U → EReal}
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {Y_h : ℝ → Submodule ℝ Y} {S_h : (h : ℝ) → U → Y_h h}
    {ψ_h : (h : ℝ) → U_h h → EReal} {h τ : ℝ} {v_h : U_h h}
    (hψ : IsProperClosedConvex ψ) (hτ : 0 < τ)
    (heq : ∀ u_h : U_h h, ψ_h h u_h = ψ (u_h : U))
    (hproj : ∀ u : U, ψ ((U_h h).starProjection u) ≤ ψ u)
    (hchi : chiNor (discSubspaceObj J U_h Y_h S_h h) (ψ_h h) τ v_h = 0) :
    chiNor (reducedObj J S) ψ τ (v_h : U) =
      ‖gateauxGrad (reducedObj J S)
          ((proxHilbert (erealScaleInv (ψ_h h) τ) v_h : U_h h) : U) -
        ((gateauxGrad (discSubspaceObj J U_h Y_h S_h h)
          (proxHilbert (erealScaleInv (ψ_h h) τ) v_h) : U_h h) : U)‖ :=
  chiNor_eq_norm_gateauxGrad_sub_of_chiNor_disc_eq_zero
    (proxHilbert_coe_eq_of_starProjection_le hψ hτ heq hproj v_h) hchi

end SubspaceRestriction

section LpProxCounterexample

/-- Oblique closed line segment $\{t (e_0 + e_1) \mid t \in [0, 1]\} \subset \ell^2(\mathbb{N})$
used in the subspace-restriction counterexample. -/
def lpObliqueSegment : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  (fun t : ℝ ↦ t • (lp.single 2 0 (1 : ℝ) + lp.single 2 1 (1 : ℝ))) '' Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `lpObliqueSegment`. -/
theorem lpObliqueSegment_def :
    lpObliqueSegment =
      (fun t : ℝ ↦ t • (lp.single 2 0 (1 : ℝ) + lp.single 2 1 (1 : ℝ))) '' Set.Icc (0 : ℝ) 1 := by
  rfl

private lemma surjective_inclusionInDoubleDual_lp_two :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := fun Φ ↦ by
  let U := lp (fun _ : ℕ ↦ ℝ) 2
  let D := InnerProductSpace.toDual ℝ U
  let φ : StrongDual ℝ U := Φ.comp D.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨D.symm φ, ContinuousLinearMap.ext fun f ↦ ?_⟩
  obtain ⟨y, rfl⟩ := D.surjective f
  exact InnerProductSpace.toDual_apply_apply.trans
    ((real_inner_comm (D.symm φ) y).trans InnerProductSpace.toDual_symm_apply)

/-- **Infinite-dimensional $\ell^2(\mathbb{N})$ counterexample to zero proximity error without
projection monotonicity**: on $U = \widehat{U} = \ell^2(\mathbb{N})$ with $U_h =
\mathrm{span}\{e_0\}$, oblique segment $H_0 = \{t(e_0 + e_1) \mid t \in [0, 1]\}$, $\psi =
\delta_{H_0}$, $\psi_h(u_h) = \psi(u_h)$, and linear objective $J(y, u) = -\langle e_0, u \rangle$,
`IsInfiniteDimOptProblem`, `IsDiscretizedOptProblem`, finite-dimensionality of every $U_h$,
`IsGelfandProjection`, `IsUniformlyBoundedGrad`, and $\psi_h = \psi$ on $U_h$ hold simultaneously,
and $v_h = e_0 \in U_h \cap W_U$ satisfies $\chi_{\mathrm{nor}}(\widehat{j}_1, \psi_1, 1, v_h) = 0$;
nevertheless `IsProxApproximation` with $\rho_{\mathrm{prox}} = 0$ fails and
$\chi_{\mathrm{nor}}(\widehat{J}, \psi, 1, v_h) > 0$ while
$\|\nabla \widehat{J}(\mathrm{prox}_\psi(v_h)) - \nabla \widehat{j}_1(u_h)\|_U = 0$ for every
$u_h \in U_h$. -/
theorem eq_on_lpSingleZeroSubmodule_not_isProxApproximation_zero :
    let U := lp (fun _ : ℕ ↦ ℝ) 2
    let e₀ : U := lp.single 2 0 (1 : ℝ)
    let J : U × U → ℝ := fun p ↦ -⟪e₀, p.2⟫_ℝ
    let S : U → U := fun _ ↦ 0
    let U_h : ℝ → Submodule ℝ U := fun _ ↦ lpSingleZeroSubmodule
    let S_h : (h : ℝ) → U → U_h h := fun _ _ ↦ 0
    let ψ : U → EReal := VariationalAnalysis.charIndicator lpObliqueSegment
    let ψ_h : (h : ℝ) → U_h h → EReal := fun _ u_h ↦ ψ (u_h : U)
    let v_h : U_h 1 :=
      ⟨e₀, by
        change e₀ ∈ lpSingleZeroSubmodule
        rw [lpSingleZeroSubmodule_def]; exact Submodule.subset_span rfl⟩
    IsInfiniteDimOptProblem Set.univ J S ψ ∧
      IsDiscretizedOptProblem Set.univ U_h U_h S_h ψ_h ∧
      (∀ h > 0, FiniteDimensional ℝ (U_h h)) ∧
      IsGelfandProjection U_h (ContinuousLinearMap.id ℝ U)
        (fun h : ℝ ↦ if h ≤ 0 then 0 else 1) ∧
      IsUniformlyBoundedGrad Set.univ (Metric.closedBall (0 : U) 2) J S ψ U_h U_h S_h ψ_h
        (ContinuousLinearMap.id ℝ U) 1 1 (fun _ ↦ 0) ∧
      (∀ h > 0, ∀ u_h : U_h h, ψ_h h u_h = ψ (u_h : U)) ∧
      (v_h : U) ∈ Metric.closedBall (0 : U) 2 ∧
      chiNor (discSubspaceObj J U_h U_h S_h 1) (ψ_h 1) 1 v_h = 0 ∧
      ¬ IsProxApproximation U_h ψ ψ_h 1 (fun _ ↦ 0) ∧
      0 < chiNor (reducedObj J S) ψ 1 (v_h : U) ∧
      ∀ u_h : U_h 1,
        ‖gateauxGrad (reducedObj J S) (proxHilbert (erealScaleInv ψ 1) (v_h : U)) -
          ((gateauxGrad (discSubspaceObj J U_h U_h S_h 1) u_h : U_h 1) : U)‖ = 0 := by
  intro U e₀ J S U_h S_h ψ ψ_h v_h
  let e₁ : U := lp.single 2 1 (1 : ℝ)
  let w₀ : U := e₀ + e₁
  have he₀_norm : ‖e₀‖ = 1 := by
    simpa only [norm_one] using lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) 0 (1 : ℝ)
  have he₁_norm : ‖e₁‖ = 1 := by
    simpa only [norm_one] using lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) 1 (1 : ℝ)
  have hw₀_norm_le : ‖w₀‖ ≤ 2 := by
    calc ‖e₀ + e₁‖ ≤ ‖e₀‖ + ‖e₁‖ := norm_add_le e₀ e₁
      _ = 2 := by rw [he₀_norm, he₁_norm]; norm_num
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : U ↦ (f : ℕ → ℝ) 0) h0
    simp [w₀, e₀, e₁] at hval
  have hH₀_ne : lpObliqueSegment.Nonempty :=
    ⟨0, 0, ⟨le_rfl, zero_le_one⟩, zero_smul ℝ w₀⟩
  have hH₀_closed : IsClosed lpObliqueSegment := by
    have hcomp : IsCompact lpObliqueSegment :=
      isCompact_Icc.image (continuous_id.smul continuous_const)
    exact hcomp.isClosed
  have hH₀_conv : Convex ℝ lpObliqueSegment := by
    let L : ℝ →ₗ[ℝ] U := LinearMap.toSpanSingleton ℝ U w₀
    exact (convex_Icc (0 : ℝ) 1).linear_image L
  have hψ : IsProperClosedConvex ψ :=
    isProperClosedConvex_charIndicator hH₀_ne hH₀_closed hH₀_conv
  have hψ_h_eq_zero : ∀ h : ℝ,
      ψ_h h = VariationalAnalysis.charIndicator {(0 : U_h h)} := fun h ↦ by
    ext u_h
    have hmem : (u_h : U) ∈ lpObliqueSegment ↔ u_h = 0 := by
      constructor
      · rintro ⟨t, -, ht_eq⟩
        have hu_span : (u_h : U) ∈ Submodule.span ℝ {lp.single 2 0 (1 : ℝ)} := by
          rw [← lpSingleZeroSubmodule_def]; exact u_h.2
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu_span
        have hcoord := congrArg (fun f : U ↦ (f : ℕ → ℝ) 1) (ht_eq.trans hc.symm)
        dsimp only [U] at hcoord
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          lp.single_apply] at hcoord
        norm_num at hcoord
        have ht0 : t = 0 := hcoord
        apply Subtype.ext
        rw [← ht_eq, ht0]
        simp
      · rintro rfl
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, zero_smul ℝ w₀⟩
    by_cases hu0 : u_h = 0
    · rw [VariationalAnalysis.charIndicator_of_mem (Set.mem_singleton_iff.mpr hu0)]
      exact VariationalAnalysis.charIndicator_of_mem (hmem.mpr hu0)
    · rw [VariationalAnalysis.charIndicator_of_notMem (Set.mem_singleton_iff.not.mpr hu0)]
      exact VariationalAnalysis.charIndicator_of_notMem (mt hmem.mp hu0)
  have hsep : TopologicalSpace.SeparableSpace U := by
    dsimp only [U]
    exact lp.separableSpace ENNReal.coe_ne_top
  have hJ_clm : J = fun p : U × U ↦ -(InnerProductSpace.toDual ℝ U e₀ p.2) := by
    ext p; simp [J]
  have hJ_diff : ContDiff ℝ 1 J := by
    rw [hJ_clm]
    exact ((InnerProductSpace.toDual ℝ U e₀).contDiff.comp contDiff_snd).neg
  have hTrue : IsInfiniteDimOptProblem Set.univ J S ψ :=
    isInfiniteDimOptProblem_iff.mpr
      ⟨inferInstance, hsep, hsep, hψ, hJ_diff, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hDisc : IsDiscretizedOptProblem Set.univ U_h U_h S_h ψ_h :=
    isDiscretizedOptProblem_of_completeSpace
      (fun h _ ↦ by
        rw [hψ_h_eq_zero h]
        exact isProperClosedConvex_charIndicator (Set.singleton_nonempty 0) isClosed_singleton
          (convex_singleton 0))
      (fun _ _ _ _ ↦ trivial) (fun _ _ ↦ contDiffOn_const)
  let ρ_Pi : ℝ → ℝ := fun h ↦ if h ≤ 0 then 0 else 1
  have hρ_Pi : IsErrorRate ρ_Pi := by
    refine IsErrorRate.of_monotoneOn (fun a _ b _ hab ↦ ?_) (ite_eq_left le_rfl)
    dsimp only [ρ_Pi]; split_ifs <;> linarith
  have hG : IsGelfandProjection U_h (ContinuousLinearMap.id ℝ U) ρ_Pi := by
    refine isGelfandProjection_iff.mpr ⟨inferInstance, surjective_inclusionInDoubleDual_lp_two,
      Function.injective_id, denseRange_id, hρ_Pi, fun v h hh ↦ ?_⟩
    rw [show ρ_Pi h = 1 from ite_eq_right (not_le.mpr hh), one_mul, ContinuousLinearMap.id_apply,
      norm_sub_rev, ← lpSingleZeroSubmodule.starProjection_orthogonal_val v]
    exact lpSingleZeroSubmoduleᗮ.norm_starProjection_apply_le v
  have hgrad_red : ∀ u : U, gateauxGrad (reducedObj J S) u = -e₀ := fun u ↦ by
    have hfun : reducedObj J S = fun z : U ↦ InnerProductSpace.toDual ℝ U (-e₀) z := by
      ext z; simp only [reducedObj_apply, J, InnerProductSpace.toDual_apply_apply, inner_neg_left]
    rw [hfun]
    exact gateauxGrad_eq_of_hasGradientAt
      (hasGradientAt_iff_hasFDerivAt.mpr (InnerProductSpace.toDual ℝ U (-e₀)).hasFDerivAt)
  have hgrad_amb_eq : ∀ h : ℝ, discAmbientObj J U_h S_h h = reducedObj J S := fun _ ↦ by
    ext u; simp only [discAmbientObj_apply, reducedObj_apply, J]
  have hgrad_sub : ∀ (h : ℝ) (u_h : U_h h),
      ((gateauxGrad (discSubspaceObj J U_h U_h S_h h) u_h : U_h h) : U) = -e₀ := fun h u_h ↦ by
    have he₀_uh : e₀ ∈ U_h h := by
      change e₀ ∈ lpSingleZeroSubmodule
      rw [lpSingleZeroSubmodule_def]; exact Submodule.subset_span rfl
    let e_sub : U_h h := ⟨-e₀, Submodule.neg_mem _ he₀_uh⟩
    have hfun : discSubspaceObj J U_h U_h S_h h =
        fun z_h : U_h h ↦ InnerProductSpace.toDual ℝ (U_h h) e_sub z_h := by
      ext z_h
      simp only [discSubspaceObj_apply, J, e_sub, InnerProductSpace.toDual_apply_apply,
        Submodule.coe_inner, inner_neg_left]
    have hg : gateauxGrad (discSubspaceObj J U_h U_h S_h h) u_h = e_sub := by
      rw [hfun]
      exact gateauxGrad_eq_of_hasGradientAt
        (hasGradientAt_iff_hasFDerivAt.mpr (InnerProductSpace.toDual ℝ (U_h h) e_sub).hasFDerivAt)
    rw [hg]
  have hdom_sub_ball : effectiveDom ψ ⊆ Metric.closedBall (0 : U) 2 := by
    rw [effectiveDom_charIndicator]
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖w₀‖ ≤ 1 * 2 := mul_le_mul ht.2 hw₀_norm_le (norm_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  have hUnif : IsUniformlyBoundedGrad Set.univ (Metric.closedBall (0 : U) 2) J S ψ
      U_h U_h S_h ψ_h (ContinuousLinearMap.id ℝ U) 1 1 (fun _ ↦ 0) := by
    refine isUniformlyBoundedGrad_iff.mpr
      ⟨Metric.isBounded_closedBall, subset_univ _, hdom_sub_ball, ?_, zero_lt_one, ?_,
        zero_lt_one, ?_, isErrorRate_zero, ?_⟩
    · intro h _ u_h hu_h
      rw [hψ_h_eq_zero h, effectiveDom_charIndicator, Set.mem_singleton_iff] at hu_h
      subst hu_h
      exact Metric.mem_closedBall_self (by norm_num)
    · intro u₁ _ u₂ _
      rw [hgrad_red u₁, hgrad_red u₂, sub_self, norm_zero]
      exact mul_nonneg zero_le_one (norm_nonneg _)
    · intro _ _ v_h' _
      exact ⟨-e₀, by simp [hgrad_red], by rw [norm_neg, he₀_norm]⟩
    · intro h _ _ _
      rw [hgrad_amb_eq h, sub_self, norm_zero]
  have hv_h_ball : (v_h : U) ∈ Metric.closedBall (0 : U) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact he₀_norm.trans_le (by norm_num)
  have hprox_disc : proxHilbert (erealScaleInv (ψ_h 1) 1) v_h = 0 := by
    symm
    rw [eq_proxHilbert_erealScaleInv_iff_mem_subdifferential
        (hDisc.isProperClosedConvex zero_lt_one) zero_lt_one,
      hψ_h_eq_zero 1, VariationalAnalysis.mem_subdifferential_charIndicator_iff]
    refine ⟨Set.mem_singleton 0, fun z hz ↦ ?_⟩
    simp [Set.mem_singleton_iff.mp hz]
  have hprox_true : proxHilbert (erealScaleInv ψ 1) (v_h : U) = (1 / 2 : ℝ) • w₀ := by
    symm
    rw [eq_proxHilbert_erealScaleInv_iff_mem_subdifferential hψ zero_lt_one,
      VariationalAnalysis.mem_subdifferential_charIndicator_iff]
    refine ⟨⟨1 / 2, by norm_num, rfl⟩, ?_⟩
    rintro _ ⟨t, -, rfl⟩
    rw [innerₗ_apply_apply]
    have hdiff : (v_h : U) - (1 / 2 : ℝ) • w₀ = (1 / 2 : ℝ) • (e₀ - e₁) := by
      dsimp only [v_h, w₀]; module
    have hseg : t • w₀ - (1 / 2 : ℝ) • w₀ = (t - 1 / 2) • w₀ := (sub_smul t (1 / 2) w₀).symm
    have horth : ⟪e₀ - e₁, w₀⟫_ℝ = 0 := by
      dsimp only [w₀]
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm e₁ e₀,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₀_norm, he₁_norm]
      ring
    rw [hdiff, hseg]
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm] at horth
    rw [horth]
    ring_nf
    exact le_rfl
  have hchi_disc : chiNor (discSubspaceObj J U_h U_h S_h 1) (ψ_h 1) 1 v_h = 0 := by
    rw [chiNor_discSubspaceObj_eq_ambient_norm, hprox_disc, hgrad_sub 1 0, Submodule.coe_zero,
      sub_zero, one_smul]
    simp [v_h]
  have hnot_prox : ¬ IsProxApproximation U_h ψ ψ_h 1 (fun _ ↦ 0) := by
    intro hProx
    have hle := hProx.norm_proxHilbert_sub_le zero_lt_one v_h
    rw [hprox_true, hprox_disc, Submodule.coe_zero, sub_zero, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hle
    have hpos : 0 < (1 / 2 : ℝ) * ‖w₀‖ :=
      mul_pos (by norm_num) (norm_pos_iff.mpr hw₀_ne)
    linarith
  have hchi_true_pos : 0 < chiNor (reducedObj J S) ψ 1 (v_h : U) := by
    rw [chiNor_apply, hprox_true, hgrad_red]
    have hvec : (1 : ℝ) • ((v_h : U) - (1 / 2 : ℝ) • w₀) + -e₀ = -((1 / 2 : ℝ) • w₀) := by
      dsimp only [v_h]; module
    rw [hvec, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_pos (by norm_num) (norm_pos_iff.mpr hw₀_ne)
  refine ⟨hTrue, ⟨hDisc, ⟨fun _ _ ↦ inferInstance, ⟨hG, ⟨hUnif, ⟨fun _ _ _ ↦ rfl,
    ⟨hv_h_ball, ⟨hchi_disc, ⟨hnot_prox, ⟨hchi_true_pos, fun u_h ↦ ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rw [hgrad_red, hgrad_sub 1 u_h, sub_self, norm_zero]

/-- Existential summary on $\ell^2(\mathbb{N})$ showing that $\psi_h = \psi$ on $U_h$ together with
every standing composite, discretization, Gelfand, and uniform gradient hypothesis neither implies
`IsProxApproximation` with $\rho_{\mathrm{prox}} = 0$ nor reduces $\chi_{\mathrm{nor}}(v_h; \tau)$
to $\|\nabla \widehat{J}(\mathrm{prox}_{\psi / \tau}(v_h)) - \nabla \widehat{j}_h(u_h)\|_U$ when
$\chi_{\mathrm{nor}}(\widehat{j}_h, \psi_h, \tau, v_h) = 0$. -/
theorem exists_eq_on_subspace_not_isProxApproximation_zero :
    ∃ (V_U W_U : Set (lp (fun _ : ℕ ↦ ℝ) 2))
      (J : lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2 → ℝ)
      (S : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2)
      (ψ : lp (fun _ : ℕ ↦ ℝ) 2 → EReal)
      (U_h : ℝ → Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (_ : ∀ h, CompleteSpace (U_h h))
      (S_h : (h : ℝ) → lp (fun _ : ℕ ↦ ℝ) 2 → U_h h)
      (ψ_h : (h : ℝ) → U_h h → EReal)
      (ι : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (ρ_Pi : ℝ → ℝ) (v_h : U_h 1),
      IsInfiniteDimOptProblem V_U J S ψ ∧
        IsDiscretizedOptProblem V_U U_h U_h S_h ψ_h ∧
        (∀ h > 0, FiniteDimensional ℝ (U_h h)) ∧
        IsGelfandProjection U_h ι ρ_Pi ∧
        IsUniformlyBoundedGrad V_U W_U J S ψ U_h U_h S_h ψ_h ι 1 1 (fun _ ↦ 0) ∧
        (∀ h > 0, ∀ u_h : U_h h, ψ_h h u_h = ψ (u_h : lp (fun _ : ℕ ↦ ℝ) 2)) ∧
        (v_h : lp (fun _ : ℕ ↦ ℝ) 2) ∈ W_U ∧
        chiNor (discSubspaceObj J U_h U_h S_h 1) (ψ_h 1) 1 v_h = 0 ∧
        ¬ IsProxApproximation U_h ψ ψ_h 1 (fun _ ↦ 0) ∧
        chiNor (reducedObj J S) ψ 1 (v_h : lp (fun _ : ℕ ↦ ℝ) 2) ≠
          ‖gateauxGrad (reducedObj J S)
              (proxHilbert (erealScaleInv ψ 1) (v_h : lp (fun _ : ℕ ↦ ℝ) 2)) -
            ((gateauxGrad (discSubspaceObj J U_h U_h S_h 1)
              (proxHilbert (erealScaleInv (ψ_h 1) 1) v_h) : U_h 1) :
                lp (fun _ : ℕ ↦ ℝ) 2)‖ := by
  obtain ⟨hTrue, hDisc, hFin, hG, hUnif, heq, hv_h, hchi0, hnotProx, hpos, hgrad0⟩ :=
    eq_on_lpSingleZeroSubmodule_not_isProxApproximation_zero
  refine ⟨_, _, _, _, _, _, fun _ ↦ inferInstance, _, _, _, _, _,
    hTrue, hDisc, hFin, hG, hUnif, heq, hv_h, hchi0, hnotProx, ?_⟩
  rw [hgrad0]
  exact hpos.ne'

end LpProxCounterexample

/-! ### 4. Normal map-based discretization error estimates -/

section NormalMapErrorEstimates
variable {U Y UHat : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup UHat] [NormedSpace ℝ UHat]

/-- **Basic five-term normal map decomposition** (ambient-norm form): under
`IsInfiniteDimOptProblem` and `IsDiscretizedOptProblem`, for $\tau > 0$, $h > 0$, and $v_h \in U_h$,
with $u_h = \mathrm{prox}_{\psi_h / \tau}(v_h)$ and $\bar u_h = \mathrm{prox}_{\psi / \tau}(v_h)$,
the ambient normal-map residual $\|\tau(v_h - \bar u_h) + \nabla \widehat{J}(\bar u_h)\|_U$ is
bounded by the discrete normal-map residual plus proximity, Lipschitz-gradient, state-gradient, and
projection-gradient discrepancies. -/
theorem norm_normalMap_le_basic_estimate
    {V_U : Set U} {J : Y × U → ℝ} {S : U → Y} {ψ : U → EReal}
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {Y_h : ℝ → Submodule ℝ Y} {S_h : (h : ℝ) → U → Y_h h}
    {ψ_h : (h : ℝ) → U_h h → EReal} {τ h : ℝ}
    (hTrue : IsInfiniteDimOptProblem V_U J S ψ)
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h)
    (hτ : 0 < τ) (hh : 0 < h) (v_h : U_h h) :
    let u_h := proxHilbert (erealScaleInv (ψ_h h) τ) v_h
    let uBar_h := proxHilbert (erealScaleInv ψ τ) (v_h : U)
    ‖τ • ((v_h : U) - uBar_h) + gateauxGrad (reducedObj J S) uBar_h‖ ≤
      ‖τ • ((v_h : U) - (u_h : U)) +
          ((gateauxGrad (discSubspaceObj J U_h Y_h S_h h) u_h : U_h h) : U)‖ +
        τ * ‖uBar_h - (u_h : U)‖ +
        ‖gateauxGrad (reducedObj J S) uBar_h - gateauxGrad (reducedObj J S) (u_h : U)‖ +
        ‖gateauxGrad (discAmbientObj J Y_h S_h h) (u_h : U) -
          gateauxGrad (reducedObj J S) (u_h : U)‖ +
        ‖gateauxGrad (reducedObj J S) (u_h : U) -
          (U_h h).starProjection (gateauxGrad (reducedObj J S) (u_h : U))‖ := by
  intro u_h uBar_h
  have hu_h_dom : u_h ∈ effectiveDom (ψ_h h) :=
    proxHilbert_erealScaleInv_mem_effectiveDom (hDisc.isProperClosedConvex hh) hτ v_h
  have hu_h_V : (u_h : U) ∈ V_U := hDisc.coe_mem_V_U_of_mem_effectiveDom hh hu_h_dom
  let r_disc : U := τ • ((v_h : U) - (u_h : U)) +
    ((gateauxGrad (discSubspaceObj J U_h Y_h S_h h) u_h : U_h h) : U)
  let e_prox : U := τ • ((u_h : U) - uBar_h)
  let e_lip : U := gateauxGrad (reducedObj J S) uBar_h - gateauxGrad (reducedObj J S) (u_h : U)
  let e_state : U := (U_h h).starProjection (gateauxGrad (reducedObj J S) (u_h : U)) -
    ((gateauxGrad (discSubspaceObj J U_h Y_h S_h h) u_h : U_h h) : U)
  let e_proj : U := gateauxGrad (reducedObj J S) (u_h : U) -
    (U_h h).starProjection (gateauxGrad (reducedObj J S) (u_h : U))
  have hdecomp : τ • ((v_h : U) - uBar_h) + gateauxGrad (reducedObj J S) uBar_h =
      r_disc + e_prox + e_lip + e_state + e_proj := by
    dsimp only [r_disc, e_prox, e_lip, e_state, e_proj]
    module
  have hnorm_sum : ‖r_disc + e_prox + e_lip + e_state + e_proj‖ ≤
      ‖r_disc‖ + ‖e_prox‖ + ‖e_lip‖ + ‖e_state‖ + ‖e_proj‖ := by
    calc ‖r_disc + e_prox + e_lip + e_state + e_proj‖
        ≤ ‖r_disc + e_prox + e_lip + e_state‖ + ‖e_proj‖ := norm_add_le _ _
      _ ≤ ‖r_disc + e_prox + e_lip‖ + ‖e_state‖ + ‖e_proj‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖r_disc + e_prox‖ + ‖e_lip‖ + ‖e_state‖ + ‖e_proj‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖r_disc‖ + ‖e_prox‖ + ‖e_lip‖ + ‖e_state‖ + ‖e_proj‖ := by gcongr; exact norm_add_le _ _
  have hnorm_prox : ‖e_prox‖ = τ * ‖uBar_h - (u_h : U)‖ := by
    dsimp only [e_prox]
    rw [norm_smul, Real.norm_of_nonneg hτ.le, norm_sub_rev]
  have hnorm_state : ‖e_state‖ ≤
      ‖gateauxGrad (discAmbientObj J Y_h S_h h) (u_h : U) -
        gateauxGrad (reducedObj J S) (u_h : U)‖ := by
    dsimp only [e_state]
    rw [norm_sub_rev]
    exact norm_coe_gateauxGrad_discSubspaceObj_sub_starProjection_le hTrue hDisc hh hu_h_V
  rw [hdecomp]
  linarith [hnorm_sum, hnorm_prox, hnorm_state]

/-- **Basic five-term normal map decomposition** (`chiNor` form): under `IsInfiniteDimOptProblem`
and `IsDiscretizedOptProblem`, for $\tau > 0$, $h > 0$, and $v_h \in U_h$, with
$u_h = \mathrm{prox}_{\psi_h / \tau}(v_h)$ and $\bar u_h = \mathrm{prox}_{\psi / \tau}(v_h)$,
$\chi_{\mathrm{nor}}(\widehat{J}, \psi, \tau, v_h)$ is bounded by
$\chi_{\mathrm{nor}}(\widehat{j}_h, \psi_h, \tau, v_h)$ plus proximity, Lipschitz-gradient,
state-gradient, and projection-gradient discrepancies. -/
theorem chiNor_le_basic_estimate
    {V_U : Set U} {J : Y × U → ℝ} {S : U → Y} {ψ : U → EReal}
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {Y_h : ℝ → Submodule ℝ Y} {S_h : (h : ℝ) → U → Y_h h}
    {ψ_h : (h : ℝ) → U_h h → EReal} {τ h : ℝ}
    (hTrue : IsInfiniteDimOptProblem V_U J S ψ)
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h)
    (hτ : 0 < τ) (hh : 0 < h) (v_h : U_h h) :
    let u_h := proxHilbert (erealScaleInv (ψ_h h) τ) v_h
    let uBar_h := proxHilbert (erealScaleInv ψ τ) (v_h : U)
    chiNor (reducedObj J S) ψ τ (v_h : U) ≤
      chiNor (discSubspaceObj J U_h Y_h S_h h) (ψ_h h) τ v_h +
        τ * ‖uBar_h - (u_h : U)‖ +
        ‖gateauxGrad (reducedObj J S) uBar_h - gateauxGrad (reducedObj J S) (u_h : U)‖ +
        ‖gateauxGrad (discAmbientObj J Y_h S_h h) (u_h : U) -
          gateauxGrad (reducedObj J S) (u_h : U)‖ +
        ‖gateauxGrad (reducedObj J S) (u_h : U) -
          (U_h h).starProjection (gateauxGrad (reducedObj J S) (u_h : U))‖ := by
  intro u_h uBar_h
  rw [chiNor_apply, chiNor_discSubspaceObj_eq_ambient_norm]
  exact norm_normalMap_le_basic_estimate hTrue hDisc hτ hh v_h

/-- **Normal map-based discretization error estimate**: for $\tau > 0$ under
`IsInfiniteDimOptProblem`, `IsDiscretizedOptProblem`, `IsGelfandProjection`,
`IsProxApproximation`, and `IsUniformlyBoundedGrad`, for all $h > 0$ and $\bar v_h \in U_h$,
$\chi_{\mathrm{nor}}(\widehat{J}, \psi, \tau, \bar v_h) \le
\chi_{\mathrm{nor}}(\widehat{j}_h, \psi_h, \tau, \bar v_h) +
(\tau + L_{\nabla \widehat{J}}) \rho_{\mathrm{prox}}(h) + \rho_{\nabla \widehat{J}}(h) +
\rho_\Pi(h) \ell_{\nabla \widehat{J}}$. -/
theorem chiNor_le_of_isProxApproximation
    {V_U W_U : Set U} {J : Y × U → ℝ} {S : U → Y} {ψ : U → EReal}
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {Y_h : ℝ → Submodule ℝ Y} {S_h : (h : ℝ) → U → Y_h h}
    {ψ_h : (h : ℝ) → U_h h → EReal} {ι : UHat →L[ℝ] U}
    {τ L_gradJ ℓ_gradJ : ℝ} {ρ_Pi ρ_prox ρ_gradJ : ℝ → ℝ} {h : ℝ}
    (hτ : 0 < τ)
    (hTrue : IsInfiniteDimOptProblem V_U J S ψ)
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h)
    (hGelfand : IsGelfandProjection U_h ι ρ_Pi)
    (hProx : IsProxApproximation U_h ψ ψ_h τ ρ_prox)
    (hUnif : IsUniformlyBoundedGrad V_U W_U J S ψ U_h Y_h S_h ψ_h ι L_gradJ ℓ_gradJ ρ_gradJ)
    (hh : 0 < h) (vBar_h : U_h h) :
    chiNor (reducedObj J S) ψ τ (vBar_h : U) ≤
      chiNor (discSubspaceObj J U_h Y_h S_h h) (ψ_h h) τ vBar_h +
        (τ + L_gradJ) * ρ_prox h + ρ_gradJ h + ρ_Pi h * ℓ_gradJ := by
  set u_h := proxHilbert (erealScaleInv (ψ_h h) τ) vBar_h
  set uBar_h := proxHilbert (erealScaleInv ψ τ) (vBar_h : U)
  have huBar_W : uBar_h ∈ W_U :=
    hUnif.effectiveDom_subset_W_U
      (proxHilbert_erealScaleInv_mem_effectiveDom hTrue.isProperClosedConvex hτ (vBar_h : U))
  have hu_W : (u_h : U) ∈ W_U :=
    hUnif.coe_mem_W_U_of_mem_effectiveDom hh
      (proxHilbert_erealScaleInv_mem_effectiveDom (hDisc.isProperClosedConvex hh) hτ vBar_h)
  have hbasic := chiNor_le_basic_estimate hTrue hDisc hτ hh vBar_h
  have hprox_le : ‖uBar_h - (u_h : U)‖ ≤ ρ_prox h := hProx.norm_proxHilbert_sub_le hh vBar_h
  have hτ_prox : τ * ‖uBar_h - (u_h : U)‖ ≤ τ * ρ_prox h :=
    mul_le_mul_of_nonneg_left hprox_le hτ.le
  have hlip : ‖gateauxGrad (reducedObj J S) uBar_h - gateauxGrad (reducedObj J S) (u_h : U)‖ ≤
      L_gradJ * ρ_prox h :=
    (hUnif.norm_gateauxGrad_reducedObj_sub_le huBar_W hu_W).trans
      (mul_le_mul_of_nonneg_left hprox_le hUnif.L_gradJ_pos.le)
  have hstate : ‖gateauxGrad (discAmbientObj J Y_h S_h h) (u_h : U) -
      gateauxGrad (reducedObj J S) (u_h : U)‖ ≤ ρ_gradJ h :=
    hUnif.norm_gateauxGrad_discAmbientObj_sub_le hh hu_W
  have hproj : ‖gateauxGrad (reducedObj J S) (u_h : U) -
      (U_h h).starProjection (gateauxGrad (reducedObj J S) (u_h : U))‖ ≤ ρ_Pi h * ℓ_gradJ :=
    norm_gateauxGrad_sub_starProjection_le hGelfand hUnif hh hu_W
  linarith

end NormalMapErrorEstimates

/-! ### 5. Canonical criticality measure-based discretization error estimates -/

section DiscreteCanonicalMeasure
variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]

/-- Ambient-norm representation of the discrete canonical criticality measure on $U_h$:
$\chi_{\mathrm{can}}(\widehat{j}_h, \psi_h, \tau, u_h) =
\|u_h - \mathrm{prox}_{\psi_h / \tau}(u_h - (1 / \tau) \nabla \widehat{j}_h(u_h))\|_U$. -/
theorem chiCan_discSubspaceObj_eq_ambient_norm
    (J : Y × U → ℝ) (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)]
    (Y_h : ℝ → Submodule ℝ Y) (S_h : (h : ℝ) → U → Y_h h) (ψ_h : (h : ℝ) → U_h h → EReal)
    (h τ : ℝ) (u_h : U_h h) :
    chiCan (discSubspaceObj J U_h Y_h S_h h) (ψ_h h) τ u_h =
      ‖(u_h : U) -
        ((proxHilbert (erealScaleInv (ψ_h h) τ)
          (u_h - (1 / τ) • gateauxGrad (discSubspaceObj J U_h Y_h S_h h) u_h) : U_h h) : U)‖ := by
  rw [chiCan_apply, ← Submodule.norm_coe, Submodule.coe_sub]

end DiscreteCanonicalMeasure

section CanonicalErrorEstimates
variable {U Y UHat : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup UHat] [NormedSpace ℝ UHat]

/-- **Postprocessed canonical criticality measure bound**: for $\tau > 0$ and $\bar v_h \in U_h$,
the postprocessed control $\bar u_h = \mathrm{prox}_{\psi / \tau}(\bar v_h)$ satisfies
$\chi_{\mathrm{can}}(\widehat{J}, \psi, \tau, \bar u_h) \le (1 / \tau) \bigl(
\chi_{\mathrm{nor}}(\widehat{j}_h, \psi_h, \tau, \bar v_h) + (\tau + L_{\nabla \widehat{J}})
\rho_{\mathrm{prox}}(h) + \rho_{\nabla \widehat{J}}(h) + \rho_\Pi(h) \ell_{\nabla \widehat{J}}
\bigr)$ for every $h > 0$. -/
theorem chiCan_proxHilbert_le_of_isProxApproximation
    {V_U W_U : Set U} {J : Y × U → ℝ} {S : U → Y} {ψ : U → EReal}
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {Y_h : ℝ → Submodule ℝ Y} {S_h : (h : ℝ) → U → Y_h h}
    {ψ_h : (h : ℝ) → U_h h → EReal} {ι : UHat →L[ℝ] U}
    {τ L_gradJ ℓ_gradJ : ℝ} {ρ_Pi ρ_prox ρ_gradJ : ℝ → ℝ} {h : ℝ}
    (hτ : 0 < τ)
    (hTrue : IsInfiniteDimOptProblem V_U J S ψ)
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h)
    (hGelfand : IsGelfandProjection U_h ι ρ_Pi)
    (hProx : IsProxApproximation U_h ψ ψ_h τ ρ_prox)
    (hUnif : IsUniformlyBoundedGrad V_U W_U J S ψ U_h Y_h S_h ψ_h ι L_gradJ ℓ_gradJ ρ_gradJ)
    (hh : 0 < h) (vBar_h : U_h h) :
    chiCan (reducedObj J S) ψ τ (proxHilbert (erealScaleInv ψ τ) (vBar_h : U)) ≤
      (1 / τ) * (chiNor (discSubspaceObj J U_h Y_h S_h h) (ψ_h h) τ vBar_h +
        (τ + L_gradJ) * ρ_prox h + ρ_gradJ h + ρ_Pi h * ℓ_gradJ) :=
  (chiCan_proxHilbert_le_div_chiNor hTrue.isCompositePrelim hτ (vBar_h : U)).trans
    (mul_le_mul_of_nonneg_left
      (chiNor_le_of_isProxApproximation hτ hTrue hDisc hGelfand hProx hUnif hh vBar_h)
      (one_div_nonneg.mpr hτ.le))

/-- **Canonical criticality measure-based discretization error estimate**: for $\tau > 0$ under
`IsInfiniteDimOptProblem`, `IsDiscretizedOptProblem`, `IsGelfandProjection`,
`IsProxApproximation`, and `IsUniformlyBoundedGrad`, for all $h > 0$ and $u_h \in W_U \cap U_h$,
$\chi_{\mathrm{can}}(\widehat{J}, \psi, \tau, u_h) \le
\chi_{\mathrm{can}}(\widehat{j}_h, \psi_h, \tau, u_h) + (1 / \tau) \rho_{\nabla \widehat{J}}(h) +
\rho_{\mathrm{prox}}(h) + (1 / \tau) (\rho_\Pi(h) \ell_{\nabla \widehat{J}})$. -/
theorem chiCan_le_of_isProxApproximation
    {V_U W_U : Set U} {J : Y × U → ℝ} {S : U → Y} {ψ : U → EReal}
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {Y_h : ℝ → Submodule ℝ Y} {S_h : (h : ℝ) → U → Y_h h}
    {ψ_h : (h : ℝ) → U_h h → EReal} {ι : UHat →L[ℝ] U}
    {τ L_gradJ ℓ_gradJ : ℝ} {ρ_Pi ρ_prox ρ_gradJ : ℝ → ℝ} {h : ℝ}
    (hτ : 0 < τ)
    (hTrue : IsInfiniteDimOptProblem V_U J S ψ)
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h)
    (hGelfand : IsGelfandProjection U_h ι ρ_Pi)
    (hProx : IsProxApproximation U_h ψ ψ_h τ ρ_prox)
    (hUnif : IsUniformlyBoundedGrad V_U W_U J S ψ U_h Y_h S_h ψ_h ι L_gradJ ℓ_gradJ ρ_gradJ)
    (hh : 0 < h) {u_h : U_h h} (hu_h : (u_h : U) ∈ W_U) :
    chiCan (reducedObj J S) ψ τ (u_h : U) ≤
      chiCan (discSubspaceObj J U_h Y_h S_h h) (ψ_h h) τ u_h +
        (1 / τ) * ρ_gradJ h + ρ_prox h + (1 / τ) * (ρ_Pi h * ℓ_gradJ) := by
  let g_true : U := gateauxGrad (reducedObj J S) (u_h : U)
  let g_sub : U_h h := gateauxGrad (discSubspaceObj J U_h Y_h S_h h) u_h
  let g_proj_sub : U_h h := (U_h h).orthogonalProjectionOnto g_true
  let w_sub : U_h h := u_h - (1 / τ) • g_sub
  let w_proj : U_h h := u_h - (1 / τ) • g_proj_sub
  let w_true : U := (u_h : U) - (1 / τ) • g_true
  let p₁ : U := ((proxHilbert (erealScaleInv (ψ_h h) τ) w_sub : U_h h) : U)
  let p₂ : U := ((proxHilbert (erealScaleInv (ψ_h h) τ) w_proj : U_h h) : U)
  let p₃ : U := proxHilbert (erealScaleInv ψ τ) (w_proj : U)
  let p₄ : U := proxHilbert (erealScaleInv ψ τ) w_true
  have hdecomp : (u_h : U) - p₄ = ((u_h : U) - p₁) + (p₁ - p₂) + (p₂ - p₃) + (p₃ - p₄) := by
    abel
  have htri : ‖(u_h : U) - p₄‖ ≤ ‖(u_h : U) - p₁‖ + ‖p₁ - p₂‖ + ‖p₂ - p₃‖ + ‖p₃ - p₄‖ := by
    rw [hdecomp]
    calc ‖((u_h : U) - p₁) + (p₁ - p₂) + (p₂ - p₃) + (p₃ - p₄)‖
        ≤ ‖((u_h : U) - p₁) + (p₁ - p₂) + (p₂ - p₃)‖ + ‖p₃ - p₄‖ := norm_add_le _ _
      _ ≤ ‖((u_h : U) - p₁) + (p₁ - p₂)‖ + ‖p₂ - p₃‖ + ‖p₃ - p₄‖ := by
        gcongr; exact norm_add_le _ _
      _ ≤ ‖(u_h : U) - p₁‖ + ‖p₁ - p₂‖ + ‖p₂ - p₃‖ + ‖p₃ - p₄‖ := by
        gcongr; exact norm_add_le _ _
  have h1 : ‖(u_h : U) - p₁‖ = chiCan (discSubspaceObj J U_h Y_h S_h h) (ψ_h h) τ u_h :=
    (chiCan_discSubspaceObj_eq_ambient_norm J U_h Y_h S_h ψ_h h τ u_h).symm
  have h2 : ‖p₁ - p₂‖ ≤ (1 / τ) * ρ_gradJ h := by
    have hnonexp : ‖p₁ - p₂‖ ≤ ‖w_sub - w_proj‖ := by
      dsimp only [p₁, p₂]
      rw [← Submodule.coe_sub, Submodule.norm_coe]
      exact norm_proxHilbert_erealScaleInv_sub_le (hDisc.isProperClosedConvex hh) hτ w_sub w_proj
    have hw_diff : ((w_sub - w_proj : U_h h) : U) =
        -(1 / τ) • ((g_sub : U) - (U_h h).starProjection g_true) := by
      dsimp only [w_sub, w_proj, g_proj_sub]
      simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower,
        Submodule.coe_orthogonalProjectionOnto_apply]
      module
    have hw_norm : ‖w_sub - w_proj‖ =
        (1 / τ) * ‖(g_sub : U) - (U_h h).starProjection g_true‖ := by
      rw [← Submodule.norm_coe, hw_diff, neg_smul, norm_neg, norm_smul,
        Real.norm_of_nonneg (one_div_nonneg.mpr hτ.le)]
    have hgrad_le : ‖(g_sub : U) - (U_h h).starProjection g_true‖ ≤ ρ_gradJ h :=
      (norm_coe_gateauxGrad_discSubspaceObj_sub_starProjection_le hTrue hDisc hh
        (hUnif.W_U_subset_V_U hu_h)).trans
        (hUnif.norm_gateauxGrad_discAmbientObj_sub_le hh hu_h)
    exact hnonexp.trans (hw_norm.trans_le (mul_le_mul_of_nonneg_left hgrad_le
      (one_div_nonneg.mpr hτ.le)))
  have h3 : ‖p₂ - p₃‖ ≤ ρ_prox h := hProx.norm_coe_proxHilbert_sub_le hh w_proj
  have h4 : ‖p₃ - p₄‖ ≤ (1 / τ) * (ρ_Pi h * ℓ_gradJ) := by
    have hnonexp : ‖p₃ - p₄‖ ≤ ‖(w_proj : U) - w_true‖ :=
      norm_proxHilbert_erealScaleInv_sub_le hTrue.isProperClosedConvex hτ (w_proj : U) w_true
    have hw_diff : (w_proj : U) - w_true =
        (1 / τ) • (g_true - (U_h h).starProjection g_true) := by
      dsimp only [w_proj, w_true, g_proj_sub]
      simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower,
        Submodule.coe_orthogonalProjectionOnto_apply]
      module
    have hw_norm : ‖(w_proj : U) - w_true‖ =
        (1 / τ) * ‖g_true - (U_h h).starProjection g_true‖ := by
      rw [hw_diff, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hτ.le)]
    have hproj_le : ‖g_true - (U_h h).starProjection g_true‖ ≤ ρ_Pi h * ℓ_gradJ :=
      norm_gateauxGrad_sub_starProjection_le hGelfand hUnif hh hu_h
    exact hnonexp.trans (hw_norm.trans_le (mul_le_mul_of_nonneg_left hproj_le
      (one_div_nonneg.mpr hτ.le)))
  rw [chiCan_apply]
  exact htri.trans (by linarith [h1, h2, h3, h4])

/-- Difference-form corollary of `chiCan_le_of_isProxApproximation`: for $\tau > 0$, $h > 0$, and
$u_h \in W_U \cap U_h$, $\chi_{\mathrm{can}}(\widehat{J}, \psi, \tau, u_h) -
\chi_{\mathrm{can}}(\widehat{j}_h, \psi_h, \tau, u_h) \le (1 / \tau) \rho_{\nabla \widehat{J}}(h) +
\rho_{\mathrm{prox}}(h) + (1 / \tau) (\rho_\Pi(h) \ell_{\nabla \widehat{J}})$. -/
theorem chiCan_sub_chiCan_disc_le_of_isProxApproximation
    {V_U W_U : Set U} {J : Y × U → ℝ} {S : U → Y} {ψ : U → EReal}
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {Y_h : ℝ → Submodule ℝ Y} {S_h : (h : ℝ) → U → Y_h h}
    {ψ_h : (h : ℝ) → U_h h → EReal} {ι : UHat →L[ℝ] U}
    {τ L_gradJ ℓ_gradJ : ℝ} {ρ_Pi ρ_prox ρ_gradJ : ℝ → ℝ} {h : ℝ}
    (hτ : 0 < τ)
    (hTrue : IsInfiniteDimOptProblem V_U J S ψ)
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h)
    (hGelfand : IsGelfandProjection U_h ι ρ_Pi)
    (hProx : IsProxApproximation U_h ψ ψ_h τ ρ_prox)
    (hUnif : IsUniformlyBoundedGrad V_U W_U J S ψ U_h Y_h S_h ψ_h ι L_gradJ ℓ_gradJ ρ_gradJ)
    (hh : 0 < h) {u_h : U_h h} (hu_h : (u_h : U) ∈ W_U) :
    chiCan (reducedObj J S) ψ τ (u_h : U) -
        chiCan (discSubspaceObj J U_h Y_h S_h h) (ψ_h h) τ u_h ≤
      (1 / τ) * ρ_gradJ h + ρ_prox h + (1 / τ) * (ρ_Pi h * ℓ_gradJ) := by
  linarith [chiCan_le_of_isProxApproximation hτ hTrue hDisc hGelfand hProx hUnif hh hu_h]

end CanonicalErrorEstimates

end Papers.arxiv_2402_15948

end
