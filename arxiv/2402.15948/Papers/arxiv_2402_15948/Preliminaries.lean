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

public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

import PaperLib.Optimization.VariationalAnalysis.ProximalRescaling
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Hilbert-Space Composite Optimization Preliminaries and Criticality Measures

This module formalizes Hilbert-space variational preliminaries and three composite criticality
measures for nonsmooth composite optimization.

For a composite minimization problem $\min_{u \in H} f(u) + \psi(u)$ on a real Hilbert space $H$,
where $\psi : H \to (-\infty, \infty]$ is proper, closed (lower semicontinuous), and convex and
$f$ is Gâteaux differentiable on an open set $V_H \supseteq \mathrm{dom}(\psi)$, we develop:

1. **Effective domains and proper closed convex functionals**: `effectiveDom` and
   `IsProperClosedConvex`, together with nonemptiness and convexity of the effective
   domain.
2. **Hilbert proximity operators, positive scaling $\psi / \tau$, and metric projections**:
   `proxHilbert`, `erealScaleInv`, and `projHilbert`, with
   subdifferential optimality characterizations, nonexpansiveness, variational inequalities, and
   compatibility with `VariationalAnalysis.charIndicator` and `GameTheory.hilbertProjection`.
3. **Riesz Gâteaux gradients and standing composite assumptions**: `gateauxGrad`
   (agreeing with Mathlib's `gradient` at Fréchet-differentiable points) and
   `IsCompositePrelim`.
4. **Composite critical points and local/global minimizers**: `IsCompositeCriticalPt`
   and first-order stationarity of local and global solutions of $f + \psi$.
5. **Normal-map, canonical, and regularized gap criticality measures**:
   `chiNor`, `chiCan`, and `chiRgap`, together with their
   exact zero/level-set characterizations and mutual quantitative bounds.

## Main declarations

* `effectiveDom`, `IsProperClosedConvex`: effective domain
  $\mathrm{dom}(\psi) = \{u \in H \mid \psi(u) \neq \infty\}$ and proper lower-semicontinuous
  epigraph-convex functionals.
* `proxHilbert`, `erealScaleInv`, `projHilbert`: unit-step
  Hilbert proximity operator $\mathrm{prox}_\varphi$, scaled functional $\psi / \tau$, and metric
  projection $\mathrm{proj}_{H_0} = \mathrm{prox}_{I_{H_0}}$.
* `gateauxGrad`, `gateauxGrad_eq_gradient`,
  `IsCompositePrelim`: Riesz representation of the Gâteaux derivative and the standing
  composite optimization hypotheses on $(V_H, f, \psi)$.
* `IsCompositeCriticalPt`, `isCompositeCriticalPt_of_isLocalMin`,
  `isCompositeCriticalPt_of_isLocalMinOn`: critical points
  $\bar u \in \mathrm{dom}(\psi)$ with $-\nabla f(\bar u) \in \partial \psi(\bar u)$ and
  necessary optimality of local solutions.
* `chiNor`, `isCompositeCriticalPt_proxHilbert_of_chiNor_eq_zero`,
  `chiNor_sub_inv_smul_gateauxGrad_eq_zero`: normal map-based criticality measure
  $\chi_{\mathrm{nor}}(v; \tau)$ and its two-way correspondence with critical points.
* `chiCan`, `chiCan_eq_zero_iff_isCompositeCriticalPt`,
  `chiCan_proxHilbert_le_div_chiNor`: canonical criticality measure
  $\chi_{\mathrm{can}}(u; \tau)$ and its $(1 / \tau)\chi_{\mathrm{nor}}(v; \tau)$ bound.
* `chiRgap`, `chiRgap_eq_top_of_notMem_effectiveDom`,
  `chiRgap_nonneg`, `chiRgap_le_chiRgap_zero`,
  `chiRgap_le_coe_iff`, `coe_mul_chiCan_sq_le_chiRgap`: regularized gap
  functional $\chi_{\mathrm{rgap}}(u; \tau)$, domain/monotonicity/$\varepsilon$-suboptimality
  properties, and the lower bound $(\tau - \nu / 2)\chi_{\mathrm{can}}(u; \tau)^2 \le
  \chi_{\mathrm{rgap}}(u; \nu)$.

## Source correspondence

Read against `ErrorEstimates4PDE-arXiv.tex` (`arXiv:2402.15948v1`),
Section 2 ("Notation and preliminaries", lines 291–547):

* Lines 323–337 (effective domain, proximity operator, indicator, projection):
  `effectiveDom`, `IsProperClosedConvex`, `proxHilbert`,
  `erealScaleInv`, `projHilbert`,
  `isProperClosedConvex_erealScaleInv`,
  `proxHilbert_erealScaleInv_eq_proximalMap`,
  `smul_sub_proxHilbert_erealScaleInv_mem_subdifferential`,
  `eq_proxHilbert_erealScaleInv_iff_mem_subdifferential`,
  `inner_sub_proxHilbert_erealScaleInv_add_div_le`,
  `isProperClosedConvex_charIndicator`,
  `projHilbert_eq_hilbertProjection`.
* `\label{eq:fpsi}` and `\label{assumption:preliminaries}` (lines 341–357):
  `gateauxGrad`, `IsCompositePrelim`.
* Critical points and local solutions of `\label{eq:fpsi}` (lines 360–365):
  `IsCompositeCriticalPt`, `isCompositeCriticalPt_of_isLocalMin`,
  `isCompositeCriticalPt_of_isLocalMinOn`,
  `isCompositeCriticalPt_of_isLocalMinOn_effectiveDom`,
  `isCompositeCriticalPt_of_isMinOn`.
* `\label{eq:chinor}` and `\label{lem:chinor}` (Lemma 1, lines 366–397):
  `chiNor`, `isCompositeCriticalPt_proxHilbert_of_chiNor_eq_zero`,
  `chiNor_sub_inv_smul_gateauxGrad_eq_zero`.
* `\label{eq:canmeasure}` and `\label{lem:chican_chinor}` (Lemma 2, lines 399–432):
  `chiCan`, `chiCan_eq_zero_iff_isCompositeCriticalPt`,
  `chiCan_proxHilbert_le_div_chiNor`.
* `\label{eq:gapfunctional}` and `\label{lem:chivarbound}` (Lemma 3, lines 434–496):
  `chiRgap`, `chiRgap_eq_top_of_notMem_effectiveDom`,
  `chiRgap_nonneg`, `chiRgap_le_chiRgap_zero`,
  `chiRgap_nonneg_and_le_chiRgap_zero`, `chiRgap_le_coe_iff`.
* `\label{lem:chicanchivar}` and `\label{eq:chicanchivar}` (Lemma 4, lines 503–546):
  `coe_mul_chiCan_sq_le_chiRgap`,
  `coe_mul_chiCan_sq_le_chiRgap_zero`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2402_15948

/-! ### 1. Effective domain and proper closed convex functionals -/

section EffectiveDom

variable {H : Type*}

/-- Effective domain $\mathrm{dom}(\psi) = \{u \in H \mid \psi(u) \neq \top\}$ of an extended-real
functional $\psi : H \to \overline{\mathbb{R}}$. -/
def effectiveDom (ψ : H → EReal) : Set H := {u : H | ψ u ≠ ⊤}

/-- Definitional unfolding of `effectiveDom`. -/
theorem effectiveDom_def (ψ : H → EReal) : effectiveDom ψ = {u : H | ψ u ≠ ⊤} := by rfl

@[simp, grind =]
theorem mem_effectiveDom_iff {ψ : H → EReal} {u : H} : u ∈ effectiveDom ψ ↔ ψ u ≠ ⊤ := by rfl

theorem notMem_effectiveDom_iff {ψ : H → EReal} {u : H} : u ∉ effectiveDom ψ ↔ ψ u = ⊤ :=
  not_ne_iff

/-- The effective domain of the characteristic indicator of $H_0$ is $H_0$. -/
@[simp]
theorem effectiveDom_charIndicator (H₀ : Set H) :
    effectiveDom (VariationalAnalysis.charIndicator H₀) = H₀ := by
  rw [effectiveDom_def, VariationalAnalysis.setOf_charIndicator_ne_top]

/-- Inverse-scalar rescaling $(\psi / \tau)(u) = \tau^{-1} \psi(u)$ of an extended-real functional
$\psi : H \to \overline{\mathbb{R}}$ by $\tau \in \mathbb{R}$. -/
def erealScaleInv (ψ : H → EReal) (τ : ℝ) (u : H) : EReal := ((τ⁻¹ : ℝ) : EReal) * ψ u

/-- Definitional unfolding of `erealScaleInv`. -/
theorem erealScaleInv_def (ψ : H → EReal) (τ : ℝ) (u : H) :
    erealScaleInv ψ τ u = ((τ⁻¹ : ℝ) : EReal) * ψ u := by rfl

@[simp, grind =]
theorem erealScaleInv_apply (ψ : H → EReal) (τ : ℝ) (u : H) :
    erealScaleInv ψ τ u = ((τ⁻¹ : ℝ) : EReal) * ψ u := by rfl

/-- For $\tau > 0$, scaling $\psi$ by $\tau^{-1}$ preserves the effective domain:
$\mathrm{dom}(\psi / \tau) = \mathrm{dom}(\psi)$. -/
theorem effectiveDom_erealScaleInv (ψ : H → EReal) {τ : ℝ} (hτ : 0 < τ) :
    effectiveDom (erealScaleInv ψ τ) = effectiveDom ψ := by
  have hinv : 0 < τ⁻¹ := inv_pos.mpr hτ
  ext u
  rw [mem_effectiveDom_iff, mem_effectiveDom_iff, erealScaleInv_apply]
  induction ψ u with
  | bot => simp [EReal.coe_mul_bot_of_pos hinv]
  | coe r => rw [← EReal.coe_mul]; exact ⟨fun _ ↦ EReal.coe_ne_top _, fun _ ↦ EReal.coe_ne_top _⟩
  | top => simp [EReal.coe_mul_top_of_pos hinv]

end EffectiveDom

section ProperClosedConvex

variable {H : Type*} [AddCommMonoid H] [SMul ℝ H] [TopologicalSpace H]

/-- An extended-real functional $\psi : H \to \overline{\mathbb{R}}$ is *proper, closed, and
convex* if it is proper (`TauCeti.IsProper`), lower semicontinuous, and has convex real epigraph
$\{(u, r) \in H \times \mathbb{R} \mid \psi(u) \le r\}$. -/
def IsProperClosedConvex (ψ : H → EReal) : Prop :=
  TauCeti.IsProper ψ ∧ LowerSemicontinuous ψ ∧ Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}

/-- Definitional unfolding of `IsProperClosedConvex`. -/
theorem isProperClosedConvex_def (ψ : H → EReal) :
    IsProperClosedConvex ψ =
      (TauCeti.IsProper ψ ∧ LowerSemicontinuous ψ ∧ Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) := by rfl

@[simp, grind =]
theorem isProperClosedConvex_iff {ψ : H → EReal} :
    IsProperClosedConvex ψ ↔
      TauCeti.IsProper ψ ∧ LowerSemicontinuous ψ ∧ Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2} := by rfl

/-- A proper closed convex functional is proper (`TauCeti.IsProper`). -/
theorem IsProperClosedConvex.isProper {ψ : H → EReal} (hψ : IsProperClosedConvex ψ) :
    TauCeti.IsProper ψ := hψ.1

/-- A proper closed convex functional never takes the value $\bot = -\infty$. -/
theorem IsProperClosedConvex.ne_bot {ψ : H → EReal} (hψ : IsProperClosedConvex ψ) (u : H) :
    ψ u ≠ ⊥ := hψ.1.ne_bot u

/-- A proper closed convex functional is lower semicontinuous. -/
theorem IsProperClosedConvex.lowerSemicontinuous {ψ : H → EReal}
    (hψ : IsProperClosedConvex ψ) : LowerSemicontinuous ψ := hψ.2.1

/-- A proper closed convex functional has convex real epigraph in $H \times \mathbb{R}$. -/
theorem IsProperClosedConvex.convex_epigraph {ψ : H → EReal} (hψ : IsProperClosedConvex ψ) :
    Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2} := hψ.2.2

/-- The effective domain of a proper closed convex functional is nonempty. -/
theorem IsProperClosedConvex.nonempty_effectiveDom {ψ : H → EReal}
    (hψ : IsProperClosedConvex ψ) : (effectiveDom ψ).Nonempty := hψ.1.exists_ne_top

/-- The effective domain of a proper closed convex functional is convex. -/
theorem IsProperClosedConvex.convex_effectiveDom {ψ : H → EReal}
    (hψ : IsProperClosedConvex ψ) : Convex ℝ (effectiveDom ψ) :=
  TauCeti.convex_setOf_ne_top hψ.2.2

/-- For $\tau > 0$, if $\psi$ is proper, closed, and convex, then so is $\psi / \tau$. -/
theorem isProperClosedConvex_erealScaleInv {ψ : H → EReal} {τ : ℝ}
    (hψ : IsProperClosedConvex ψ) (hτ : 0 < τ) :
    IsProperClosedConvex (erealScaleInv ψ τ) := by
  have hg : VariationalAnalysis.InGamma0 ψ :=
    ⟨⟨hψ.ne_bot, hψ.nonempty_effectiveDom⟩, hψ.lowerSemicontinuous, hψ.convex_epigraph⟩
  have hg' := hg.smul_pos (inv_pos.mpr hτ)
  exact ⟨TauCeti.isProper_iff.mpr ⟨hg'.ne_bot, hg'.exists_ne_top⟩,
    hg'.lowerSemicontinuous, hg'.convex_epigraph⟩

/-- The characteristic indicator $\delta_{H_0}$ of a nonempty, closed, convex set $H_0 \subseteq H$
is proper, closed, and convex. -/
theorem isProperClosedConvex_charIndicator {H₀ : Set H}
    (hne : H₀.Nonempty) (hclosed : IsClosed H₀) (hconv : Convex ℝ H₀) :
    IsProperClosedConvex (VariationalAnalysis.charIndicator H₀) := by
  obtain ⟨u₀, hu₀⟩ := hne
  exact ⟨TauCeti.isProper_iff.mpr ⟨VariationalAnalysis.charIndicator_ne_bot H₀, u₀, by simp [hu₀]⟩,
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hclosed,
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hconv⟩

end ProperClosedConvex

/-! ### 2. Proximity operator, scaling $\psi / \tau$, indicator, and projection -/

section ProxAndProjDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- Unit-parameter proximity operator $\mathrm{prox}_\varphi : H \to H$ of an extended-real
functional $\varphi : H \to \overline{\mathbb{R}}$, defined via `TauCeti.proximalMap φ 1`. -/
def proxHilbert (φ : H → EReal) (u : H) : H := TauCeti.proximalMap φ 1 u

/-- Definitional unfolding of `proxHilbert`. -/
theorem proxHilbert_def (φ : H → EReal) (u : H) : proxHilbert φ u = TauCeti.proximalMap φ 1 u := by
  rfl

@[simp, grind =]
theorem proxHilbert_apply (φ : H → EReal) (u : H) :
    proxHilbert φ u = TauCeti.proximalMap φ 1 u := by rfl

/-- For $\tau > 0$, $\mathrm{prox}_{\psi / \tau}(v)$ coincides with
`TauCeti.proximalMap ψ (Real.toNNReal τ⁻¹) v`. -/
theorem proxHilbert_erealScaleInv_eq_proximalMap (ψ : H → EReal) {τ : ℝ} (hτ : 0 < τ) (v : H) :
    proxHilbert (erealScaleInv ψ τ) v = TauCeti.proximalMap ψ (Real.toNNReal τ⁻¹) v := by
  have hfun : erealScaleInv ψ τ = fun z ↦ ((τ⁻¹ : ℝ) : EReal) * ψ z := by
    ext z; rfl
  have hres : TauCeti.moreauYosidaResolvent (erealScaleInv ψ τ) 1 v =
      TauCeti.moreauYosidaResolvent ψ (Real.toNNReal τ⁻¹) v := by
    rw [hfun]
    simpa only [one_mul] using
      VariationalAnalysis.moreauYosidaResolvent_coe_mul ψ (inv_pos.mpr hτ) one_pos v
  let sel : Set H → H := fun S ↦
    @dite H S.Nonempty (Classical.propDecidable _) (fun h ↦ h.some) (fun _ ↦ v)
  calc proxHilbert (erealScaleInv ψ τ) v
      = sel (TauCeti.moreauYosidaResolvent (erealScaleInv ψ τ) 1 v) := by
        rw [proxHilbert_apply, TauCeti.proximalMap_def]
    _ = sel (TauCeti.moreauYosidaResolvent ψ (Real.toNNReal τ⁻¹) v) := congrArg sel hres
    _ = TauCeti.proximalMap ψ (Real.toNNReal τ⁻¹) v := (TauCeti.proximalMap_def _ _ _).symm

/-- Metric projection $\mathrm{proj}_{H_0} : H \to H$ onto a subset $H_0 \subseteq H$, defined as
the proximity operator $\mathrm{prox}_{\delta_{H_0}}$ of its characteristic indicator. -/
def projHilbert (H₀ : Set H) (u : H) : H := proxHilbert (VariationalAnalysis.charIndicator H₀) u

/-- Definitional unfolding of `projHilbert`. -/
theorem projHilbert_def (H₀ : Set H) (u : H) :
    projHilbert H₀ u = proxHilbert (VariationalAnalysis.charIndicator H₀) u := by rfl

@[simp, grind =]
theorem projHilbert_apply (H₀ : Set H) (u : H) :
    projHilbert H₀ u = proxHilbert (VariationalAnalysis.charIndicator H₀) u := by rfl

/-- Every point $u \in H_0$ is fixed by `projHilbert H₀`. -/
theorem projHilbert_eq_self {H₀ : Set H} {u : H} (hu : u ∈ H₀) :
    projHilbert H₀ u = u := by
  have hres : TauCeti.moreauYosidaResolvent (VariationalAnalysis.charIndicator H₀) 1 u = {u} := by
    ext p
    rw [TauCeti.mem_moreauYosidaResolvent_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hp⟩ ↦ ?_, ?_⟩
    · have hle := hp u (edist_ne_top u u)
      rw [VariationalAnalysis.charIndicator_of_mem hu, edist_self] at hle
      simp only [zero_pow two_ne_zero, ENNReal.zero_div, EReal.coe_ennreal_zero, zero_add] at hle
      have h0 : 0 ≤ VariationalAnalysis.charIndicator H₀ p :=
        VariationalAnalysis.charIndicator_nonneg H₀ p
      have hed_le : ((edist u p ^ 2 / (2 * (1 : ℝ≥0)) : ℝ≥0∞) : EReal) ≤
          ((0 : ℝ≥0∞) : EReal) := by
        simpa only [EReal.coe_ennreal_zero] using (le_add_of_nonneg_left h0).trans hle
      rw [EReal.coe_ennreal_le_coe_ennreal_iff, nonpos_iff_eq_zero, ENNReal.div_eq_zero_iff]
        at hed_le
      have hsq : edist u p ^ 2 = 0 := hed_le.resolve_right (by finiteness)
      rw [sq, mul_eq_zero, or_self, edist_eq_zero] at hsq
      exact hsq.symm
    · rintro rfl
      refine ⟨edist_ne_top p p, fun z _ ↦ ?_⟩
      rw [VariationalAnalysis.charIndicator_of_mem hu, edist_self]
      simp only [zero_pow two_ne_zero, ENNReal.zero_div, EReal.coe_ennreal_zero, zero_add]
      exact add_nonneg (VariationalAnalysis.charIndicator_nonneg H₀ z)
        (EReal.coe_ennreal_nonneg _)
  have hmem := TauCeti.proximalMap_mem_of_nonempty (hres ▸ Set.singleton_nonempty u)
  rw [projHilbert_apply, proxHilbert_apply]
  rwa [hres, Set.mem_singleton_iff] at hmem

end ProxAndProjDefs

section HilbertProxAndProj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For proper, closed, convex $\varphi$ on a Hilbert space $H$, $\mathrm{prox}_\varphi(v)$ lies in
$\mathrm{dom}(\varphi)$. -/
theorem proxHilbert_mem_effectiveDom {φ : H → EReal} (hφ : IsProperClosedConvex φ) (v : H) :
    proxHilbert φ v ∈ effectiveDom φ := by
  rw [mem_effectiveDom_iff, proxHilbert_apply]
  exact TauCeti.apply_proximalMap_ne_top hφ.isProper hφ.convex_epigraph hφ.lowerSemicontinuous
    one_pos v

/-- For proper, closed, convex $\varphi$ on a Hilbert space $H$, $\mathrm{prox}_\varphi$ is
$1$-Lipschitz continuous. -/
theorem lipschitzWith_one_proxHilbert {φ : H → EReal} (hφ : IsProperClosedConvex φ) :
    LipschitzWith 1 (proxHilbert φ) :=
  TauCeti.lipschitzWith_proximalMap hφ.isProper hφ.convex_epigraph hφ.lowerSemicontinuous one_pos

/-- For proper, closed, convex $\psi$ and $\tau > 0$, $\mathrm{prox}_{\psi / \tau}(v)$ lies in
$\mathrm{dom}(\psi)$. -/
theorem proxHilbert_erealScaleInv_mem_effectiveDom {ψ : H → EReal} {τ : ℝ}
    (hψ : IsProperClosedConvex ψ) (hτ : 0 < τ) (v : H) :
    proxHilbert (erealScaleInv ψ τ) v ∈ effectiveDom ψ := by
  rw [← effectiveDom_erealScaleInv ψ hτ]
  exact proxHilbert_mem_effectiveDom (isProperClosedConvex_erealScaleInv hψ hτ) v

/-- For proper, closed, convex $\psi$ and $\tau > 0$, $\mathrm{prox}_{\psi / \tau}$ is
$1$-Lipschitz continuous (nonexpansive). -/
theorem lipschitzWith_one_proxHilbert_erealScaleInv {ψ : H → EReal} {τ : ℝ}
    (hψ : IsProperClosedConvex ψ) (hτ : 0 < τ) :
    LipschitzWith 1 (proxHilbert (erealScaleInv ψ τ)) :=
  lipschitzWith_one_proxHilbert (isProperClosedConvex_erealScaleInv hψ hτ)

/-- Nonexpansiveness bound $\|\mathrm{prox}_{\psi / \tau}(v_1) - \mathrm{prox}_{\psi / \tau}(v_2)\|
\le \|v_1 - v_2\|$ for proper, closed, convex $\psi$ and $\tau > 0$. -/
theorem norm_proxHilbert_erealScaleInv_sub_le {ψ : H → EReal} {τ : ℝ}
    (hψ : IsProperClosedConvex ψ) (hτ : 0 < τ) (v₁ v₂ : H) :
    ‖proxHilbert (erealScaleInv ψ τ) v₁ - proxHilbert (erealScaleInv ψ τ) v₂‖ ≤ ‖v₁ - v₂‖ := by
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
    (lipschitzWith_one_proxHilbert_erealScaleInv hψ hτ).dist_le_mul v₁ v₂

/-- Subgradient optimality property of $\mathrm{prox}_{\psi / \tau}$: for proper, closed, convex
$\psi$ and $\tau > 0$, $\tau (v - \mathrm{prox}_{\psi / \tau}(v)) \in \partial \psi
(\mathrm{prox}_{\psi / \tau}(v))$. -/
theorem smul_sub_proxHilbert_erealScaleInv_mem_subdifferential {ψ : H → EReal} {τ : ℝ}
    (hψ : IsProperClosedConvex ψ) (hτ : 0 < τ) (v : H) :
    τ • (v - proxHilbert (erealScaleInv ψ τ) v) ∈
      TauCeti.subdifferential (innerₗ H) ψ (proxHilbert (erealScaleInv ψ τ) v) := by
  have hγ : 0 < Real.toNNReal τ⁻¹ := Real.toNNReal_pos.mpr (inv_pos.mpr hτ)
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential hψ.isProper hψ.convex_epigraph
    hψ.lowerSemicontinuous hγ v
  have hcoe : ((Real.toNNReal τ⁻¹ : ℝ≥0) : ℝ)⁻¹ = τ := by
    rw [Real.coe_toNNReal τ⁻¹ (inv_nonneg.mpr hτ.le), inv_inv]
  rwa [hcoe, ← proxHilbert_erealScaleInv_eq_proximalMap ψ hτ v] at hsub

/-- Subdifferential characterization of $\mathrm{prox}_{\psi / \tau}$: for proper, closed, convex
$\psi$ and $\tau > 0$, $p = \mathrm{prox}_{\psi / \tau}(v)$ if and only if
$\tau (v - p) \in \partial \psi(p)$. -/
theorem eq_proxHilbert_erealScaleInv_iff_mem_subdifferential {ψ : H → EReal} {τ : ℝ}
    (hψ : IsProperClosedConvex ψ) (hτ : 0 < τ) {v p : H} :
    p = proxHilbert (erealScaleInv ψ τ) v ↔
      τ • (v - p) ∈ TauCeti.subdifferential (innerₗ H) ψ p := by
  have hγ : 0 < Real.toNNReal τ⁻¹ := Real.toNNReal_pos.mpr (inv_pos.mpr hτ)
  have hcoe : ((Real.toNNReal τ⁻¹ : ℝ≥0) : ℝ)⁻¹ = τ := by
    rw [Real.coe_toNNReal τ⁻¹ (inv_nonneg.mpr hτ.le), inv_inv]
  rw [proxHilbert_erealScaleInv_eq_proximalMap ψ hτ v,
    TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hψ.isProper hψ.convex_epigraph
      hψ.lowerSemicontinuous hγ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hψ.isProper hψ.convex_epigraph hγ,
    hcoe]

/-- Real variational inequality for $\mathrm{prox}_{\psi / \tau}$: for proper, closed, convex
$\psi$, $\tau > 0$, $v \in H$, and $u \in \mathrm{dom}(\psi)$, with
$w = \mathrm{prox}_{\psi / \tau}(v)$, one has
$\langle u - w, v - w \rangle_H + \psi(w) / \tau \le \psi(u) / \tau$. -/
theorem inner_sub_proxHilbert_erealScaleInv_add_div_le {ψ : H → EReal} {τ : ℝ}
    (hψ : IsProperClosedConvex ψ) (hτ : 0 < τ) (v : H) {u : H} (hu : u ∈ effectiveDom ψ) :
    ⟪u - proxHilbert (erealScaleInv ψ τ) v, v - proxHilbert (erealScaleInv ψ τ) v⟫_ℝ +
        (ψ (proxHilbert (erealScaleInv ψ τ) v)).toReal / τ ≤
      (ψ u).toReal / τ := by
  set w := proxHilbert (erealScaleInv ψ τ) v
  have hsub := smul_sub_proxHilbert_erealScaleInv_mem_subdifferential hψ hτ v
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub
    (mem_effectiveDom_iff.mp hu)
  rw [innerₗ_apply_apply, real_inner_smul_right] at hineq
  have hdiv : ((ψ w).toReal + τ * ⟪u - w, v - w⟫_ℝ) / τ ≤ (ψ u).toReal / τ :=
    div_le_div_of_nonneg_right hineq hτ.le
  rw [add_div, mul_div_cancel_left₀ _ hτ.ne', add_comm] at hdiv
  exact hdiv

/-- For a nonempty, closed, convex subset $H_0 \subseteq H$ of a Hilbert space $H$,
`projHilbert H₀` coincides with the metric projection `GameTheory.hilbertProjection`. -/
theorem projHilbert_eq_hilbertProjection {H₀ : Set H}
    (hne : H₀.Nonempty) (hclosed : IsClosed H₀) (hconv : Convex ℝ H₀) (u : H) :
    projHilbert H₀ u = GameTheory.hilbertProjection H₀ hne hclosed.isComplete hconv u := by
  have hφ := isProperClosedConvex_charIndicator hne hclosed hconv
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential hφ.isProper hφ.convex_epigraph
    hφ.lowerSemicontinuous one_pos u
  simp only [NNReal.coe_one, inv_one, one_smul] at hsub
  rw [← proxHilbert_apply, ← projHilbert_apply,
    VariationalAnalysis.mem_subdifferential_charIndicator_iff] at hsub
  refine (GameTheory.eq_hilbertProjection_iff hne hclosed.isComplete hconv).mpr ⟨hsub.1, ?_⟩
  intro y hy
  have hy' := hsub.2 y hy
  rwa [innerₗ_apply_apply, real_inner_comm] at hy'

/-- For a nonempty, closed, convex subset $H_0 \subseteq H$, $\mathrm{proj}_{H_0}(u) \in H_0$. -/
theorem projHilbert_mem {H₀ : Set H}
    (hne : H₀.Nonempty) (hclosed : IsClosed H₀) (hconv : Convex ℝ H₀) (u : H) :
    projHilbert H₀ u ∈ H₀ := by
  rw [projHilbert_eq_hilbertProjection hne hclosed hconv u]
  exact GameTheory.hilbertProjection_mem H₀ hne hclosed.isComplete hconv u

/-- For a nonempty, closed, convex subset $H_0 \subseteq H$, `projHilbert H₀` is $1$-Lipschitz
continuous (nonexpansive). -/
theorem lipschitzWith_one_projHilbert {H₀ : Set H}
    (hne : H₀.Nonempty) (hclosed : IsClosed H₀) (hconv : Convex ℝ H₀) :
    LipschitzWith 1 (projHilbert H₀) :=
  lipschitzWith_one_proxHilbert (isProperClosedConvex_charIndicator hne hclosed hconv)

end HilbertProxAndProj

/-! ### 3. Gâteaux gradient and standing composite preliminaries -/

section CompositePrelim

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Standing hypotheses on the composite optimization problem $\min_{u \in H} f(u) + \psi(u)$:
$\psi : H \to \overline{\mathbb{R}}$ is proper, closed, and convex, $V_H \subseteq H$ is open with
$\mathrm{dom}(\psi) \subseteq V_H$, and $f : H \to \mathbb{R}$ is Gâteaux differentiable at every
point of $V_H$. -/
def IsCompositePrelim (V_H : Set H) (f : H → ℝ) (ψ : H → EReal) : Prop :=
  IsProperClosedConvex ψ ∧ IsOpen V_H ∧ effectiveDom ψ ⊆ V_H ∧
    ∀ u ∈ V_H, GateauxDifferentiableAt ℝ f u

/-- Definitional unfolding of `IsCompositePrelim`. -/
theorem isCompositePrelim_def (V_H : Set H) (f : H → ℝ) (ψ : H → EReal) :
    IsCompositePrelim V_H f ψ =
      (IsProperClosedConvex ψ ∧ IsOpen V_H ∧ effectiveDom ψ ⊆ V_H ∧
        ∀ u ∈ V_H, GateauxDifferentiableAt ℝ f u) := by rfl

@[simp, grind =]
theorem isCompositePrelim_iff {V_H : Set H} {f : H → ℝ} {ψ : H → EReal} :
    IsCompositePrelim V_H f ψ ↔
      IsProperClosedConvex ψ ∧ IsOpen V_H ∧ effectiveDom ψ ⊆ V_H ∧
        ∀ u ∈ V_H, GateauxDifferentiableAt ℝ f u := by rfl

/-- Extract `IsProperClosedConvex ψ` from `IsCompositePrelim V_H f ψ`. -/
theorem IsCompositePrelim.isProperClosedConvex {V_H : Set H} {f : H → ℝ} {ψ : H → EReal}
    (h : IsCompositePrelim V_H f ψ) : IsProperClosedConvex ψ := h.1

/-- Extract `TauCeti.IsProper ψ` from `IsCompositePrelim V_H f ψ`. -/
theorem IsCompositePrelim.isProper {V_H : Set H} {f : H → ℝ} {ψ : H → EReal}
    (h : IsCompositePrelim V_H f ψ) : TauCeti.IsProper ψ := h.1.isProper

/-- Extract `LowerSemicontinuous ψ` from `IsCompositePrelim V_H f ψ`. -/
theorem IsCompositePrelim.lowerSemicontinuous {V_H : Set H} {f : H → ℝ} {ψ : H → EReal}
    (h : IsCompositePrelim V_H f ψ) : LowerSemicontinuous ψ := h.1.lowerSemicontinuous

/-- Extract epigraph convexity of $\psi$ from `IsCompositePrelim V_H f ψ`. -/
theorem IsCompositePrelim.convex_epigraph {V_H : Set H} {f : H → ℝ} {ψ : H → EReal}
    (h : IsCompositePrelim V_H f ψ) : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2} := h.1.convex_epigraph

/-- Extract `(effectiveDom ψ).Nonempty` from `IsCompositePrelim V_H f ψ`. -/
theorem IsCompositePrelim.nonempty_effectiveDom {V_H : Set H} {f : H → ℝ} {ψ : H → EReal}
    (h : IsCompositePrelim V_H f ψ) : (effectiveDom ψ).Nonempty := h.1.nonempty_effectiveDom

/-- Extract `Convex ℝ (effectiveDom ψ)` from `IsCompositePrelim V_H f ψ`. -/
theorem IsCompositePrelim.convex_effectiveDom {V_H : Set H} {f : H → ℝ} {ψ : H → EReal}
    (h : IsCompositePrelim V_H f ψ) : Convex ℝ (effectiveDom ψ) := h.1.convex_effectiveDom

/-- Extract `IsOpen V_H` from `IsCompositePrelim V_H f ψ`. -/
theorem IsCompositePrelim.isOpen {V_H : Set H} {f : H → ℝ} {ψ : H → EReal}
    (h : IsCompositePrelim V_H f ψ) : IsOpen V_H := h.2.1

/-- Extract `effectiveDom ψ ⊆ V_H` from `IsCompositePrelim V_H f ψ`. -/
theorem IsCompositePrelim.effectiveDom_subset {V_H : Set H} {f : H → ℝ} {ψ : H → EReal}
    (h : IsCompositePrelim V_H f ψ) : effectiveDom ψ ⊆ V_H := h.2.2.1

/-- Every point of $\mathrm{dom}(\psi)$ belongs to $V_H$ under `IsCompositePrelim V_H f ψ`. -/
theorem IsCompositePrelim.mem_of_mem_effectiveDom {V_H : Set H} {f : H → ℝ} {ψ : H → EReal}
    (h : IsCompositePrelim V_H f ψ) {u : H} (hu : u ∈ effectiveDom ψ) : u ∈ V_H := h.2.2.1 hu

/-- Gâteaux differentiability of $f$ at any $u \in V_H$ under `IsCompositePrelim V_H f ψ`. -/
theorem IsCompositePrelim.gateauxDifferentiableAt {V_H : Set H} {f : H → ℝ} {ψ : H → EReal}
    (h : IsCompositePrelim V_H f ψ) {u : H} (hu : u ∈ V_H) : GateauxDifferentiableAt ℝ f u :=
  h.2.2.2 u hu

/-- Gâteaux differentiability of $f$ at any $u \in \mathrm{dom}(\psi)$ under
`IsCompositePrelim V_H f ψ`. -/
theorem IsCompositePrelim.gateauxDifferentiableAt_of_mem_effectiveDom
    {V_H : Set H} {f : H → ℝ} {ψ : H → EReal}
    (h : IsCompositePrelim V_H f ψ) {u : H} (hu : u ∈ effectiveDom ψ) :
    GateauxDifferentiableAt ℝ f u := h.2.2.2 u (h.2.2.1 hu)

end CompositePrelim

section GateauxGradAndCriticality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Riesz gradient $\nabla f(u) \in H$ associated with the Gâteaux derivative
$\mathrm{D}f(u) \in H^*$ of $f : H \to \mathbb{R}$ on a real Hilbert space $H$ (returning $0$ when
$f$ is not Gâteaux differentiable at $u$). -/
def gateauxGrad (f : H → ℝ) (u : H) : H :=
  (InnerProductSpace.toDual ℝ H).symm (gateauxDeriv ℝ f u)

/-- Definitional unfolding of `gateauxGrad`. -/
theorem gateauxGrad_def (f : H → ℝ) (u : H) :
    gateauxGrad f u = (InnerProductSpace.toDual ℝ H).symm (gateauxDeriv ℝ f u) := by rfl

/-- Applying the Riesz isomorphism `InnerProductSpace.toDual ℝ H` to `gateauxGrad f u` recovers
`gateauxDeriv ℝ f u`. -/
@[simp]
theorem toDual_gateauxGrad (f : H → ℝ) (u : H) :
    InnerProductSpace.toDual ℝ H (gateauxGrad f u) = gateauxDeriv ℝ f u :=
  (InnerProductSpace.toDual ℝ H).apply_symm_apply _

/-- Riesz pairing identity $\langle \nabla f(u), w \rangle_H = \mathrm{D}f(u)(w)$. -/
theorem inner_gateauxGrad_left (f : H → ℝ) (u w : H) :
    ⟪gateauxGrad f u, w⟫_ℝ = gateauxDeriv ℝ f u w := by
  rw [gateauxGrad_def, InnerProductSpace.toDual_symm_apply]

/-- Symmetric Riesz pairing identity $\langle w, \nabla f(u) \rangle_H = \mathrm{D}f(u)(w)$. -/
theorem inner_gateauxGrad_right (f : H → ℝ) (u w : H) :
    ⟪w, gateauxGrad f u⟫_ℝ = gateauxDeriv ℝ f u w := by
  rw [real_inner_comm, inner_gateauxGrad_left]

/-- When $f$ is Gâteaux differentiable at $u$, its directional derivative along any $w \in H$ is
given by $\langle \nabla f(u), w \rangle_H$. -/
theorem hasLineDerivAt_inner_gateauxGrad {f : H → ℝ} {u : H}
    (hf : GateauxDifferentiableAt ℝ f u) (w : H) :
    HasLineDerivAt ℝ f ⟪gateauxGrad f u, w⟫_ℝ u w := by
  rw [inner_gateauxGrad_left]; exact hf.hasGateauxDerivAt w

/-- At any Fréchet-differentiable point $u \in H$, `gateauxGrad` coincides with Mathlib's Fréchet
`gradient`. -/
@[simp]
theorem gateauxGrad_eq_gradient {f : H → ℝ} {u : H}
    (hf : DifferentiableAt ℝ f u) : gateauxGrad f u = gradient f u := by
  apply (InnerProductSpace.toDual ℝ H).injective
  rw [toDual_gateauxGrad, hf.gateauxDeriv_eq_fderiv, toDual_gradient]

/-- If `HasGradientAt f g u`, then `gateauxGrad f u = g`. -/
theorem gateauxGrad_eq_of_hasGradientAt {f : H → ℝ} {g u : H}
    (hf : HasGradientAt f g u) : gateauxGrad f u = g := by
  rw [gateauxGrad_eq_gradient hf.differentiableAt, hf.gradient]

/-! ### 4. Critical points and local solutions -/

/-- A point $u \in H$ is a *critical point* of the composite optimization problem
$\min_{u \in H} f(u) + \psi(u)$ if $u \in \mathrm{dom}(\psi)$ and
$-\nabla f(u) \in \partial \psi(u)$. -/
def IsCompositeCriticalPt (f : H → ℝ) (ψ : H → EReal) (u : H) : Prop :=
  u ∈ effectiveDom ψ ∧ -gateauxGrad f u ∈ TauCeti.subdifferential (innerₗ H) ψ u

/-- Definitional unfolding of `IsCompositeCriticalPt`. -/
theorem isCompositeCriticalPt_def (f : H → ℝ) (ψ : H → EReal) (u : H) :
    IsCompositeCriticalPt f ψ u =
      (u ∈ effectiveDom ψ ∧ -gateauxGrad f u ∈ TauCeti.subdifferential (innerₗ H) ψ u) := by rfl

@[simp, grind =]
theorem isCompositeCriticalPt_iff {f : H → ℝ} {ψ : H → EReal} {u : H} :
    IsCompositeCriticalPt f ψ u ↔
      u ∈ effectiveDom ψ ∧ -gateauxGrad f u ∈ TauCeti.subdifferential (innerₗ H) ψ u := by rfl

/-- Every composite critical point lies in $\mathrm{dom}(\psi)$. -/
theorem IsCompositeCriticalPt.mem_effectiveDom {f : H → ℝ} {ψ : H → EReal} {u : H}
    (h : IsCompositeCriticalPt f ψ u) : u ∈ effectiveDom ψ := h.1

/-- Every composite critical point satisfies $-\nabla f(u) \in \partial \psi(u)$. -/
theorem IsCompositeCriticalPt.neg_gateauxGrad_mem_subdifferential {f : H → ℝ} {ψ : H → EReal}
    {u : H} (h : IsCompositeCriticalPt f ψ u) :
    -gateauxGrad f u ∈ TauCeti.subdifferential (innerₗ H) ψ u := h.2

/-- Since `TauCeti.subdifferential` is empty outside $\mathrm{dom}(\psi)$, `IsCompositeCriticalPt`
is equivalent to $-\nabla f(u) \in \partial \psi(u)$ alone. -/
theorem isCompositeCriticalPt_iff_neg_mem_subdifferential {f : H → ℝ} {ψ : H → EReal} {u : H} :
    IsCompositeCriticalPt f ψ u ↔
      -gateauxGrad f u ∈ TauCeti.subdifferential (innerₗ H) ψ u :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨TauCeti.ne_top_of_mem_subdifferential (innerₗ H) h, h⟩⟩

/-- **First-order necessary optimality condition for local solutions (`IsLocalMin` form)**:
under `IsCompositePrelim V_H f ψ`, every feasible local minimizer $\bar u \in \mathrm{dom}(\psi)$
of the extended-real composite objective $f + \psi$ is a composite critical point. -/
theorem isCompositeCriticalPt_of_isLocalMin {V_H : Set H} {f : H → ℝ} {ψ : H → EReal}
    (h : IsCompositePrelim V_H f ψ) {uBar : H} (huBar : uBar ∈ effectiveDom ψ)
    (hmin : IsLocalMin (TauCeti.erealCompositeObj f ψ) uBar) :
    IsCompositeCriticalPt f ψ uBar := by
  have huBar_top : ψ uBar ≠ ⊤ := mem_effectiveDom_iff.mp huBar
  refine ⟨huBar, (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
    h.isProperClosedConvex.ne_bot huBar_top).mpr fun z hz ↦ ?_⟩
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]
  let γ : ℝ → H := fun t ↦ uBar + t • (z - uBar)
  have hγ_cont : ContinuousAt γ 0 := Continuous.continuousAt (by fun_prop)
  have hγ0 : γ 0 = uBar := by simp [γ]
  have hloc_min : IsLocalMin (fun t : ℝ ↦ TauCeti.erealCompositeObj f ψ (γ t)) 0 := by
    rw [IsLocalMin, IsMinFilter]
    rw [IsLocalMin, IsMinFilter, ← hγ0] at hmin
    exact hγ_cont.eventually hmin
  have hloc_ray : ∀ᶠ t in 𝓝 (0 : ℝ),
      TauCeti.erealCompositeObj f ψ uBar ≤ TauCeti.erealCompositeObj f ψ (γ t) := by
    rw [IsLocalMin, IsMinFilter, hγ0] at hloc_min
    exact hloc_min
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (γ t)) ⟪gateauxGrad f uBar, z - uBar⟫_ℝ 0 :=
    hasLineDerivAt_inner_gateauxGrad (h.gateauxDifferentiableAt_of_mem_effectiveDom huBar)
      (z - uBar)
  have hslope_lim : Tendsto (slope (fun t : ℝ ↦ f (γ t)) 0) (𝓝[>] 0)
      (𝓝 ⟪gateauxGrad f uBar, z - uBar⟫_ℝ) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hderiv.hasDerivWithinAt
  have hslope_ge : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (ψ uBar).toReal - (ψ z).toReal ≤ slope (fun t : ℝ ↦ f (γ t)) 0 t := by
    filter_upwards [nhdsWithin_le_nhds hloc_ray, Ioo_mem_nhdsGT zero_lt_one] with t ht_min ht
    have hcomb : γ t = (1 - t) • uBar + t • z := by simp only [γ]; module
    have hw_epi : ψ (γ t) ≤ (((1 - t) * (ψ uBar).toReal + t * (ψ z).toReal : ℝ) : EReal) := by
      rw [hcomb]
      exact TauCeti.le_coe_of_convex_epigraph h.convex_epigraph huBar_top hz
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hw_top : ψ (γ t) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hw_epi
    have hw_real : (ψ (γ t)).toReal ≤ (1 - t) * (ψ uBar).toReal + t * (ψ z).toReal := by
      simpa only [EReal.toReal_coe] using
        EReal.toReal_le_toReal hw_epi (h.isProperClosedConvex.ne_bot (γ t)) (EReal.coe_ne_top _)
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (h.isProperClosedConvex.ne_bot uBar)
        huBar_top,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (h.isProperClosedConvex.ne_bot (γ t)) hw_top,
      EReal.coe_le_coe_iff, TauCeti.compositeObj_def, TauCeti.compositeObj_def] at ht_min
    simp only [slope_def_field, hγ0, sub_zero]
    rw [le_div_iff₀ ht.1]
    nlinarith
  linarith [ge_of_tendsto hslope_lim hslope_ge]

/-- **First-order necessary optimality condition for local solutions on $V_H$ (`IsLocalMinOn`
form)**: under `IsCompositePrelim V_H f ψ`, every feasible local minimizer
$\bar u \in \mathrm{dom}(\psi)$ of $f + \psi$ within $V_H$ is a composite critical point. -/
theorem isCompositeCriticalPt_of_isLocalMinOn {V_H : Set H} {f : H → ℝ} {ψ : H → EReal}
    (h : IsCompositePrelim V_H f ψ) {uBar : H} (huBar : uBar ∈ effectiveDom ψ)
    (hmin : IsLocalMinOn (TauCeti.erealCompositeObj f ψ) V_H uBar) :
    IsCompositeCriticalPt f ψ uBar :=
  isCompositeCriticalPt_of_isLocalMin h huBar
    (hmin.isLocalMin (h.isOpen.mem_nhds (h.mem_of_mem_effectiveDom huBar)))

/-- Real-objective counterpart of `isCompositeCriticalPt_of_isLocalMin`: every local minimizer
$\bar u \in \mathrm{dom}(\psi)$ of `TauCeti.compositeObj f ψ` on $\mathrm{dom}(\psi)$ is a
composite critical point. -/
theorem isCompositeCriticalPt_of_isLocalMinOn_effectiveDom {V_H : Set H} {f : H → ℝ}
    {ψ : H → EReal} (h : IsCompositePrelim V_H f ψ) {uBar : H} (huBar : uBar ∈ effectiveDom ψ)
    (hmin : IsLocalMinOn (TauCeti.compositeObj f ψ) (effectiveDom ψ) uBar) :
    IsCompositeCriticalPt f ψ uBar := by
  refine isCompositeCriticalPt_of_isLocalMin h huBar ?_
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
  filter_upwards [hmin] with u hu
  by_cases hu_dom : u ∈ effectiveDom ψ
  · rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (h.isProperClosedConvex.ne_bot uBar) huBar,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (h.isProperClosedConvex.ne_bot u) hu_dom,
      EReal.coe_le_coe_iff]
    exact hu hu_dom
  · rw [notMem_effectiveDom_iff] at hu_dom
    rw [TauCeti.erealCompositeObj_def f ψ u, hu_dom, EReal.coe_add_top]
    exact le_top

/-- Global minimizer corollary on $V_H$: under `IsCompositePrelim V_H f ψ`, any $\bar u \in V_H$
globally minimizing `TauCeti.erealCompositeObj f ψ` over $V_H$ automatically lies in
$\mathrm{dom}(\psi)$ and is a composite critical point. -/
theorem isCompositeCriticalPt_of_isMinOn {V_H : Set H} {f : H → ℝ} {ψ : H → EReal}
    (h : IsCompositePrelim V_H f ψ) {uBar : H} (huBar : uBar ∈ V_H)
    (hmin : IsMinOn (TauCeti.erealCompositeObj f ψ) V_H uBar) :
    IsCompositeCriticalPt f ψ uBar := by
  obtain ⟨u₀, hu₀⟩ := h.nonempty_effectiveDom
  have hle : TauCeti.erealCompositeObj f ψ uBar ≤ TauCeti.erealCompositeObj f ψ u₀ :=
    hmin (h.mem_of_mem_effectiveDom hu₀)
  have hu₀_top : TauCeti.erealCompositeObj f ψ u₀ ≠ ⊤ := by
    rw [ne_eq, TauCeti.erealCompositeObj_eq_top_iff]
    exact hu₀
  have huBar_dom : uBar ∈ effectiveDom ψ := by
    rw [mem_effectiveDom_iff]
    intro htop
    have huBar_top : TauCeti.erealCompositeObj f ψ uBar = ⊤ :=
      TauCeti.erealCompositeObj_eq_top_iff.mpr htop
    exact hu₀_top (top_le_iff.mp (huBar_top ▸ hle))
  exact isCompositeCriticalPt_of_isLocalMin h huBar_dom
    (hmin.isLocalMin (h.isOpen.mem_nhds huBar))

/-! ### 5. Criticality measures and mutual bounds -/

/-- Normal map-based criticality measure
$\chi_{\mathrm{nor}}(v; \tau) = \|\tau (v - \mathrm{prox}_{\psi / \tau}(v)) +
\nabla f(\mathrm{prox}_{\psi / \tau}(v))\|_H$. -/
def chiNor (f : H → ℝ) (ψ : H → EReal) (τ : ℝ) (v : H) : ℝ :=
  ‖τ • (v - proxHilbert (erealScaleInv ψ τ) v) +
    gateauxGrad f (proxHilbert (erealScaleInv ψ τ) v)‖

/-- Definitional unfolding of `chiNor`. -/
theorem chiNor_def (f : H → ℝ) (ψ : H → EReal) (τ : ℝ) (v : H) :
    chiNor f ψ τ v =
      ‖τ • (v - proxHilbert (erealScaleInv ψ τ) v) +
        gateauxGrad f (proxHilbert (erealScaleInv ψ τ) v)‖ := by rfl

@[simp, grind =]
theorem chiNor_apply (f : H → ℝ) (ψ : H → EReal) (τ : ℝ) (v : H) :
    chiNor f ψ τ v =
      ‖τ • (v - proxHilbert (erealScaleInv ψ τ) v) +
        gateauxGrad f (proxHilbert (erealScaleInv ψ τ) v)‖ := by rfl

/-- The normal map-based criticality measure is everywhere nonnegative. -/
theorem chiNor_nonneg (f : H → ℝ) (ψ : H → EReal) (τ : ℝ) (v : H) : 0 ≤ chiNor f ψ τ v :=
  norm_nonneg _

/-- If $\chi_{\mathrm{nor}}(\bar v; \tau) = 0$ for $\tau > 0$ under `IsCompositePrelim V_H f ψ`,
then $\bar u = \mathrm{prox}_{\psi / \tau}(\bar v)$ is a composite critical point of $f + \psi$. -/
theorem isCompositeCriticalPt_proxHilbert_of_chiNor_eq_zero
    {V_H : Set H} {f : H → ℝ} {ψ : H → EReal} {τ : ℝ} {vBar : H}
    (h : IsCompositePrelim V_H f ψ) (hτ : 0 < τ) (hchi : chiNor f ψ τ vBar = 0) :
    IsCompositeCriticalPt f ψ (proxHilbert (erealScaleInv ψ τ) vBar) := by
  set uBar := proxHilbert (erealScaleInv ψ τ) vBar
  have hdom : uBar ∈ effectiveDom ψ :=
    proxHilbert_erealScaleInv_mem_effectiveDom h.isProperClosedConvex hτ vBar
  have hsub :=
    smul_sub_proxHilbert_erealScaleInv_mem_subdifferential h.isProperClosedConvex hτ vBar
  rw [chiNor_apply, norm_eq_zero, add_eq_zero_iff_eq_neg] at hchi
  exact ⟨hdom, hchi ▸ hsub⟩

/-- If $\bar u$ is a composite critical point of $f + \psi$ and $\tau > 0$ under
`IsCompositePrelim V_H f ψ`, then $\bar v = \bar u - (1 / \tau) \nabla f(\bar u)$ satisfies
$\chi_{\mathrm{nor}}(\bar v; \tau) = 0$. -/
theorem chiNor_sub_inv_smul_gateauxGrad_eq_zero
    {V_H : Set H} {f : H → ℝ} {ψ : H → EReal} {τ : ℝ} {uBar : H}
    (h : IsCompositePrelim V_H f ψ) (hτ : 0 < τ) (hcrit : IsCompositeCriticalPt f ψ uBar) :
    chiNor f ψ τ (uBar - (1 / τ) • gateauxGrad f uBar) = 0 := by
  set vBar := uBar - (1 / τ) • gateauxGrad f uBar
  have hsmul : τ • (vBar - uBar) = -gateauxGrad f uBar := by
    simp only [vBar, sub_sub_cancel_left, smul_neg, smul_smul, one_div,
      mul_inv_cancel₀ hτ.ne', one_smul]
  have hprox : uBar = proxHilbert (erealScaleInv ψ τ) vBar :=
    (eq_proxHilbert_erealScaleInv_iff_mem_subdifferential h.isProperClosedConvex hτ).mpr
      (hsmul.symm ▸ hcrit.neg_gateauxGrad_mem_subdifferential)
  rw [chiNor_apply, ← hprox, hsmul, neg_add_cancel, norm_zero]

/-- Canonical criticality measure
$\chi_{\mathrm{can}}(u; \tau) = \|u - \mathrm{prox}_{\psi / \tau}(u - (1 / \tau) \nabla f(u))\|_H$.
-/
def chiCan (f : H → ℝ) (ψ : H → EReal) (τ : ℝ) (u : H) : ℝ :=
  ‖u - proxHilbert (erealScaleInv ψ τ) (u - (1 / τ) • gateauxGrad f u)‖

/-- Definitional unfolding of `chiCan`. -/
theorem chiCan_def (f : H → ℝ) (ψ : H → EReal) (τ : ℝ) (u : H) :
    chiCan f ψ τ u = ‖u - proxHilbert (erealScaleInv ψ τ) (u - (1 / τ) • gateauxGrad f u)‖ := by rfl

@[simp, grind =]
theorem chiCan_apply (f : H → ℝ) (ψ : H → EReal) (τ : ℝ) (u : H) :
    chiCan f ψ τ u = ‖u - proxHilbert (erealScaleInv ψ τ) (u - (1 / τ) • gateauxGrad f u)‖ := by rfl

/-- The canonical criticality measure is everywhere nonnegative. -/
theorem chiCan_nonneg (f : H → ℝ) (ψ : H → EReal) (τ : ℝ) (u : H) : 0 ≤ chiCan f ψ τ u :=
  norm_nonneg _

/-- Exact criticality characterization of `chiCan`: for $\tau > 0$ under
`IsCompositePrelim V_H f ψ`, $\chi_{\mathrm{can}}(u; \tau) = 0$ if and only if $u$ is a composite
critical point of $f + \psi$. -/
theorem chiCan_eq_zero_iff_isCompositeCriticalPt
    {V_H : Set H} {f : H → ℝ} {ψ : H → EReal} {τ : ℝ}
    (h : IsCompositePrelim V_H f ψ) (hτ : 0 < τ) (u : H) :
    chiCan f ψ τ u = 0 ↔ IsCompositeCriticalPt f ψ u := by
  rw [chiCan_apply, norm_eq_zero, sub_eq_zero,
    eq_proxHilbert_erealScaleInv_iff_mem_subdifferential h.isProperClosedConvex hτ,
    isCompositeCriticalPt_iff_neg_mem_subdifferential]
  have hsmul : τ • (u - (1 / τ) • gateauxGrad f u - u) = -gateauxGrad f u := by
    simp only [sub_sub_cancel_left, smul_neg, smul_smul, one_div, mul_inv_cancel₀ hτ.ne', one_smul]
  rw [hsmul]

/-- Upper bound on the canonical criticality measure at $u = \mathrm{prox}_{\psi / \tau}(v)$ in
terms of the normal map-based criticality measure: for $\tau > 0$ under
`IsCompositePrelim V_H f ψ`,
$\chi_{\mathrm{can}}(\mathrm{prox}_{\psi / \tau}(v); \tau) \le
(1 / \tau) \chi_{\mathrm{nor}}(v; \tau)$. -/
theorem chiCan_proxHilbert_le_div_chiNor
    {V_H : Set H} {f : H → ℝ} {ψ : H → EReal} {τ : ℝ}
    (h : IsCompositePrelim V_H f ψ) (hτ : 0 < τ) (v : H) :
    chiCan f ψ τ (proxHilbert (erealScaleInv ψ τ) v) ≤ (1 / τ) * chiNor f ψ τ v := by
  set u := proxHilbert (erealScaleInv ψ τ) v
  have hlip := norm_proxHilbert_erealScaleInv_sub_le h.isProperClosedConvex hτ v
    (u - (1 / τ) • gateauxGrad f u)
  have hvec : v - (u - (1 / τ) • gateauxGrad f u) =
      (1 / τ) • (τ • (v - u) + gateauxGrad f u) := by
    rw [smul_add, smul_smul, one_div, inv_mul_cancel₀ hτ.ne', one_smul, sub_sub_eq_add_sub,
      add_sub_right_comm]
  calc chiCan f ψ τ u
      = ‖proxHilbert (erealScaleInv ψ τ) v -
          proxHilbert (erealScaleInv ψ τ) (u - (1 / τ) • gateauxGrad f u)‖ := rfl
    _ ≤ ‖v - (u - (1 / τ) • gateauxGrad f u)‖ := hlip
    _ = ‖(1 / τ) • (τ • (v - u) + gateauxGrad f u)‖ := by rw [hvec]
    _ = (1 / τ) * chiNor f ψ τ v := by
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hτ.le), chiNor_apply]

/-- Regularized gap function
$\chi_{\mathrm{rgap}}(u; \tau) = \sup_{v \in \mathrm{dom}(\psi)}
\bigl\{ \langle \nabla f(u), u - v \rangle_H - (\tau / 2) \|u - v\|_H^2 + \psi(u) - \psi(v) \bigr\}$
valued in $\overline{\mathbb{R}}$. -/
def chiRgap (f : H → ℝ) (ψ : H → EReal) (τ : ℝ) (u : H) : EReal :=
  ⨆ v ∈ effectiveDom ψ,
    (((⟪gateauxGrad f u, u - v⟫_ℝ - (τ / 2) * ‖u - v‖ ^ 2 : ℝ) : EReal) + ψ u - ψ v)

/-- Definitional unfolding of `chiRgap`. -/
theorem chiRgap_def (f : H → ℝ) (ψ : H → EReal) (τ : ℝ) (u : H) :
    chiRgap f ψ τ u =
      ⨆ v ∈ effectiveDom ψ,
        (((⟪gateauxGrad f u, u - v⟫_ℝ - (τ / 2) * ‖u - v‖ ^ 2 : ℝ) : EReal) + ψ u - ψ v) := by
  rfl

@[simp, grind =]
theorem chiRgap_apply (f : H → ℝ) (ψ : H → EReal) (τ : ℝ) (u : H) :
    chiRgap f ψ τ u =
      ⨆ v ∈ effectiveDom ψ,
        (((⟪gateauxGrad f u, u - v⟫_ℝ - (τ / 2) * ‖u - v‖ ^ 2 : ℝ) : EReal) + ψ u - ψ v) := by
  rfl

/-- Outside $\mathrm{dom}(\psi)$ (in particular for $u \in V_H \setminus \mathrm{dom}(\psi)$), the
regularized gap function takes the value $\top = \infty$ under `IsCompositePrelim V_H f ψ` (valid
for arbitrary $\tau \in \mathbb{R}$). -/
theorem chiRgap_eq_top_of_notMem_effectiveDom
    {V_H : Set H} {f : H → ℝ} {ψ : H → EReal}
    (h : IsCompositePrelim V_H f ψ) (τ : ℝ) {u : H} (hu : u ∉ effectiveDom ψ) :
    chiRgap f ψ τ u = ⊤ := by
  obtain ⟨v₀, hv₀⟩ := h.nonempty_effectiveDom
  have hu_top : ψ u = ⊤ := notMem_effectiveDom_iff.mp hu
  have hv₀_coe : ψ v₀ = ((ψ v₀).toReal : EReal) :=
    (EReal.coe_toReal hv₀ (h.isProperClosedConvex.ne_bot v₀)).symm
  rw [chiRgap_apply, eq_top_iff]
  refine le_trans ?_ (le_biSup
    (fun v ↦ (((⟪gateauxGrad f u, u - v⟫_ℝ - (τ / 2) * ‖u - v‖ ^ 2 : ℝ) : EReal) + ψ u - ψ v))
    hv₀)
  rw [hu_top, hv₀_coe, EReal.coe_add_top, EReal.top_sub_coe]

/-- Under `IsCompositePrelim V_H f ψ`, the regularized gap function is nonnegative at every point
$u \in H$ (for arbitrary $\tau \in \mathbb{R}$). -/
theorem chiRgap_nonneg
    {V_H : Set H} {f : H → ℝ} {ψ : H → EReal}
    (h : IsCompositePrelim V_H f ψ) (τ : ℝ) (u : H) :
    0 ≤ chiRgap f ψ τ u := by
  by_cases hu : u ∈ effectiveDom ψ
  · rw [chiRgap_apply]
    refine le_trans ?_ (le_biSup
      (fun v ↦ (((⟪gateauxGrad f u, u - v⟫_ℝ - (τ / 2) * ‖u - v‖ ^ 2 : ℝ) : EReal) + ψ u - ψ v))
      hu)
    have hu_coe : ψ u = ((ψ u).toReal : EReal) :=
      (EReal.coe_toReal hu (h.isProperClosedConvex.ne_bot u)).symm
    rw [sub_self, inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero,
      EReal.coe_zero, zero_add, hu_coe, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  · rw [chiRgap_eq_top_of_notMem_effectiveDom h τ hu]
    exact le_top

/-- For $\tau \ge 0$, quadratic regularization decreases the gap functional:
$\chi_{\mathrm{rgap}}(u; \tau) \le \chi_{\mathrm{rgap}}(u; 0)$. -/
theorem chiRgap_le_chiRgap_zero
    (f : H → ℝ) (ψ : H → EReal) {τ : ℝ} (hτ : 0 ≤ τ) (u : H) :
    chiRgap f ψ τ u ≤ chiRgap f ψ 0 u := by
  rw [chiRgap_apply, chiRgap_apply]
  refine iSup₂_mono fun v _ ↦ ?_
  have hle : ⟪gateauxGrad f u, u - v⟫_ℝ - (τ / 2) * ‖u - v‖ ^ 2 ≤
      ⟪gateauxGrad f u, u - v⟫_ℝ - (0 / 2) * ‖u - v‖ ^ 2 := by
    have hsq : 0 ≤ (τ / 2) * ‖u - v‖ ^ 2 := mul_nonneg (div_nonneg hτ two_pos.le) (sq_nonneg _)
    linarith
  exact EReal.sub_le_sub (add_le_add_left (EReal.coe_le_coe_iff.mpr hle) (ψ u)) le_rfl

/-- Combined two-sided gap bound $0 \le \chi_{\mathrm{rgap}}(u; \tau) \le
\chi_{\mathrm{rgap}}(u; 0)$ for $\tau \ge 0$ under `IsCompositePrelim V_H f ψ`. -/
theorem chiRgap_nonneg_and_le_chiRgap_zero
    {V_H : Set H} {f : H → ℝ} {ψ : H → EReal} {τ : ℝ}
    (h : IsCompositePrelim V_H f ψ) (hτ : 0 ≤ τ) (u : H) :
    0 ≤ chiRgap f ψ τ u ∧ chiRgap f ψ τ u ≤ chiRgap f ψ 0 u :=
  ⟨chiRgap_nonneg h τ u, chiRgap_le_chiRgap_zero f ψ hτ u⟩

/-- Sublevel characterization of the regularized gap function: under `IsCompositePrelim V_H f ψ`,
$\chi_{\mathrm{rgap}}(u; \tau) \le \varepsilon$ if and only if $u \in \mathrm{dom}(\psi)$ and
$-(\tau / 2) \|u - v\|_H^2 - \varepsilon \le \langle \nabla f(u), v - u \rangle_H + \psi(v) -
\psi(u)$ for every $v \in H$ (valid for all $\tau, \varepsilon \in \mathbb{R}$). -/
theorem chiRgap_le_coe_iff
    {V_H : Set H} {f : H → ℝ} {ψ : H → EReal}
    (h : IsCompositePrelim V_H f ψ) (τ ε : ℝ) (u : H) :
    chiRgap f ψ τ u ≤ (ε : EReal) ↔
      u ∈ effectiveDom ψ ∧
        ∀ v : H,
          ((-(τ / 2) * ‖u - v‖ ^ 2 - ε : ℝ) : EReal) ≤
            ((⟪gateauxGrad f u, v - u⟫_ℝ : ℝ) : EReal) + ψ v - ψ u := by
  constructor
  · intro hle
    have hu_dom : u ∈ effectiveDom ψ := by
      by_contra hu_not
      rw [chiRgap_eq_top_of_notMem_effectiveDom h τ hu_not, top_le_iff] at hle
      exact EReal.coe_ne_top ε hle
    refine ⟨hu_dom, fun v ↦ ?_⟩
    have hu_coe : ψ u = ((ψ u).toReal : EReal) :=
      (EReal.coe_toReal hu_dom (h.isProperClosedConvex.ne_bot u)).symm
    by_cases hv_dom : v ∈ effectiveDom ψ
    · have hv_coe : ψ v = ((ψ v).toReal : EReal) :=
        (EReal.coe_toReal hv_dom (h.isProperClosedConvex.ne_bot v)).symm
      rw [chiRgap_apply, iSup₂_le_iff] at hle
      have hv_le := hle v hv_dom
      rw [hu_coe, hv_coe, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hv_le
      rw [hu_coe, hv_coe, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hinner : ⟪gateauxGrad f u, v - u⟫_ℝ = -⟪gateauxGrad f u, u - v⟫_ℝ := by
        rw [← neg_sub u v, inner_neg_right]
      linarith
    · rw [notMem_effectiveDom_iff.mp hv_dom, hu_coe, EReal.coe_add_top, EReal.top_sub_coe]
      exact le_top
  · rintro ⟨hu_dom, hvi⟩
    have hu_coe : ψ u = ((ψ u).toReal : EReal) :=
      (EReal.coe_toReal hu_dom (h.isProperClosedConvex.ne_bot u)).symm
    rw [chiRgap_apply, iSup₂_le_iff]
    intro v hv_dom
    have hv_coe : ψ v = ((ψ v).toReal : EReal) :=
      (EReal.coe_toReal hv_dom (h.isProperClosedConvex.ne_bot v)).symm
    have hv_ge := hvi v
    rw [hu_coe, hv_coe, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hv_ge ⊢
    have hinner : ⟪gateauxGrad f u, v - u⟫_ℝ = -⟪gateauxGrad f u, u - v⟫_ℝ := by
      rw [← neg_sub u v, inner_neg_right]
    linarith

/-- Vanishing of the unregularized gap function characterizes composite critical points: under
`IsCompositePrelim V_H f ψ`, $\chi_{\mathrm{rgap}}(u; 0) = 0$ if and only if $u$ is a composite
critical point of $f + \psi$. -/
theorem chiRgap_zero_eq_zero_iff_isCompositeCriticalPt
    {V_H : Set H} {f : H → ℝ} {ψ : H → EReal}
    (h : IsCompositePrelim V_H f ψ) (u : H) :
    chiRgap f ψ 0 u = 0 ↔ IsCompositeCriticalPt f ψ u := by
  have hle_iff : chiRgap f ψ 0 u ≤ (0 : ℝ) ↔ chiRgap f ψ 0 u = 0 :=
    ⟨fun hle ↦ le_antisymm hle (chiRgap_nonneg h 0 u), fun heq ↦ heq ▸ le_rfl⟩
  rw [← hle_iff, chiRgap_le_coe_iff h 0 0 u]
  refine and_congr_right fun hu_dom ↦ ?_
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
    h.isProperClosedConvex.ne_bot hu_dom]
  have hu_coe : ψ u = ((ψ u).toReal : EReal) :=
    (EReal.coe_toReal hu_dom (h.isProperClosedConvex.ne_bot u)).symm
  constructor
  · intro hvi z hz
    have hz_coe : ψ z = ((ψ z).toReal : EReal) :=
      (EReal.coe_toReal hz (h.isProperClosedConvex.ne_bot z)).symm
    have hz_ge := hvi z
    simp only [zero_div, zero_mul, neg_zero, sub_zero, EReal.coe_zero] at hz_ge
    rw [hu_coe, hz_coe, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_nonneg] at hz_ge
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]
    linarith
  · intro hsub v
    by_cases hv : ψ v = ⊤
    · rw [hv, hu_coe, EReal.coe_add_top, EReal.top_sub_coe]
      exact le_top
    · have hv_coe : ψ v = ((ψ v).toReal : EReal) :=
        (EReal.coe_toReal hv (h.isProperClosedConvex.ne_bot v)).symm
      have hv_le := hsub v hv
      rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hv_le
      simp only [zero_div, zero_mul, neg_zero, sub_zero, EReal.coe_zero]
      rw [hu_coe, hv_coe, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_nonneg]
      linarith

/-- Lower bound on the regularized gap function in terms of the squared canonical criticality
measure: for $\tau > 0$ and $\nu \in \mathbb{R}$ under `IsCompositePrelim V_H f ψ`,
$(\tau - \nu / 2) \chi_{\mathrm{can}}(u; \tau)^2 \le \chi_{\mathrm{rgap}}(u; \nu)$. -/
theorem coe_mul_chiCan_sq_le_chiRgap
    {V_H : Set H} {f : H → ℝ} {ψ : H → EReal} {τ : ℝ}
    (h : IsCompositePrelim V_H f ψ) (hτ : 0 < τ) (ν : ℝ) (u : H) :
    (((τ - ν / 2) * chiCan f ψ τ u ^ 2 : ℝ) : EReal) ≤ chiRgap f ψ ν u := by
  by_cases hu_dom : u ∈ effectiveDom ψ
  · set v := u - (1 / τ) • gateauxGrad f u
    set w := proxHilbert (erealScaleInv ψ τ) v
    have hw_dom : w ∈ effectiveDom ψ :=
      proxHilbert_erealScaleInv_mem_effectiveDom h.isProperClosedConvex hτ v
    have hvi := inner_sub_proxHilbert_erealScaleInv_add_div_le h.isProperClosedConvex hτ v hu_dom
    have hvi_mul : τ * ⟪u - w, v - w⟫_ℝ + (ψ w).toReal ≤ (ψ u).toReal := by
      have hmul := mul_le_mul_of_nonneg_left hvi hτ.le
      rw [mul_add, mul_div_cancel₀ _ hτ.ne', mul_div_cancel₀ _ hτ.ne'] at hmul
      exact hmul
    have huv : u - v = (1 / τ) • gateauxGrad f u := by simp [v]
    have hsq : τ * ‖u - w‖ ^ 2 = τ * ⟪u - w, v - w⟫_ℝ + ⟪gateauxGrad f u, u - w⟫_ℝ := by
      have hsplit : u - w = (v - w) + (u - v) := by abel
      calc τ * ‖u - w‖ ^ 2
          = τ * ⟪u - w, (v - w) + (u - v)⟫_ℝ := by
            rw [← hsplit, real_inner_self_eq_norm_sq]
        _ = τ * ⟪u - w, v - w⟫_ℝ + τ * ⟪u - w, (1 / τ) • gateauxGrad f u⟫_ℝ := by
            rw [inner_add_right, mul_add, huv]
        _ = τ * ⟪u - w, v - w⟫_ℝ + ⟪gateauxGrad f u, u - w⟫_ℝ := by
            rw [real_inner_smul_right, ← mul_assoc, one_div, mul_inv_cancel₀ hτ.ne', one_mul,
              real_inner_comm (u - w) (gateauxGrad f u)]
    have hreal : (τ - ν / 2) * ‖u - w‖ ^ 2 ≤
        (⟪gateauxGrad f u, u - w⟫_ℝ - (ν / 2) * ‖u - w‖ ^ 2) + (ψ u).toReal - (ψ w).toReal := by
      linarith
    have hu_coe : ψ u = ((ψ u).toReal : EReal) :=
      (EReal.coe_toReal hu_dom (h.isProperClosedConvex.ne_bot u)).symm
    have hw_coe : ψ w = ((ψ w).toReal : EReal) :=
      (EReal.coe_toReal hw_dom (h.isProperClosedConvex.ne_bot w)).symm
    rw [chiCan_apply, chiRgap_apply]
    refine le_trans ?_ (le_biSup
      (fun z ↦ (((⟪gateauxGrad f u, u - z⟫_ℝ - (ν / 2) * ‖u - z‖ ^ 2 : ℝ) : EReal) + ψ u - ψ z))
      hw_dom)
    rw [hu_coe, hw_coe, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact hreal
  · rw [chiRgap_eq_top_of_notMem_effectiveDom h ν hu_dom]
    exact le_top

/-- Unregularized ($\nu = 0$) specialization of `coe_mul_chiCan_sq_le_chiRgap`: for $\tau > 0$
under `IsCompositePrelim V_H f ψ`,
$\tau \chi_{\mathrm{can}}(u; \tau)^2 \le \chi_{\mathrm{rgap}}(u; 0)$. -/
theorem coe_mul_chiCan_sq_le_chiRgap_zero
    {V_H : Set H} {f : H → ℝ} {ψ : H → EReal} {τ : ℝ}
    (h : IsCompositePrelim V_H f ψ) (hτ : 0 < τ) (u : H) :
    ((τ * chiCan f ψ τ u ^ 2 : ℝ) : EReal) ≤ chiRgap f ψ 0 u := by
  simpa using coe_mul_chiCan_sq_le_chiRgap h hτ 0 u

/-! ### 6. Hilbert-space quadratic–indicator instantiation -/

/-- On any real Hilbert space $H$, constrained quadratic tracking
$\min_{u \in H} \frac{1}{2}\|u - u_0\|_H^2 + \delta_{H_0}(u)$ over a nonempty, closed, convex set
$H_0 \subseteq H$ satisfies `IsCompositePrelim Set.univ` with unique critical point
$\mathrm{proj}_{H_0}(u_0)$. -/
theorem isCompositePrelim_half_norm_sub_sq_charIndicator {H₀ : Set H}
    (hne : H₀.Nonempty) (hclosed : IsClosed H₀) (hconv : Convex ℝ H₀) (u₀ : H) :
    IsCompositePrelim Set.univ (fun u : H ↦ (1 / 2 : ℝ) * ‖u - u₀‖ ^ 2)
        (VariationalAnalysis.charIndicator H₀) ∧
      IsCompositeCriticalPt (fun u : H ↦ (1 / 2 : ℝ) * ‖u - u₀‖ ^ 2)
        (VariationalAnalysis.charIndicator H₀) (projHilbert H₀ u₀) := by
  let f : H → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u - u₀‖ ^ 2
  have hf_fderiv : ∀ u : H, HasFDerivAt f (InnerProductSpace.toDual ℝ H (u - u₀)) u := fun u ↦ by
    have hsub : HasFDerivAt (fun z : H ↦ z - u₀) (ContinuousLinearMap.id ℝ H) u :=
      (hasFDerivAt_id u).sub_const u₀
    refine (((hasStrictFDerivAt_norm_sq (u - u₀)).hasFDerivAt.comp u hsub).const_mul
      (1 / 2 : ℝ)).congr_fderiv ?_
    ext w
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul]
    ring
  have hprelim : IsCompositePrelim Set.univ f (VariationalAnalysis.charIndicator H₀) :=
    ⟨isProperClosedConvex_charIndicator hne hclosed hconv, isOpen_univ, subset_univ _,
      fun u _ ↦ (hf_fderiv u).differentiableAt.gateauxDifferentiableAt⟩
  set p := projHilbert H₀ u₀
  have hp_grad : gateauxGrad f p = p - u₀ :=
    gateauxGrad_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt.mpr (hf_fderiv p))
  have hp_mem : p ∈ effectiveDom (VariationalAnalysis.charIndicator H₀) := by
    rw [effectiveDom_charIndicator]
    exact projHilbert_mem hne hclosed hconv u₀
  have hp_sub : -gateauxGrad f p ∈
      TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator H₀) p := by
    rw [hp_grad, neg_sub, VariationalAnalysis.mem_subdifferential_charIndicator_iff]
    refine ⟨projHilbert_mem hne hclosed hconv u₀, fun z hz ↦ ?_⟩
    rw [innerₗ_apply_apply, real_inner_comm]
    dsimp only [p]
    rw [projHilbert_eq_hilbertProjection hne hclosed hconv u₀]
    exact GameTheory.inner_hilbertProjection_le_zero hne hclosed.isComplete hconv u₀ hz
  exact ⟨hprelim, hp_mem, hp_sub⟩

end GateauxGradAndCriticality

end Papers.arxiv_2402_15948

end
