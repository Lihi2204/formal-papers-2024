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
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Gap Function-Based Error Estimates for Discretized Composite Optimization

This module formalizes unregularized gap function-based *a posteriori* error estimates for subspace
discretizations of infinite-dimensional composite optimization problems whose nonsmooth regularizer
decomposes into a real-valued convex penalty $\phi$ plus the characteristic indicator of a bounded,
closed, convex, nonempty admissible control set $U_{\mathrm{ad}} \subseteq U$.

Working on a real Hilbert control space $U$ with state Banach space $Y$, Gelfand pivot
embedding $\iota : \widehat{U} \to U$, and closed subspace discretizations $(U_h)_{h > 0}$ and
$(Y_h)_{h > 0}$, we develop:

1. **Admissible-set composite regularizers and weak-compactness closedness of
   $\Pi_h U_{\mathrm{ad}}$**:
   `admissibleReg` and `discAdmissibleReg`, characterization of their
   effective domains, norm-closedness of the orthogonal-projection image $\Pi_K U_{\mathrm{ad}}$ of
   any closed, convex, bounded subset $U_{\mathrm{ad}} \subseteq U$ via Hilbert-space reflexivity
   and weak compactness, and proper closed convexity of both regularizers.
2. **Continuous and discretized unregularized gap functions**:
   `chiGap` and `chiGapDisc`, equivalence of `chiGapDisc` with the
   subspace gap function on $U_h$, finiteness of `chiGap` even outside $\mathrm{dom}(\psi) =
   U_{\mathrm{ad}}$ when $\phi$ is Lipschitz on bounded $U_{\mathrm{ad}}$, agreement with
   $\chi_{\mathrm{rgap}}(\cdot; 0)$ on $U_{\mathrm{ad}}$, and the canonical criticality lower bound
   $\tau \chi_{\mathrm{can}}(u; \tau)^2 \le \chi_{\mathrm{gap}}(u)$ for $u \in U_{\mathrm{ad}}$.
3. **Metric-projection approximation hypothesis**:
   `IsProjApproximation`, quantifying uniform approximation between
   $\mathrm{proj}_{U_{\mathrm{ad}}}$ and $\mathrm{proj}_{\Pi_h U_{\mathrm{ad}}}$ on $U_h$.
4. **Gap function-based error bounds and sharpness counterexamples on $\ell^2(\mathbb{N})$**:
   quantitative bounds on $\chi_{\mathrm{gap}}(\mathrm{proj}_{U_{\mathrm{ad}}}(u_h))$ in terms of
   $\chi_{\mathrm{gap}, h}(u_h)$ both for arbitrary continuous embeddings
   $\iota : \widehat{U} \to U$ (`chiGap_projHilbert_le_general`) and for nonexpansive embeddings
   $\|\iota\| \le 1$ (`chiGap_projHilbert_le_of_norm_le_one`) when
   $u_h \in W_U \cap \Pi_h U_{\mathrm{ad}}$, together with infinite-dimensional counterexamples
   on $\ell^2(\mathbb{N})$ showing that neither discrete feasibility $u_h \in \Pi_h U_{\mathrm{ad}}$
   nor the operator-norm factor $\|\iota\|$ can be omitted under the standing assumptions alone.

## Main declarations

* `admissibleReg`, `effectiveDom_admissibleReg`,
  `discAdmissibleReg`, `effectiveDom_discAdmissibleReg`,
  `image_coe_effectiveDom_discAdmissibleReg`: continuous and subspace-discretized
  admissible-set regularizers $\psi = \phi + \delta_{U_{\mathrm{ad}}}$ and
  $\psi_h = \phi + \delta_{\Pi_h U_{\mathrm{ad}}}$.
* `isClosed_image_starProjection_of_isClosed_convex_isBounded`,
  `isProperClosedConvex_admissibleReg`,
  `isProperClosedConvex_discAdmissibleReg`: norm-closedness of $\Pi_K U_{\mathrm{ad}}$
  via weak compactness and proper closed convexity of $\psi$ and $\psi_h$.
* `chiGap`, `chiGapDisc`, `chiGapDisc_eq_chiGap_subspace`,
  `chiGap_lt_top_of_lipschitzOn`, `chiGap_eq_chiRgap_zero_of_mem`,
  `chiGap_nonneg_of_mem`, `coe_mul_chiCan_sq_le_chiGap`,
  `chiGap_eq_zero_iff_isCompositeCriticalPt_of_mem`: unregularized gap functions,
  finiteness outside $U_{\mathrm{ad}}$, and relation to $\chi_{\mathrm{rgap}}$ and
  $\chi_{\mathrm{can}}$.
* `IsProjApproximation`: metric-projection error-rate hypothesis between $U_{\mathrm{ad}}$
  and $\Pi_h U_{\mathrm{ad}}$ over $U_h$.
* `nonempty_isClosed_convex_isBounded_of_admissibleReg`,
  `chiGap_projHilbert_le_general`,
  `chiGap_projHilbert_le_of_norm_le_one`: *a posteriori* gap error bounds at
  $\bar u_h = \mathrm{proj}_{U_{\mathrm{ad}}}(u_h)$ for discretely feasible $u_h \in W_U \cap
  \Pi_h U_{\mathrm{ad}}$.
* `exists_counterexample_gap_without_discrete_feasibility`,
  `exists_counterexample_gap_without_embedding_norm_le_one`: $\ell^2(\mathbb{N})$
  counterexamples when $u_h \notin \Pi_h U_{\mathrm{ad}}$ or $\|\iota\| > 1$.

## Source correspondence

Read against `ErrorEstimates4PDE-arXiv.tex` (`arXiv:2402.15948v1`),
Section 4.3 (`\label{subsection:gapfunction}`, lines 1137–1295):

* `\label{eq:compositephi}` (lines 1142–1155):
  `admissibleReg`, `effectiveDom_admissibleReg`,
  `discAdmissibleReg`, `effectiveDom_discAdmissibleReg`,
  `image_coe_effectiveDom_discAdmissibleReg`,
  `isClosed_image_starProjection_of_isClosed_convex_isBounded`,
  `isProperClosedConvex_admissibleReg`,
  `isProperClosedConvex_discAdmissibleReg`.
* `\label{eq:chivar}` and `\label{eq:chivarh}` (lines 1157–1186):
  `chiGap`, `chiGapDisc`, `chiGapDisc_eq_chiGap_subspace`,
  `chiGap_lt_top_of_lipschitzOn`, `chiGap_eq_chiRgap_zero_of_mem`,
  `chiGap_nonneg_of_mem`, `coe_mul_chiCan_sq_le_chiGap`,
  `chiGap_eq_zero_iff_isCompositeCriticalPt_of_mem`.
* `\label{assumption:proj}` (Assumption 7, lines 1191–1203):
  `IsProjApproximation`.
* `\label{thm:gapbased}` (Theorem 3, lines 1208–1284):
  `nonempty_isClosed_convex_isBounded_of_admissibleReg`,
  `chiGap_projHilbert_le_general`,
  `chiGap_projHilbert_le_of_norm_le_one`,
  `exists_counterexample_gap_without_discrete_feasibility`,
  `exists_counterexample_gap_without_embedding_norm_le_one`.

## Formalization notes

* **Theorem 3 (`\label{thm:gapbased}`, `arXiv:2402.15948v1`, Section 4.3, lines 1208–1284)**:
  The printed statement quantifies over all $u_h \in W_U \cap U_h$ and writes the first projection
  term as $(\ell_{\nabla \widehat{J}} + L_\phi) \rho_{\mathrm{proj}}(h)$. Two implicit conditions
  are used in the proof:
  1. *Discrete feasibility $u_h \in \Pi_h U_{\mathrm{ad}}$*: Assumption 7
     (`\label{assumption:proj}`) bounds
     $\|\mathrm{proj}_{U_{\mathrm{ad}}}(u_h) - \mathrm{proj}_{\Pi_h U_{\mathrm{ad}}}(u_h)\|_U
     \le \rho_{\mathrm{proj}}(h)$, which equals $\|\bar u_h - u_h\|_U$ (used on lines 1258–1265 and
     1272) when $\mathrm{proj}_{\Pi_h U_{\mathrm{ad}}}(u_h) = u_h$, i.e.,
     $u_h \in \Pi_h U_{\mathrm{ad}} = \mathrm{dom}(\psi_h)$. On $U = \widehat{U} =
     \ell^2(\mathbb{N})$ with $U_h = U$, $U_{\mathrm{ad}} = \{0\}$, $W_U = \overline{B}(0, 2)$,
     $J(y, u) = -\frac{1}{2}\|u\|_U^2$, $\phi = 0$, and $\rho_\Pi = \rho_{\mathrm{proj}} =
     \rho_{\nabla \widehat{J}} = 0$, the point $u_h = e_0 \in (W_U \cap U_h) \setminus
     \Pi_h U_{\mathrm{ad}}$ satisfies $\chi_{\mathrm{gap}}(\bar u_h) = 0 > -1 =
     \chi_{\mathrm{gap}, h}(u_h)$ while all error terms vanish
     (`exists_counterexample_gap_without_discrete_feasibility`).
  2. *Embedding operator norm $\|\iota_{\widehat{U}, U}\|$*: Assumption 4(a)
     (`\label{assumption:gelfand-projection}`) requires $\iota_{\widehat{U}, U} : \widehat{U} \to U$
     to be continuous without normalizing $\|\iota_{\widehat{U}, U}\| \le 1$, so Assumption 5(c)
     gives $\|\nabla \widehat{J}(u_h)\|_U \le \|\iota_{\widehat{U}, U}\| \ell_{\nabla \widehat{J}}$
     rather than $\ell_{\nabla \widehat{J}}$. Even when $u_h \in \Pi_h U_{\mathrm{ad}}$ and every
     $U_h$ is finite-dimensional, scaling the $e_0$-direction of $\iota$ on $\ell^2(\mathbb{N})$
     produces an instance satisfying all standing assumptions where the unscaled bound fails
     (`exists_counterexample_gap_without_embedding_norm_le_one`). Note also that line 1259 bounds
     $(\nabla \widehat{J}(\bar u_h), \bar u_h - u_h)_U$ using $\ell_{\nabla \widehat{J}}$ even
     though Assumption 5(c) applies on $W_U \cap U_h$ rather than at $\bar u_h$; decomposing around
     $\nabla \widehat{J}(u_h)$ avoids any extra term and yields both the general
     $\|\iota\|$-explicit bound (`chiGap_projHilbert_le_general`) and, under $\|\iota\| \le 1$ (as
     holds for standard $H^1(\Omega) \hookrightarrow L^2(\Omega)$ embeddings), the exact printed
     formula (`chiGap_projHilbert_le_of_norm_le_one`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2402_15948

/-! ### 1. Composite admissible-set regularizers and weak-compactness closedness -/

section AdmissibleRegDefs

variable {U : Type*}

/-- Continuous admissible-set regularizer
$\psi(u) = \phi(u) + \delta_{U_{\mathrm{ad}}}(u)$ combining a real-valued penalty
$\phi : U \to \mathbb{R}$ with the characteristic indicator of $U_{\mathrm{ad}} \subseteq U$. -/
def admissibleReg (φ : U → ℝ) (U_ad : Set U) (u : U) : EReal :=
  (φ u : EReal) + VariationalAnalysis.charIndicator U_ad u

/-- Definitional unfolding of `admissibleReg`. -/
theorem admissibleReg_def (φ : U → ℝ) (U_ad : Set U) (u : U) :
    admissibleReg φ U_ad u = (φ u : EReal) + VariationalAnalysis.charIndicator U_ad u := by rfl

@[simp, grind =]
theorem admissibleReg_apply (φ : U → ℝ) (U_ad : Set U) (u : U) :
    admissibleReg φ U_ad u = (φ u : EReal) + VariationalAnalysis.charIndicator U_ad u := by rfl

/-- On $U_{\mathrm{ad}}$, `admissibleReg φ U_ad u` reduces to `(φ u : EReal)`. -/
theorem admissibleReg_of_mem {φ : U → ℝ} {U_ad : Set U} {u : U} (hu : u ∈ U_ad) :
    admissibleReg φ U_ad u = (φ u : EReal) := by
  rw [admissibleReg_apply, VariationalAnalysis.charIndicator_of_mem hu, add_zero]

/-- Outside $U_{\mathrm{ad}}$, `admissibleReg φ U_ad u` equals $\top = \infty$. -/
theorem admissibleReg_of_notMem {φ : U → ℝ} {U_ad : Set U} {u : U} (hu : u ∉ U_ad) :
    admissibleReg φ U_ad u = ⊤ := by
  rw [admissibleReg_apply, VariationalAnalysis.charIndicator_of_notMem hu, EReal.coe_add_top]

/-- `admissibleReg φ U_ad` never takes the value $\bot = -\infty$. -/
theorem admissibleReg_ne_bot (φ : U → ℝ) (U_ad : Set U) (u : U) :
    admissibleReg φ U_ad u ≠ ⊥ := by
  by_cases hu : u ∈ U_ad
  · rw [admissibleReg_of_mem hu]; exact EReal.coe_ne_bot _
  · rw [admissibleReg_of_notMem hu]; exact top_ne_bot

/-- The effective domain of `admissibleReg φ U_ad` is $U_{\mathrm{ad}}$. -/
@[simp]
theorem effectiveDom_admissibleReg (φ : U → ℝ) (U_ad : Set U) :
    effectiveDom (admissibleReg φ U_ad) = U_ad := by
  ext u
  rw [mem_effectiveDom_iff]
  by_cases hu : u ∈ U_ad
  · rw [admissibleReg_of_mem hu]; exact ⟨fun _ ↦ hu, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [admissibleReg_of_notMem hu]; exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hu⟩

end AdmissibleRegDefs

section DiscAdmissibleRegDefs

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Subspace-discretized admissible-set regularizer
$\psi_h(u_h) = \phi(u_h) + \delta_{\Pi_h U_{\mathrm{ad}}}(u_h)$ on $U_h$. -/
def discAdmissibleReg (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)]
    (φ : U → ℝ) (U_ad : Set U) (h : ℝ) (u_h : U_h h) : EReal :=
  (φ (u_h : U) : EReal) +
    VariationalAnalysis.charIndicator
      {z_h : U_h h | (z_h : U) ∈ (U_h h).starProjection '' U_ad} u_h

/-- Definitional unfolding of `discAdmissibleReg`. -/
theorem discAdmissibleReg_def (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)]
    (φ : U → ℝ) (U_ad : Set U) (h : ℝ) (u_h : U_h h) :
    discAdmissibleReg U_h φ U_ad h u_h =
      (φ (u_h : U) : EReal) +
        VariationalAnalysis.charIndicator
          {z_h : U_h h | (z_h : U) ∈ (U_h h).starProjection '' U_ad} u_h := by rfl

@[simp, grind =]
theorem discAdmissibleReg_apply (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)]
    (φ : U → ℝ) (U_ad : Set U) (h : ℝ) (u_h : U_h h) :
    discAdmissibleReg U_h φ U_ad h u_h =
      (φ (u_h : U) : EReal) +
        VariationalAnalysis.charIndicator
          {z_h : U_h h | (z_h : U) ∈ (U_h h).starProjection '' U_ad} u_h := by rfl

/-- `discAdmissibleReg` is `admissibleReg` on the Hilbert subspace $U_h$ with restricted penalty
$z_h \mapsto \phi(z_h)$ and admissible set $\{z_h \in U_h \mid z_h \in \Pi_h U_{\mathrm{ad}}\}$. -/
theorem discAdmissibleReg_eq_admissibleReg (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)]
    (φ : U → ℝ) (U_ad : Set U) (h : ℝ) (u_h : U_h h) :
    discAdmissibleReg U_h φ U_ad h u_h =
      admissibleReg (fun z_h : U_h h ↦ φ (z_h : U))
        {z_h : U_h h | (z_h : U) ∈ (U_h h).starProjection '' U_ad} u_h := by rfl

/-- The effective domain of `discAdmissibleReg U_h φ U_ad h` is
$\{z_h \in U_h \mid (z_h : U) \in \Pi_h U_{\mathrm{ad}}\}$. -/
@[simp]
theorem effectiveDom_discAdmissibleReg (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)]
    (φ : U → ℝ) (U_ad : Set U) (h : ℝ) :
    effectiveDom (discAdmissibleReg U_h φ U_ad h) =
      {z_h : U_h h | (z_h : U) ∈ (U_h h).starProjection '' U_ad} :=
  effectiveDom_admissibleReg (fun z_h : U_h h ↦ φ (z_h : U))
    {z_h : U_h h | (z_h : U) ∈ (U_h h).starProjection '' U_ad}

/-- Ambient image of `effectiveDom (discAdmissibleReg U_h φ U_ad h)` in $U$ equals
$\Pi_h U_{\mathrm{ad}}$. -/
theorem image_coe_effectiveDom_discAdmissibleReg
    (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)]
    (φ : U → ℝ) (U_ad : Set U) (h : ℝ) :
    (Subtype.val : U_h h → U) '' effectiveDom (discAdmissibleReg U_h φ U_ad h) =
      (U_h h).starProjection '' U_ad := by
  rw [effectiveDom_discAdmissibleReg]
  ext x
  constructor
  · rintro ⟨z_h, hz_h, rfl⟩
    exact hz_h
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(U_h h).orthogonalProjectionOnto u, ⟨u, hu, rfl⟩,
      Submodule.coe_orthogonalProjectionOnto_apply (U_h h) u⟩

end DiscAdmissibleRegDefs

section ProperClosedConvexAdmissibleReg

private lemma surjective_inclusionInDoubleDual_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := fun Φ ↦ by
  let D := InnerProductSpace.toDual ℝ H
  let ψ : StrongDual ℝ H := Φ.comp D.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨D.symm ψ, ContinuousLinearMap.ext fun f ↦ ?_⟩
  obtain ⟨y, rfl⟩ := D.surjective f
  exact InnerProductSpace.toDual_apply_apply.trans
    ((real_inner_comm (D.symm ψ) y).trans InnerProductSpace.toDual_symm_apply)

/-- **Weak-compactness closedness of orthogonal projections of closed convex bounded sets**:
on any real Hilbert space $U$, if $U_{\mathrm{ad}} \subseteq U$ is closed, convex, and bounded,
then for every complete subspace $K \subseteq U$, its orthogonal projection image
$\Pi_K U_{\mathrm{ad}}$ is norm-closed (as well as convex and bounded, and nonempty whenever
$U_{\mathrm{ad}}$ is nonempty). -/
theorem isClosed_image_starProjection_of_isClosed_convex_isBounded
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (K : Submodule ℝ U) [CompleteSpace K] {U_ad : Set U}
    (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad) (hbdd : Bornology.IsBounded U_ad) :
    IsClosed (K.starProjection '' U_ad) := by
  have hwk_comp : IsCompact (toWeakSpace ℝ U '' U_ad) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      surjective_inclusionInDoubleDual_hilbert hclosed hconv hbdd
  let Tw : WeakSpace ℝ U → WeakSpace ℝ U :=
    fun w ↦ toWeakSpace ℝ U (K.starProjection ((toWeakSpace ℝ U).symm w))
  have hTw_cont : Continuous Tw :=
    WeakBilin.continuous_of_continuous_eval _ fun f ↦
      WeakBilin.eval_continuous _ (f.comp K.starProjection)
  have himg : Tw '' (toWeakSpace ℝ U '' U_ad) = toWeakSpace ℝ U '' (K.starProjection '' U_ad) := by
    rw [← Set.image_comp]
    ext w
    simp only [Tw, Set.mem_image, Function.comp_apply, LinearEquiv.symm_apply_apply,
      exists_exists_and_eq_and]
  have hwk_closed : IsClosed (toWeakSpace ℝ U '' (K.starProjection '' U_ad)) :=
    (himg ▸ hwk_comp.image hTw_cont).isClosed
  have hpre : (toWeakSpace ℝ U) ⁻¹' (toWeakSpace ℝ U '' (K.starProjection '' U_ad)) =
      K.starProjection '' U_ad :=
    Set.preimage_image_eq _ (toWeakSpace ℝ U).injective
  exact hpre ▸ hwk_closed.preimage (map_continuous (toWeakSpaceCLM ℝ U))

/-- If $U_{\mathrm{ad}} \subseteq U$ is nonempty and closed, and $\phi : U \to \mathbb{R}$ is
convex and continuous on $U_{\mathrm{ad}}$, then `admissibleReg φ U_ad` is proper, closed, and
convex. -/
theorem isProperClosedConvex_admissibleReg
    {U : Type*} [TopologicalSpace U] [AddCommMonoid U] [SMul ℝ U]
    {φ : U → ℝ} {U_ad : Set U}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad)
    (hconv : ConvexOn ℝ U_ad φ) (hcont : ContinuousOn φ U_ad) :
    IsProperClosedConvex (admissibleReg φ U_ad) := by
  obtain ⟨u₀, hu₀⟩ := hne
  have hproper : TauCeti.IsProper (admissibleReg φ U_ad) :=
    TauCeti.isProper_iff.mpr ⟨admissibleReg_ne_bot φ U_ad, u₀,
      by rw [admissibleReg_of_mem hu₀]; exact EReal.coe_ne_top _⟩
  have hlsc : LowerSemicontinuous (admissibleReg φ U_ad) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y with
    | bot =>
      have hemp : admissibleReg φ U_ad ⁻¹' Set.Iic ⊥ = ∅ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, Set.mem_empty_iff_false, iff_false]
        exact admissibleReg_ne_bot φ U_ad u
      rw [hemp]; exact isClosed_empty
    | coe r =>
      have heq : admissibleReg φ U_ad ⁻¹' Set.Iic (r : EReal) = U_ad ∩ φ ⁻¹' Set.Iic r := by
        ext u
        by_cases hu : u ∈ U_ad
        · simp [hu]
        · simp [hu]
      rw [heq]
      exact hcont.preimage_isClosed_of_isClosed hclosed isClosed_Iic
    | top =>
      have huniv : admissibleReg φ U_ad ⁻¹' Set.Iic ⊤ = Set.univ := by
        ext u; simp
      rw [huniv]; exact isClosed_univ
  have hepi : Convex ℝ {p : U × ℝ | admissibleReg φ U_ad p.1 ≤ p.2} := by
    classical
    have hite : ∀ x : U,
        admissibleReg φ U_ad x = if x ∈ U_ad then (φ x : EReal) else ⊤ := fun x ↦ by
      by_cases hx : x ∈ U_ad
      · simp [hx]
      · simp [hx]
    simpa only [hite] using TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv
  exact isProperClosedConvex_iff.mpr ⟨hproper, hlsc, hepi⟩

/-- On any real Hilbert space $U$, if $U_{\mathrm{ad}} \subseteq U$ is nonempty, closed, convex,
and bounded, and $\phi : U \to \mathbb{R}$ is convex and continuous on $\Pi_h U_{\mathrm{ad}}$,
then `discAdmissibleReg U_h φ U_ad h` is proper, closed, and convex on $U_h$. -/
theorem isProperClosedConvex_discAdmissibleReg
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)]
    {φ : U → ℝ} {U_ad : Set U} (h : ℝ)
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv_set : Convex ℝ U_ad)
    (hbdd : Bornology.IsBounded U_ad)
    (hconv_φ : ConvexOn ℝ ((U_h h).starProjection '' U_ad) φ)
    (hcont_φ : ContinuousOn φ ((U_h h).starProjection '' U_ad)) :
    IsProperClosedConvex (discAdmissibleReg U_h φ U_ad h) := by
  let S_h : Set (U_h h) := {z_h : U_h h | (z_h : U) ∈ (U_h h).starProjection '' U_ad}
  obtain ⟨u₀, hu₀⟩ := hne
  have hS_ne : S_h.Nonempty :=
    ⟨(U_h h).orthogonalProjectionOnto u₀, u₀, hu₀,
      (Submodule.coe_orthogonalProjectionOnto_apply (U_h h) u₀).symm⟩
  have hS_closed : IsClosed S_h :=
    (isClosed_image_starProjection_of_isClosed_convex_isBounded (U_h h) hclosed hconv_set
      hbdd).preimage continuous_subtype_val
  have hS_conv_φ : ConvexOn ℝ S_h (fun z_h : U_h h ↦ φ (z_h : U)) := by
    refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
    · exact hconv_φ.1 hx hy ha hb hab
    · exact hconv_φ.2 hx hy ha hb hab
  have hS_cont_φ : ContinuousOn (fun z_h : U_h h ↦ φ (z_h : U)) S_h :=
    hcont_φ.comp continuous_subtype_val.continuousOn fun _ hz ↦ hz
  exact isProperClosedConvex_admissibleReg hS_ne hS_closed hS_conv_φ hS_cont_φ

end ProperClosedConvexAdmissibleReg

/-! ### 2. Continuous and discretized unregularized gap functions -/

section GapFunctions

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Unregularized composite gap function
$\chi_{\mathrm{gap}}(u) = \sup_{v \in U_{\mathrm{ad}}}
\bigl\{\langle \nabla f(u), u - v \rangle_U + \phi(u) - \phi(v)\bigr\}$ valued in
$\overline{\mathbb{R}}$. -/
def chiGap (f : U → ℝ) (φ : U → ℝ) (U_ad : Set U) (u : U) : EReal :=
  ⨆ v ∈ U_ad, (((⟪gateauxGrad f u, u - v⟫_ℝ + φ u - φ v : ℝ)) : EReal)

/-- Definitional unfolding of `chiGap`. -/
theorem chiGap_def (f : U → ℝ) (φ : U → ℝ) (U_ad : Set U) (u : U) :
    chiGap f φ U_ad u =
      ⨆ v ∈ U_ad, (((⟪gateauxGrad f u, u - v⟫_ℝ + φ u - φ v : ℝ)) : EReal) := by rfl

@[simp, grind =]
theorem chiGap_apply (f : U → ℝ) (φ : U → ℝ) (U_ad : Set U) (u : U) :
    chiGap f φ U_ad u =
      ⨆ v ∈ U_ad, (((⟪gateauxGrad f u, u - v⟫_ℝ + φ u - φ v : ℝ)) : EReal) := by rfl

/-- Discretized unregularized gap function
$\chi_{\mathrm{gap}, h}(u_h) = \sup_{v_h \in \Pi_h U_{\mathrm{ad}}}
\bigl\{\langle \nabla \widehat{j}_h(u_h), u_h - v_h \rangle_U + \phi(u_h) - \phi(v_h)\bigr\}$
for $u_h \in U_h$. -/
def chiGapDisc {Y : Type*} [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]
    (J : Y × U → ℝ) (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)]
    (Y_h : ℝ → Submodule ℝ Y) (S_h : (h : ℝ) → U → Y_h h)
    (φ : U → ℝ) (U_ad : Set U) (h : ℝ) (u_h : U_h h) : EReal :=
  ⨆ v_h ∈ (U_h h).starProjection '' U_ad,
    (((⟪((gateauxGrad (discSubspaceObj J U_h Y_h S_h h) u_h : U_h h) : U),
        (u_h : U) - v_h⟫_ℝ + φ (u_h : U) - φ v_h : ℝ)) : EReal)

omit [CompleteSpace U] in
/-- Definitional unfolding of `chiGapDisc`. -/
theorem chiGapDisc_def {Y : Type*} [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]
    (J : Y × U → ℝ) (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)]
    (Y_h : ℝ → Submodule ℝ Y) (S_h : (h : ℝ) → U → Y_h h)
    (φ : U → ℝ) (U_ad : Set U) (h : ℝ) (u_h : U_h h) :
    chiGapDisc J U_h Y_h S_h φ U_ad h u_h =
      ⨆ v_h ∈ (U_h h).starProjection '' U_ad,
        (((⟪((gateauxGrad (discSubspaceObj J U_h Y_h S_h h) u_h : U_h h) : U),
            (u_h : U) - v_h⟫_ℝ + φ (u_h : U) - φ v_h : ℝ)) : EReal) := by rfl

omit [CompleteSpace U] in
@[simp, grind =]
theorem chiGapDisc_apply {Y : Type*} [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]
    (J : Y × U → ℝ) (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)]
    (Y_h : ℝ → Submodule ℝ Y) (S_h : (h : ℝ) → U → Y_h h)
    (φ : U → ℝ) (U_ad : Set U) (h : ℝ) (u_h : U_h h) :
    chiGapDisc J U_h Y_h S_h φ U_ad h u_h =
      ⨆ v_h ∈ (U_h h).starProjection '' U_ad,
        (((⟪((gateauxGrad (discSubspaceObj J U_h Y_h S_h h) u_h : U_h h) : U),
            (u_h : U) - v_h⟫_ℝ + φ (u_h : U) - φ v_h : ℝ)) : EReal) := by rfl

omit [CompleteSpace U] in
/-- `chiGapDisc` agrees with `chiGap` evaluated on the Hilbert subspace $U_h$ with objective
`discSubspaceObj J U_h Y_h S_h h`, restricted penalty $z_h \mapsto \phi(z_h)$, and discrete
admissible set $\{z_h \in U_h \mid (z_h : U) \in \Pi_h U_{\mathrm{ad}}\}$. -/
theorem chiGapDisc_eq_chiGap_subspace {Y : Type*} [TopologicalSpace Y] [AddCommMonoid Y]
    [Module ℝ Y] (J : Y × U → ℝ) (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)]
    (Y_h : ℝ → Submodule ℝ Y) (S_h : (h : ℝ) → U → Y_h h)
    (φ : U → ℝ) (U_ad : Set U) (h : ℝ) (u_h : U_h h) :
    chiGapDisc J U_h Y_h S_h φ U_ad h u_h =
      chiGap (discSubspaceObj J U_h Y_h S_h h) (fun z_h : U_h h ↦ φ (z_h : U))
        {z_h : U_h h | (z_h : U) ∈ (U_h h).starProjection '' U_ad} u_h := by
  rw [chiGapDisc_apply, chiGap_apply]
  refine le_antisymm (iSup₂_le fun v_h hv_h ↦ ?_) (iSup₂_le fun z_h hz_h ↦ ?_)
  · obtain ⟨v, hv, rfl⟩ := hv_h
    let z_h : U_h h := (U_h h).orthogonalProjectionOnto v
    have hz_mem : z_h ∈ {w_h : U_h h | (w_h : U) ∈ (U_h h).starProjection '' U_ad} :=
      ⟨v, hv, (Submodule.coe_orthogonalProjectionOnto_apply (U_h h) v).symm⟩
    have hz_coe : (z_h : U) = (U_h h).starProjection v :=
      Submodule.coe_orthogonalProjectionOnto_apply (U_h h) v
    refine le_trans ?_ (le_biSup
      (fun w_h : U_h h ↦
        (((⟪gateauxGrad (discSubspaceObj J U_h Y_h S_h h) u_h, u_h - w_h⟫_ℝ +
            φ (u_h : U) - φ (w_h : U) : ℝ)) : EReal))
      hz_mem)
    rw [Submodule.coe_inner, Submodule.coe_sub, hz_coe]
  · refine le_trans ?_ (le_biSup
      (fun v_h : U ↦
        (((⟪((gateauxGrad (discSubspaceObj J U_h Y_h S_h h) u_h : U_h h) : U),
            (u_h : U) - v_h⟫_ℝ + φ (u_h : U) - φ v_h : ℝ)) : EReal))
      hz_h)
    rw [Submodule.coe_inner, Submodule.coe_sub]

/-- **Global finiteness of `chiGap` outside $\mathrm{dom}(\psi)$**: if $U_{\mathrm{ad}}$ is
nonempty and bounded and $\phi$ is Lipschitz continuous on $U_{\mathrm{ad}}$, then for every
$u \in U$ (including $u \notin U_{\mathrm{ad}}$), $\chi_{\mathrm{gap}}(u)$ is finite
($\chi_{\mathrm{gap}}(u) \neq \bot$ and $\chi_{\mathrm{gap}}(u) < \top$). -/
theorem chiGap_lt_top_of_lipschitzOn (f : U → ℝ) {φ : U → ℝ} {U_ad : Set U}
    (hne : U_ad.Nonempty) (hbdd : Bornology.IsBounded U_ad)
    (hLip : ∃ L_φ ≥ 0, ∀ v₁ ∈ U_ad, ∀ v₂ ∈ U_ad, |φ v₁ - φ v₂| ≤ L_φ * ‖v₁ - v₂‖)
    (u : U) :
    chiGap f φ U_ad u ≠ ⊥ ∧ chiGap f φ U_ad u < ⊤ := by
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨L_φ, hLφ, hφ_lip⟩ := hLip
  constructor
  · intro hbot
    have hle : (((⟪gateauxGrad f u, u - v₀⟫_ℝ + φ u - φ v₀ : ℝ)) : EReal) ≤
        chiGap f φ U_ad u := by
      rw [chiGap_apply]
      exact le_biSup
        (fun v ↦ (((⟪gateauxGrad f u, u - v⟫_ℝ + φ u - φ v : ℝ)) : EReal)) hv₀
    rw [hbot, le_bot_iff] at hle
    exact EReal.coe_ne_bot _ hle
  · set D := Metric.diam U_ad
    let M : ℝ := ‖gateauxGrad f u‖ * (‖u - v₀‖ + D) + (φ u - φ v₀) + L_φ * D
    refine lt_of_le_of_lt ?_ (EReal.coe_lt_top M)
    rw [chiGap_apply]
    refine iSup₂_le fun v hv ↦ EReal.coe_le_coe_iff.mpr ?_
    have hv_diam : ‖v - v₀‖ ≤ D := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hbdd hv hv₀
    have huv : ‖u - v‖ ≤ ‖u - v₀‖ + D := by
      calc ‖u - v‖ = ‖(u - v₀) - (v - v₀)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖u - v₀‖ + ‖v - v₀‖ := norm_sub_le _ _
        _ ≤ ‖u - v₀‖ + D := by linarith
    have hinner : ⟪gateauxGrad f u, u - v⟫_ℝ ≤ ‖gateauxGrad f u‖ * (‖u - v₀‖ + D) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left huv (norm_nonneg _))
    have hφ_bound : φ v₀ - φ v ≤ L_φ * D := by
      have hv_rev : ‖v₀ - v‖ ≤ D := by rwa [norm_sub_rev]
      exact (le_abs_self _).trans
        ((hφ_lip v₀ hv₀ v hv).trans (mul_le_mul_of_nonneg_left hv_rev hLφ))
    dsimp only [M]
    linarith

/-- On the admissible set $U_{\mathrm{ad}}$, `chiGap f φ U_ad u` coincides with the unregularized
($\tau = 0$) composite gap functional `chiRgap f (admissibleReg φ U_ad) 0 u`. -/
theorem chiGap_eq_chiRgap_zero_of_mem (f : U → ℝ) (φ : U → ℝ) {U_ad : Set U} {u : U}
    (hu : u ∈ U_ad) :
    chiGap f φ U_ad u = chiRgap f (admissibleReg φ U_ad) 0 u := by
  rw [chiGap_apply, chiRgap_apply, effectiveDom_admissibleReg]
  refine iSup_congr fun v ↦ iSup_congr fun hv ↦ ?_
  rw [admissibleReg_of_mem hu, admissibleReg_of_mem hv]
  simp only [zero_div, zero_mul, sub_zero, ← EReal.coe_add, ← EReal.coe_sub]

/-- For every feasible point $u \in U_{\mathrm{ad}}$, $\chi_{\mathrm{gap}}(u) \ge 0$. -/
theorem chiGap_nonneg_of_mem (f : U → ℝ) (φ : U → ℝ) {U_ad : Set U} {u : U} (hu : u ∈ U_ad) :
    0 ≤ chiGap f φ U_ad u := by
  rw [chiGap_apply]
  refine le_trans ?_ (le_biSup
    (fun v ↦ (((⟪gateauxGrad f u, u - v⟫_ℝ + φ u - φ v : ℝ)) : EReal)) hu)
  simp

/-- **Canonical criticality lower bound on `chiGap`**: for $u \in U_{\mathrm{ad}}$ and $\tau > 0$
under `IsCompositePrelim V_U f (admissibleReg φ U_ad)`,
$\tau \chi_{\mathrm{can}}(u; \tau)^2 \le \chi_{\mathrm{gap}}(u)$. -/
theorem coe_mul_chiCan_sq_le_chiGap {V_U : Set U} {f : U → ℝ} {φ : U → ℝ} {U_ad : Set U} {τ : ℝ}
    (h : IsCompositePrelim V_U f (admissibleReg φ U_ad)) (hτ : 0 < τ) {u : U} (hu : u ∈ U_ad) :
    ((τ * chiCan f (admissibleReg φ U_ad) τ u ^ 2 : ℝ) : EReal) ≤ chiGap f φ U_ad u := by
  rw [chiGap_eq_chiRgap_zero_of_mem f φ hu]
  exact coe_mul_chiCan_sq_le_chiRgap_zero h hτ u

/-- For $u \in U_{\mathrm{ad}}$ under `IsCompositePrelim V_U f (admissibleReg φ U_ad)`,
$\chi_{\mathrm{gap}}(u) = 0$ if and only if $u$ is a composite critical point of
$f + (\phi + \delta_{U_{\mathrm{ad}}})$. -/
theorem chiGap_eq_zero_iff_isCompositeCriticalPt_of_mem
    {V_U : Set U} {f : U → ℝ} {φ : U → ℝ} {U_ad : Set U}
    (h : IsCompositePrelim V_U f (admissibleReg φ U_ad)) {u : U} (hu : u ∈ U_ad) :
    chiGap f φ U_ad u = 0 ↔ IsCompositeCriticalPt f (admissibleReg φ U_ad) u := by
  rw [chiGap_eq_chiRgap_zero_of_mem f φ hu]
  exact chiRgap_zero_eq_zero_iff_isCompositeCriticalPt h u

end GapFunctions

/-! ### 3. Metric-projection approximation hypothesis -/

section ProjApproximation

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Uniform metric-projection approximation between $U_{\mathrm{ad}}$ and $\Pi_h U_{\mathrm{ad}}$
over the subspace family $(U_h)_{h > 0}$: $\rho_{\mathrm{proj}}$ is an error-rate function and
$\|\mathrm{proj}_{U_{\mathrm{ad}}}(v_h) - \mathrm{proj}_{\Pi_h U_{\mathrm{ad}}}(v_h)\|_U \le
\rho_{\mathrm{proj}}(h)$ for all $h > 0$ and $v_h \in U_h$. -/
def IsProjApproximation (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)]
    (U_ad : Set U) (ρ_proj : ℝ → ℝ) : Prop :=
  IsErrorRate ρ_proj ∧
    ∀ h > 0, ∀ v_h : U_h h,
      ‖projHilbert U_ad (v_h : U) - projHilbert ((U_h h).starProjection '' U_ad) (v_h : U)‖ ≤
        ρ_proj h

/-- Definitional unfolding of `IsProjApproximation`. -/
theorem isProjApproximation_def (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)]
    (U_ad : Set U) (ρ_proj : ℝ → ℝ) :
    IsProjApproximation U_h U_ad ρ_proj =
      (IsErrorRate ρ_proj ∧
        ∀ h > 0, ∀ v_h : U_h h,
          ‖projHilbert U_ad (v_h : U) - projHilbert ((U_h h).starProjection '' U_ad) (v_h : U)‖ ≤
            ρ_proj h) := by rfl

@[simp, grind =]
theorem isProjApproximation_iff {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {U_ad : Set U} {ρ_proj : ℝ → ℝ} :
    IsProjApproximation U_h U_ad ρ_proj ↔
      IsErrorRate ρ_proj ∧
        ∀ h > 0, ∀ v_h : U_h h,
          ‖projHilbert U_ad (v_h : U) - projHilbert ((U_h h).starProjection '' U_ad) (v_h : U)‖ ≤
            ρ_proj h := by rfl

/-- Extract `IsErrorRate ρ_proj` from `IsProjApproximation`. -/
theorem IsProjApproximation.isErrorRate {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {U_ad : Set U} {ρ_proj : ℝ → ℝ} (hProj : IsProjApproximation U_h U_ad ρ_proj) :
    IsErrorRate ρ_proj := hProj.1

/-- Extract the metric-projection error bound at $v_h \in U_h$ for $h > 0$. -/
theorem IsProjApproximation.norm_projHilbert_sub_le
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {U_ad : Set U} {ρ_proj : ℝ → ℝ} (hProj : IsProjApproximation U_h U_ad ρ_proj)
    {h : ℝ} (hh : 0 < h) (v_h : U_h h) :
    ‖projHilbert U_ad (v_h : U) - projHilbert ((U_h h).starProjection '' U_ad) (v_h : U)‖ ≤
      ρ_proj h := hProj.2 h hh v_h

/-- For any discretely feasible $v_h \in U_h$ with $(v_h : U) \in \Pi_h U_{\mathrm{ad}}$ and
$h > 0$, $\|\mathrm{proj}_{U_{\mathrm{ad}}}(v_h) - v_h\|_U \le \rho_{\mathrm{proj}}(h)$. -/
theorem IsProjApproximation.norm_projHilbert_sub_self_le
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {U_ad : Set U} {ρ_proj : ℝ → ℝ} (hProj : IsProjApproximation U_h U_ad ρ_proj)
    {h : ℝ} (hh : 0 < h) {v_h : U_h h} (hv_feas : (v_h : U) ∈ (U_h h).starProjection '' U_ad) :
    ‖projHilbert U_ad (v_h : U) - (v_h : U)‖ ≤ ρ_proj h := by
  simpa only [projHilbert_eq_self hv_feas] using hProj.norm_projHilbert_sub_le hh v_h

end ProjApproximation

/-! ### 4. Gap function-based error bounds -/

section GapErrorBounds

/-- Under proper closed convexity of `admissibleReg φ U_ad`, boundedness of $W_U \supseteq
U_{\mathrm{ad}}$, and $L_\phi$-Lipschitz continuity of $\phi$ on $W_U$, the admissible set
$U_{\mathrm{ad}}$ is automatically nonempty, closed, convex, and bounded. -/
theorem nonempty_isClosed_convex_isBounded_of_admissibleReg
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W_U U_ad : Set U} {φ : U → ℝ} {L_φ : ℝ}
    (hψ : IsProperClosedConvex (admissibleReg φ U_ad))
    (hW_bdd : Bornology.IsBounded W_U)
    (hsub : U_ad ⊆ W_U)
    (hLφ : 0 ≤ L_φ)
    (hLip_φ : ∀ w₁ ∈ W_U, ∀ w₂ ∈ W_U, |φ w₁ - φ w₂| ≤ L_φ * ‖w₁ - w₂‖) :
    U_ad.Nonempty ∧ IsClosed U_ad ∧ Convex ℝ U_ad ∧ Bornology.IsBounded U_ad := by
  have hdom : effectiveDom (admissibleReg φ U_ad) = U_ad := effectiveDom_admissibleReg φ U_ad
  have hne : U_ad.Nonempty := by rw [← hdom]; exact hψ.nonempty_effectiveDom
  have hconv : Convex ℝ U_ad := by rw [← hdom]; exact hψ.convex_effectiveDom
  have hbdd : Bornology.IsBounded U_ad := hW_bdd.subset hsub
  have ⟨u₀, hu₀⟩ := hne
  let M : ℝ := φ u₀ + L_φ * Metric.diam W_U
  have hsublevel : U_ad = admissibleReg φ U_ad ⁻¹' Set.Iic (M : EReal) := by
    ext u
    constructor
    · intro hu
      rw [Set.mem_preimage, Set.mem_Iic, admissibleReg_of_mem hu, EReal.coe_le_coe_iff]
      have hdist : ‖u - u₀‖ ≤ Metric.diam W_U := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hW_bdd (hsub hu) (hsub hu₀)
      have hφ_diff : φ u - φ u₀ ≤ L_φ * Metric.diam W_U :=
        (le_abs_self _).trans ((hLip_φ u (hsub hu) u₀ (hsub hu₀)).trans
          (mul_le_mul_of_nonneg_left hdist hLφ))
      dsimp only [M]
      linarith
    · intro hu_le
      by_contra hu_not
      rw [Set.mem_preimage, Set.mem_Iic, admissibleReg_of_notMem hu_not, top_le_iff] at hu_le
      exact EReal.coe_ne_top M hu_le
  have hclosed : IsClosed U_ad := by
    rw [hsublevel]
    exact lowerSemicontinuous_iff_isClosed_preimage.mp hψ.lowerSemicontinuous (M : EReal)
  exact ⟨hne, hclosed, hconv, hbdd⟩

variable {U Y UHat : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup UHat] [NormedSpace ℝ UHat]

/-- **Gap function-based *a posteriori* error estimate (general embedding-norm form)**:
under $\phi(\Pi_h u) \le \phi(u)$ for $h > 0$, $L_\phi$-Lipschitz continuity of $\phi$ on $W_U$,
and the standing problem, discretization, Gelfand-projection, projection-approximation, and
uniformly bounded gradient assumptions for $\psi = \phi + \delta_{U_{\mathrm{ad}}}$ and
$\psi_h = \phi + \delta_{\Pi_h U_{\mathrm{ad}}}$, every discretely feasible point
$u_h \in U_h$ with $(u_h : U) \in W_U \cap \Pi_h U_{\mathrm{ad}}$ and $h > 0$ satisfies, for
$\bar u_h = \mathrm{proj}_{U_{\mathrm{ad}}}(u_h)$,
$$\chi_{\mathrm{gap}}(\bar u_h) \le \chi_{\mathrm{gap}, h}(u_h)
  + (\|\iota\| \ell_{\nabla \widehat{J}} + L_\phi) \rho_{\mathrm{proj}}(h)
  + \mathrm{diam}(W_U) \bigl[L_{\nabla \widehat{J}} \rho_{\mathrm{proj}}(h)
    + \rho_\Pi(h) \ell_{\nabla \widehat{J}} + \rho_{\nabla \widehat{J}}(h)\bigr].$$ -/
theorem chiGap_projHilbert_le_general
    {V_U W_U U_ad : Set U} {J : Y × U → ℝ} {S : U → Y} {φ : U → ℝ}
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {Y_h : ℝ → Submodule ℝ Y} {S_h : (h : ℝ) → U → Y_h h}
    {ι : UHat →L[ℝ] U} {L_φ L_gradJ ℓ_gradJ : ℝ} {ρ_Pi ρ_proj ρ_gradJ : ℝ → ℝ}
    (hφ_proj : ∀ h > 0, ∀ u : U, φ ((U_h h).starProjection u) ≤ φ u)
    (hLφ_nonneg : 0 ≤ L_φ)
    (hLip_φ : ∀ w₁ ∈ W_U, ∀ w₂ ∈ W_U, |φ w₁ - φ w₂| ≤ L_φ * ‖w₁ - w₂‖)
    (hTrue : IsInfiniteDimOptProblem V_U J S (admissibleReg φ U_ad))
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h (discAdmissibleReg U_h φ U_ad))
    (hGelfand : IsGelfandProjection U_h ι ρ_Pi)
    (hProj : IsProjApproximation U_h U_ad ρ_proj)
    (hUnif : IsUniformlyBoundedGrad V_U W_U J S (admissibleReg φ U_ad) U_h Y_h S_h
      (discAdmissibleReg U_h φ U_ad) ι L_gradJ ℓ_gradJ ρ_gradJ)
    {h : ℝ} (hh : 0 < h) (u_h : U_h h) (hu_W : (u_h : U) ∈ W_U)
    (hu_feas : (u_h : U) ∈ (U_h h).starProjection '' U_ad) :
    chiGap (reducedObj J S) φ U_ad (projHilbert U_ad (u_h : U)) ≤
      chiGapDisc J U_h Y_h S_h φ U_ad h u_h +
        ((((‖ι‖ * ℓ_gradJ + L_φ) * ρ_proj h +
            Metric.diam W_U *
              (L_gradJ * ρ_proj h + ρ_Pi h * ℓ_gradJ + ρ_gradJ h) : ℝ)) : EReal) := by
  have hU_ad_W : U_ad ⊆ W_U :=
    effectiveDom_admissibleReg φ U_ad ▸ hUnif.effectiveDom_subset_W_U
  obtain ⟨hne, hClosed, hConv, -⟩ :=
    nonempty_isClosed_convex_isBounded_of_admissibleReg hTrue.isProperClosedConvex
      hUnif.isBounded_W_U hU_ad_W hLφ_nonneg hLip_φ
  set uBar_h := projHilbert U_ad (u_h : U)
  have huBar_mem : uBar_h ∈ U_ad := projHilbert_mem hne hClosed hConv (u_h : U)
  have huBar_W : uBar_h ∈ W_U := hU_ad_W huBar_mem
  have hu_proj : ‖uBar_h - (u_h : U)‖ ≤ ρ_proj h := hProj.norm_projHilbert_sub_self_le hh hu_feas
  set g_uBar := gateauxGrad (reducedObj J S) uBar_h
  set g_u := gateauxGrad (reducedObj J S) (u_h : U)
  set g_h := ((gateauxGrad (discSubspaceObj J U_h Y_h S_h h) u_h : U_h h) : U)
  have hg_lip : ‖g_uBar - g_u‖ ≤ L_gradJ * ρ_proj h :=
    (hUnif.norm_gateauxGrad_reducedObj_sub_le huBar_W hu_W).trans
      (mul_le_mul_of_nonneg_left hu_proj hUnif.L_gradJ_pos.le)
  have hg_disc : ‖g_u - g_h‖ ≤ ρ_Pi h * ℓ_gradJ + ρ_gradJ h := by
    have h1 := norm_gateauxGrad_sub_starProjection_le hGelfand hUnif hh hu_W
    have h2 : ‖(U_h h).starProjection g_u - g_h‖ ≤ ρ_gradJ h := by
      rw [norm_sub_rev]
      exact (norm_coe_gateauxGrad_discSubspaceObj_sub_starProjection_le hTrue hDisc hh
        (hUnif.W_U_subset_V_U hu_W)).trans
        (hUnif.norm_gateauxGrad_discAmbientObj_sub_le hh hu_W)
    calc ‖g_u - g_h‖
        = ‖(g_u - (U_h h).starProjection g_u) + ((U_h h).starProjection g_u - g_h)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖g_u - (U_h h).starProjection g_u‖ + ‖(U_h h).starProjection g_u - g_h‖ :=
          norm_add_le _ _
      _ ≤ ρ_Pi h * ℓ_gradJ + ρ_gradJ h := add_le_add h1 h2
  obtain ⟨gHat, hgHat_eq, hgHat_norm⟩ := hUnif.exists_map_eq_gateauxGrad_reducedObj hh hu_W
  have hg_u_norm : ‖g_u‖ ≤ ‖ι‖ * ℓ_gradJ := by
    calc ‖g_u‖ = ‖ι gHat‖ := by rw [hgHat_eq]
      _ ≤ ‖ι‖ * ‖gHat‖ := ι.le_opNorm gHat
      _ ≤ ‖ι‖ * ℓ_gradJ := mul_le_mul_of_nonneg_left hgHat_norm (norm_nonneg ι)
  have hφ_uBar : φ uBar_h - φ (u_h : U) ≤ L_φ * ρ_proj h :=
    (le_abs_self _).trans
      ((hLip_φ uBar_h huBar_W (u_h : U) hu_W).trans
        (mul_le_mul_of_nonneg_left hu_proj hLφ_nonneg))
  let Err : ℝ :=
    (‖ι‖ * ℓ_gradJ + L_φ) * ρ_proj h +
      Metric.diam W_U * (L_gradJ * ρ_proj h + ρ_Pi h * ℓ_gradJ + ρ_gradJ h)
  rw [chiGap_apply]
  refine iSup₂_le fun v hv ↦ ?_
  have hv_W : v ∈ W_U := hU_ad_W hv
  let v_h : U := (U_h h).starProjection v
  have hv_h_mem : v_h ∈ (U_h h).starProjection '' U_ad := ⟨v, hv, rfl⟩
  have horth : ⟪g_h, (u_h : U) - v⟫_ℝ = ⟪g_h, (u_h : U) - v_h⟫_ℝ := by
    have hinner := inner_starProjection_coe_left U_h h v
      (gateauxGrad (discSubspaceObj J U_h Y_h S_h h) u_h)
    rw [real_inner_comm] at hinner
    calc ⟪g_h, (u_h : U) - v⟫_ℝ
        = ⟪g_h, (u_h : U)⟫_ℝ - ⟪v, g_h⟫_ℝ := by rw [inner_sub_right, real_inner_comm g_h v]
      _ = ⟪g_h, (u_h : U)⟫_ℝ - ⟪g_h, v_h⟫_ℝ := by rw [← hinner]
      _ = ⟪g_h, (u_h : U) - v_h⟫_ℝ := (inner_sub_right _ _ _).symm
  have hdiam_uBar : ‖uBar_h - v‖ ≤ Metric.diam W_U := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hUnif.isBounded_W_U huBar_W hv_W
  have hdiam_u : ‖(u_h : U) - v‖ ≤ Metric.diam W_U := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hUnif.isBounded_W_U hu_W hv_W
  have hident : ⟪g_uBar, uBar_h - v⟫_ℝ =
      ⟪g_h, (u_h : U) - v⟫_ℝ + ⟪g_uBar - g_u, uBar_h - v⟫_ℝ +
        ⟪g_u - g_h, (u_h : U) - v⟫_ℝ + ⟪g_u, uBar_h - (u_h : U)⟫_ℝ := by
    have h1 : ⟪g_uBar, uBar_h - v⟫_ℝ =
        ⟪g_uBar - g_u, uBar_h - v⟫_ℝ + ⟪g_u, uBar_h - v⟫_ℝ := by
      rw [← inner_add_left, sub_add_cancel]
    have h2 : ⟪g_u, uBar_h - v⟫_ℝ =
        ⟪g_u, uBar_h - (u_h : U)⟫_ℝ + ⟪g_u, (u_h : U) - v⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    have h3 : ⟪g_u, (u_h : U) - v⟫_ℝ =
        ⟪g_u - g_h, (u_h : U) - v⟫_ℝ + ⟪g_h, (u_h : U) - v⟫_ℝ := by
      rw [← inner_add_left, sub_add_cancel]
    linarith
  have hterm1 : ⟪g_uBar - g_u, uBar_h - v⟫_ℝ ≤ Metric.diam W_U * (L_gradJ * ρ_proj h) := by
    calc ⟪g_uBar - g_u, uBar_h - v⟫_ℝ
        ≤ ‖g_uBar - g_u‖ * ‖uBar_h - v‖ := real_inner_le_norm _ _
      _ ≤ (L_gradJ * ρ_proj h) * Metric.diam W_U :=
          mul_le_mul hg_lip hdiam_uBar (norm_nonneg _)
            (mul_nonneg hUnif.L_gradJ_pos.le (hProj.isErrorRate.nonneg hh.le))
      _ = Metric.diam W_U * (L_gradJ * ρ_proj h) := mul_comm _ _
  have hterm2 : ⟪g_u - g_h, (u_h : U) - v⟫_ℝ ≤
      Metric.diam W_U * (ρ_Pi h * ℓ_gradJ + ρ_gradJ h) := by
    calc ⟪g_u - g_h, (u_h : U) - v⟫_ℝ
        ≤ ‖g_u - g_h‖ * ‖(u_h : U) - v‖ := real_inner_le_norm _ _
      _ ≤ (ρ_Pi h * ℓ_gradJ + ρ_gradJ h) * Metric.diam W_U :=
          mul_le_mul hg_disc hdiam_u (norm_nonneg _)
            (add_nonneg (mul_nonneg (hGelfand.isErrorRate.nonneg hh.le) hUnif.ell_gradJ_pos.le)
              (hUnif.isErrorRate_gradJ.nonneg hh.le))
      _ = Metric.diam W_U * (ρ_Pi h * ℓ_gradJ + ρ_gradJ h) := mul_comm _ _
  have hterm3 : ⟪g_u, uBar_h - (u_h : U)⟫_ℝ ≤ (‖ι‖ * ℓ_gradJ) * ρ_proj h := by
    calc ⟪g_u, uBar_h - (u_h : U)⟫_ℝ
        ≤ ‖g_u‖ * ‖uBar_h - (u_h : U)‖ := real_inner_le_norm _ _
      _ ≤ (‖ι‖ * ℓ_gradJ) * ρ_proj h :=
          mul_le_mul hg_u_norm hu_proj (norm_nonneg _)
            (mul_nonneg (norm_nonneg ι) hUnif.ell_gradJ_pos.le)
  have hφ_v : φ v_h - φ v ≤ 0 := sub_nonpos.mpr (hφ_proj h hh v)
  have hreal : ⟪g_uBar, uBar_h - v⟫_ℝ + φ uBar_h - φ v ≤
      (⟪g_h, (u_h : U) - v_h⟫_ℝ + φ (u_h : U) - φ v_h) + Err := by
    rw [hident, horth]
    dsimp only [Err]
    linarith
  calc (((⟪g_uBar, uBar_h - v⟫_ℝ + φ uBar_h - φ v : ℝ)) : EReal)
      ≤ (((⟪g_h, (u_h : U) - v_h⟫_ℝ + φ (u_h : U) - φ v_h : ℝ) + Err : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr hreal
    _ = (((⟪g_h, (u_h : U) - v_h⟫_ℝ + φ (u_h : U) - φ v_h : ℝ)) : EReal) + (Err : EReal) :=
        EReal.coe_add _ _
    _ ≤ chiGapDisc J U_h Y_h S_h φ U_ad h u_h + (Err : EReal) := by
        rw [chiGapDisc_apply]
        gcongr
        exact le_biSup
          (fun w_h ↦ (((⟪g_h, (u_h : U) - w_h⟫_ℝ + φ (u_h : U) - φ w_h : ℝ)) : EReal)) hv_h_mem

/-- **Gap function-based *a posteriori* error estimate (nonexpansive embedding $\|\iota\| \le 1$)**:
when the Gelfand embedding satisfies $\|\iota\| \le 1$, `chiGap_projHilbert_le_general` specializes
to the exact formula
$$\chi_{\mathrm{gap}}(\bar u_h) \le \chi_{\mathrm{gap}, h}(u_h)
  + (\ell_{\nabla \widehat{J}} + L_\phi) \rho_{\mathrm{proj}}(h)
  + \mathrm{diam}(W_U) \bigl[L_{\nabla \widehat{J}} \rho_{\mathrm{proj}}(h)
    + \rho_\Pi(h) \ell_{\nabla \widehat{J}} + \rho_{\nabla \widehat{J}}(h)\bigr].$$ -/
theorem chiGap_projHilbert_le_of_norm_le_one
    {V_U W_U U_ad : Set U} {J : Y × U → ℝ} {S : U → Y} {φ : U → ℝ}
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {Y_h : ℝ → Submodule ℝ Y} {S_h : (h : ℝ) → U → Y_h h}
    {ι : UHat →L[ℝ] U} {L_φ L_gradJ ℓ_gradJ : ℝ} {ρ_Pi ρ_proj ρ_gradJ : ℝ → ℝ}
    (hφ_proj : ∀ h > 0, ∀ u : U, φ ((U_h h).starProjection u) ≤ φ u)
    (hLφ_nonneg : 0 ≤ L_φ)
    (hLip_φ : ∀ w₁ ∈ W_U, ∀ w₂ ∈ W_U, |φ w₁ - φ w₂| ≤ L_φ * ‖w₁ - w₂‖)
    (hTrue : IsInfiniteDimOptProblem V_U J S (admissibleReg φ U_ad))
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h (discAdmissibleReg U_h φ U_ad))
    (hGelfand : IsGelfandProjection U_h ι ρ_Pi)
    (hι : ‖ι‖ ≤ 1)
    (hProj : IsProjApproximation U_h U_ad ρ_proj)
    (hUnif : IsUniformlyBoundedGrad V_U W_U J S (admissibleReg φ U_ad) U_h Y_h S_h
      (discAdmissibleReg U_h φ U_ad) ι L_gradJ ℓ_gradJ ρ_gradJ)
    {h : ℝ} (hh : 0 < h) (u_h : U_h h) (hu_W : (u_h : U) ∈ W_U)
    (hu_feas : (u_h : U) ∈ (U_h h).starProjection '' U_ad) :
    chiGap (reducedObj J S) φ U_ad (projHilbert U_ad (u_h : U)) ≤
      chiGapDisc J U_h Y_h S_h φ U_ad h u_h +
        ((((ℓ_gradJ + L_φ) * ρ_proj h +
            Metric.diam W_U *
              (L_gradJ * ρ_proj h + ρ_Pi h * ℓ_gradJ + ρ_gradJ h) : ℝ)) : EReal) := by
  refine (chiGap_projHilbert_le_general hφ_proj hLφ_nonneg hLip_φ hTrue hDisc hGelfand hProj
    hUnif hh u_h hu_W hu_feas).trans ?_
  gcongr
  · exact hProj.isErrorRate.nonneg hh.le
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hι hUnif.ell_gradJ_pos.le

end GapErrorBounds

/-! ### 5. Infinite-dimensional $\ell^2(\mathbb{N})$ counterexamples for sharpness -/

section Counterexamples

private abbrev LpTwo := lp (fun _ : ℕ ↦ ℝ) 2

private lemma inner_lp_single_left (i : ℕ) (c : ℝ) (x : LpTwo) :
    ⟪lp.single 2 i c, x⟫_ℝ = c * (x : ℕ → ℝ) i := by
  rw [lp.inner_eq_tsum]
  refine (tsum_eq_single i fun j hj ↦ ?_).trans ?_
  · simp [lp.single_apply, hj]
  · simp [lp.single_apply, mul_comm]

private lemma norm_lp_single_one (i : ℕ) :
    ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)‖ = 1 := by
  simpa only [norm_one] using
    lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) i
      (1 : (fun _ : ℕ ↦ ℝ) i)

private def topSubmoduleFamily : ℝ → Submodule ℝ LpTwo := fun _ ↦ ⊤

private instance instCompleteSpaceTopSubmoduleFamily (h : ℝ) :
    CompleteSpace (topSubmoduleFamily h) :=
  (isClosed_univ :
    IsClosed ((topSubmoduleFamily h : Submodule ℝ LpTwo) : Set LpTwo)).completeSpace_coe

private def singleZeroSubmoduleFamily : ℝ → Submodule ℝ LpTwo := fun _ ↦ lpSingleZeroSubmodule

private instance instCompleteSpaceSingleZeroSubmoduleFamily (h : ℝ) :
    CompleteSpace (singleZeroSubmoduleFamily h) := by
  change CompleteSpace lpSingleZeroSubmodule
  infer_instance

private lemma starProjection_lpSingleZeroSubmodule (v : LpTwo) :
    lpSingleZeroSubmodule.starProjection v =
      ((v : ℕ → ℝ) 0) • lp.single 2 0 (1 : ℝ) := by
  set e₀ : LpTwo := lp.single 2 0 (1 : ℝ)
  set w : LpTwo := ((v : ℕ → ℝ) 0) • e₀
  have hw_mem : w ∈ lpSingleZeroSubmodule := by
    rw [lpSingleZeroSubmodule_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have horth : v - w ∈ lpSingleZeroSubmoduleᗮ := by
    rw [lpSingleZeroSubmodule_def, Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hv0 : ⟪v, lp.single 2 0 (1 : ℝ)⟫_ℝ = 1 * (v : ℕ → ℝ) 0 := by
      rw [real_inner_comm]
      exact inner_lp_single_left 0 1 v
    rw [inner_sub_left, real_inner_smul_left]
    dsimp only [e₀]
    rw [hv0, inner_lp_single_left, one_mul, one_mul]
    simp [lp.single_apply]
  have hdecomp : v = w + (v - w) := (add_sub_cancel w v).symm
  calc lpSingleZeroSubmodule.starProjection v
      = lpSingleZeroSubmodule.starProjection w +
          lpSingleZeroSubmodule.starProjection (v - w) := by
        conv_lhs => rw [hdecomp]
        exact map_add _ _ _
    _ = w + 0 := by
        rw [Submodule.starProjection_eq_self_iff.mpr hw_mem,
          lpSingleZeroSubmodule.starProjection_apply_eq_zero_iff.mpr horth]
    _ = w := add_zero w

private lemma clamp_variational {s t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (s - max 0 (min 1 s)) * (t - max 0 (min 1 s)) ≤ 0 := by
  rcases le_total s 0 with hs0 | hs0
  · have hmin : min 1 s = s := min_eq_right (hs0.trans zero_le_one)
    have hmax : max 0 (min 1 s) = 0 := by rw [hmin]; exact max_eq_left hs0
    rw [hmax, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hs0 ht0
  · rcases le_total s 1 with hs1 | hs1
    · have hmax : max 0 (min 1 s) = s := by rw [min_eq_right hs1, max_eq_right hs0]
      rw [hmax, sub_self, zero_mul]
    · have hmax : max 0 (min 1 s) = 1 := by rw [min_eq_left hs1, max_eq_right zero_le_one]
      rw [hmax]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs1) (sub_nonpos.mpr ht1)

private lemma clamp_proj_err_sq_le_one (s : ℝ) :
    (max 0 (min 1 (s / 2)) - max 0 (min 1 s)) ^ 2 + (max 0 (min 1 (s / 2))) ^ 2 ≤ 1 := by
  rcases le_total s 0 with hs0 | hs0
  · have h1 : max 0 (min 1 (s / 2)) = 0 := by
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    have h2 : max 0 (min 1 s) = 0 := by
      rw [min_eq_right (by linarith), max_eq_left hs0]
    rw [h1, h2]; norm_num
  · rcases le_total s 1 with hs1 | hs1
    · have h1 : max 0 (min 1 (s / 2)) = s / 2 := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have h2 : max 0 (min 1 s) = s := by
        rw [min_eq_right hs1, max_eq_right hs0]
      rw [h1, h2]; nlinarith
    · rcases le_total s 2 with hs2 | hs2
      · have h1 : max 0 (min 1 (s / 2)) = s / 2 := by
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        have h2 : max 0 (min 1 s) = 1 := by
          rw [min_eq_left hs1, max_eq_right zero_le_one]
        rw [h1, h2]; nlinarith
      · have h1 : max 0 (min 1 (s / 2)) = 1 := by
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        have h2 : max 0 (min 1 s) = 1 := by
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        rw [h1, h2]; norm_num

private lemma eq_projHilbert_of_inner_le_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {H₀ : Set H}
    (hne : H₀.Nonempty) (hclosed : IsClosed H₀) (hconv : Convex ℝ H₀)
    {u p : H} (hp : p ∈ H₀) (hvi : ∀ z ∈ H₀, ⟪u - p, z - p⟫_ℝ ≤ 0) :
    projHilbert H₀ u = p := by
  rw [projHilbert_eq_hilbertProjection hne hclosed hconv u]
  exact ((GameTheory.eq_hilbertProjection_iff hne hclosed.isComplete hconv).mpr ⟨hp, hvi⟩).symm

/-- **Counterexample without discrete feasibility $u_h \in \Pi_h U_{\mathrm{ad}}$**:
on the separable infinite-dimensional Hilbert space $U = \widehat{U} = \ell^2(\mathbb{N})$ with
state space $\mathbb{R}$ and nonexpansive embedding $\iota = \mathrm{id}_{\ell^2(\mathbb{N})}$
($\|\iota\| \le 1$), there exist data satisfying all standing problem, discretization, Gelfand,
projection-approximation, and uniform gradient hypotheses, together with $h > 0$ and
$u_h \in W_U \cap U_h$ (with $u_h \notin \Pi_h U_{\mathrm{ad}}$), for which both the general
$\|\iota\|$-explicit bound and the unscaled gap bound fail strictly. -/
theorem exists_counterexample_gap_without_discrete_feasibility :
    ∃ (V_U W_U U_ad : Set (lp (fun _ : ℕ ↦ ℝ) 2))
      (J : ℝ × lp (fun _ : ℕ ↦ ℝ) 2 → ℝ)
      (S : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ)
      (φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ)
      (U_h : ℝ → Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (_ : ∀ h, CompleteSpace (U_h h))
      (Y_h : ℝ → Submodule ℝ ℝ)
      (S_h : (h : ℝ) → lp (fun _ : ℕ ↦ ℝ) 2 → Y_h h)
      (ι : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (L_φ L_gradJ ℓ_gradJ : ℝ)
      (ρ_Pi ρ_proj ρ_gradJ : ℝ → ℝ)
      (h : ℝ) (u_h : U_h h),
      U_ad.Nonempty ∧ IsClosed U_ad ∧ Convex ℝ U_ad ∧ Bornology.IsBounded U_ad ∧
      ConvexOn ℝ Set.univ φ ∧
      0 ≤ L_φ ∧ (∀ w₁ ∈ W_U, ∀ w₂ ∈ W_U, |φ w₁ - φ w₂| ≤ L_φ * ‖w₁ - w₂‖) ∧
      (∀ h' > 0, ∀ u, φ ((U_h h').starProjection u) ≤ φ u) ∧
      IsInfiniteDimOptProblem V_U J S (admissibleReg φ U_ad) ∧
      IsDiscretizedOptProblem V_U U_h Y_h S_h (discAdmissibleReg U_h φ U_ad) ∧
      IsGelfandProjection U_h ι ρ_Pi ∧ ‖ι‖ ≤ 1 ∧
      IsProjApproximation U_h U_ad ρ_proj ∧
      IsUniformlyBoundedGrad V_U W_U J S (admissibleReg φ U_ad) U_h Y_h S_h
        (discAdmissibleReg U_h φ U_ad) ι L_gradJ ℓ_gradJ ρ_gradJ ∧
      0 < h ∧ (u_h : lp (fun _ : ℕ ↦ ℝ) 2) ∈ W_U ∧
      ¬ (chiGap (reducedObj J S) φ U_ad (projHilbert U_ad (u_h : lp (fun _ : ℕ ↦ ℝ) 2)) ≤
          chiGapDisc J U_h Y_h S_h φ U_ad h u_h +
            ((((‖ι‖ * ℓ_gradJ + L_φ) * ρ_proj h +
                Metric.diam W_U *
                  (L_gradJ * ρ_proj h + ρ_Pi h * ℓ_gradJ + ρ_gradJ h) : ℝ)) : EReal)) ∧
      ¬ (chiGap (reducedObj J S) φ U_ad (projHilbert U_ad (u_h : lp (fun _ : ℕ ↦ ℝ) 2)) ≤
          chiGapDisc J U_h Y_h S_h φ U_ad h u_h +
            ((((ℓ_gradJ + L_φ) * ρ_proj h +
                Metric.diam W_U *
                  (L_gradJ * ρ_proj h + ρ_Pi h * ℓ_gradJ + ρ_gradJ h) : ℝ)) : EReal)) := by
  let U_ad : Set LpTwo := {0}
  let W_U : Set LpTwo := Metric.closedBall 0 2
  let J : ℝ × LpTwo → ℝ := fun p ↦ -(1 / 2 : ℝ) * ‖p.2‖ ^ 2
  let S : LpTwo → ℝ := fun _ ↦ 0
  let φ : LpTwo → ℝ := fun _ ↦ 0
  let U_h : ℝ → Submodule ℝ LpTwo := topSubmoduleFamily
  let Y_h : ℝ → Submodule ℝ ℝ := fun _ ↦ ⊤
  let S_h : (h : ℝ) → LpTwo → Y_h h := fun _ _ ↦ ⟨0, trivial⟩
  let ι : LpTwo →L[ℝ] LpTwo := ContinuousLinearMap.id ℝ LpTwo
  let e₀ : LpTwo := lp.single 2 0 1
  let u_h : U_h 1 := ⟨e₀, trivial⟩
  have hsep : TopologicalSpace.SeparableSpace LpTwo := lp.separableSpace ENNReal.coe_ne_top
  have hstar_top : ∀ h' : ℝ, (U_h h').starProjection = ContinuousLinearMap.id ℝ LpTwo := fun _ ↦
    Submodule.starProjection_top
  have himg_top : ∀ h' : ℝ, (U_h h').starProjection '' U_ad = U_ad := fun h' ↦ by
    rw [hstar_top h']; exact Set.image_id U_ad
  have hψ : IsProperClosedConvex (admissibleReg φ U_ad) :=
    isProperClosedConvex_admissibleReg (Set.singleton_nonempty 0) isClosed_singleton
      (convexOn_const 0 (convex_singleton 0)) continuousOn_const
  have hψ_h : ∀ h' > 0, IsProperClosedConvex (discAdmissibleReg U_h φ U_ad h') := fun h' _ ↦
    isProperClosedConvex_discAdmissibleReg U_h h' (Set.singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0) Bornology.isBounded_singleton
      (convexOn_const 0 (by rw [himg_top]; exact convex_singleton 0)) continuousOn_const
  have hJ_diff : ContDiff ℝ 1 J := contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have hTrue : IsInfiniteDimOptProblem Set.univ J S (admissibleReg φ U_ad) :=
    isInfiniteDimOptProblem_iff.mpr
      ⟨inferInstance, hsep, inferInstance, hψ, hJ_diff, isOpen_univ, subset_univ _,
        contDiffOn_const⟩
  have hDisc : IsDiscretizedOptProblem Set.univ U_h Y_h S_h (discAdmissibleReg U_h φ U_ad) :=
    isDiscretizedOptProblem_of_completeSpace hψ_h (fun _ _ _ _ ↦ trivial)
      (fun _ _ ↦ contDiffOn_const)
  have hGelfand : IsGelfandProjection U_h ι (fun _ ↦ 0) := by
    refine isGelfandProjection_iff.mpr ⟨inferInstance, surjective_inclusionInDoubleDual_hilbert,
      Function.injective_id, Function.surjective_id.denseRange, isErrorRate_zero, fun v h' _ ↦ ?_⟩
    rw [hstar_top h', ContinuousLinearMap.id_apply, sub_self, norm_zero, zero_mul]
  have hι_le : ‖ι‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hProj : IsProjApproximation U_h U_ad (fun _ ↦ 0) := by
    refine isProjApproximation_iff.mpr ⟨isErrorRate_zero, fun h' _ v_h ↦ ?_⟩
    rw [himg_top h', sub_self, norm_zero]
  have hgrad : ∀ u : LpTwo, gateauxGrad (reducedObj J S) u = -u := fun u ↦ by
    have hfun : reducedObj J S = fun y : LpTwo ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2 := by
      ext y; simp only [reducedObj_apply, J]
    have hf : HasFDerivAt (reducedObj J S) (InnerProductSpace.toDual ℝ LpTwo (-u)) u := by
      rw [hfun]
      refine (((hasStrictFDerivAt_norm_sq u).hasFDerivAt).const_mul
        (-(1 / 2 : ℝ))).congr_fderiv ?_
      ext w
      simp only [smul_apply, innerSL_apply_apply, map_neg, neg_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      ring
    exact gateauxGrad_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt.mpr hf)
  have hUnif : IsUniformlyBoundedGrad Set.univ W_U J S (admissibleReg φ U_ad) U_h Y_h S_h
      (discAdmissibleReg U_h φ U_ad) ι 1 2 (fun _ ↦ 0) := by
    refine isUniformlyBoundedGrad_iff.mpr
      ⟨Metric.isBounded_closedBall, subset_univ _, ?_, ?_, zero_lt_one, ?_, two_pos, ?_,
        isErrorRate_zero, ?_⟩
    · rw [effectiveDom_admissibleReg, Set.singleton_subset_iff]
      exact Metric.mem_closedBall_self (by norm_num)
    · intro h' _ z_h hz_h
      rw [effectiveDom_discAdmissibleReg, himg_top h', Set.mem_ofPred_eq,
        Set.mem_singleton_iff] at hz_h
      rw [hz_h]
      exact Metric.mem_closedBall_self (by norm_num)
    · intro u₁ _ u₂ _
      rw [hgrad u₁, hgrad u₂, neg_sub_neg, norm_sub_rev, one_mul]
    · intro _ _ v_h hv_h
      refine ⟨-(v_h : LpTwo), by simp [ι, hgrad], ?_⟩
      rw [norm_neg]
      simpa only [W_U, Metric.mem_closedBall, dist_zero_right] using hv_h
    · intro h' _ v_h _
      rw [discAmbientObj_top J S h', sub_self, norm_zero]
  have hu_W : (u_h : LpTwo) ∈ W_U := by
    simp only [W_U, u_h, e₀, Metric.mem_closedBall, dist_zero_right, norm_lp_single_one]
    norm_num
  have hproj_zero : projHilbert U_ad (u_h : LpTwo) = 0 :=
    projHilbert_mem (Set.singleton_nonempty 0) isClosed_singleton (convex_singleton 0) _
  have hgap_true : chiGap (reducedObj J S) φ U_ad (projHilbert U_ad (u_h : LpTwo)) = 0 := by
    rw [hproj_zero, chiGap_apply]
    simp [U_ad, φ]
  have hgrad_disc : ((gateauxGrad (discSubspaceObj J U_h Y_h S_h 1) u_h : U_h 1) : LpTwo) =
      -e₀ := by
    rw [coe_gateauxGrad_discSubspaceObj hTrue hDisc zero_lt_one (Set.mem_univ (u_h : LpTwo)),
      hstar_top 1, ContinuousLinearMap.id_apply, discAmbientObj_top J S 1, hgrad]
  have hgap_disc : chiGapDisc J U_h Y_h S_h φ U_ad 1 u_h = ((-1 : ℝ) : EReal) := by
    rw [chiGapDisc_apply, himg_top 1, hgrad_disc]
    simp only [U_ad, Set.mem_singleton_iff, iSup_iSup_eq_left, u_h, φ, sub_zero]
    rw [inner_neg_left, real_inner_self_eq_norm_sq, norm_lp_single_one]
    norm_num
  refine ⟨Set.univ, W_U, U_ad, J, S, φ, U_h, inferInstance, Y_h, S_h, ι,
    0, 1, 2, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, 1, u_h,
    Set.singleton_nonempty 0, isClosed_singleton, convex_singleton 0,
    Bornology.isBounded_singleton, convexOn_const 0 convex_univ, le_rfl,
    fun _ _ _ _ ↦ by simp [φ], fun _ _ _ ↦ le_rfl,
    hTrue, hDisc, hGelfand, hι_le, hProj, hUnif, zero_lt_one, hu_W, ?_, ?_⟩
  · rw [hgap_true, hgap_disc, ← EReal.coe_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  · rw [hgap_true, hgap_disc, ← EReal.coe_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- **Counterexample without $\|\iota\| \le 1$ even under discrete feasibility
$u_h \in \Pi_h U_{\mathrm{ad}}$ and finite-dimensional $U_h$**:
on $U = \widehat{U} = \ell^2(\mathbb{N})$ with state space $\mathbb{R}$ and one-dimensional
subspaces $U_h = \mathrm{span}\{e_0\}$, there exist data satisfying all standing problem,
discretization, Gelfand, projection-approximation, and uniform gradient hypotheses, together with
$h > 0$ and $u_h \in W_U \cap \Pi_h U_{\mathrm{ad}}$, for which the unscaled gap bound fails
strictly because $\|\iota\| > 1$. -/
theorem exists_counterexample_gap_without_embedding_norm_le_one :
    ∃ (V_U W_U U_ad : Set (lp (fun _ : ℕ ↦ ℝ) 2))
      (J : ℝ × lp (fun _ : ℕ ↦ ℝ) 2 → ℝ)
      (S : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ)
      (φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ)
      (U_h : ℝ → Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (_ : ∀ h, CompleteSpace (U_h h))
      (Y_h : ℝ → Submodule ℝ ℝ)
      (S_h : (h : ℝ) → lp (fun _ : ℕ ↦ ℝ) 2 → Y_h h)
      (ι : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (L_φ L_gradJ ℓ_gradJ : ℝ)
      (ρ_Pi ρ_proj ρ_gradJ : ℝ → ℝ)
      (h : ℝ) (u_h : U_h h),
      U_ad.Nonempty ∧ IsClosed U_ad ∧ Convex ℝ U_ad ∧ Bornology.IsBounded U_ad ∧
      ConvexOn ℝ Set.univ φ ∧
      0 ≤ L_φ ∧ (∀ w₁ ∈ W_U, ∀ w₂ ∈ W_U, |φ w₁ - φ w₂| ≤ L_φ * ‖w₁ - w₂‖) ∧
      (∀ h' > 0, ∀ u, φ ((U_h h').starProjection u) ≤ φ u) ∧
      IsInfiniteDimOptProblem V_U J S (admissibleReg φ U_ad) ∧
      IsDiscretizedOptProblem V_U U_h Y_h S_h (discAdmissibleReg U_h φ U_ad) ∧
      (∀ h' > 0, FiniteDimensional ℝ (U_h h')) ∧
      IsGelfandProjection U_h ι ρ_Pi ∧
      IsProjApproximation U_h U_ad ρ_proj ∧
      IsUniformlyBoundedGrad V_U W_U J S (admissibleReg φ U_ad) U_h Y_h S_h
        (discAdmissibleReg U_h φ U_ad) ι L_gradJ ℓ_gradJ ρ_gradJ ∧
      0 < h ∧ (u_h : lp (fun _ : ℕ ↦ ℝ) 2) ∈ W_U ∧
      (u_h : lp (fun _ : ℕ ↦ ℝ) 2) ∈ (U_h h).starProjection '' U_ad ∧
      ¬ (chiGap (reducedObj J S) φ U_ad (projHilbert U_ad (u_h : lp (fun _ : ℕ ↦ ℝ) 2)) ≤
          chiGapDisc J U_h Y_h S_h φ U_ad h u_h +
            ((((ℓ_gradJ + L_φ) * ρ_proj h +
                Metric.diam W_U *
                  (L_gradJ * ρ_proj h + ρ_Pi h * ℓ_gradJ + ρ_gradJ h) : ℝ)) : EReal)) := by
  let e₀ : LpTwo := lp.single 2 0 1
  let e₁ : LpTwo := lp.single 2 1 1
  let d : LpTwo := e₀ + e₁
  let P : LpTwo →L[ℝ] LpTwo := lpSingleZeroSubmodule.starProjection
  let U_ad : Set LpTwo := (fun t : ℝ ↦ t • d) '' Set.Icc (0 : ℝ) 1
  let W_U : Set LpTwo := Metric.closedBall 0 2
  let J : ℝ × LpTwo → ℝ := fun p ↦ ⟪(-10 : ℝ) • e₀, p.2⟫_ℝ
  let S : LpTwo → ℝ := fun _ ↦ 0
  let φ : LpTwo → ℝ := fun _ ↦ 0
  let U_h : ℝ → Submodule ℝ LpTwo := singleZeroSubmoduleFamily
  let Y_h : ℝ → Submodule ℝ ℝ := fun _ ↦ ⊤
  let S_h : (h : ℝ) → LpTwo → Y_h h := fun _ _ ↦ ⟨0, trivial⟩
  let ι : LpTwo →L[ℝ] LpTwo :=
    (1 / 10 : ℝ) • ContinuousLinearMap.id ℝ LpTwo + (99 / 10 : ℝ) • P
  let ρ_Pi : ℝ → ℝ := fun h' ↦ if h' ≤ 0 then 0 else 1 / 10
  let ρ_proj : ℝ → ℝ := fun h' ↦ if h' ≤ 0 then 0 else 1
  have he₀_mem : e₀ ∈ lpSingleZeroSubmodule := by
    rw [lpSingleZeroSubmodule_def]; exact Submodule.subset_span rfl
  let u_h : U_h 1 := ⟨e₀, he₀_mem⟩
  have he₀_norm : ‖e₀‖ = 1 := norm_lp_single_one 0
  have he₁_norm : ‖e₁‖ = 1 := norm_lp_single_one 1
  have he₀_e₀ : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have he₁_e₁ : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
  have he₀_e₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [inner_lp_single_left]; simp [e₁, lp.single_apply]
  have he₁_e₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀_e₁]
  have hP_e₀ : P e₀ = e₀ := Submodule.starProjection_eq_self_iff.mpr he₀_mem
  have hP_e₁ : P e₁ = 0 := by
    rw [starProjection_lpSingleZeroSubmodule]
    simp [e₁, lp.single_apply]
  have hP_d : P d = e₀ := by rw [map_add, hP_e₀, hP_e₁, add_zero]
  have hP_idem : ∀ v : LpTwo, P (P v) = P v := fun v ↦
    Submodule.starProjection_eq_self_iff.mpr (lpSingleZeroSubmodule.starProjection_apply_mem v)
  have hU_ad_ne : U_ad.Nonempty := ⟨0, 0, ⟨le_rfl, zero_le_one⟩, zero_smul ℝ d⟩
  have hU_ad_comp : IsCompact U_ad := isCompact_Icc.image (by fun_prop)
  have hU_ad_closed : IsClosed U_ad := hU_ad_comp.isClosed
  have hU_ad_bdd : Bornology.IsBounded U_ad := hU_ad_comp.isBounded
  have hU_ad_conv : Convex ℝ U_ad :=
    (convex_Icc 0 1).linear_image (LinearMap.toSpanSingleton ℝ LpTwo d)
  have himg_P : P '' U_ad = (fun t : ℝ ↦ t • e₀) '' Set.Icc (0 : ℝ) 1 := by
    dsimp only [U_ad]
    rw [← Set.image_comp]
    refine Set.image_congr fun t _ ↦ ?_
    simp [Function.comp_apply, map_smul, hP_d]
  have hPU_ne : (P '' U_ad).Nonempty := hU_ad_ne.image P
  have hPU_closed : IsClosed (P '' U_ad) :=
    isClosed_image_starProjection_of_isClosed_convex_isBounded lpSingleZeroSubmodule
      hU_ad_closed hU_ad_conv hU_ad_bdd
  have hPU_conv : Convex ℝ (P '' U_ad) := hU_ad_conv.linear_image P.toLinearMap
  have hsep : TopologicalSpace.SeparableSpace LpTwo := lp.separableSpace ENNReal.coe_ne_top
  have hψ : IsProperClosedConvex (admissibleReg φ U_ad) :=
    isProperClosedConvex_admissibleReg hU_ad_ne hU_ad_closed (convexOn_const 0 hU_ad_conv)
      continuousOn_const
  have hψ_h : ∀ h' > 0, IsProperClosedConvex (discAdmissibleReg U_h φ U_ad h') := fun h' _ ↦
    isProperClosedConvex_discAdmissibleReg U_h h' hU_ad_ne hU_ad_closed hU_ad_conv hU_ad_bdd
      (convexOn_const 0 hPU_conv) continuousOn_const
  have hJ_diff : ContDiff ℝ 1 J :=
    ((InnerProductSpace.toDual ℝ LpTwo ((-10 : ℝ) • e₀)).contDiff).comp contDiff_snd
  have hTrue : IsInfiniteDimOptProblem Set.univ J S (admissibleReg φ U_ad) :=
    isInfiniteDimOptProblem_iff.mpr
      ⟨inferInstance, hsep, inferInstance, hψ, hJ_diff, isOpen_univ, subset_univ _,
        contDiffOn_const⟩
  have hDisc : IsDiscretizedOptProblem Set.univ U_h Y_h S_h (discAdmissibleReg U_h φ U_ad) :=
    isDiscretizedOptProblem_of_completeSpace hψ_h (fun _ _ _ _ ↦ trivial)
      (fun _ _ ↦ contDiffOn_const)
  have hι_eval : ∀ v : LpTwo, ι v = (1 / 10 : ℝ) • v + (99 / 10 : ℝ) • P v := fun _ ↦ rfl
  have hι_bij : Function.Bijective ι := by
    let ι_inv : LpTwo → LpTwo := fun w ↦ (10 : ℝ) • w - (99 / 10 : ℝ) • P w
    have hleft : Function.LeftInverse ι_inv ι := fun v ↦ by
      dsimp only [ι_inv]
      rw [hι_eval v, map_add, map_smul, map_smul, hP_idem]
      module
    have hright : Function.RightInverse ι_inv ι := fun w ↦ by
      dsimp only [ι_inv]
      rw [hι_eval, map_sub, map_smul, map_smul, hP_idem]
      module
    exact ⟨hleft.injective, hright.surjective⟩
  have hρ_Pi : IsErrorRate ρ_Pi := by
    refine IsErrorRate.of_monotoneOn (fun a _ b _ hab ↦ ?_) (ite_eq_left le_rfl)
    dsimp only [ρ_Pi]; split_ifs <;> linarith
  have hGelfand : IsGelfandProjection U_h ι ρ_Pi := by
    refine isGelfandProjection_iff.mpr ⟨inferInstance, surjective_inclusionInDoubleDual_hilbert,
      hι_bij.injective, hι_bij.surjective.denseRange, hρ_Pi, fun v h' hh' ↦ ?_⟩
    have hdiff : P (ι v) - ι v = (1 / 10 : ℝ) • (P v - v) := by
      rw [hι_eval v, map_add, map_smul, map_smul, hP_idem]
      module
    rw [show ρ_Pi h' = 1 / 10 from ite_eq_right (not_le.mpr hh'), show (U_h h').starProjection = P
      from rfl, hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [norm_sub_rev, ← lpSingleZeroSubmodule.starProjection_orthogonal_val v]
    exact lpSingleZeroSubmoduleᗮ.norm_starProjection_apply_le v
  have hproj_U_ad : ∀ s : ℝ, projHilbert U_ad (s • e₀) = max 0 (min 1 (s / 2)) • d := fun s ↦ by
    set c := max 0 (min 1 (s / 2))
    have hc0 : 0 ≤ c := le_max_left 0 _
    have hc1 : c ≤ 1 := max_le zero_le_one (min_le_left 1 _)
    refine eq_projHilbert_of_inner_le_zero hU_ad_ne hU_ad_closed hU_ad_conv
      ⟨c, ⟨hc0, hc1⟩, rfl⟩ ?_
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hvec1 : s • e₀ - c • d = (s - c) • e₀ - c • e₁ := by dsimp only [d]; module
    have hvec2 : t • d - c • d = (t - c) • e₀ + (t - c) • e₁ := by dsimp only [d]; module
    rw [hvec1, hvec2, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      he₀_e₀, he₀_e₁, he₁_e₀, he₁_e₁]
    have hcv := clamp_variational (s := s / 2) ht0 ht1
    dsimp only [c]
    linarith
  have hproj_PU : ∀ s : ℝ, projHilbert (P '' U_ad) (s • e₀) = max 0 (min 1 s) • e₀ := fun s ↦ by
    set b := max 0 (min 1 s)
    have hb0 : 0 ≤ b := le_max_left 0 _
    have hb1 : b ≤ 1 := max_le zero_le_one (min_le_left 1 _)
    refine eq_projHilbert_of_inner_le_zero hPU_ne hPU_closed hPU_conv
      (by rw [himg_P]; exact ⟨b, ⟨hb0, hb1⟩, rfl⟩) ?_
    rw [himg_P]
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [← sub_smul, ← sub_smul, real_inner_smul_left, real_inner_smul_right, he₀_e₀, mul_one]
    exact clamp_variational ht0 ht1
  have hρ_proj : IsErrorRate ρ_proj := by
    refine IsErrorRate.of_monotoneOn (fun a _ b _ hab ↦ ?_) (ite_eq_left le_rfl)
    dsimp only [ρ_proj]; split_ifs <;> linarith
  have hProj : IsProjApproximation U_h U_ad ρ_proj := by
    refine isProjApproximation_iff.mpr ⟨hρ_proj, fun h' hh' v_h ↦ ?_⟩
    rw [show ρ_proj h' = 1 from ite_eq_right (not_le.mpr hh'),
      show (U_h h').starProjection = P from rfl]
    obtain ⟨s, hs⟩ : ∃ s : ℝ, (v_h : LpTwo) = s • e₀ := by
      have hv_mem : (v_h : LpTwo) ∈ lpSingleZeroSubmodule := v_h.2
      rw [lpSingleZeroSubmodule_def, Submodule.mem_span_singleton] at hv_mem
      obtain ⟨s, hs⟩ := hv_mem
      exact ⟨s, hs.symm⟩
    rw [hs, hproj_U_ad s, hproj_PU s]
    set a := max 0 (min 1 (s / 2))
    set b := max 0 (min 1 s)
    have hdiff : a • d - b • e₀ = (a - b) • e₀ + a • e₁ := by dsimp only [d]; module
    have hsq : ‖(a - b) • e₀ + a • e₁‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        he₀_e₀, he₀_e₁, he₁_e₀, he₁_e₁]
      have herr := clamp_proj_err_sq_le_one s
      dsimp only [a, b]
      linarith
    rw [hdiff]
    rw [sq, sq] at hsq
    exact nonneg_le_nonneg_of_sq_le_sq zero_le_one hsq
  have hgrad : ∀ u : LpTwo, gateauxGrad (reducedObj J S) u = (-10 : ℝ) • e₀ := fun u ↦ by
    have hf : HasFDerivAt (reducedObj J S)
        (InnerProductSpace.toDual ℝ LpTwo ((-10 : ℝ) • e₀)) u := by
      convert (InnerProductSpace.toDual ℝ LpTwo ((-10 : ℝ) • e₀)).hasFDerivAt using 1
      ext w
      simp [reducedObj_apply, J, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    exact gateauxGrad_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt.mpr hf)
  have hι_neg_e₀ : ι (-e₀) = (-10 : ℝ) • e₀ := by
    rw [hι_eval (-e₀), map_neg, hP_e₀]
    module
  have hUnif : IsUniformlyBoundedGrad Set.univ W_U J S (admissibleReg φ U_ad) U_h Y_h S_h
      (discAdmissibleReg U_h φ U_ad) ι (1 / 10) 1 (fun _ ↦ 0) := by
    refine isUniformlyBoundedGrad_iff.mpr
      ⟨Metric.isBounded_closedBall, subset_univ _, ?_, ?_, by positivity, ?_, zero_lt_one,
        ?_, isErrorRate_zero, ?_⟩
    · rw [effectiveDom_admissibleReg]
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht0]
      have hd_le : ‖d‖ ≤ 2 := by
        calc ‖d‖ ≤ ‖e₀‖ + ‖e₁‖ := norm_add_le _ _
          _ = 2 := by rw [he₀_norm, he₁_norm]; norm_num
      nlinarith [norm_nonneg d]
    · intro h' _ z_h hz_h
      rw [effectiveDom_discAdmissibleReg, Set.mem_ofPred_eq,
        show (U_h h').starProjection = P from rfl, himg_P] at hz_h
      obtain ⟨t, ⟨ht0, ht1⟩, htz⟩ := hz_h
      rw [← htz, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht0,
        he₀_norm, mul_one]
      linarith
    · intro u₁ _ u₂ _
      rw [hgrad u₁, hgrad u₂, sub_self, norm_zero]
      exact mul_nonneg (by positivity) (norm_nonneg _)
    · intro _ _ v_h _
      refine ⟨-e₀, ?_, ?_⟩
      · rw [hι_neg_e₀, hgrad]
      · rw [norm_neg, he₀_norm]
    · intro h' _ v_h _
      rw [discAmbientObj_top J S h', sub_self, norm_zero]
  have hu_W : (u_h : LpTwo) ∈ W_U := by
    simp only [W_U, u_h, Metric.mem_closedBall, dist_zero_right, he₀_norm]
    norm_num
  have hu_feas : (u_h : LpTwo) ∈ (U_h 1).starProjection '' U_ad := by
    rw [show (U_h 1).starProjection = P from rfl, himg_P]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul ℝ e₀⟩
  have hgap_true_ge : ((5 : ℝ) : EReal) ≤
      chiGap (reducedObj J S) φ U_ad (projHilbert U_ad (u_h : LpTwo)) := by
    have huBar : projHilbert U_ad (u_h : LpTwo) = (1 / 2 : ℝ) • d := by
      have h1 := hproj_U_ad 1
      rw [one_smul] at h1
      have hclamp : max 0 (min 1 ((1 : ℝ) / 2)) = 1 / 2 := by
        rw [min_eq_right (by norm_num), max_eq_right (by norm_num)]
      rw [hclamp] at h1
      exact h1
    have hd_mem : d ∈ U_ad := ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul ℝ d⟩
    rw [huBar, chiGap_apply]
    refine le_trans ?_ (le_biSup
      (fun v ↦ (((⟪gateauxGrad (reducedObj J S) ((1 / 2 : ℝ) • d),
          (1 / 2 : ℝ) • d - v⟫_ℝ + φ ((1 / 2 : ℝ) • d) - φ v : ℝ)) : EReal)) hd_mem)
    rw [hgrad, EReal.coe_le_coe_iff]
    have hsub_d : (1 / 2 : ℝ) • d - d = (-1 / 2 : ℝ) • (e₀ + e₁) := by dsimp only [d]; module
    rw [hsub_d, real_inner_smul_left, real_inner_smul_right, inner_add_right, he₀_e₀, he₀_e₁]
    simp only [φ]
    norm_num
  have hgap_disc_le : chiGapDisc J U_h Y_h S_h φ U_ad 1 u_h ≤ ((0 : ℝ) : EReal) := by
    have hgrad_disc : ((gateauxGrad (discSubspaceObj J U_h Y_h S_h 1) u_h : U_h 1) : LpTwo) =
        (-10 : ℝ) • e₀ := by
      rw [coe_gateauxGrad_discSubspaceObj hTrue hDisc zero_lt_one (Set.mem_univ (u_h : LpTwo)),
        show (U_h 1).starProjection = P from rfl, discAmbientObj_top J S 1, hgrad,
        map_smul, hP_e₀]
    rw [chiGapDisc_apply, show (U_h 1).starProjection = P from rfl, himg_P, hgrad_disc]
    refine iSup₂_le ?_
    rintro _ ⟨t, ⟨_, ht1⟩, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have hsub_t : (u_h : LpTwo) - t • e₀ = (1 - t) • e₀ := by
      dsimp only [u_h]; module
    rw [hsub_t, real_inner_smul_left, real_inner_smul_right, he₀_e₀]
    simp only [φ]
    linarith
  have hdiam_le : Metric.diam W_U ≤ 4 := by
    simpa only [W_U] using
      (Metric.diam_closedBall (x := (0 : LpTwo)) (by norm_num : (0 : ℝ) ≤ 2)).trans (by norm_num)
  refine ⟨Set.univ, W_U, U_ad, J, S, φ, U_h, inferInstance, Y_h, S_h, ι,
    0, 1 / 10, 1, ρ_Pi, ρ_proj, fun _ ↦ 0, 1, u_h,
    hU_ad_ne, hU_ad_closed, hU_ad_conv, hU_ad_bdd, convexOn_const 0 convex_univ, le_rfl,
    fun _ _ _ _ ↦ by simp [φ], fun _ _ _ ↦ le_rfl,
    hTrue, hDisc, fun _ _ ↦ instFiniteDimensionalLpSingleZeroSubmodule,
    hGelfand, hProj, hUnif, zero_lt_one, hu_W,
    hu_feas, ?_⟩
  intro hle
  have herr_le : ((((1 + 0) * ρ_proj 1 +
      Metric.diam W_U * ((1 / 10) * ρ_proj 1 + ρ_Pi 1 * 1 + 0) : ℝ)) : EReal) ≤
      ((9 / 5 : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff, show ρ_proj 1 = 1 from ite_eq_right (by norm_num),
      show ρ_Pi 1 = 1 / 10 from ite_eq_right (by norm_num)]
    linarith
  have hrhs_le : chiGapDisc J U_h Y_h S_h φ U_ad 1 u_h +
      ((((1 + 0) * ρ_proj 1 +
          Metric.diam W_U * ((1 / 10) * ρ_proj 1 + ρ_Pi 1 * 1 + 0) : ℝ)) : EReal) ≤
      ((9 / 5 : ℝ) : EReal) := by
    calc chiGapDisc J U_h Y_h S_h φ U_ad 1 u_h +
          ((((1 + 0) * ρ_proj 1 +
              Metric.diam W_U * ((1 / 10) * ρ_proj 1 + ρ_Pi 1 * 1 + 0) : ℝ)) : EReal)
        ≤ ((0 : ℝ) : EReal) + ((9 / 5 : ℝ) : EReal) := add_le_add hgap_disc_le herr_le
      _ = ((9 / 5 : ℝ) : EReal) := by rw [← EReal.coe_add, zero_add]
  have h5_le : ((5 : ℝ) : EReal) ≤ ((9 / 5 : ℝ) : EReal) :=
    hgap_true_ge.trans (hle.trans hrhs_le)
  rw [EReal.coe_le_coe_iff] at h5_le
  norm_num at h5_le

end Counterexamples

end Papers.arxiv_2402_15948

end
