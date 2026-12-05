module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Bor, Mark Spivakovsky, Serge
   Tabachnikov, "Cusps of caustics by reflection in ellipses", arXiv:2406.11074,
   https://arxiv.org/abs/2406.11074, DOI: https://doi.org/10.1112/jlms.70033. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Billiard.IntegrableFoliation

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Discrete Arnold–Liouville Theorem, 2-Jet Preservation, and Liouville Billiards

Paper-specific formalization of Section 2.1 (Proposition `prop:int`, Remarks `remark:ind` and
`remark:hyp`), the integrable-leaf 2-jet preservation core of Section 3 (Lemma `lemma:inf` and its
iterates along single-component and two-component hyperbolic leaves), and Section 5.1
(`sec:Lio`, 2D Liouville metrics and abstract integrable inflection preservation) from
`main.tex` (Bor, Spivakovsky, Tabachnikov, *Cusps of caustics by
reflection in ellipses*), built directly on `PaperLib.Dynamics.Billiard.IntegrableFoliation`.

## Main declarations

- **Discrete planar Arnold–Liouville on invariant foliation leaves** (`prop:int`, `remark:ind`,
  `remark:hyp`):
  - `Papers.arxiv_2406_11074.prop_int_invariant_form`: existence of the $T$-invariant
    non-vanishing
    $1$-form density `Dynamics.leafFormDensity` via the Hamiltonian vector field
    `Dynamics.planarHamField` along any regular $T$-invariant leaf.
  - `Papers.arxiv_2406_11074.prop_int_unique_up_to_const`: reparametrizing the integral
    $g = \varphi \circ f$ scales `Dynamics.planarHamField` by $\varphi'(f)$ and
    `Dynamics.leafFormDensity` by $(\varphi'(f))^{-1}$ (a non-zero constant along each regular
    leaf).
  - `Papers.arxiv_2406_11074.prop_int_local_translation`: existence of local translation
    coordinates
    $t_0, t_1$ near $r_0$ and $T(r_0)$ in which $t_1(T(r)) = t_0(r) + c$.
  - `Papers.arxiv_2406_11074.remark_hyp_two_component_translation`: two-component hyperbolic leaf
    version
    where $T$ exchanges leaf components $\gamma_0, \gamma_1$ by translation and $T^2$ acts on the
    first component by translation.
  - `Papers.arxiv_2406_11074.remark_ind_table_independence`: if two planar symplectic maps $T$ and
    $T_1$
    share the same invariant integral $f$ near $r_0$, then the same local coordinate $t_0$ built
    from $f$ linearizes both $T$ and $T_1$ simultaneously as translations.
- **2-jet preservation along integrable leaves** (`lemma:inf`, Cases 1 and 2):
  - `Papers.arxiv_2406_11074.hasMatchingTwoJetVia_of_leafShift_chart`: if $\Phi, \Phi_1$ are $C^2$
    local
    action-angle diffeomorphisms (`ContDiffAt ℝ 2` with bijective `fderiv`) with local inverses
    $\Psi, \Psi_1$ conjugating $T$ near $r_0$ to a leaf shift
    $(t, \lambda) \mapsto (t + c(\lambda), \lambda)$, and two $C^2$ leaf-tangent curves $\gamma$
    (at $r_0$) and $\gamma_1$ (at $T(r_0)$) share the same `Dynamics.leafTangencyCurvature` in
    these action-angle coordinates, then $T \circ \gamma$ and $\gamma_1$ have matching 2-jets at
    $T(r_0)$.
  - `Papers.arxiv_2406_11074.hasMatchingTwoJetVia_of_leafShift_param`: chart-parametrized form of
    `lemma:inf` for curves written directly as $\Phi \circ (t, \lambda)$ and
    $\Phi_1 \circ (t_1, \lambda_1)$.
  - `Papers.arxiv_2406_11074.iterate_hasMatchingTwoJetVia`: induction on $n$ along an orbit of
    leaf-shift
    charts (covering both single-component elliptic leaves and two-component hyperbolic leaves),
    yielding matching 2-jets between $T^{[n]} \circ \gamma$ and $\gamma_n$ at $T^{[n]}(r_0)$.
  - `Papers.arxiv_2406_11074.iterate_twoComponent_hasMatchingTwoJetVia`: alternating two-component
    hyperbolic specialization of `Papers.arxiv_2406_11074.iterate_hasMatchingTwoJetVia`.
- **2D Liouville metrics and abstract integrable inflection preservation** (`sec:Lio`):
  - `Papers.arxiv_2406_11074.IsLiouvilleMetric2D`,
    `Papers.arxiv_2406_11074.isLiouvilleMetric2D_def`,
    `Papers.arxiv_2406_11074.isLiouvilleMetric2D_iff`,
    `Papers.arxiv_2406_11074.IsLiouvilleMetric2D.mono`: smooth
    2D Liouville metric condition $(f(x) + g(y))(dx^2 + dy^2)$ with $f(x) + g(y) > 0$ on
    $U \subseteq \mathbb{R}^2$.
  - `Papers.arxiv_2406_11074.isLiouvilleMetric2D_euclidean`,
    `Papers.arxiv_2406_11074.isLiouvilleMetric2D_polar`,
    `Papers.arxiv_2406_11074.isLiouvilleMetric2D_confocalElliptic`,
    `Papers.arxiv_2406_11074.not_isLiouvilleMetric2D_zero`: positive and negative witnesses.
  - `Papers.arxiv_2406_11074.sec_lio_integrable_inflection_preservation`: abstract integrable-map
    inflection-preservation theorem along regular leaves of an invariant foliation
    $I : \mathbb{R}^2 \to \mathbb{R}$ and its iterates.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.1, Proposition 1:
  `Papers.arxiv_2406_11074.prop_int_invariant_form`,
  `Papers.arxiv_2406_11074.prop_int_unique_up_to_const`,
  `Papers.arxiv_2406_11074.prop_int_local_translation`.
- Section 2.1, Remark 3:
  `Papers.arxiv_2406_11074.remark_ind_table_independence`.
- Section 2.1, Remark 4:
  `Papers.arxiv_2406_11074.remark_hyp_two_component_translation`.
- Section 3, Lemma 2 & Case 1 / Case 2 induction:
  `Papers.arxiv_2406_11074.hasMatchingTwoJetVia_of_leafShift_chart`,
  `Papers.arxiv_2406_11074.hasMatchingTwoJetVia_of_leafShift_param`,
  `Papers.arxiv_2406_11074.iterate_hasMatchingTwoJetVia`,
  `Papers.arxiv_2406_11074.iterate_twoComponent_hasMatchingTwoJetVia`.
- Section 5.1: `Papers.arxiv_2406_11074.IsLiouvilleMetric2D`,
  `Papers.arxiv_2406_11074.isLiouvilleMetric2D_def`,
  `Papers.arxiv_2406_11074.isLiouvilleMetric2D_iff`,
  `Papers.arxiv_2406_11074.IsLiouvilleMetric2D.mono`,
  `Papers.arxiv_2406_11074.isLiouvilleMetric2D_euclidean`,
  `Papers.arxiv_2406_11074.isLiouvilleMetric2D_polar`,
  `Papers.arxiv_2406_11074.isLiouvilleMetric2D_confocalElliptic`,
  `Papers.arxiv_2406_11074.not_isLiouvilleMetric2D_zero`,
  `Papers.arxiv_2406_11074.sec_lio_integrable_inflection_preservation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_11074

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Discrete Arnold–Liouville theorem on regular invariant leaves (`prop:int`) -/

section DiscreteArnoldLiouville

/-- Along a regular level curve $\gamma$ of a locally $T$-invariant integral $f$ for a planar
area-preserving map $T$, the Hamiltonian vector field $X_f$ is $T$-invariant and tangent to
$\gamma$, and the induced $1$-form density $\alpha_f$ satisfying $\gamma'(s) = \alpha_f(s) X_f$
is uniquely determined, non-vanishing, and $T$-invariant under
$T \circ \gamma = \gamma_1 \circ \tau$. -/
theorem prop_int_invariant_form {T : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    {γ γ₁ : ℝ → ℝ × ℝ} {τ : ℝ → ℝ} {s₀ c : ℝ}
    (hT : Dynamics.IsPlanarSymplecticAt T (γ s₀))
    (hf_T : DifferentiableAt ℝ f (T (γ s₀)))
    (hinv : f ∘ T =ᶠ[𝓝 (γ s₀)] f)
    (hreg : fderiv ℝ f (γ s₀) ≠ 0)
    (hγ : DifferentiableAt ℝ γ s₀)
    (hγ₁ : DifferentiableAt ℝ γ₁ (τ s₀))
    (hτ : DifferentiableAt ℝ τ s₀)
    (hγ' : deriv γ s₀ ≠ 0)
    (hlevel : (fun s ↦ f (γ s)) =ᶠ[𝓝 s₀] fun _ ↦ c)
    (hconj : (fun s ↦ T (γ s)) =ᶠ[𝓝 s₀] fun s ↦ γ₁ (τ s)) :
    fderiv ℝ T (γ s₀) (Dynamics.planarHamField f (γ s₀)) =
        Dynamics.planarHamField f (T (γ s₀)) ∧
      (∃! a : ℝ, deriv γ s₀ = a • Dynamics.planarHamField f (γ s₀)) ∧
      Dynamics.leafFormDensity f γ s₀ ≠ 0 ∧
      deriv τ s₀ * Dynamics.leafFormDensity f γ₁ (τ s₀) =
        Dynamics.leafFormDensity f γ s₀ := by
  have hf : DifferentiableAt ℝ f (γ s₀) :=
    (hf_T.comp (γ s₀) hT.differentiableAt).congr_of_eventuallyEq hinv.symm
  refine ⟨Dynamics.fderiv_planarHamField_of_isPlanarSymplecticAt hT hf_T hinv,
    Dynamics.existsUnique_deriv_eq_smul_planarHamField hγ hf hlevel hreg,
    Dynamics.leafFormDensity_ne_zero hγ hf hlevel hreg hγ',
    Dynamics.deriv_mul_leafFormDensity_eq_of_isPlanarSymplecticAt
      hT hf_T hinv hreg hγ hγ₁ hτ hlevel hconj⟩

/-- Uniqueness up to a constant multiple along a regular leaf: replacing the integral $f$ by
$g = \varphi \circ f$ with $\varphi'(c) \ne 0$ along $\{f = c\}$ scales the Hamiltonian vector
field $X_f$ by the constant $\varphi'(c)$ and scales the induced $1$-form density $\alpha_f$ by
the non-zero constant $\varphi'(c)^{-1}$ at every point of the leaf. -/
theorem prop_int_unique_up_to_const {φ : ℝ → ℝ} {φ' c : ℝ} {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ}
    {I : Set ℝ}
    (hφ : HasDerivAt φ φ' c) (hφ' : φ' ≠ 0)
    (hf : ∀ s ∈ I, DifferentiableAt ℝ f (γ s))
    (hreg : ∀ s ∈ I, fderiv ℝ f (γ s) ≠ 0)
    (hlevel : ∀ s ∈ I, f (γ s) = c) :
    ∀ s ∈ I,
      Dynamics.planarHamField (φ ∘ f) (γ s) = φ' • Dynamics.planarHamField f (γ s) ∧
        Dynamics.leafFormDensity (φ ∘ f) γ s = φ'⁻¹ * Dynamics.leafFormDensity f γ s := by
  intro s hs
  have hφs : HasDerivAt φ φ' (f (γ s)) := (hlevel s hs).symm ▸ hφ
  exact ⟨Dynamics.planarHamField_comp hφs (hf s hs),
    Dynamics.leafFormDensity_comp hφs hφ' (hf s hs) (hreg s hs)⟩

/-- Local translation coordinates on regular invariant leaves: for a planar area-preserving map $T$
on an open set $U$ and a $C^2$ integral $f$ with $f \circ T = f$ near a regular point $r_0 \in U$
with $T(r_0) \in U$, there exist local Hamiltonian-flow parametrizations $\gamma_0, \gamma_1$ and
local coordinates $t_0, t_1$ near $r_0$ and $T(r_0)$ in which $T$ is given by translation
$t_1(T(r)) = t_0(r) + c$. -/
theorem prop_int_local_translation {U : Set (ℝ × ℝ)} {T : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    {r₀ : ℝ × ℝ}
    (hU : IsOpen U) (hT : ∀ r ∈ U, Dynamics.IsPlanarSymplecticAt T r)
    (hf : ContDiffOn ℝ 2 f U) (hinv : f ∘ T =ᶠ[𝓝 r₀] f)
    (hr₀ : r₀ ∈ U) (hTr₀ : T r₀ ∈ U) (hreg : fderiv ℝ f r₀ ≠ 0) :
    ∃ ε₀ > 0, ∃ ε₁ > 0, ∃ (γ₀ γ₁ : ℝ → ℝ × ℝ) (t₀ t₁ : ℝ × ℝ → ℝ) (c : ℝ),
      γ₀ 0 = r₀ ∧ γ₁ 0 = T r₀ ∧
      ContDiffOn ℝ 1 γ₀ (Ioo (-ε₀) ε₀) ∧ ContDiffOn ℝ 1 γ₁ (Ioo (-ε₁) ε₁) ∧
      (∀ u ∈ Ioo (-ε₀) ε₀,
        f (γ₀ u) = f r₀ ∧ HasDerivAt γ₀ (Dynamics.planarHamField f (γ₀ u)) u ∧ deriv γ₀ u ≠ 0) ∧
      (∀ u ∈ Ioo (-ε₁) ε₁,
        f (γ₁ u) = f r₀ ∧ HasDerivAt γ₁ (Dynamics.planarHamField f (γ₁ u)) u ∧ deriv γ₁ u ≠ 0) ∧
      (∀ u ∈ Ioo (-ε₀) ε₀, t₀ (γ₀ u) = u) ∧
      (∀ u ∈ Ioo (-ε₁) ε₁, t₁ (γ₁ u) = u) ∧
      ∀ᶠ u in 𝓝 0, T (γ₀ u) = γ₁ (u + c) ∧ t₁ (T (γ₀ u)) = t₀ (γ₀ u) + c :=
  Dynamics.exists_local_translation_coord_of_symplectic_invariant hU hT hf hinv hr₀ hTr₀ hreg

/-- Two-component hyperbolic translation law: suppose two regular leaf components
$\gamma_0, \gamma_1$ are parametrized by Hamiltonian-flow coordinates $t_0, t_1$ for a
$T$-invariant integral $f$, and $T$ maps a point $\gamma_0(u_0)$ on the first component to
$\gamma_1(v_0)$ on the second and maps $\gamma_1(v_0)$ back to $\gamma_0(w_0)$ on the first.
Then locally near $u_0$ and $v_0$, $T$ acts between components by translations with shifts
$c_0 = v_0 - u_0$ and $c_1 = w_0 - v_0$, and $T^2$ acts on the first component by translation
with shift $c_0 + c_1 = w_0 - u_0$. -/
theorem remark_hyp_two_component_translation {T : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    {γ₀ γ₁ : ℝ → ℝ × ℝ} {t₀ t₁ : ℝ × ℝ → ℝ} {u₀ v₀ w₀ : ℝ}
    (hT₀₁ : T (γ₀ u₀) = γ₁ v₀)
    (hT₁₀ : T (γ₁ v₀) = γ₀ w₀)
    (hT₀ : ∀ᶠ u in 𝓝 u₀, Dynamics.IsPlanarSymplecticAt T (γ₀ u))
    (hT₁ : ∀ᶠ v in 𝓝 v₀, Dynamics.IsPlanarSymplecticAt T (γ₁ v))
    (hf_T₀ : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ f (T (γ₀ u)))
    (hf_T₁ : ∀ᶠ v in 𝓝 v₀, DifferentiableAt ℝ f (T (γ₁ v)))
    (hinv₀ : ∀ᶠ u in 𝓝 u₀, f ∘ T =ᶠ[𝓝 (γ₀ u)] f)
    (hinv₁ : ∀ᶠ v in 𝓝 v₀, f ∘ T =ᶠ[𝓝 (γ₁ v)] f)
    (hreg₀ : ∀ᶠ u in 𝓝 u₀, fderiv ℝ f (γ₀ u) ≠ 0)
    (hreg₁ : ∀ᶠ v in 𝓝 v₀, fderiv ℝ f (γ₁ v) ≠ 0)
    (hγ₀ : ∀ᶠ u in 𝓝 u₀, HasDerivAt γ₀ (Dynamics.planarHamField f (γ₀ u)) u)
    (hγ₁ : ∀ᶠ v in 𝓝 v₀, HasDerivAt γ₁ (Dynamics.planarHamField f (γ₁ v)) v)
    (hγ₀_w : ∀ᶠ w in 𝓝 w₀, HasDerivAt γ₀ (Dynamics.planarHamField f (γ₀ w)) w)
    (ht₀ : ∀ᶠ u in 𝓝 u₀, t₀ (γ₀ u) = u)
    (ht₁ : ∀ᶠ v in 𝓝 v₀, t₁ (γ₁ v) = v)
    (ht₀_w : t₀ (γ₀ w₀) = w₀)
    (ht₁_diff : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ t₁ (T (γ₀ u)))
    (ht₀_diff : ∀ᶠ v in 𝓝 v₀, DifferentiableAt ℝ t₀ (T (γ₁ v)))
    (hγ₁_inv : ∀ᶠ u in 𝓝 u₀, γ₁ (t₁ (T (γ₀ u))) = T (γ₀ u))
    (hγ₀_inv : ∀ᶠ v in 𝓝 v₀, γ₀ (t₀ (T (γ₁ v))) = T (γ₁ v)) :
    (∀ᶠ u in 𝓝 u₀,
        T (γ₀ u) = γ₁ (u + (v₀ - u₀)) ∧ t₁ (T (γ₀ u)) = t₀ (γ₀ u) + (v₀ - u₀)) ∧
      (∀ᶠ v in 𝓝 v₀,
        T (γ₁ v) = γ₀ (v + (w₀ - v₀)) ∧ t₀ (T (γ₁ v)) = t₁ (γ₁ v) + (w₀ - v₀)) ∧
      (∀ᶠ u in 𝓝 u₀,
        T (T (γ₀ u)) = γ₀ (u + (w₀ - u₀)) ∧ t₀ (T (T (γ₀ u))) = t₀ (γ₀ u) + (w₀ - u₀)) := by
  have h01 := Dynamics.local_translation_of_hamFlow_coords
    hT₀₁ hT₀ hf_T₀ hinv₀ hreg₀ hγ₀ hγ₁ ht₀ ht₁.self_of_nhds ht₁_diff hγ₁_inv
  have h10 := Dynamics.local_translation_of_hamFlow_coords
    hT₁₀ hT₁ hf_T₁ hinv₁ hreg₁ hγ₁ hγ₀_w ht₁ ht₀_w ht₀_diff hγ₀_inv
  have hshift_tendsto : Tendsto (fun u : ℝ ↦ u + (v₀ - u₀)) (𝓝 u₀) (𝓝 v₀) := by
    have h : ContinuousAt (fun u : ℝ ↦ u + (v₀ - u₀)) u₀ :=
      continuousAt_id.add continuousAt_const
    simpa only [add_sub_cancel] using h.tendsto
  have h10_pull := hshift_tendsto.eventually h10
  have ht₁_pull := hshift_tendsto.eventually ht₁
  refine ⟨h01, h10, ?_⟩
  filter_upwards [h01, h10_pull, ht₁_pull, ht₀] with u ⟨hTu, htu⟩ ⟨hT1u, ht1u⟩ ht₁u ht₀u
  refine ⟨?_, ?_⟩
  · rw [hTu, hT1u]
    congr 1
    ring
  · rw [hTu, ht1u, ht₁u, ht₀u]
    ring

private lemma fderiv_ne_zero_of_symplectic_invariant {T : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    {r₀ : ℝ × ℝ}
    (hT : Dynamics.IsPlanarSymplecticAt T r₀) (hf_T : DifferentiableAt ℝ f (T r₀))
    (hinv : f ∘ T =ᶠ[𝓝 r₀] f) (hreg : fderiv ℝ f r₀ ≠ 0) :
    fderiv ℝ f (T r₀) ≠ 0 := by
  have hX := Dynamics.fderiv_planarHamField_of_isPlanarSymplecticAt hT hf_T hinv
  rw [← Dynamics.planarHamField_ne_zero_iff, ← hX]
  intro hz
  exact (Dynamics.planarHamField_ne_zero_iff f r₀).2 hreg
    (hT.fderiv_bijective.injective (hz.trans (map_zero _).symm))

private lemma local_translation_at_zero {U : Set (ℝ × ℝ)} {T : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    {γ₀ γ₁ : ℝ → ℝ × ℝ} {t₀ t₁ : ℝ × ℝ → ℝ} {r₀ : ℝ × ℝ} {ε₀ ε₁ : ℝ}
    (hU : IsOpen U) (hT : ∀ r ∈ U, Dynamics.IsPlanarSymplecticAt T r)
    (hf : ContDiffOn ℝ 2 f U) (hinv : f ∘ T =ᶠ[𝓝 r₀] f)
    (hr₀ : r₀ ∈ U) (hTr₀ : T r₀ ∈ U) (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁)
    (hγ₀0 : γ₀ 0 = r₀) (hγ₁0 : γ₁ 0 = T r₀)
    (hγ₀_cd : ContDiffOn ℝ 1 γ₀ (Ioo (-ε₀) ε₀))
    (hγ₀_prop : ∀ u ∈ Ioo (-ε₀) ε₀,
      f (γ₀ u) = f r₀ ∧ HasDerivAt γ₀ (Dynamics.planarHamField f (γ₀ u)) u ∧ deriv γ₀ u ≠ 0)
    (hγ₁_prop : ∀ u ∈ Ioo (-ε₁) ε₁,
      f (γ₁ u) = f (T r₀) ∧ HasDerivAt γ₁ (Dynamics.planarHamField f (γ₁ u)) u ∧ deriv γ₁ u ≠ 0)
    (ht₀_left : ∀ u ∈ Ioo (-ε₀) ε₀, t₀ (γ₀ u) = u)
    (ht₁_left : ∀ u ∈ Ioo (-ε₁) ε₁, t₁ (γ₁ u) = u)
    (ht₁_ev : ∀ᶠ q in 𝓝 (T r₀), DifferentiableAt ℝ t₁ q ∧ (f q = f (T r₀) → γ₁ (t₁ q) = q)) :
    ∀ᶠ u in 𝓝 0, T (γ₀ u) = γ₁ (u + 0) ∧ t₁ (T (γ₀ u)) = t₀ (γ₀ u) + 0 := by
  have h0₀ : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨neg_lt_zero.mpr hε₀, hε₀⟩
  have h0₁ : (0 : ℝ) ∈ Ioo (-ε₁) ε₁ := ⟨neg_lt_zero.mpr hε₁, hε₁⟩
  have hTr₀_f : f (T r₀) = f r₀ := hinv.eq_of_nhds
  have hγ₀_cont : ContinuousAt γ₀ 0 :=
    hγ₀_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0₀)
  have hγ₀_U : ∀ᶠ u in 𝓝 0, γ₀ u ∈ U :=
    hγ₀_cont.tendsto.eventually (by rw [hγ₀0]; exact hU.mem_nhds hr₀)
  have hγ₀_ev : ∀ᶠ u in 𝓝 0, u ∈ Ioo (-ε₀) ε₀ := isOpen_Ioo.mem_nhds h0₀
  have hγ₁_ev : ∀ᶠ v in 𝓝 0, v ∈ Ioo (-ε₁) ε₁ := isOpen_Ioo.mem_nhds h0₁
  have hTγ₀_cont : ContinuousAt (fun u ↦ T (γ₀ u)) 0 :=
    ((hγ₀0.symm ▸ (hT r₀ hr₀).differentiableAt.continuousAt) :
      ContinuousAt T (γ₀ 0)).comp hγ₀_cont
  have hTγ₀_U : ∀ᶠ u in 𝓝 0, T (γ₀ u) ∈ U :=
    hTγ₀_cont.tendsto.eventually
      (by rw [show T (γ₀ 0) = T r₀ by rw [hγ₀0]]; exact hU.mem_nhds hTr₀)
  have hinv_u : ∀ᶠ u in 𝓝 0, f ∘ T =ᶠ[𝓝 (γ₀ u)] f :=
    hγ₀_cont.tendsto.eventually (by rw [hγ₀0]; exact eventually_eventually_nhds.mpr hinv)
  have hTγ₀_ht₁ : ∀ᶠ u in 𝓝 0,
      DifferentiableAt ℝ t₁ (T (γ₀ u)) ∧
        (f (T (γ₀ u)) = f (T r₀) → γ₁ (t₁ (T (γ₀ u))) = T (γ₀ u)) :=
    hTγ₀_cont.tendsto.eventually (by rwa [show T (γ₀ 0) = T r₀ by rw [hγ₀0]])
  have h := Dynamics.local_translation_of_hamFlow_coords (u₀ := 0) (v₀ := 0)
    (by rw [hγ₀0, hγ₁0])
    (hγ₀_U.mono fun u hu ↦ hT _ hu)
    (hTγ₀_U.mono fun u hu ↦ (hf.contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num))
    hinv_u
    (hγ₀_ev.mono fun u hu ↦ (Dynamics.planarHamField_ne_zero_iff f (γ₀ u)).1
      (by rw [← (hγ₀_prop u hu).2.1.deriv]; exact (hγ₀_prop u hu).2.2))
    (hγ₀_ev.mono fun u hu ↦ (hγ₀_prop u hu).2.1)
    (hγ₁_ev.mono fun v hv ↦ (hγ₁_prop v hv).2.1)
    (hγ₀_ev.mono fun u hu ↦ ht₀_left u hu)
    (ht₁_left 0 h0₁)
    (hTγ₀_ht₁.mono fun _ h ↦ h.1)
    (by
      filter_upwards [hTγ₀_ht₁, hinv_u, hγ₀_ev] with u ht₁u hinvu hu
      have hfu : f (T (γ₀ u)) = f (γ₀ u) := hinvu.eq_of_nhds
      exact ht₁u.2 (by rw [hfu, (hγ₀_prop u hu).1, hTr₀_f]))
  simpa only [sub_self] using h

/-- Table independence of the translation coordinate: if two planar symplectic maps $T$ and $T_1$
share the same $C^2$ invariant integral $f$ near a regular point $r_0 \in U$ (with
$T(r_0), T_1(r_0) \in U$), then a single Hamiltonian-flow parametrization $\gamma_0$ and local
coordinate $t_0$ constructed solely from $f$ at $r_0$ simultaneously linearizes both $T$ and
$T_1$ as local translations $t_1(T(r)) = t_0(r) + c$ and $t_2(T_1(r)) = t_0(r) + c_1$. -/
theorem remark_ind_table_independence {U : Set (ℝ × ℝ)} {T T₁ : ℝ × ℝ → ℝ × ℝ}
    {f : ℝ × ℝ → ℝ} {r₀ : ℝ × ℝ}
    (hU : IsOpen U)
    (hT : ∀ r ∈ U, Dynamics.IsPlanarSymplecticAt T r)
    (hT₁ : ∀ r ∈ U, Dynamics.IsPlanarSymplecticAt T₁ r)
    (hf : ContDiffOn ℝ 2 f U)
    (hinv : f ∘ T =ᶠ[𝓝 r₀] f) (hinv₁ : f ∘ T₁ =ᶠ[𝓝 r₀] f)
    (hr₀ : r₀ ∈ U) (hTr₀ : T r₀ ∈ U) (hT₁r₀ : T₁ r₀ ∈ U)
    (hreg : fderiv ℝ f r₀ ≠ 0) :
    ∃ ε₀ > 0, ∃ ε₁ > 0, ∃ ε₂ > 0,
      ∃ (γ₀ γ₁ γ₂ : ℝ → ℝ × ℝ) (t₀ t₁ t₂ : ℝ × ℝ → ℝ) (c c₁ : ℝ),
        γ₀ 0 = r₀ ∧ γ₁ 0 = T r₀ ∧ γ₂ 0 = T₁ r₀ ∧
        ContDiffOn ℝ 1 γ₀ (Ioo (-ε₀) ε₀) ∧
        ContDiffOn ℝ 1 γ₁ (Ioo (-ε₁) ε₁) ∧
        ContDiffOn ℝ 1 γ₂ (Ioo (-ε₂) ε₂) ∧
        (∀ u ∈ Ioo (-ε₀) ε₀,
          f (γ₀ u) = f r₀ ∧ HasDerivAt γ₀ (Dynamics.planarHamField f (γ₀ u)) u ∧
            deriv γ₀ u ≠ 0 ∧ t₀ (γ₀ u) = u) ∧
        (∀ u ∈ Ioo (-ε₁) ε₁,
          f (γ₁ u) = f r₀ ∧ HasDerivAt γ₁ (Dynamics.planarHamField f (γ₁ u)) u ∧
            deriv γ₁ u ≠ 0 ∧ t₁ (γ₁ u) = u) ∧
        (∀ u ∈ Ioo (-ε₂) ε₂,
          f (γ₂ u) = f r₀ ∧ HasDerivAt γ₂ (Dynamics.planarHamField f (γ₂ u)) u ∧
            deriv γ₂ u ≠ 0 ∧ t₂ (γ₂ u) = u) ∧
        (∀ᶠ u in 𝓝 0, T (γ₀ u) = γ₁ (u + c) ∧ t₁ (T (γ₀ u)) = t₀ (γ₀ u) + c) ∧
        (∀ᶠ u in 𝓝 0, T₁ (γ₀ u) = γ₂ (u + c₁) ∧ t₂ (T₁ (γ₀ u)) = t₀ (γ₀ u) + c₁) := by
  have hf_r₀ : ContDiffAt ℝ 2 f r₀ := hf.contDiffAt (hU.mem_nhds hr₀)
  have hf_Tr₀ : ContDiffAt ℝ 2 f (T r₀) := hf.contDiffAt (hU.mem_nhds hTr₀)
  have hf_T₁r₀ : ContDiffAt ℝ 2 f (T₁ r₀) := hf.contDiffAt (hU.mem_nhds hT₁r₀)
  have hTr₀_f : f (T r₀) = f r₀ := hinv.eq_of_nhds
  have hT₁r₀_f : f (T₁ r₀) = f r₀ := hinv₁.eq_of_nhds
  have hreg_T : fderiv ℝ f (T r₀) ≠ 0 :=
    fderiv_ne_zero_of_symplectic_invariant (hT r₀ hr₀)
      (hf_Tr₀.differentiableAt (by norm_num)) hinv hreg
  have hreg_T₁ : fderiv ℝ f (T₁ r₀) ≠ 0 :=
    fderiv_ne_zero_of_symplectic_invariant (hT₁ r₀ hr₀)
      (hf_T₁r₀.differentiableAt (by norm_num)) hinv₁ hreg
  obtain ⟨ε₀, hε₀, γ₀, t₀, hγ₀0, hγ₀_cd, hγ₀_prop, ht₀_left, _⟩ :=
    Dynamics.exists_local_hamFlow_coord hf_r₀ hreg
  obtain ⟨ε₁, hε₁, γ₁, t₁, hγ₁0, hγ₁_cd, hγ₁_prop, ht₁_left, ht₁_ev⟩ :=
    Dynamics.exists_local_hamFlow_coord hf_Tr₀ hreg_T
  obtain ⟨ε₂, hε₂, γ₂, t₂, hγ₂0, hγ₂_cd, hγ₂_prop, ht₂_left, ht₂_ev⟩ :=
    Dynamics.exists_local_hamFlow_coord hf_T₁r₀ hreg_T₁
  refine ⟨ε₀, hε₀, ε₁, hε₁, ε₂, hε₂, γ₀, γ₁, γ₂, t₀, t₁, t₂, 0, 0,
    hγ₀0, hγ₁0, hγ₂0, hγ₀_cd, hγ₁_cd, hγ₂_cd,
    fun u hu ↦ ⟨(hγ₀_prop u hu).1, (hγ₀_prop u hu).2.1, (hγ₀_prop u hu).2.2, ht₀_left u hu⟩,
    fun u hu ↦ ⟨(hγ₁_prop u hu).1.trans hTr₀_f, (hγ₁_prop u hu).2.1, (hγ₁_prop u hu).2.2,
      ht₁_left u hu⟩,
    fun u hu ↦ ⟨(hγ₂_prop u hu).1.trans hT₁r₀_f, (hγ₂_prop u hu).2.1, (hγ₂_prop u hu).2.2,
      ht₂_left u hu⟩,
    local_translation_at_zero hU hT hf hinv hr₀ hTr₀ hε₀ hε₁ hγ₀0 hγ₁0 hγ₀_cd
      hγ₀_prop hγ₁_prop ht₀_left ht₁_left ht₁_ev,
    local_translation_at_zero hU hT₁ hf hinv₁ hr₀ hT₁r₀ hε₀ hε₂ hγ₀0 hγ₂0 hγ₀_cd
      hγ₀_prop hγ₂_prop ht₀_left ht₂_left ht₂_ev⟩

end DiscreteArnoldLiouville

/-! ### 2. 2-jet preservation of inflections along integrable leaves (`lemma:inf`) -/

section IntegrableTwoJet

private lemma hasMatchingTwoJetVia_congr_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ₁ γ₁' γ₂ : ℝ → E} {s₁ s₂ : ℝ} {ψ : ℝ → ℝ}
    (hfg : γ₁ =ᶠ[𝓝 s₁] γ₁') (h : Dynamics.HasMatchingTwoJetVia γ₁ γ₂ s₁ s₂ ψ) :
    Dynamics.HasMatchingTwoJetVia γ₁' γ₂ s₁ s₂ ψ := by
  rw [Dynamics.hasMatchingTwoJetVia_iff] at h ⊢
  refine ⟨h.1.congr_of_eventuallyEq hfg.symm, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun k hk ↦ ?_⟩
  have hsub : (fun s ↦ γ₁' s - γ₂ (ψ s)) =ᶠ[𝓝 s₁] fun s ↦ γ₁ s - γ₂ (ψ s) :=
    hfg.mono fun s hs ↦ by simp only [hs]
  rw [hsub.iteratedDeriv_eq k]
  exact h.2.2.2.2.2 k hk

private lemma hasMatchingTwoJetVia_congr_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ₁ γ₂ γ₂' : ℝ → E} {s₁ s₂ : ℝ} {ψ : ℝ → ℝ}
    (hfg : γ₂ =ᶠ[𝓝 s₂] γ₂') (h : Dynamics.HasMatchingTwoJetVia γ₁ γ₂ s₁ s₂ ψ) :
    Dynamics.HasMatchingTwoJetVia γ₁ γ₂' s₁ s₂ ψ := by
  rw [Dynamics.hasMatchingTwoJetVia_iff] at h ⊢
  have hcont : ContinuousAt ψ s₁ := (h.2.2.1.differentiableAt (by norm_num)).continuousAt
  have hsub : (fun s ↦ γ₁ s - γ₂' (ψ s)) =ᶠ[𝓝 s₁] fun s ↦ γ₁ s - γ₂ (ψ s) :=
    (hcont.tendsto.eventually (h.2.2.2.1.symm ▸ hfg)).mono fun s hs ↦ by simp only [hs]
  refine ⟨h.1, h.2.1.congr_of_eventuallyEq hfg.symm, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun k hk ↦ ?_⟩
  rw [hsub.iteratedDeriv_eq k]
  exact h.2.2.2.2.2 k hk

private lemma hasMatchingTwoJetVia_trans {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ₁ γ₂ γ₃ : ℝ → E} {s₁ s₂ s₃ : ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hγ₁ : ContDiffAt ℝ 2 γ₁ s₁) (hγ₂ : ContDiffAt ℝ 2 γ₂ s₂) (hγ₃ : ContDiffAt ℝ 2 γ₃ s₃)
    (h12 : Dynamics.HasMatchingTwoJetVia γ₁ γ₂ s₁ s₂ ψ₁)
    (h23 : Dynamics.HasMatchingTwoJetVia γ₂ γ₃ s₂ s₃ ψ₂) :
    Dynamics.HasMatchingTwoJetVia γ₁ γ₃ s₁ s₃ (ψ₂ ∘ ψ₁) := by
  obtain ⟨hψ₁, hψ₁₀, hψ₁', h12_0, h12_1, h12_2⟩ :=
    (Dynamics.hasMatchingTwoJetVia_iff_iteratedDeriv_eq hγ₁ hγ₂).mp h12
  obtain ⟨hψ₂, hψ₂₀, hψ₂', h23_0, h23_1, h23_2⟩ :=
    (Dynamics.hasMatchingTwoJetVia_iff_iteratedDeriv_eq hγ₂ hγ₃).mp h23
  have hcomp_ψ : ContDiffAt ℝ 2 (ψ₂ ∘ ψ₁) s₁ := (hψ₁₀.symm ▸ hψ₂).comp s₁ hψ₁
  have hψ₀ : (ψ₂ ∘ ψ₁) s₁ = s₃ := by simp only [Function.comp_apply, hψ₁₀, hψ₂₀]
  have hψ' : deriv (ψ₂ ∘ ψ₁) s₁ ≠ 0 := by
    rw [deriv_comp s₁ ((hψ₁₀.symm ▸ hψ₂).differentiableAt (by norm_num))
      (hψ₁.differentiableAt (by norm_num)), hψ₁₀]
    exact mul_ne_zero hψ₂' hψ₁'
  have hγ₃ψ₂ : ContDiffAt ℝ 2 (γ₃ ∘ ψ₂) s₂ := (hψ₂₀.symm ▸ hγ₃).comp s₂ hψ₂
  have h1 : deriv γ₁ s₁ = deriv (γ₃ ∘ (ψ₂ ∘ ψ₁)) s₁ := by
    rw [h12_1]
    have hd1 := ((hψ₁₀.symm ▸ hγ₂).differentiableAt (by norm_num)).hasDerivAt.scomp s₁
      (hψ₁.differentiableAt (by norm_num)).hasDerivAt
    have hd2 := ((hψ₁₀.symm ▸ hγ₃ψ₂).differentiableAt (by norm_num)).hasDerivAt.scomp s₁
      (hψ₁.differentiableAt (by norm_num)).hasDerivAt
    change deriv (γ₂ ∘ ψ₁) s₁ = deriv ((γ₃ ∘ ψ₂) ∘ ψ₁) s₁
    rw [hd1.deriv, hd2.deriv, hψ₁₀, h23_1]
  have h2 : iteratedDeriv 2 γ₁ s₁ = iteratedDeriv 2 (γ₃ ∘ (ψ₂ ∘ ψ₁)) s₁ := by
    rw [h12_2]
    change iteratedDeriv 2 (γ₂ ∘ ψ₁) s₁ = iteratedDeriv 2 ((γ₃ ∘ ψ₂) ∘ ψ₁) s₁
    rw [iteratedDeriv_scomp_two (hψ₁₀.symm ▸ hγ₂) hψ₁,
      iteratedDeriv_scomp_two (hψ₁₀.symm ▸ hγ₃ψ₂) hψ₁, hψ₁₀, h23_1, h23_2]
  exact (Dynamics.hasMatchingTwoJetVia_iff_iteratedDeriv_eq hγ₁ hγ₃).mpr
    ⟨hcomp_ψ, hψ₀, hψ', h12_0.trans h23_0, h1, h2⟩

private lemma localInverse_props_of_left_inverse {Φ Ψ : ℝ × ℝ → ℝ × ℝ} {z₀ : ℝ × ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ z₀) (hΦ_bij : Function.Bijective (fderiv ℝ Φ z₀))
    (hΨ_left : ∀ᶠ z in 𝓝 z₀, Ψ (Φ z) = z) :
    ContDiffAt ℝ 2 Ψ (Φ z₀) ∧
      Ψ (Φ z₀) = z₀ ∧
      (∀ᶠ q in 𝓝 (Φ z₀), Φ (Ψ q) = q) := by
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearEquiv.ofBijective (fderiv ℝ Φ z₀).toLinearMap hΦ_bij).toContinuousLinearEquiv
  have he : (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ Φ z₀ :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  have hΦ_fd : HasFDerivAt Φ (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z₀ :=
    he ▸ (hΦ.differentiableAt (by norm_num)).hasFDerivAt
  have hΦ_strict := hΦ.hasStrictFDerivAt hΦ_fd (by norm_num)
  let Ψc := hΦ.localInverse hΦ_fd (by norm_num)
  have hΨc_cd : ContDiffAt ℝ 2 Ψc (Φ z₀) := hΦ.to_localInverse hΦ_fd (by norm_num)
  have hΨc_pt : Ψc (Φ z₀) = z₀ := hΦ.localInverse_apply_image hΦ_fd (by norm_num)
  have hΨc_right : ∀ᶠ q in 𝓝 (Φ z₀), Φ (Ψc q) = q := hΦ_strict.eventually_right_inverse
  have hΨ_eq : Ψ =ᶠ[𝓝 (Φ z₀)] Ψc := by
    have hpull : ∀ᶠ q in 𝓝 (Φ z₀), Ψ (Φ (Ψc q)) = Ψc q :=
      hΨc_cd.continuousAt.tendsto.eventually (hΨc_pt.symm ▸ hΨ_left)
    filter_upwards [hpull, hΨc_right] with q h1 h2
    rwa [h2] at h1
  refine ⟨hΨc_cd.congr_of_eventuallyEq hΨ_eq, hΨ_left.self_of_nhds, ?_⟩
  filter_upwards [hΨ_eq, hΨc_right] with q h1 h2
  rw [h1, h2]

/-- Abstract integrable-leaf 2-jet preservation (local diffeomorphism form): suppose $\Phi$ and
$\Phi_1$ are $C^2$ local action-angle diffeomorphisms (`ContDiffAt ℝ 2` with bijective `fderiv`)
mapping $(t_0, \lambda_0) \mapsto r_0$ and $(t_0 + c(\lambda_0), \lambda_0) \mapsto T(r_0)$, with
local coordinate charts $\Psi, \Psi_1$ satisfying $\Psi(\Phi(z)) = z$ near $(t_0, \lambda_0)$ and
$\Psi_1(\Phi_1(z)) = z$ near $(t_0 + c(\lambda_0), \lambda_0)$, such that
$T(\Phi(t, \lambda)) = \Phi_1(t + c(\lambda), \lambda)$ near $(t_0, \lambda_0)$ for a $C^2$
shift function $c$. If two $C^2$ curves $\gamma$ (near $s_0$, passing through $r_0$) and $\gamma_1$
(near $s_1$, passing through $T(r_0)$) are tangent in action-angle coordinates to the leaf
$\lambda = \lambda_0$ with non-vanishing longitudinal speed and equal
`Dynamics.leafTangencyCurvature`, then $T \circ \gamma$ and $\gamma_1$ have matching 2-jets at
$T(r_0)$. -/
theorem hasMatchingTwoJetVia_of_leafShift_chart {T Φ Φ₁ Ψ Ψ₁ : ℝ × ℝ → ℝ × ℝ} {c : ℝ → ℝ}
    {γ γ₁ : ℝ → ℝ × ℝ} {t₀ lam₀ s₀ s₁ : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (t₀, lam₀))
    (hΦ_bij : Function.Bijective (fderiv ℝ Φ (t₀, lam₀)))
    (hΦ₁ : ContDiffAt ℝ 2 Φ₁ (t₀ + c lam₀, lam₀))
    (hΦ₁_bij : Function.Bijective (fderiv ℝ Φ₁ (t₀ + c lam₀, lam₀)))
    (hΨ_left : ∀ᶠ z in 𝓝 (t₀, lam₀), Ψ (Φ z) = z)
    (hΨ₁_left : ∀ᶠ z in 𝓝 (t₀ + c lam₀, lam₀), Ψ₁ (Φ₁ z) = z)
    (hc : ContDiffAt ℝ 2 c lam₀)
    (hconj : (fun z : ℝ × ℝ ↦ T (Φ z)) =ᶠ[𝓝 (t₀, lam₀)]
      fun z ↦ Φ₁ (z.1 + c z.2, z.2))
    (hγ : ContDiffAt ℝ 2 γ s₀) (hγ₁ : ContDiffAt ℝ 2 γ₁ s₁)
    (hγ₀ : γ s₀ = Φ (t₀, lam₀)) (hγ₁₀ : γ₁ s₁ = Φ₁ (t₀ + c lam₀, lam₀))
    (htang : deriv (fun s ↦ (Ψ (γ s)).2) s₀ = 0)
    (htang₁ : deriv (fun s ↦ (Ψ₁ (γ₁ s)).2) s₁ = 0)
    (hspeed : deriv (fun s ↦ (Ψ (γ s)).1) s₀ ≠ 0)
    (hspeed₁ : deriv (fun s ↦ (Ψ₁ (γ₁ s)).1) s₁ ≠ 0)
    (hcurv : Dynamics.leafTangencyCurvature (fun s ↦ (Ψ (γ s)).1) (fun s ↦ (Ψ (γ s)).2) s₀ =
      Dynamics.leafTangencyCurvature (fun s ↦ (Ψ₁ (γ₁ s)).1) (fun s ↦ (Ψ₁ (γ₁ s)).2) s₁) :
    ∃ ψ : ℝ → ℝ, Dynamics.HasMatchingTwoJetVia (T ∘ γ) γ₁ s₀ s₁ ψ := by
  obtain ⟨hΨ_cd, hΨ_pt0, hΨ_right⟩ := localInverse_props_of_left_inverse hΦ hΦ_bij hΨ_left
  obtain ⟨hΨ₁_cd, hΨ₁_pt0, hΨ₁_right⟩ := localInverse_props_of_left_inverse hΦ₁ hΦ₁_bij hΨ₁_left
  let α : ℝ → ℝ × ℝ := Ψ ∘ γ
  let α₁ : ℝ → ℝ × ℝ := Ψ₁ ∘ γ₁
  have hα_cd : ContDiffAt ℝ 2 α s₀ := (hγ₀.symm ▸ hΨ_cd).comp s₀ hγ
  have hα₁_cd : ContDiffAt ℝ 2 α₁ s₁ := (hγ₁₀.symm ▸ hΨ₁_cd).comp s₁ hγ₁
  have ht_cd : ContDiffAt ℝ 2 (fun s ↦ (α s).1) s₀ := contDiffAt_fst.comp s₀ hα_cd
  have hlam_cd : ContDiffAt ℝ 2 (fun s ↦ (α s).2) s₀ := contDiffAt_snd.comp s₀ hα_cd
  have ht₁_cd : ContDiffAt ℝ 2 (fun s ↦ (α₁ s).1) s₁ := contDiffAt_fst.comp s₁ hα₁_cd
  have hlam₁_cd : ContDiffAt ℝ 2 (fun s ↦ (α₁ s).2) s₁ := contDiffAt_snd.comp s₁ hα₁_cd
  have hα_pt : α s₀ = (t₀, lam₀) := by simp only [α, Function.comp_apply, hγ₀, hΨ_pt0]
  have hα₁_pt : α₁ s₁ = (t₀ + c lam₀, lam₀) := by simp only [α₁, Function.comp_apply, hγ₁₀, hΨ₁_pt0]
  have ht_eq : (α s₀).1 + c (α s₀).2 = (α₁ s₁).1 := by rw [hα_pt, hα₁_pt]
  have hlam_eq : (α s₀).2 = (α₁ s₁).2 := by rw [hα_pt, hα₁_pt]
  have hc_pt : ContDiffAt ℝ 2 c (α s₀).2 := by rwa [hα_pt]
  obtain ⟨ψ, hmatch⟩ := Dynamics.exists_hasMatchingTwoJetVia_leafShift
    ht_cd hlam_cd ht₁_cd hlam₁_cd hc_pt ht_eq hlam_eq htang htang₁ hspeed hspeed₁ hcurv
  have hΦ₁_pt : ContDiffAt ℝ 2 Φ₁ ((α s₀).1 + c (α s₀).2, (α s₀).2) := by rwa [hα_pt]
  have hpush : Dynamics.HasMatchingTwoJetVia
      (Φ₁ ∘ fun s ↦ ((α s).1 + c (α s).2, (α s).2))
      (Φ₁ ∘ fun s ↦ ((α₁ s).1, (α₁ s).2)) s₀ s₁ ψ :=
    hmatch.comp hΦ₁_pt
  have hΦ_right_ev : ∀ᶠ s in 𝓝 s₀, Φ (α s) = γ s :=
    hγ.continuousAt.tendsto.eventually (hγ₀.symm ▸ hΨ_right)
  have hΦ₁_right_ev : ∀ᶠ s in 𝓝 s₁, Φ₁ (α₁ s) = γ₁ s :=
    hγ₁.continuousAt.tendsto.eventually (hγ₁₀.symm ▸ hΨ₁_right)
  have hconj_ev : ∀ᶠ s in 𝓝 s₀, T (Φ (α s)) = Φ₁ ((α s).1 + c (α s).2, (α s).2) :=
    hα_cd.continuousAt.tendsto.eventually (hα_pt.symm ▸ hconj)
  have hleft_eq : (Φ₁ ∘ fun s ↦ ((α s).1 + c (α s).2, (α s).2)) =ᶠ[𝓝 s₀] (T ∘ γ) := by
    filter_upwards [hΦ_right_ev, hconj_ev] with s h1 h2
    simp only [Function.comp_apply, ← h2, h1]
  have hright_eq : (Φ₁ ∘ fun s ↦ ((α₁ s).1, (α₁ s).2)) =ᶠ[𝓝 s₁] γ₁ := by
    filter_upwards [hΦ₁_right_ev] with s hs
    simpa only [Function.comp_apply, Prod.mk.eta] using hs
  exact ⟨ψ, hasMatchingTwoJetVia_congr_right hright_eq
    (hasMatchingTwoJetVia_congr_left hleft_eq hpush)⟩

/-- Chart-coordinate integrable-leaf 2-jet preservation: given $C^2$ action-angle chart maps
$\Phi, \Phi_1$ conjugating $T$ near $(t_0, \lambda_0)$ to
$(t, \lambda) \mapsto (t + c(\lambda), \lambda)$ and two $C^2$ coordinate curves
$\alpha = (t, \lambda)$ (at $s_0$) and $\alpha_1 = (t_1, \lambda_1)$ (at $s_1$) tangent to the leaf
$\lambda = \lambda_0$ with equal `Dynamics.leafTangencyCurvature`, the pushed-forward curves
$T \circ (\Phi \circ \alpha)$ and $\Phi_1 \circ \alpha_1$ have matching 2-jets at
$\Phi_1(t_0 + c(\lambda_0), \lambda_0)$. -/
theorem hasMatchingTwoJetVia_of_leafShift_param {T Φ Φ₁ : ℝ × ℝ → ℝ × ℝ} {c : ℝ → ℝ}
    {t lam t₁ lam₁ : ℝ → ℝ} {t₀ lam₀ s₀ s₁ : ℝ}
    (hΦ₁ : ContDiffAt ℝ 2 Φ₁ (t₀ + c lam₀, lam₀))
    (hc : ContDiffAt ℝ 2 c lam₀)
    (hconj : (fun z : ℝ × ℝ ↦ T (Φ z)) =ᶠ[𝓝 (t₀, lam₀)]
      fun z ↦ Φ₁ (z.1 + c z.2, z.2))
    (ht : ContDiffAt ℝ 2 t s₀) (hlam : ContDiffAt ℝ 2 lam s₀)
    (ht₁ : ContDiffAt ℝ 2 t₁ s₁) (hlam₁ : ContDiffAt ℝ 2 lam₁ s₁)
    (ht₀ : t s₀ = t₀) (hlam₀ : lam s₀ = lam₀)
    (ht₁₀ : t₁ s₁ = t₀ + c lam₀) (hlam₁₀ : lam₁ s₁ = lam₀)
    (htang : deriv lam s₀ = 0) (htang₁ : deriv lam₁ s₁ = 0)
    (ht' : deriv t s₀ ≠ 0) (ht₁' : deriv t₁ s₁ ≠ 0)
    (hcurv : Dynamics.leafTangencyCurvature t lam s₀ =
      Dynamics.leafTangencyCurvature t₁ lam₁ s₁) :
    ∃ ψ : ℝ → ℝ,
      Dynamics.HasMatchingTwoJetVia
        (T ∘ Φ ∘ fun s ↦ (t s, lam s)) (Φ₁ ∘ fun s ↦ (t₁ s, lam₁ s)) s₀ s₁ ψ := by
  have hc_pt : ContDiffAt ℝ 2 c (lam s₀) := hlam₀.symm ▸ hc
  obtain ⟨ψ, hmatch⟩ := Dynamics.exists_hasMatchingTwoJetVia_leafShift
    ht hlam ht₁ hlam₁ hc_pt (by rw [ht₀, hlam₀, ht₁₀]) (by rw [hlam₀, hlam₁₀])
    htang htang₁ ht' ht₁' hcurv
  have hα_cd : ContDiffAt ℝ 2 (fun s ↦ (t s, lam s)) s₀ := ht.prodMk hlam
  have hΦ₁_pt : ContDiffAt ℝ 2 Φ₁ (t s₀ + c (lam s₀), lam s₀) := by rwa [ht₀, hlam₀]
  have hpush : Dynamics.HasMatchingTwoJetVia
      (Φ₁ ∘ fun s ↦ (t s + c (lam s), lam s))
      (Φ₁ ∘ fun s ↦ (t₁ s, lam₁ s)) s₀ s₁ ψ :=
    hmatch.comp hΦ₁_pt
  have hleft_eq : (Φ₁ ∘ fun s ↦ (t s + c (lam s), lam s)) =ᶠ[𝓝 s₀]
      (T ∘ Φ ∘ fun s ↦ (t s, lam s)) := by
    have hpt : (t s₀, lam s₀) = (t₀, lam₀) := Prod.ext ht₀ hlam₀
    filter_upwards [hα_cd.continuousAt.tendsto.eventually (hpt.symm ▸ hconj)] with s hs
    exact hs.symm
  exact ⟨ψ, hasMatchingTwoJetVia_congr_left hleft_eq hpush⟩

/-- Induction on $n$ along a chain of integrable leaf-shift charts: suppose along an orbit
$r_k = T^{[k]}(r_0)$ we have $C^2$ action-angle charts $\Phi_k$ at $(u_k, \lambda_0)$ (mapping
$(u_k, \lambda_0) \mapsto r_k$) in which $T$ is locally a leafwise translation
$T(\Phi_k(t, \lambda)) = \Phi_{k+1}(t + c_k(\lambda), \lambda)$ with
$u_{k+1} = u_k + c_k(\lambda_0)$, and $C^2$ reference dual curves $\gamma_k = \Phi_k \circ
(t_k, \lambda_k)$ at $s_k$ tangent to $\lambda = \lambda_0$ with a common
`Dynamics.leafTangencyCurvature` $\kappa$. Then for every $n \in \mathbb{N}$,
$T^{[n]} \circ \gamma_0$ has matching 2-jet with $\gamma_n$ at $r_n = T^{[n]}(r_0)$. -/
theorem iterate_hasMatchingTwoJetVia {T : ℝ × ℝ → ℝ × ℝ}
    {Φ : ℕ → ℝ × ℝ → ℝ × ℝ} {c : ℕ → ℝ → ℝ}
    {t lam : ℕ → ℝ → ℝ} {u s : ℕ → ℝ} {lam₀ κ : ℝ}
    (hT_cd : ∀ k, ContDiffAt ℝ 2 T (Φ k (u k, lam₀)))
    (hΦ_cd : ∀ k, ContDiffAt ℝ 2 (Φ k) (u k, lam₀))
    (hc_cd : ∀ k, ContDiffAt ℝ 2 (c k) lam₀)
    (hu_step : ∀ k, u (k + 1) = u k + c k lam₀)
    (hconj : ∀ k, (fun z : ℝ × ℝ ↦ T (Φ k z)) =ᶠ[𝓝 (u k, lam₀)]
      fun z ↦ Φ (k + 1) (z.1 + c k z.2, z.2))
    (ht_cd : ∀ k, ContDiffAt ℝ 2 (t k) (s k))
    (hlam_cd : ∀ k, ContDiffAt ℝ 2 (lam k) (s k))
    (ht_pt : ∀ k, t k (s k) = u k)
    (hlam_pt : ∀ k, lam k (s k) = lam₀)
    (htang : ∀ k, deriv (lam k) (s k) = 0)
    (ht' : ∀ k, deriv (t k) (s k) ≠ 0)
    (hcurv : ∀ k, Dynamics.leafTangencyCurvature (t k) (lam k) (s k) = κ) :
    ∀ n : ℕ, ∃ ψ : ℝ → ℝ,
      Dynamics.HasMatchingTwoJetVia
        (T^[n] ∘ Φ 0 ∘ fun x ↦ (t 0 x, lam 0 x))
        (Φ n ∘ fun x ↦ (t n x, lam n x)) (s 0) (s n) ψ := by
  let γ : ℕ → ℝ → ℝ × ℝ := fun k ↦ Φ k ∘ fun x ↦ (t k x, lam k x)
  have hγ_pt : ∀ k, γ k (s k) = Φ k (u k, lam₀) := fun k ↦ by
    simp only [γ, Function.comp_apply, ht_pt k, hlam_pt k]
  have hγ_cd : ∀ k, ContDiffAt ℝ 2 (γ k) (s k) := fun k ↦ by
    have hα : ContDiffAt ℝ 2 (fun x ↦ (t k x, lam k x)) (s k) := (ht_cd k).prodMk (hlam_cd k)
    have hpt : (t k (s k), lam k (s k)) = (u k, lam₀) := Prod.ext (ht_pt k) (hlam_pt k)
    exact (hpt.symm ▸ hΦ_cd k).comp (s k) hα
  have hT_orbit : ∀ k, T (Φ k (u k, lam₀)) = Φ (k + 1) (u (k + 1), lam₀) := fun k ↦ by
    have h := (hconj k).eq_of_nhds
    simpa only [hu_step k] using h
  have hTn_pt : ∀ n, (T^[n] ∘ γ 0) (s 0) = Φ n (u n, lam₀) := fun n ↦ by
    induction n with
    | zero => simpa only [Function.comp_apply, Function.iterate_zero, id_eq] using hγ_pt 0
    | succ m ih =>
      change T^[m + 1] (γ 0 (s 0)) = _
      rw [Function.iterate_succ_apply']
      change T ((T^[m] ∘ γ 0) (s 0)) = _
      rw [ih, hT_orbit m]
  have hTn_cd : ∀ n, ContDiffAt ℝ 2 (T^[n] ∘ γ 0) (s 0) := fun n ↦ by
    induction n with
    | zero => simpa only [Function.iterate_zero, Function.id_comp] using hγ_cd 0
    | succ m ih =>
      rw [Function.iterate_succ', Function.comp_assoc]
      exact ((hTn_pt m).symm ▸ hT_cd m).comp (s 0) ih
  intro n
  induction n with
  | zero =>
    exact ⟨id, Dynamics.HasMatchingTwoJetVia.refl (hγ_cd 0)⟩
  | succ m ih =>
    obtain ⟨ψm, hmatch_m⟩ := ih
    have hpush : Dynamics.HasMatchingTwoJetVia
        (T ∘ (T^[m] ∘ γ 0)) (T ∘ γ m) (s 0) (s m) ψm :=
      hmatch_m.comp ((hTn_pt m).symm ▸ hT_cd m)
    obtain ⟨ψstep, hstep⟩ := hasMatchingTwoJetVia_of_leafShift_param
      (hu_step m ▸ hΦ_cd (m + 1)) (hc_cd m) (hconj m)
      (ht_cd m) (hlam_cd m) (ht_cd (m + 1)) (hlam_cd (m + 1))
      (ht_pt m) (hlam_pt m) ((ht_pt (m + 1)).trans (hu_step m)) (hlam_pt (m + 1))
      (htang m) (htang (m + 1)) (ht' m) (ht' (m + 1))
      ((hcurv m).trans (hcurv (m + 1)).symm)
    have hTγm_cd : ContDiffAt ℝ 2 (T ∘ γ m) (s m) :=
      ((hγ_pt m).symm ▸ hT_cd m).comp (s m) (hγ_cd m)
    have hcomp : Dynamics.HasMatchingTwoJetVia
        (T ∘ (T^[m] ∘ γ 0)) (γ (m + 1)) (s 0) (s (m + 1)) (ψstep ∘ ψm) :=
      hasMatchingTwoJetVia_trans
        (((hTn_pt m).symm ▸ hT_cd m).comp (s 0) (hTn_cd m)) hTγm_cd (hγ_cd (m + 1))
        hpush hstep
    refine ⟨ψstep ∘ ψm, ?_⟩
    simpa only [γ, Function.iterate_succ', Function.comp_assoc] using hcomp

/-- Alternating two-component hyperbolic induction: when $T$ alternates between two leaf components
charted by $\Phi_{\mathrm{even}}$ and $\Phi_{\mathrm{odd}}$ via leaf shifts $c_{\mathrm{even}}$
and $c_{\mathrm{odd}}$, the $n$-th iterate $T^{[n]} \circ \gamma_0$ matches the 2-jet of the
$n$-th dual curve $\gamma_n$ on the component of parity $n \bmod 2$ for every $n \in \mathbb{N}$.
-/
theorem iterate_twoComponent_hasMatchingTwoJetVia {T Φ₀ Φ₁ : ℝ × ℝ → ℝ × ℝ}
    {c₀ c₁ : ℝ → ℝ} {t lam : ℕ → ℝ → ℝ} {u s : ℕ → ℝ} {lam₀ κ : ℝ}
    (hT₀_cd : ∀ k, Even k → ContDiffAt ℝ 2 T (Φ₀ (u k, lam₀)))
    (hT₁_cd : ∀ k, Odd k → ContDiffAt ℝ 2 T (Φ₁ (u k, lam₀)))
    (hΦ₀_cd : ∀ k, Even k → ContDiffAt ℝ 2 Φ₀ (u k, lam₀))
    (hΦ₁_cd : ∀ k, Odd k → ContDiffAt ℝ 2 Φ₁ (u k, lam₀))
    (hc₀_cd : ContDiffAt ℝ 2 c₀ lam₀)
    (hc₁_cd : ContDiffAt ℝ 2 c₁ lam₀)
    (hu_even : ∀ k, Even k → u (k + 1) = u k + c₀ lam₀)
    (hu_odd : ∀ k, Odd k → u (k + 1) = u k + c₁ lam₀)
    (hconj₀ : ∀ k, Even k →
      (fun z : ℝ × ℝ ↦ T (Φ₀ z)) =ᶠ[𝓝 (u k, lam₀)] fun z ↦ Φ₁ (z.1 + c₀ z.2, z.2))
    (hconj₁ : ∀ k, Odd k →
      (fun z : ℝ × ℝ ↦ T (Φ₁ z)) =ᶠ[𝓝 (u k, lam₀)] fun z ↦ Φ₀ (z.1 + c₁ z.2, z.2))
    (ht_cd : ∀ k, ContDiffAt ℝ 2 (t k) (s k))
    (hlam_cd : ∀ k, ContDiffAt ℝ 2 (lam k) (s k))
    (ht_pt : ∀ k, t k (s k) = u k)
    (hlam_pt : ∀ k, lam k (s k) = lam₀)
    (htang : ∀ k, deriv (lam k) (s k) = 0)
    (ht' : ∀ k, deriv (t k) (s k) ≠ 0)
    (hcurv : ∀ k, Dynamics.leafTangencyCurvature (t k) (lam k) (s k) = κ) :
    ∀ n : ℕ, ∃ ψ : ℝ → ℝ,
      Dynamics.HasMatchingTwoJetVia
        (T^[n] ∘ Φ₀ ∘ fun x ↦ (t 0 x, lam 0 x))
        ((if Even n then Φ₀ else Φ₁) ∘ fun x ↦ (t n x, lam n x)) (s 0) (s n) ψ := by
  let Φ : ℕ → ℝ × ℝ → ℝ × ℝ := fun k ↦ if Even k then Φ₀ else Φ₁
  let c : ℕ → ℝ → ℝ := fun k ↦ if Even k then c₀ else c₁
  have hΦ_zero : Φ 0 = Φ₀ := by simp [Φ]
  have hT_all : ∀ k, ContDiffAt ℝ 2 T (Φ k (u k, lam₀)) := fun k ↦ by
    by_cases hk : Even k
    · simp only [Φ, hk, ↓reduceIte]; exact hT₀_cd k hk
    · simp only [Φ, hk, ↓reduceIte]; exact hT₁_cd k (Nat.not_even_iff_odd.mp hk)
  have hΦ_all : ∀ k, ContDiffAt ℝ 2 (Φ k) (u k, lam₀) := fun k ↦ by
    by_cases hk : Even k
    · simp only [Φ, hk, ↓reduceIte]; exact hΦ₀_cd k hk
    · simp only [Φ, hk, ↓reduceIte]; exact hΦ₁_cd k (Nat.not_even_iff_odd.mp hk)
  have hc_all : ∀ k, ContDiffAt ℝ 2 (c k) lam₀ := fun k ↦ by
    by_cases hk : Even k <;> simp only [c, hk, ↓reduceIte]
    · exact hc₀_cd
    · exact hc₁_cd
  have hu_all : ∀ k, u (k + 1) = u k + c k lam₀ := fun k ↦ by
    by_cases hk : Even k
    · simp only [c, hk, ↓reduceIte]; exact hu_even k hk
    · simp only [c, hk, ↓reduceIte]; exact hu_odd k (Nat.not_even_iff_odd.mp hk)
  have hconj_all : ∀ k, (fun z : ℝ × ℝ ↦ T (Φ k z)) =ᶠ[𝓝 (u k, lam₀)]
      fun z ↦ Φ (k + 1) (z.1 + c k z.2, z.2) := fun k ↦ by
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by
        rw [Nat.even_add_one]
        exact not_not.mpr hk
      simp only [Φ, c, hk, hk1, ↓reduceIte]
      exact hconj₀ k hk
    · have hk1 : Even (k + 1) := by
        rw [Nat.even_add_one]
        exact hk
      simp only [Φ, c, hk, hk1, ↓reduceIte]
      exact hconj₁ k (Nat.not_even_iff_odd.mp hk)
  intro n
  simpa only [Φ, hΦ_zero] using iterate_hasMatchingTwoJetVia hT_all hΦ_all hc_all hu_all
    hconj_all ht_cd hlam_cd ht_pt hlam_pt htang ht' hcurv n

end IntegrableTwoJet

/-! ### 3. 2D Liouville metrics and abstract integrable inflection preservation (`sec:Lio`) -/

section LiouvilleBilliards

/-- A pair of functions `(f, g)` defines a smooth 2D Liouville metric
$(f(x) + g(y))(dx^2 + dy^2)$ on a coordinate domain $U \subseteq \mathbb{R} \times \mathbb{R}$ if
$f$ is $C^\infty$ on the $x$-projection of $U$, $g$ is $C^\infty$ on the $y$-projection of $U$, and
the conformal factor $f(x) + g(y)$ is strictly positive throughout $U$. -/
def IsLiouvilleMetric2D (f g : ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ ∞ f (Prod.fst '' U) ∧
    ContDiffOn ℝ ∞ g (Prod.snd '' U) ∧
    ∀ x y : ℝ, (x, y) ∈ U → 0 < f x + g y

/-- Definitional equation for `Papers.arxiv_2406_11074.IsLiouvilleMetric2D`. -/
lemma isLiouvilleMetric2D_def (f g : ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsLiouvilleMetric2D f g U =
      (ContDiffOn ℝ ∞ f (Prod.fst '' U) ∧
        ContDiffOn ℝ ∞ g (Prod.snd '' U) ∧
        ∀ x y : ℝ, (x, y) ∈ U → 0 < f x + g y) :=
  rfl

@[simp, grind =]
lemma isLiouvilleMetric2D_iff (f g : ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsLiouvilleMetric2D f g U ↔
      ContDiffOn ℝ ∞ f (Prod.fst '' U) ∧
        ContDiffOn ℝ ∞ g (Prod.snd '' U) ∧
        ∀ x y : ℝ, (x, y) ∈ U → 0 < f x + g y :=
  Iff.rfl

/-- Restricting a 2D Liouville metric to a subdomain preserves `IsLiouvilleMetric2D`. -/
theorem IsLiouvilleMetric2D.mono {f g : ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (h : IsLiouvilleMetric2D f g U) (hVU : V ⊆ U) : IsLiouvilleMetric2D f g V :=
  ⟨h.1.mono (image_mono hVU), h.2.1.mono (image_mono hVU), fun x y hxy ↦ h.2.2 x y (hVU hxy)⟩

/-- Positive witness: the standard Euclidean metric
$dx^2 + dy^2 = (\tfrac{1}{2} + \tfrac{1}{2})(dx^2 + dy^2)$ is a 2D Liouville metric on
$\mathbb{R} \times \mathbb{R}$. -/
theorem isLiouvilleMetric2D_euclidean :
    IsLiouvilleMetric2D (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) univ := by
  rw [isLiouvilleMetric2D_iff]
  exact ⟨contDiffOn_const, contDiffOn_const, fun _ _ _ ↦ by norm_num⟩

/-- Positive witness: polar-exponential coordinates $(x, y) = (\log r, \theta)$ give the Euclidean
metric $e^{2x}(dx^2 + dy^2)$, a 2D Liouville metric with $f(x) = e^{2x}$ and $g(y) = 0$ on
$\mathbb{R} \times \mathbb{R}$. -/
theorem isLiouvilleMetric2D_polar :
    IsLiouvilleMetric2D (fun x ↦ Real.exp (2 * x)) (fun _ ↦ 0) univ := by
  rw [isLiouvilleMetric2D_iff]
  refine ⟨(contDiff_const.mul contDiff_id).exp.contDiffOn, contDiffOn_const, fun x _ _ ↦ ?_⟩
  rw [add_zero]
  exact Real.exp_pos (2 * x)

/-- Positive witness: confocal elliptic coordinates $(x, y)$ with focal parameter $c > 0$ give the
Euclidean metric $c^2(\cosh^2 x - \cos^2 y)(dx^2 + dy^2) = c^2(\sinh^2 x + \sin^2 y)(dx^2 + dy^2)$,
which is a 2D Liouville metric on the complement of the focal set $\{(\sinh x, \sin y) = (0, 0)\}$.
-/
theorem isLiouvilleMetric2D_confocalElliptic {c : ℝ} (hc : c ≠ 0) :
    IsLiouvilleMetric2D (fun x ↦ c ^ 2 * (Real.sinh x) ^ 2) (fun y ↦ c ^ 2 * (Real.sin y) ^ 2)
      {p : ℝ × ℝ | Real.sinh p.1 ≠ 0 ∨ Real.sin p.2 ≠ 0} := by
  rw [isLiouvilleMetric2D_iff]
  refine ⟨(contDiff_const.mul (Real.contDiff_sinh.pow 2)).contDiffOn,
    (contDiff_const.mul ((Real.contDiff_sin (n := ∞)).pow 2)).contDiffOn, fun x y hxy ↦ ?_⟩
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  rcases hxy with hx | hy
  · have hx2 : 0 < (Real.sinh x) ^ 2 := sq_pos_of_ne_zero hx
    have hy2 : 0 ≤ (Real.sin y) ^ 2 := sq_nonneg (Real.sin y)
    nlinarith
  · have hx2 : 0 ≤ (Real.sinh x) ^ 2 := sq_nonneg (Real.sinh x)
    have hy2 : 0 < (Real.sin y) ^ 2 := sq_pos_of_ne_zero hy
    nlinarith

/-- Negative witness: the identically zero conformal factor $(0, 0)$ does not define a 2D Liouville
metric on any nonempty domain. -/
theorem not_isLiouvilleMetric2D_zero {U : Set (ℝ × ℝ)} (hU : U.Nonempty) :
    ¬ IsLiouvilleMetric2D (fun _ ↦ 0) (fun _ ↦ 0) U := by
  rw [isLiouvilleMetric2D_iff]
  rintro ⟨_, _, hpos⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := hU
  have h := hpos x y hxy
  norm_num at h

/-- Abstract integrable inflection preservation: let $T$ be a planar area-preserving map on an open
phase domain $U \subseteq \mathbb{R}^2$ preserving a $C^2$ first integral
$I : \mathbb{R}^2 \to \mathbb{R}$. Along any regular leaf $\{I = \lambda_0\}$ whose local $C^2$
action-angle charts $\Phi_k$ conjugate $T$ to leafwise translations
$(t, \lambda) \mapsto (t + c_k(\lambda), \lambda)$ and carry leaf-tangent reference curves
$\gamma_k = \Phi_k \circ (t_k, \lambda_k)$ of a common `Dynamics.leafTangencyCurvature` $\kappa$:
1. $T$ acts in local Hamiltonian-flow coordinates on $\{I = \lambda_0\}$ at every step as a
   translation, and
2. for every $n \in \mathbb{N}$, $T^{[n]} \circ \gamma_0$ has matching 2-jet with $\gamma_n$ at
   $T^{[n]}(r_0)$ (preserving inflections at leaf-tangency points under all iterates $T^{[n]}$). -/
theorem sec_lio_integrable_inflection_preservation {U : Set (ℝ × ℝ)}
    {T : ℝ × ℝ → ℝ × ℝ} {I : ℝ × ℝ → ℝ}
    {Φ : ℕ → ℝ × ℝ → ℝ × ℝ} {c : ℕ → ℝ → ℝ}
    {t lam : ℕ → ℝ → ℝ} {u s : ℕ → ℝ} {lam₀ κ : ℝ}
    (hU : IsOpen U)
    (hT_symp : ∀ r ∈ U, Dynamics.IsPlanarSymplecticAt T r)
    (hI_cd : ContDiffOn ℝ 2 I U)
    (hI_inv : ∀ k, I ∘ T =ᶠ[𝓝 (Φ k (u k, lam₀))] I)
    (hmem : ∀ k, Φ k (u k, lam₀) ∈ U)
    (hreg : ∀ k, fderiv ℝ I (Φ k (u k, lam₀)) ≠ 0)
    (hT_cd : ∀ k, ContDiffAt ℝ 2 T (Φ k (u k, lam₀)))
    (hΦ_cd : ∀ k, ContDiffAt ℝ 2 (Φ k) (u k, lam₀))
    (hc_cd : ∀ k, ContDiffAt ℝ 2 (c k) lam₀)
    (hu_step : ∀ k, u (k + 1) = u k + c k lam₀)
    (hconj : ∀ k, (fun z : ℝ × ℝ ↦ T (Φ k z)) =ᶠ[𝓝 (u k, lam₀)]
      fun z ↦ Φ (k + 1) (z.1 + c k z.2, z.2))
    (ht_cd : ∀ k, ContDiffAt ℝ 2 (t k) (s k))
    (hlam_cd : ∀ k, ContDiffAt ℝ 2 (lam k) (s k))
    (ht_pt : ∀ k, t k (s k) = u k)
    (hlam_pt : ∀ k, lam k (s k) = lam₀)
    (htang : ∀ k, deriv (lam k) (s k) = 0)
    (ht' : ∀ k, deriv (t k) (s k) ≠ 0)
    (hcurv : ∀ k, Dynamics.leafTangencyCurvature (t k) (lam k) (s k) = κ) :
    (∀ k : ℕ, ∃ ε₀ > 0, ∃ ε₁ > 0,
      ∃ (η₀ η₁ : ℝ → ℝ × ℝ) (τ₀ τ₁ : ℝ × ℝ → ℝ) (d : ℝ),
        η₀ 0 = Φ k (u k, lam₀) ∧ η₁ 0 = T (Φ k (u k, lam₀)) ∧
        ContDiffOn ℝ 1 η₀ (Ioo (-ε₀) ε₀) ∧ ContDiffOn ℝ 1 η₁ (Ioo (-ε₁) ε₁) ∧
        (∀ x ∈ Ioo (-ε₀) ε₀, τ₀ (η₀ x) = x) ∧
        (∀ x ∈ Ioo (-ε₁) ε₁, τ₁ (η₁ x) = x) ∧
        ∀ᶠ x in 𝓝 0, T (η₀ x) = η₁ (x + d) ∧ τ₁ (T (η₀ x)) = τ₀ (η₀ x) + d) ∧
    (∀ n : ℕ, ∃ ψ : ℝ → ℝ,
      Dynamics.HasMatchingTwoJetVia
        (T^[n] ∘ Φ 0 ∘ fun x ↦ (t 0 x, lam 0 x))
        (Φ n ∘ fun x ↦ (t n x, lam n x)) (s 0) (s n) ψ) := by
  refine ⟨fun k ↦ ?_, iterate_hasMatchingTwoJetVia hT_cd hΦ_cd hc_cd hu_step hconj
    ht_cd hlam_cd ht_pt hlam_pt htang ht' hcurv⟩
  have hT_eq : T (Φ k (u k, lam₀)) = Φ (k + 1) (u (k + 1), lam₀) := by
    have h := (hconj k).eq_of_nhds
    simpa only [hu_step k] using h
  obtain ⟨ε₀, hε₀, ε₁, hε₁, η₀, η₁, τ₀, τ₁, d, hη₀0, hη₁0, hη₀_cd, hη₁_cd,
    _, _, hτ₀, hτ₁, htrans⟩ :=
    prop_int_local_translation hU hT_symp hI_cd (hI_inv k) (hmem k)
      (hT_eq.symm ▸ hmem (k + 1)) (hreg k)
  exact ⟨ε₀, hε₀, ε₁, hε₁, η₀, η₁, τ₀, τ₁, d, hη₀0, hη₁0, hη₀_cd, hη₁_cd, hτ₀, hτ₁, htrans⟩

end LiouvilleBilliards

end Papers.arxiv_2406_11074
