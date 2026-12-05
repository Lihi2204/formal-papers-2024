module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Ghosh, Włodzimierz Zwonek,
   "Holomorphic retracts in the Lie ball and the tetrablock", arXiv:2406.18396 (v1),
   https://arxiv.org/abs/2406.18396. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18396.LempertRetracts

import PaperLib.Analysis.SeveralComplexVariables.CartanRigidity
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.Submanifold.Dimension
import TauCeti.Analysis.Analytic.Submanifold.Transport
import TauCeti.Analysis.Calculus.TangentCone.Chart

/-!
# Linear Retracts in the Indicatrix and Equivalence of Retracts with Matching Tangent Spaces

This module formalizes Subsections 1.3 (*"Linear retracts in the indicatrix provide a necessary
form of a retract"*) and 1.4 (*"Equivalence of retracts with the same tangent space"*) of Gargi
Ghosh and Włodzimierz Zwonek, *"Holomorphic retracts in the Lie ball and the tetrablock"*
(`arXiv:2406.18396v1`), together with extremal-dimension retract lemmas ($k = 0$ and $k = n$),
proved under standard Lean axioms:

1. **Indicatrix linear retractions (Proposition 1.7, `main.tex:457–474`)**:
   At any fixed point $z \in M = \mathrm{Fix}_D(F)$ of a holomorphic self-map $F : D \to D$,
   $d_z F$ maps both the Kobayashi–Royden indicatrix $I_D^\kappa(z)$ and the Carathéodory–Reiffen
   indicatrix $I_D^\gamma(z)$ into themselves and restricts to the identity on $T_z M$. When $F$
   is a holomorphic retraction onto $M = F(D)$, $d_z F$ is a continuous $\mathbb{C}$-linear
   retraction on $I_D(z)$ with image $T_z M \cap I_D(z)$.
2. **Balanced convex domains and geodesic unions (Remarks 1.8 & 1.9, `main.tex:475–489`)**:
   On any open balanced convex domain $D$ containing $0$, $I_D^\kappa(0) = D$, any linear
   retraction $R : D \to D \cap T_0 M$ restricts to a biholomorphism from a holomorphic retract
   $M \ni 0$ onto $D \cap T_0 M$, and in any Lempert domain with uniquely determined complex
   geodesics at $w \in M$, a positive-dimensional retract $M$ equals the union of complex geodesics
   through $w$ tangent to $T_w M$.
3. **Uniqueness of retracts up to biholomorphism (Theorem 1.10 & Remark 1.11, `main.tex:498–508`)**:
   If $M_1, M_2 \subseteq D$ are $k$-dimensional holomorphic retracts sharing $w \in M_1 \cap M_2$
   whose retractions $R_1, R_2$ have mutually inverse differentials between $T_w M_2$ and $T_w M_1$
   (in particular whenever $T_w M_1 = T_w M_2$), then $(R_1)|_{M_2} : M_2 \to M_1$ and
   $(R_2)|_{M_1} : M_1 \to M_2$ are mutually inverse biholomorphisms.

## Main declarations

* `Papers.arxiv_2406_18396.caratheodoryIndicatrix`,
  `Papers.arxiv_2406_18396.IsHolomorphicRetract.isLinearRetractOn_kobayashiIndicatrix`,
  `Papers.arxiv_2406_18396.IsHolomorphicRetract.isLinearRetractOn_caratheodoryIndicatrix`.
* `Papers.arxiv_2406_18396.kobayashiIndicatrix_zero_eq_self_of_balanced_convex`,
  `Papers.arxiv_2406_18396.retract_eq_geodesic_union_of_unique_geodesics`.
* `Papers.arxiv_2406_18396.uniqueness_of_retracts_of_fderiv_inv`,
  `Papers.arxiv_2406_18396.uniqueness_of_retracts_of_eq_tangentSpaceAt`,
  `Papers.arxiv_2406_18396.isBiholomorphicOn_linearRetraction_of_balanced_convex`.
* `Papers.arxiv_2406_18396.IsComplexSubmanifold.eq_singleton_of_zero`,
  `Papers.arxiv_2406_18396.IsHolomorphicRetract.eq_self_of_finrank_eq`.

## Source correspondence

* `main.tex` (Subsections 1.3–1.4, lines 457–508).

## Formalization Notes

None in this module.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2406_18396

/-! ### 1. Linear Retracts in the Indicatrix and Balanced Convex Domains -/

section IndicatrixRetracts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Carathéodory–Reiffen indicatrix
$I_D^\gamma(z) = \{X \in E : \gamma_D(z; X) < 1\}$ at $z \in D$. -/
def caratheodoryIndicatrix (D : Set E) (z : E) : Set E :=
  {X : E | Complex.caratheodoryReiffenOn D z X < 1}

/-- Definitional unfolding of `caratheodoryIndicatrix`. -/
lemma caratheodoryIndicatrix_def (D : Set E) (z : E) :
    caratheodoryIndicatrix D z = {X : E | Complex.caratheodoryReiffenOn D z X < 1} := by rfl

@[simp, grind =]
lemma mem_caratheodoryIndicatrix_iff {D : Set E} {z X : E} :
    X ∈ caratheodoryIndicatrix D z ↔ Complex.caratheodoryReiffenOn D z X < 1 := by rfl

/-- At any fixed point $z \in \mathrm{Fix}_D(F)$ of a holomorphic self-map $F : D \to D$ on an
open set $D$, $d_z F$ maps `kobayashiIndicatrix D z` into itself and acts as the identity on
`tangentSpaceAt (fixedPointsOn D F) z` (`main.tex:461–464`). -/
theorem mapsTo_fderiv_kobayashiIndicatrix_and_eq_self {D : Set E} (hD : IsOpen D) {F : E → E}
    (hF_diff : DifferentiableOn ℂ F D) (hF_maps : MapsTo F D D)
    {z : E} (hz : z ∈ fixedPointsOn D F) :
    MapsTo (fderiv ℂ F z) (kobayashiIndicatrix D z) (kobayashiIndicatrix D z) ∧
      ∀ v ∈ tangentSpaceAt (fixedPointsOn D F) z, fderiv ℂ F z v = v := by
  refine ⟨fun X hX ↦ ?_, fun v hv ↦
    fderiv_eq_self_of_mem_tangentSpaceAt_fixedPointsOn hD hF_diff hz hv⟩
  rw [mem_kobayashiIndicatrix_iff] at hX ⊢
  have hle := Complex.kobayashiMetric_comp_le hD hz.1 hF_diff hF_maps X
  rw [hz.2] at hle
  exact hle.trans_lt hX

/-- At any fixed point $z \in \mathrm{Fix}_D(F)$ of a holomorphic self-map $F : D \to D$ on an
open set $D$, $d_z F$ maps `caratheodoryIndicatrix D z` into itself and acts as the identity on
`tangentSpaceAt (fixedPointsOn D F) z` (`main.tex:461–464`). -/
theorem mapsTo_fderiv_caratheodoryIndicatrix_and_eq_self {D : Set E} (hD : IsOpen D) {F : E → E}
    (hF_diff : DifferentiableOn ℂ F D) (hF_maps : MapsTo F D D)
    {z : E} (hz : z ∈ fixedPointsOn D F) :
    MapsTo (fderiv ℂ F z) (caratheodoryIndicatrix D z) (caratheodoryIndicatrix D z) ∧
      ∀ v ∈ tangentSpaceAt (fixedPointsOn D F) z, fderiv ℂ F z v = v := by
  refine ⟨fun X hX ↦ ?_, fun v hv ↦
    fderiv_eq_self_of_mem_tangentSpaceAt_fixedPointsOn hD hF_diff hz hv⟩
  rw [mem_caratheodoryIndicatrix_iff] at hX ⊢
  have hle := Complex.caratheodoryReiffenOn_map_le hD hD hF_diff hF_maps hz.1 X
  rw [hz.2] at hle
  exact hle.trans_lt hX

/-- If $F$ is a holomorphic retraction on an open set $D$ and $z \in F '' D$, then `fderiv ℂ F z`
is a continuous $\mathbb{C}$-linear retraction on `kobayashiIndicatrix D z` with image
`(tangentSpaceAt (F '' D) z : Set E) ∩ kobayashiIndicatrix D z`. -/
theorem IsHolomorphicRetraction.isLinearRetractionOn_fderiv_kobayashiIndicatrix
    {D : Set E} (hD : IsOpen D) {F : E → E} (hF : IsHolomorphicRetraction D F)
    {z : E} (hz : z ∈ F '' D) :
    IsLinearRetractionOn (kobayashiIndicatrix D z) (fderiv ℂ F z) ∧
      fderiv ℂ F z '' kobayashiIndicatrix D z =
        (tangentSpaceAt (F '' D) z : Set E) ∩ kobayashiIndicatrix D z := by
  obtain ⟨hfix, -, -⟩ := hF.image_eq_fixedPointsOn
  have hz_fix : z ∈ fixedPointsOn D F := hfix ▸ hz
  have hidem := hF.fderiv_comp_self hD hz
  have hrange := hF.tangentSpaceAt_eq_range_fderiv hD hz
  have hmaps := (mapsTo_fderiv_kobayashiIndicatrix_and_eq_self hD hF.1 hF.2.1 hz_fix).1
  refine ⟨⟨hmaps, fun X _ ↦ DFunLike.congr_fun hidem X⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    refine ⟨?_, hmaps hX⟩
    rw [SetLike.mem_coe, hrange]
    exact LinearMap.mem_range_self _ X
  · rintro Y ⟨hY_tan, hY_ind⟩
    rw [SetLike.mem_coe, hrange] at hY_tan
    rcases hY_tan with ⟨u, rfl⟩
    exact ⟨(fderiv ℂ F z : E →ₗ[ℂ] E) u, hY_ind, DFunLike.congr_fun hidem u⟩

/-- If $F$ is a holomorphic retraction on an open set $D$ and $z \in F '' D$, then `fderiv ℂ F z`
is a continuous $\mathbb{C}$-linear retraction on `caratheodoryIndicatrix D z` with image
`(tangentSpaceAt (F '' D) z : Set E) ∩ caratheodoryIndicatrix D z`. -/
theorem IsHolomorphicRetraction.isLinearRetractionOn_fderiv_caratheodoryIndicatrix
    {D : Set E} (hD : IsOpen D) {F : E → E} (hF : IsHolomorphicRetraction D F)
    {z : E} (hz : z ∈ F '' D) :
    IsLinearRetractionOn (caratheodoryIndicatrix D z) (fderiv ℂ F z) ∧
      fderiv ℂ F z '' caratheodoryIndicatrix D z =
        (tangentSpaceAt (F '' D) z : Set E) ∩ caratheodoryIndicatrix D z := by
  obtain ⟨hfix, -, -⟩ := hF.image_eq_fixedPointsOn
  have hz_fix : z ∈ fixedPointsOn D F := hfix ▸ hz
  have hidem := hF.fderiv_comp_self hD hz
  have hrange := hF.tangentSpaceAt_eq_range_fderiv hD hz
  have hmaps := (mapsTo_fderiv_caratheodoryIndicatrix_and_eq_self hD hF.1 hF.2.1 hz_fix).1
  refine ⟨⟨hmaps, fun X _ ↦ DFunLike.congr_fun hidem X⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    refine ⟨?_, hmaps hX⟩
    rw [SetLike.mem_coe, hrange]
    exact LinearMap.mem_range_self _ X
  · rintro Y ⟨hY_tan, hY_ind⟩
    rw [SetLike.mem_coe, hrange] at hY_tan
    rcases hY_tan with ⟨u, rfl⟩
    exact ⟨(fderiv ℂ F z : E →ₗ[ℂ] E) u, hY_ind, DFunLike.congr_fun hidem u⟩

/-- **Proposition 1.7 (Kobayashi–Royden indicatrix, `main.tex:473–474`)**: if $D \subseteq E$ is a
Lempert domain and $M \subseteq D$ is a holomorphic retract, then for every $z \in M$,
$T_z M \cap I_D(z)$ is a linear retract of $I_D(z)$. -/
theorem IsHolomorphicRetract.isLinearRetractOn_kobayashiIndicatrix
    {D M : Set E} (hD : IsLempertDomain D) (hM : IsHolomorphicRetract D M)
    {z : E} (hz : z ∈ M) :
    IsLinearRetractOn (kobayashiIndicatrix D z)
      ((tangentSpaceAt M z : Set E) ∩ kobayashiIndicatrix D z) := by
  obtain ⟨F, hF, rfl⟩ := hM
  obtain ⟨hlin, himg⟩ := hF.isLinearRetractionOn_fderiv_kobayashiIndicatrix hD.1 hz
  exact ⟨fderiv ℂ F z, hlin, himg⟩

/-- **Proposition 1.7 (Carathéodory–Reiffen indicatrix, `main.tex:473–474`)**: if $D \subseteq E$
is a Lempert domain and $M \subseteq D$ is a holomorphic retract, then for every $z \in M$,
$T_z M \cap I_D^\gamma(z)$ is a linear retract of $I_D^\gamma(z)$. -/
theorem IsHolomorphicRetract.isLinearRetractOn_caratheodoryIndicatrix
    {D M : Set E} (hD : IsLempertDomain D) (hM : IsHolomorphicRetract D M)
    {z : E} (hz : z ∈ M) :
    IsLinearRetractOn (caratheodoryIndicatrix D z)
      ((tangentSpaceAt M z : Set E) ∩ caratheodoryIndicatrix D z) := by
  obtain ⟨F, hF, rfl⟩ := hM
  obtain ⟨hlin, himg⟩ := hF.isLinearRetractionOn_fderiv_caratheodoryIndicatrix hD.1 hz
  exact ⟨fderiv ℂ F z, hlin, himg⟩

/-- On any open, balanced, convex subset $D \subseteq E$ containing $0$, the Kobayashi–Royden
indicatrix at the origin coincides with $D$: `kobayashiIndicatrix D 0 = D`. -/
theorem kobayashiIndicatrix_zero_eq_self_of_balanced_convex {D : Set E}
    (hD_open : IsOpen D) (hD_bal : Balanced ℂ D) (hD_conv : Convex ℝ D) (h0 : (0 : E) ∈ D) :
    kobayashiIndicatrix D 0 = D := by
  refine Subset.antisymm (fun X hX ↦ ?_) (fun X hX ↦ ?_)
  · rw [mem_kobayashiIndicatrix_iff, Complex.kobayashiMetric_def] at hX
    obtain ⟨α, ⟨hα_pos, g, hg_diff, hg_maps, hg0, hg_der⟩, hα_lt⟩ :=
      exists_lt_of_csInf_lt (Complex.kobayashiMetric_admissible_nonempty (hD_open.mem_nhds h0) X) hX
    by_contra hX_not
    obtain ⟨ℓ, hℓ⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) hD_conv hD_open hX_not
    have hℓX_pos : 0 < (ℓ X).re := by simpa using hℓ 0 h0
    have hℓ_lt : ∀ y ∈ D, ‖ℓ y‖ < (ℓ X).re := fun y hy ↦ by
      by_cases hy0 : ℓ y = 0
      · simpa [hy0] using hℓX_pos
      · let u : ℂ := starRingEnd ℂ (ℓ y) / (‖ℓ y‖ : ℂ)
        have hu : ‖u‖ ≤ 1 := by
          rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
            div_self (norm_ne_zero_iff.mpr hy0)]
        have huy : u • y ∈ D := hD_bal u hu (mem_image_of_mem _ hy)
        have hre : (ℓ (u • y)).re = ‖ℓ y‖ := by
          rw [map_smul, smul_eq_mul]
          have hmul : u * ℓ y = (‖ℓ y‖ : ℂ) := by
            dsimp [u]
            rw [div_mul_eq_mul_div, Complex.conj_mul', sq]
            exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy0))
          rw [hmul, Complex.ofReal_re]
        exact hre ▸ hℓ (u • y) huy
    let c : ℂ := ((ℓ X).re : ℂ)
    let h : ℂ → ℂ := fun ζ ↦ ℓ (g ζ) / c
    have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
      (ℓ.differentiable.comp_differentiableOn hg_diff).div_const c
    have hh_maps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun ζ hζ ↦ by
      rw [mem_ball_zero_iff]
      dsimp [h, c]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hℓX_pos.le]
      exact (div_lt_one hℓX_pos).mpr (hℓ_lt (g ζ) (hg_maps hζ))
    have hh0 : h 0 = 0 := by simp [h, hg0]
    have hschwarz : ‖fderiv ℂ h 0 1‖ ≤ 1 := by
      have hbd := Complex.le_caratheodoryReiffenOn isOpen_ball (mem_ball_self zero_lt_one) 1
        hh_diff hh_maps hh0
      rwa [Complex.caratheodoryReiffenOn_unitBall_zero, norm_one] at hbd
    have hg_at : HasDerivAt g (α⁻¹ • X) 0 := by
      rw [← hg_der]
      exact (hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hh_der : HasDerivAt h (ℓ (α⁻¹ • X) / c) 0 :=
      (ℓ.hasFDerivAt.comp_hasDerivAt 0 hg_at).div_const c
    have hnorm_der : ‖fderiv ℂ h 0 1‖ = α⁻¹ * (‖ℓ X‖ / (ℓ X).re) := by
      rw [hh_der.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
        ← Complex.coe_smul, map_smul, smul_div_assoc, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le), norm_div, Complex.norm_real,
        Real.norm_of_nonneg hℓX_pos.le]
    have hge_one : 1 ≤ ‖ℓ X‖ / (ℓ X).re :=
      (one_le_div hℓX_pos).mpr (Complex.re_le_norm (ℓ X))
    have hgt_one : 1 < α⁻¹ * (‖ℓ X‖ / (ℓ X).re) := by
      have hinv_gt : 1 < α⁻¹ := (one_lt_inv₀ hα_pos).mpr hα_lt
      nlinarith
    linarith
  · rw [mem_kobayashiIndicatrix_iff, Complex.kobayashiMetric_def]
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hD_open X hX
    let ε : ℝ := δ / (2 * (‖X‖ + 1))
    have hε_pos : 0 < ε := by positivity
    have h1ε_pos : 0 < 1 + ε := by positivity
    have hscale_mem : ((1 + ε : ℝ) : ℂ) • X ∈ D := by
      apply hball
      rw [mem_ball, dist_eq_norm, show ((1 + ε : ℝ) : ℂ) • X - X = (ε : ℂ) • X by module,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
      have hle : ε * ‖X‖ ≤ δ / 2 := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg X]
      linarith
    let g : ℂ → E := fun ζ ↦ ζ • (((1 + ε : ℝ) : ℂ) • X)
    have hg_diff : Differentiable ℂ g := differentiable_id.smul_const _
    have hg_maps : MapsTo g (ball (0 : ℂ) 1) D := fun ζ hζ ↦
      hD_bal ζ (mem_ball_zero_iff.mp hζ).le (mem_image_of_mem _ hscale_mem)
    have hg_der : deriv g 0 = (1 + ε)⁻¹⁻¹ • X := by
      have hd : HasDerivAt g (((1 + ε : ℝ) : ℂ) • X) 0 := by
        simpa [g] using (hasDerivAt_id (0 : ℂ)).smul_const (((1 + ε : ℝ) : ℂ) • X)
      rw [hd.deriv, inv_inv, Complex.coe_smul]
    have hadm : (1 + ε)⁻¹ ∈ {α : ℝ | 0 < α ∧ ∃ g : ℂ → E,
        DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ MapsTo g (ball (0 : ℂ) 1) D ∧
        g 0 = 0 ∧ deriv g 0 = α⁻¹ • X} :=
      ⟨inv_pos.mpr h1ε_pos, g, hg_diff.differentiableOn, hg_maps, by simp [g], hg_der⟩
    refine (csInf_le ⟨0, ?_⟩ hadm).trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
    rintro _ ⟨hpos, -⟩
    exact hpos.le

/-- **Candidate geodesic stability (`main.tex:485`)**: if $R$ is a holomorphic retraction on an
open set $D$, $w \in R '' D$, and $f : \mathbb{D} \to D$ is a complex geodesic in $D$ with
$f(0) = w$ and $f'(0) \in T_w(R '' D)$, then $R \circ f$ is also a complex geodesic in $D$ whose
image lies in $R '' D$, satisfying $(R \circ f)(0) = w$ and $(R \circ f)'(0) = f'(0)$. -/
theorem IsHolomorphicRetraction.comp_isComplexGeodesic_of_deriv_mem_tangentSpaceAt
    {D : Set E} (hD : IsOpen D) {R : E → E} (hR : IsHolomorphicRetraction D R)
    {w : E} (hw : w ∈ R '' D) {f : ℂ → E} (hf : IsComplexGeodesic D f)
    (hf0 : f 0 = w) (hfd : deriv f 0 ∈ tangentSpaceAt (R '' D) w) :
    IsComplexGeodesic D (R ∘ f) ∧ (R ∘ f) '' ball (0 : ℂ) 1 ⊆ R '' D ∧
      (R ∘ f) 0 = w ∧ deriv (R ∘ f) 0 = deriv f 0 := by
  obtain ⟨hfix, hsub, hid⟩ := hR.image_eq_fixedPointsOn
  obtain ⟨hf_disc, F₀, hF₀_inv⟩ := hf
  obtain ⟨a, -, hF_norm⟩ := hF₀_inv.exists_automorphism_normalized
  let F := a ∘ F₀
  have hRf_disc : Complex.IsHolomorphicDisc D (R ∘ f) := hf_disc.comp_map hR.1 hR.2.1
  have hRf0 : (R ∘ f) 0 = w := by simp [Function.comp_apply, hf0, hid hw]
  have hf_at : HasDerivAt f (deriv f 0) 0 :=
    (hf_disc.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
  have hR_at : HasFDerivAt R (fderiv ℂ R w) (f 0) := by
    rw [hf0]; exact (hR.1.differentiableAt (hD.mem_nhds (hsub hw))).hasFDerivAt
  have hfix_der : fderiv ℂ R w (deriv f 0) = deriv f 0 :=
    fderiv_eq_self_of_mem_tangentSpaceAt_fixedPointsOn hD hR.1 (hfix ▸ hw) (hfix ▸ hfd)
  have hRf_at : HasDerivAt (R ∘ f) (deriv f 0) 0 := by
    simpa [hfix_der] using hR_at.comp_hasDerivAt 0 hf_at
  have hFw : F w = 0 := by
    rw [← hf0]
    exact hF_norm.2.2 (mem_ball_self zero_lt_one)
  have hF_at : HasFDerivAt F (fderiv ℂ F w) w :=
    (hF_norm.1.differentiableAt (hD.mem_nhds (hsub hw))).hasFDerivAt
  have hFf_der : fderiv ℂ F w (deriv f 0) = 1 := by
    have hF_at_f0 : HasFDerivAt F (fderiv ℂ F w) (f 0) := by rwa [hf0]
    have hcomp_at : HasDerivAt (F ∘ f) (fderiv ℂ F w (deriv f 0)) 0 :=
      hF_at_f0.comp_hasDerivAt 0 hf_at
    have hid_at : HasDerivAt (F ∘ f) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
        (hF_norm.2.2.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))
    exact hcomp_at.unique hid_at
  let h : ℂ → ℂ := F ∘ (R ∘ f)
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := hF_norm.1.comp hRf_disc.1 hRf_disc.2
  have hh_maps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := hF_norm.2.1.comp hRf_disc.2
  have hh0 : h 0 = 0 := by
    change F ((R ∘ f) 0) = 0
    rw [hRf0, hFw]
  have hh_at : HasDerivAt h 1 0 := by
    have hF_at_Rf0 : HasFDerivAt F (fderiv ℂ F w) ((R ∘ f) 0) := by rwa [hRf0]
    have hc : HasDerivAt (F ∘ (R ∘ f)) (fderiv ℂ F w (deriv f 0)) 0 :=
      hF_at_Rf0.comp_hasDerivAt 0 hRf_at
    rwa [hFf_der] at hc
  have hh_fderiv : fderiv ℂ h 0 = ContinuousLinearMap.id ℂ ℂ := by
    apply ContinuousLinearMap.ext
    intro z
    rw [hh_at.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_one,
      ContinuousLinearMap.id_apply]
  have hh_id : EqOn h id (ball (0 : ℂ) 1) :=
    Complex.cartan_uniqueness_of_finiteDimensional isBounded_ball
      ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball 0 1).isPreconnected⟩
      isOpen_ball (mem_ball_self zero_lt_one) hh_diff hh_maps hh0 hh_fderiv
  have hFRf_norm : IsNormalizedLeftInverse D (R ∘ f) F := ⟨hF_norm.1, hF_norm.2.1, hh_id⟩
  exact ⟨⟨hRf_disc, F, hFRf_norm.isLeftInverse⟩,
    fun _ ⟨ζ, hζ, e⟩ ↦ e ▸ mem_image_of_mem R (hf_disc.2 hζ), hRf0, hRf_at.deriv⟩

/-- **Remark 1.9 (`\label{remark:form-retracts}`, `main.tex:479–482`)**: in a Lempert domain
$D \subseteq E$ (`[FiniteDimensional ℂ E]`) where complex geodesics passing through $w \in D$ are
uniquely determined by their initial velocity $f'(0)$, every positive-dimensional holomorphic
retract $M \subseteq D$ passing through $w$ has the exact form
$M = \{f(\lambda) : \lambda \in \mathbb{D},\; f(0) = w,\; f'(0) \in T_w M,\; f \text{ is a complex
geodesic in } D\}$. -/
theorem retract_eq_geodesic_union_of_unique_geodesics [FiniteDimensional ℂ E]
    {k : ℕ} (hk : 1 ≤ k) {D M : Set E} (hD : IsLempertDomain D)
    (hM : IsHolomorphicRetract D M) (hM_sub : IsComplexSubmanifold k M)
    {w : E} (hw : w ∈ M)
    (huniq : ∀ f₁ f₂ : ℂ → E, IsComplexGeodesic D f₁ → IsComplexGeodesic D f₂ →
      f₁ 0 = w → f₂ 0 = w → deriv f₁ 0 = deriv f₂ 0 → EqOn f₁ f₂ (ball (0 : ℂ) 1)) :
    M = {y : E | ∃ (f : ℂ → E) (ζ : ℂ), IsComplexGeodesic D f ∧ ζ ∈ ball (0 : ℂ) 1 ∧
      f 0 = w ∧ deriv f 0 ∈ tangentSpaceAt M w ∧ f ζ = y} := by
  obtain ⟨R, hR, rfl⟩ := hM
  have hnt : (R '' D).Nontrivial :=
    (IsHolomorphicRetract.isWeaklyTotallyGeodesic_iff_nontrivial hD ⟨R, hR, rfl⟩).mp
      (IsHolomorphicRetract.isWeaklyTotallyGeodesic_of_pos_dim hk hD ⟨R, hR, rfl⟩ hM_sub)
  refine Subset.antisymm (fun y hy ↦ ?_) ?_
  · have htan_mem : ∀ (f : ℂ → E), IsComplexGeodesic D f → f '' ball (0 : ℂ) 1 ⊆ R '' D →
        f 0 = w → deriv f 0 ∈ tangentSpaceAt (R '' D) w := fun f hf hf_im hf0 ↦ by
      have hf_at : HasDerivAt f (deriv f 0) 0 :=
        (hf.1.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
      have hev : ∀ᶠ ζ in 𝓝 (0 : ℂ), f ζ ∈ R '' D :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
          fun ζ hζ ↦ hf_im (mem_image_of_mem f hζ)
      exact Submodule.subset_span (hf0 ▸ hf_at.mem_tangentConeAt hev)
    by_cases hyw : y = w
    · subst hyw
      obtain ⟨z', hz', hne⟩ := hnt.exists_ne y
      obtain ⟨f, -, hf_geo, -, hf_im, hf0, -, -⟩ :=
        IsHolomorphicRetract.exists_isComplexGeodesic_of_ne hD ⟨R, hR, rfl⟩ hy hz' hne.symm
      exact ⟨f, 0, hf_geo, mem_ball_self zero_lt_one, hf0, htan_mem f hf_geo hf_im hf0, hf0⟩
    · obtain ⟨f, r, hf_geo, hr, hf_im, hf0, hfr, -⟩ :=
        IsHolomorphicRetract.exists_isComplexGeodesic_of_ne hD ⟨R, hR, rfl⟩ hw hy (Ne.symm hyw)
      have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
      exact ⟨f, (r : ℂ), hf_geo, hr_ball, hf0, htan_mem f hf_geo hf_im hf0, hfr⟩
  · rintro _ ⟨f, ζ, hf_geo, hζ, hf0, hfd, rfl⟩
    obtain ⟨hRf_geo, hRf_im, hRf0, hRf_der⟩ :=
      hR.comp_isComplexGeodesic_of_deriv_mem_tangentSpaceAt hD.1 hw hf_geo hf0 hfd
    rw [huniq f (R ∘ f) hf_geo hRf_geo hf0 hRf0 hRf_der.symm hζ]
    exact hRf_im (mem_image_of_mem (R ∘ f) hζ)

end IndicatrixRetracts

/-! ### 2. Equivalence of Retracts Sharing a Tangent Space (Theorem 1.10 & Remarks 1.8, 1.11) -/

section UniquenessOfRetracts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma continuousOn_caratheodoryDistOn [FiniteDimensional ℂ E] {D : Set E}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) {w : E} (hw : w ∈ D) :
    ContinuousOn (fun z ↦ Complex.caratheodoryDistOn D w z) D := by
  intro z₀ hz₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hD_open z₀ hz₀
  refine ⟨min δ (δ * (ε / 2)), lt_min hδ_pos (by positivity), fun z hzD hdist ↦ ?_⟩
  have hz_ball : z ∈ ball z₀ δ := ball_subset_ball (min_le_left _ _) hdist
  have hstep : Complex.caratheodoryDistOn D z₀ z ≤ ‖z - z₀‖ / δ :=
    caratheodoryDistOn_le_norm_div_ball hD_open hD_conn hδ_pos hball hz_ball
  have hnorm_lt : ‖z - z₀‖ < δ * (ε / 2) := by
    simpa [mem_ball, dist_eq_norm] using ball_subset_ball (min_le_right _ _) hdist
  have hquo : ‖z - z₀‖ / δ < ε / 2 := (div_lt_iff₀ hδ_pos).mpr (by linarith)
  have h1 := Complex.caratheodoryDistOn_triangle hw hz₀ hzD
  have h2 := Complex.caratheodoryDistOn_triangle hw hzD hz₀
  rw [Complex.caratheodoryDistOn_comm D z z₀] at h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma caratheodory_small_ball_of_isBounded [FiniteDimensional ℂ E] {D : Set E}
    (hD_bdd : Bornology.IsBounded D) {w : E} (hw : w ∈ D) :
    ∀ δ > 0, ∃ ε > 0, {z ∈ D | Complex.caratheodoryDistOn D w z < ε} ⊆ ball w δ := by
  let n := Module.finrank ℂ E
  let L : E ≃L[ℂ] (Fin n → ℂ) := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  obtain ⟨B₀, hB₀⟩ := hD_bdd.subset_ball (0 : E)
  let B : ℝ := (‖(L : E →L[ℂ] (Fin n → ℂ))‖ + 1) * (max B₀ 0 + 1) + 1
  have hB_pos : 0 < B := by positivity
  have hL_bd : ∀ y ∈ D, ‖L y‖ < B := fun y hy ↦ by
    have hy_lt : ‖y‖ < max B₀ 0 + 1 :=
      (mem_ball_zero_iff.mp (hB₀ hy)).trans_le ((le_max_left B₀ 0).trans (by linarith))
    have hle1 : ‖L y‖ ≤ ‖(L : E →L[ℂ] (Fin n → ℂ))‖ * ‖y‖ :=
      L.toContinuousLinearMap.le_opNorm y
    have hle2 : ‖(L : E →L[ℂ] (Fin n → ℂ))‖ * ‖y‖ ≤
        (‖(L : E →L[ℂ] (Fin n → ℂ))‖ + 1) * (max B₀ 0 + 1) :=
      mul_le_mul (by linarith) hy_lt.le (norm_nonneg _) (by positivity)
    dsimp [B]; linarith
  let C_inv : ℝ := ‖(L.symm : (Fin n → ℂ) →L[ℂ] E)‖ + 1
  have hC_pos : 0 < C_inv := by positivity
  intro δ hδ
  refine ⟨δ / (2 * B * C_inv), by positivity, fun z ⟨hzD, hc⟩ ↦ ?_⟩
  have hpi : ‖L (z - w)‖ ≤ 2 * B * Complex.caratheodoryDistOn D w z := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity)
      (Complex.caratheodoryDistOn_nonneg hw hzD))]
    intro i
    let F : E → ℂ := fun y ↦ (L y i - L w i) / ((2 * B : ℝ) : ℂ)
    have hLy_diff : Differentiable ℂ (fun y : E ↦ L y i) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).differentiable.comp
        L.differentiable
    have hF_eq : F = fun y ↦ (((2 * B : ℝ) : ℂ))⁻¹ • (L y i - L w i) := by
      ext y; simp [F, div_eq_inv_mul]
    have hF_diff : DifferentiableOn ℂ F D := by
      rw [hF_eq]
      exact ((hLy_diff.sub_const (L w i)).const_smul (((2 * B : ℝ) : ℂ))⁻¹).differentiableOn
    have hF_maps : MapsTo F D (ball (0 : ℂ) 1) := fun y hy ↦ by
      rw [mem_ball_zero_iff]
      dsimp [F]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine (div_lt_one (by positivity)).mpr ?_
      have h1 : ‖L y i‖ < B := (norm_le_pi_norm (L y) i).trans_lt (hL_bd y hy)
      have h2 : ‖L w i‖ < B := (norm_le_pi_norm (L w) i).trans_lt (hL_bd w hw)
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have hle := Complex.le_caratheodoryDistOn hzD hw hF_diff hF_maps
    have hFw : F w = 0 := by simp [F]
    rw [Complex.caratheodoryDistOn_comm D z w, hFw, TauCeti.pseudoHyperbolicExpr_zero_right] at hle
    have hFz : ‖F z‖ = ‖L (z - w) i‖ / (2 * B) := by
      dsimp [F]
      rw [map_sub, Pi.sub_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hFz, div_le_iff₀ (by positivity)] at hle
    linarith
  have hzw : ‖z - w‖ < δ := by
    calc ‖z - w‖ = ‖L.symm (L (z - w))‖ := by rw [L.symm_apply_apply]
      _ ≤ ‖(L.symm : (Fin n → ℂ) →L[ℂ] E)‖ * ‖L (z - w)‖ :=
          L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ C_inv * (2 * B * Complex.caratheodoryDistOn D w z) := by
          have h1 : ‖(L.symm : (Fin n → ℂ) →L[ℂ] E)‖ ≤ C_inv := by dsimp [C_inv]; linarith
          exact mul_le_mul h1 hpi (norm_nonneg _) hC_pos.le
      _ < C_inv * (2 * B * (δ / (2 * B * C_inv))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hc (by positivity)) hC_pos
      _ = δ := by field_simp [hB_pos.ne', hC_pos.ne']
  simpa [mem_ball, dist_eq_norm] using hzw

private lemma caratheodory_small_ball_of_isLempertDomain [FiniteDimensional ℂ E] {D : Set E}
    (hD : IsLempertDomain D) {w : E} (hw : w ∈ D) :
    ∀ δ > 0, ∃ ε > 0, {z ∈ D | Complex.caratheodoryDistOn D w z < ε} ⊆ ball w δ := by
  intro δ hδ
  by_contra hnot
  push Not at hnot
  have hstep : ∀ m : ℕ, ∃ z ∈ D, Complex.caratheodoryDistOn D w z <
      1 / ((m : ℝ) + 2) ∧ z ∉ ball w δ := fun m ↦ by
    obtain ⟨z, ⟨hzD, hc⟩, hz_not⟩ := Set.not_subset.mp (hnot (1 / ((m : ℝ) + 2)) (by positivity))
    exact ⟨z, hzD, hc, hz_not⟩
  choose z_m hz_D hcara_lt hz_not using hstep
  have hne : ∀ m, w ≠ z_m m := fun m heq ↦ hz_not m (heq ▸ mem_ball_self hδ)
  have hgeo : ∀ m, ∃ (f : ℂ → E) (r : ℝ), Complex.IsHolomorphicDisc D f ∧
      r ∈ Ioo (0 : ℝ) 1 ∧ f 0 = w ∧ f (r : ℂ) = z_m m ∧
      poincareCaratheodoryDistOn D w (z_m m) = Real.artanh r := fun m ↦ by
    obtain ⟨f, _, r, hf, _, hr, h0, hfr, hd⟩ :=
      hD.exists_isComplexGeodesic_of_ne hw (hz_D m) (hne m)
    exact ⟨f, r, hf, hr, h0, hfr, hd⟩
  choose f_m r_m hf_m hr_m hf0_m hfr_m hdist_m using hgeo
  have hr_lt : ∀ m, r_m m < 1 / ((m : ℝ) + 2) := fun m ↦ by
    have heq_r : r_m m = Complex.caratheodoryDistOn D w (z_m m) := by
      have h := congrArg Real.tanh (hdist_m m)
      rw [poincareCaratheodoryDistOn_def,
        Real.tanh_artanh ⟨by linarith [Complex.caratheodoryDistOn_nonneg hw (hz_D m)],
          caratheodoryDistOn_lt_one_of_open_conn hD.1 hD.2.1 hw (hz_D m)⟩,
        Real.tanh_artanh ⟨by linarith [(hr_m m).1], (hr_m m).2⟩] at h
      exact h.symm
    rw [heq_r]
    exact hcara_lt m
  have hr_tend : Tendsto r_m atTop (𝓝 0) := by
    have hupper : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun m ↦ (hr_m m).1.le) (fun m ↦ (hr_lt m).le)
  have hr_le_half : ∀ m, r_m m ≤ 1 / 2 := fun m ↦
    (hr_lt m).le.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) m])
  rcases hD.2.2.1 f_m hf_m with ⟨ψ, g, hψ, hg_disc, hg_unif⟩ | hdiv
  · have hg0 : g 0 = w := by
      have hunif0 := (hg_unif (1 / 2) (by norm_num) (by norm_num)).tendsto_at
        (mem_closedBall_self (by norm_num))
      simp only [hf0_m] at hunif0
      exact tendsto_nhds_unique hunif0 tendsto_const_nhds
    have hg_cont : ContinuousAt g 0 :=
      (hg_disc.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).continuousAt
    have hlim_g : Tendsto (fun k ↦ g (r_m (ψ k) : ℂ)) atTop (𝓝 w) := by
      rw [← hg0, ← Complex.ofReal_zero]
      exact (hg_cont.tendsto.comp (Complex.continuous_ofReal.continuousAt.tendsto)).comp
        (hr_tend.comp hψ.tendsto_atTop)
    have hunif_half := Metric.tendstoUniformlyOn_iff.mp
      (hg_unif (1 / 2) (by norm_num) (by norm_num)) (δ / 2) (half_pos hδ)
    obtain ⟨k₀, hk₀_u, hk₀_g⟩ :=
      (hunif_half.and (hlim_g.eventually
        (isOpen_ball.mem_nhds (mem_ball_self (half_pos hδ))))).exists
    have hrk_mem : (r_m (ψ k₀) : ℂ) ∈ closedBall (0 : ℂ) (1 / 2) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (hr_m _).1.le]
      exact hr_le_half (ψ k₀)
    have hd1 : dist (g (r_m (ψ k₀) : ℂ)) (z_m (ψ k₀)) < δ / 2 := by
      rw [← hfr_m (ψ k₀)]
      exact hk₀_u (r_m (ψ k₀) : ℂ) hrk_mem
    have hd2 : dist (g (r_m (ψ k₀) : ℂ)) w < δ / 2 := hk₀_g
    have hd_tot : dist (z_m (ψ k₀)) w < δ := by
      calc dist (z_m (ψ k₀)) w
          ≤ dist (z_m (ψ k₀)) (g (r_m (ψ k₀) : ℂ)) + dist (g (r_m (ψ k₀) : ℂ)) w :=
            dist_triangle _ _ _
        _ = dist (g (r_m (ψ k₀) : ℂ)) (z_m (ψ k₀)) + dist (g (r_m (ψ k₀) : ℂ)) w := by
            rw [dist_comm]
        _ < δ := by linarith
    exact hz_not (ψ k₀) hd_tot
  · obtain ⟨m, hm⟩ := (hdiv {w} (singleton_subset_iff.mpr hw) isCompact_singleton
      (1 / 2) (by norm_num) (by norm_num)).exists
    exact Set.disjoint_left.mp hm ⟨0, mem_closedBall_self (by norm_num), hf0_m m⟩ rfl

private lemma eqOn_id_of_retract_self_map [FiniteDimensional ℂ E]
    {k : ℕ} {D M : Set E} (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hMD : M ⊆ D) (hM : IsComplexSubmanifold k M) {w : E} (hw : w ∈ M)
    (hsmall : ∀ δ > 0, ∃ ε > 0, {z ∈ D | Complex.caratheodoryDistOn D w z < ε} ⊆ ball w δ)
    {r : E → E} (hr_diff : DifferentiableOn ℂ r D) (hr_maps : MapsTo r D M)
    (hrw : r w = w) (hr_fderiv : ∀ v ∈ tangentSpaceAt M w, fderiv ℂ r w v = v) :
    EqOn r id M := by
  have ⟨hM_conn, n, L, hSM⟩ := hM
  obtain ⟨e, hwe, he⟩ := hSM.exists_isAnalyticChart (L w) (mem_image_of_mem L hw)
  let π_k := TauCeti.firstCoords ℂ n k
  let ι_k := TauCeti.firstCoords ℂ k n
  let p₀ : Fin k → ℂ := π_k (e (L w))
  have hp₀_tgt : ι_k p₀ ∈ e.target := by
    rw [he.firstCoords_firstCoords_apply hwe (mem_image_of_mem L hw)]
    exact e.map_source hwe
  let Φ : (Fin k → ℂ) → E := fun u ↦ L.symm (e.symm (ι_k u))
  let Ψ : E → (Fin k → ℂ) := fun z ↦ π_k (e (L z))
  have hΦ_p₀ : Φ p₀ = w := by
    dsimp [Φ, p₀]
    rw [he.symm_firstCoords_firstCoords_apply hwe (mem_image_of_mem L hw), L.symm_apply_apply]
  have hΨ_w : Ψ w = p₀ := rfl
  have hΦ_an : AnalyticAt ℂ Φ p₀ :=
    L.symm.toContinuousLinearMap.analyticAt _ |>.comp
      ((he.analyticOnNhd_symm _ hp₀_tgt).comp (ι_k.analyticAt p₀))
  have hΨ_an : AnalyticAt ℂ Ψ w :=
    π_k.analyticAt _ |>.comp ((he.analyticOnNhd _ hwe).comp (L.toContinuousLinearMap.analyticAt w))
  have hU_nhds : (ι_k ⁻¹' e.target) ∩ (Φ ⁻¹' D) ∈ 𝓝 p₀ :=
    Filter.inter_mem ((e.open_target.preimage ι_k.continuous).mem_nhds hp₀_tgt)
      (hΦ_an.continuousAt.preimage_mem_nhds (hΦ_p₀ ▸ hD_open.mem_nhds (hMD hw)))
  obtain ⟨ρ₀, hρ₀_pos, hball_U⟩ := Metric.eventually_nhds_iff_ball.mp hU_nhds
  let U₀ : Set (Fin k → ℂ) := ball p₀ ρ₀
  have hΦ_mem_M : ∀ u ∈ U₀, Φ u ∈ M := fun u hu ↦ by
    have hut : ι_k u ∈ e.target := (hball_U u hu).1
    have hslice : e.symm (ι_k u) ∈ L '' M :=
      (he.mem_iff (e.map_target hut)).mpr (by
        rw [e.right_inv hut]
        intro i hi
        exact TauCeti.firstCoords_apply_of_le u hi)
    rcases hslice with ⟨z, hz, hLz⟩
    simpa [Φ, ← hLz] using hz
  have hΨΦ : ∀ u ∈ U₀, Ψ (Φ u) = u := fun u hu ↦ by
    have hut : ι_k u ∈ e.target := (hball_U u hu).1
    dsimp [Ψ, Φ]
    rw [L.apply_symm_apply, e.right_inv hut]
    exact TauCeti.firstCoords_firstCoords_of_le hSM.le u
  have hΦ_an_U₀ : AnalyticOnNhd ℂ Φ U₀ := fun u hu ↦
    L.symm.toContinuousLinearMap.analyticAt _ |>.comp
      ((he.analyticOnNhd_symm _ (hball_U u hu).1).comp (ι_k.analyticAt u))
  let W_amb : Set E := L ⁻¹' (e.source ∩ e ⁻¹' (π_k ⁻¹' U₀)) ∩ D
  have hW_open : IsOpen W_amb :=
    ((e.isOpen_inter_preimage (isOpen_ball.preimage π_k.continuous)).preimage L.continuous).inter
      hD_open
  have hw_W : w ∈ W_amb := ⟨⟨hwe, mem_ball_self hρ₀_pos⟩, hMD hw⟩
  obtain ⟨δ, hδ_pos, hball_W⟩ := Metric.isOpen_iff.mp hW_open w hw_W
  obtain ⟨ε, hε_pos, hcara_sub⟩ := hsmall δ hδ_pos
  let V_ε : Set (Fin k → ℂ) := {u ∈ U₀ | Complex.caratheodoryDistOn D w (Φ u) < ε}
  have hp₀_V : p₀ ∈ V_ε :=
    ⟨mem_ball_self hρ₀_pos, by rw [hΦ_p₀, Complex.caratheodoryDistOn_self]; exact hε_pos⟩
  have hV_open : IsOpen V_ε := by
    have hcont : ContinuousOn (fun u ↦ Complex.caratheodoryDistOn D w (Φ u)) U₀ :=
      (continuousOn_caratheodoryDistOn hD_open hD_conn (hMD hw)).comp
        hΦ_an_U₀.continuousOn (fun u hu ↦ hMD (hΦ_mem_M u hu))
    exact hcont.isOpen_inter_preimage isOpen_ball isOpen_Iio
  let Ω : Set (Fin k → ℂ) := connectedComponentIn V_ε p₀
  have hΩ_sub_V : Ω ⊆ V_ε := connectedComponentIn_subset V_ε p₀
  have hΩ_open : IsOpen Ω := hV_open.connectedComponentIn
  have hΩ_conn : IsConnected Ω := isConnected_connectedComponentIn_iff.mpr hp₀_V
  have hΩ_bdd : Bornology.IsBounded Ω :=
    (isBounded_ball (x := p₀) (r := ρ₀)).subset (hΩ_sub_V.trans fun _ hu ↦ hu.1)
  have hp₀_Ω : p₀ ∈ Ω := mem_connectedComponentIn hp₀_V
  let ψ : (Fin k → ℂ) → (Fin k → ℂ) := Ψ ∘ r ∘ Φ
  have hrΦ_W : ∀ u ∈ V_ε, r (Φ u) ∈ W_amb ∧ Complex.caratheodoryDistOn D w (r (Φ u)) < ε := by
    intro u hu
    have hΦD : Φ u ∈ D := hMD (hΦ_mem_M u hu.1)
    have hrD : r (Φ u) ∈ D := hMD (hr_maps hΦD)
    have hc_le : Complex.caratheodoryDistOn D w (r (Φ u)) < ε := by
      have hle := Complex.caratheodoryDistOn_map_le hr_diff (hr_maps.mono_right hMD) (hMD hw) hΦD
      rw [hrw] at hle
      exact hle.trans_lt hu.2
    exact ⟨hball_W (hcara_sub ⟨hrD, hc_le⟩), hc_le⟩
  have hΦψ_eq : ∀ u ∈ V_ε, Φ (ψ u) = r (Φ u) := fun u hu ↦ by
    have hrW := (hrΦ_W u hu).1
    have hrM : r (Φ u) ∈ M := hr_maps (hMD (hΦ_mem_M u hu.1))
    dsimp [ψ, Ψ, Φ]
    rw [he.symm_firstCoords_firstCoords_apply hrW.1.1 (mem_image_of_mem L hrM), L.symm_apply_apply]
  have hψ_maps_V : MapsTo ψ V_ε V_ε := fun u hu ↦ by
    obtain ⟨hrW, hc_lt⟩ := hrΦ_W u hu
    exact ⟨hrW.1.2, by rwa [hΦψ_eq u hu]⟩
  have hψ_diff_V : DifferentiableOn ℂ ψ V_ε := fun u hu ↦ by
    have hΦ_at : DifferentiableAt ℂ Φ u := (hΦ_an_U₀ u hu.1).differentiableAt
    have hr_at : DifferentiableAt ℂ r (Φ u) :=
      hr_diff.differentiableAt (hD_open.mem_nhds (hMD (hΦ_mem_M u hu.1)))
    have hrW := (hrΦ_W u hu).1
    have hΨ_at : DifferentiableAt ℂ Ψ (r (Φ u)) :=
      (π_k.analyticAt _ |>.comp ((he.analyticOnNhd _ hrW.1.1).comp
        (L.toContinuousLinearMap.analyticAt _))).differentiableAt
    exact (hΨ_at.comp u (hr_at.comp u hΦ_at)).differentiableWithinAt
  have hψ_p₀ : ψ p₀ = p₀ := by simp [ψ, hΦ_p₀, hrw, hΨ_w]
  have hψ_maps_Ω : MapsTo ψ Ω Ω := by
    have him_conn : IsConnected (ψ '' Ω) :=
      hΩ_conn.image ψ (hψ_diff_V.continuousOn.mono hΩ_sub_V)
    have him_sub : ψ '' Ω ⊆ V_ε := (hψ_maps_V.mono_left hΩ_sub_V).image_subset
    have hp₀_im : p₀ ∈ ψ '' Ω := ⟨p₀, hp₀_Ω, hψ_p₀⟩
    have hsub_Ω : ψ '' Ω ⊆ Ω :=
      him_conn.isPreconnected.subset_connectedComponentIn hp₀_im him_sub
    exact fun u hu ↦ hsub_Ω (mem_image_of_mem ψ hu)
  have hψ_fderiv : fderiv ℂ ψ p₀ = ContinuousLinearMap.id ℂ (Fin k → ℂ) := by
    apply ContinuousLinearMap.ext
    intro v
    have hΦ_tan : fderiv ℂ Φ p₀ v ∈ tangentSpaceAt M w := by
      have hlin : HasDerivAt (fun t : ℂ ↦ p₀ + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add p₀
      have hγ : HasDerivAt (fun t : ℂ ↦ Φ (p₀ + t • v)) (fderiv ℂ Φ p₀ v) 0 := by
        change HasDerivAt (Φ ∘ fun t : ℂ ↦ p₀ + t • v) (fderiv ℂ Φ p₀ v) 0
        exact (by simpa using hΦ_an.differentiableAt.hasFDerivAt :
          HasFDerivAt Φ (fderiv ℂ Φ p₀) (p₀ + (0 : ℂ) • v)).comp_hasDerivAt 0 hlin
      have hmem : ∀ᶠ t in 𝓝 (0 : ℂ), Φ (p₀ + t • v) ∈ M := by
        filter_upwards [hlin.continuousAt.preimage_mem_nhds
          (by simpa using isOpen_ball.mem_nhds (mem_ball_self hρ₀_pos))] with t ht
        exact hΦ_mem_M _ ht
      exact Submodule.subset_span (by simpa [hΦ_p₀] using hγ.mem_tangentConeAt hmem)
    have hr_at : HasFDerivAt r (fderiv ℂ r w) (Φ p₀) := by
      rw [hΦ_p₀]; exact (hr_diff.differentiableAt (hD_open.mem_nhds (hMD hw))).hasFDerivAt
    have hΨ_at : HasFDerivAt Ψ (fderiv ℂ Ψ w) (r (Φ p₀)) := by
      rw [hΦ_p₀, hrw]; exact hΨ_an.differentiableAt.hasFDerivAt
    have hψ_at : HasFDerivAt ψ ((fderiv ℂ Ψ w).comp
        ((fderiv ℂ r w).comp (fderiv ℂ Φ p₀))) p₀ :=
      hΨ_at.comp p₀ (hr_at.comp p₀ hΦ_an.differentiableAt.hasFDerivAt)
    have hΨΦ_at : HasFDerivAt (Ψ ∘ Φ) ((fderiv ℂ Ψ w).comp (fderiv ℂ Φ p₀)) p₀ :=
      (by rw [hΦ_p₀]; exact hΨ_an.differentiableAt.hasFDerivAt :
        HasFDerivAt Ψ (fderiv ℂ Ψ w) (Φ p₀)).comp p₀ hΦ_an.differentiableAt.hasFDerivAt
    have hΨΦ_id : HasFDerivAt (Ψ ∘ Φ) (ContinuousLinearMap.id ℂ (Fin k → ℂ)) p₀ :=
      (hasFDerivAt_id p₀).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ₀_pos)) hΨΦ)
    rw [hψ_at.fderiv]
    simp only [ContinuousLinearMap.comp_apply, hr_fderiv _ hΦ_tan]
    exact DFunLike.congr_fun (hΨΦ_at.unique hΨΦ_id) v
  have hψ_id : EqOn ψ id Ω :=
    Complex.cartan_uniqueness_of_finiteDimensional hΩ_bdd hΩ_conn hΩ_open hp₀_Ω
      (hψ_diff_V.mono hΩ_sub_V) hψ_maps_Ω hψ_p₀ hψ_fderiv
  have hN_nhds : W_amb ∩ Ψ ⁻¹' Ω ∈ 𝓝 w :=
    Filter.inter_mem (hW_open.mem_nhds hw_W)
      (hΨ_an.continuousAt.preimage_mem_nhds (hΩ_open.mem_nhds hp₀_Ω))
  have hev : r =ᶠ[𝓝[M] w] id := eventually_nhdsWithin_iff.mpr <|
    Filter.eventually_of_mem hN_nhds fun z ⟨hzW, hzΩ⟩ hzM ↦ by
      have hΦΨz : Φ (Ψ z) = z := by
        dsimp [Φ, Ψ]
        rw [he.symm_firstCoords_firstCoords_apply hzW.1.1 (mem_image_of_mem L hzM),
          L.symm_apply_apply]
      have hz_V : Ψ z ∈ V_ε := hΩ_sub_V hzΩ
      calc r z = r (Φ (Ψ z)) := by rw [hΦΨz]
        _ = Φ (ψ (Ψ z)) := (hΦψ_eq (Ψ z) hz_V).symm
        _ = Φ (Ψ z) := by rw [hψ_id hzΩ]; rfl
        _ = z := hΦΨz
  exact hM.eqOn_of_eventuallyEq
    (DifferentiableOn.holomorphicOnSubmanifold hD_open hMD hM hr_diff)
    (DifferentiableOn.holomorphicOnSubmanifold hD_open hMD hM differentiableOn_id) hw hev

/-- Equivalence of two $k$-dimensional holomorphic retracts $M_1, M_2 \subseteq D$ on any bounded
open connected domain $D$ when $d_w R_1$ and $d_w R_2$ are mutually inverse between $T_w M_2$ and
$T_w M_1$. -/
theorem uniqueness_of_retracts_of_fderiv_inv_of_isBounded [FiniteDimensional ℂ E]
    {k : ℕ} {D M₁ M₂ : Set E} (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hD_bdd : Bornology.IsBounded D)
    {R₁ R₂ : E → E} (hR₁ : IsHolomorphicRetraction D R₁) (hM₁_eq : R₁ '' D = M₁)
    (hR₂ : IsHolomorphicRetraction D R₂) (hM₂_eq : R₂ '' D = M₂)
    (hM₁_sub : IsComplexSubmanifold k M₁) (hM₂_sub : IsComplexSubmanifold k M₂)
    {w : E} (hw₁ : w ∈ M₁) (hw₂ : w ∈ M₂)
    (hinv₁ : ∀ v ∈ tangentSpaceAt M₁ w, fderiv ℂ R₁ w (fderiv ℂ R₂ w v) = v)
    (hinv₂ : ∀ v ∈ tangentSpaceAt M₂ w, fderiv ℂ R₂ w (fderiv ℂ R₁ w v) = v) :
    LeftInvOn R₂ R₁ M₂ ∧ RightInvOn R₂ R₁ M₁ ∧
      Complex.IsBiholomorphicOn R₁ M₂ M₁ ∧ Complex.IsBiholomorphicOn R₂ M₁ M₂ ∧
      Complex.IsBiholomorphicEquiv M₁ M₂ := by
  have hM₁_D : M₁ ⊆ D := hM₁_eq ▸ hR₁.image_eq_fixedPointsOn.2.1
  have hM₂_D : M₂ ⊆ D := hM₂_eq ▸ hR₂.image_eq_fixedPointsOn.2.1
  have hR₁_w : R₁ w = w := hR₁.image_eq_fixedPointsOn.2.2 (hM₁_eq.symm ▸ hw₁)
  have hR₂_w : R₂ w = w := hR₂.image_eq_fixedPointsOn.2.2 (hM₂_eq.symm ▸ hw₂)
  have hsmall := caratheodory_small_ball_of_isBounded hD_bdd (hM₁_D hw₁)
  have hr₁_diff : DifferentiableOn ℂ (R₁ ∘ R₂) D := hR₁.1.comp hR₂.1 hR₂.2.1
  have hr₂_diff : DifferentiableOn ℂ (R₂ ∘ R₁) D := hR₂.1.comp hR₁.1 hR₁.2.1
  have hr₁_maps : MapsTo (R₁ ∘ R₂) D M₁ := fun z hz ↦
    hM₁_eq ▸ mem_image_of_mem R₁ (hR₂.2.1 hz)
  have hr₂_maps : MapsTo (R₂ ∘ R₁) D M₂ := fun z hz ↦
    hM₂_eq ▸ mem_image_of_mem R₂ (hR₁.2.1 hz)
  have hR₁_at : HasFDerivAt R₁ (fderiv ℂ R₁ w) (R₂ w) := by
    rw [hR₂_w]; exact (hR₁.1.differentiableAt (hD_open.mem_nhds (hM₁_D hw₁))).hasFDerivAt
  have hR₂_at : HasFDerivAt R₂ (fderiv ℂ R₂ w) (R₁ w) := by
    rw [hR₁_w]; exact (hR₂.1.differentiableAt (hD_open.mem_nhds (hM₁_D hw₁))).hasFDerivAt
  have hr₁_fderiv : ∀ v ∈ tangentSpaceAt M₁ w, fderiv ℂ (R₁ ∘ R₂) w v = v := fun v hv ↦ by
    rw [(hR₁_at.comp w (by rwa [hR₁_w] at hR₂_at)).fderiv]
    exact hinv₁ v hv
  have hr₂_fderiv : ∀ v ∈ tangentSpaceAt M₂ w, fderiv ℂ (R₂ ∘ R₁) w v = v := fun v hv ↦ by
    rw [(hR₂_at.comp w (by rwa [hR₂_w] at hR₁_at)).fderiv]
    exact hinv₂ v hv
  have hid₁ : EqOn (R₁ ∘ R₂) id M₁ :=
    eqOn_id_of_retract_self_map hD_open hD_conn hM₁_D hM₁_sub hw₁ hsmall
      hr₁_diff hr₁_maps (by simp [hR₁_w, hR₂_w]) hr₁_fderiv
  have hid₂ : EqOn (R₂ ∘ R₁) id M₂ :=
    eqOn_id_of_retract_self_map hD_open hD_conn hM₂_D hM₂_sub hw₂ hsmall
      hr₂_diff hr₂_maps (by simp [hR₁_w, hR₂_w]) hr₂_fderiv
  have hmaps₁₂ : MapsTo R₁ M₂ M₁ := fun z hz ↦ hM₁_eq ▸ mem_image_of_mem R₁ (hM₂_D hz)
  have hmaps₂₁ : MapsTo R₂ M₁ M₂ := fun z hz ↦ hM₂_eq ▸ mem_image_of_mem R₂ (hM₁_D hz)
  have hbihol₁ : Complex.IsBiholomorphicOn R₁ M₂ M₁ :=
    Complex.IsBiholomorphicOn.of_inv (hR₁.1.mono hM₂_D) (hR₂.1.mono hM₁_D)
      hmaps₁₂ hmaps₂₁ hid₂ hid₁
  have hbihol₂ : Complex.IsBiholomorphicOn R₂ M₁ M₂ :=
    Complex.IsBiholomorphicOn.of_inv (hR₂.1.mono hM₁_D) (hR₁.1.mono hM₂_D)
      hmaps₂₁ hmaps₁₂ hid₁ hid₂
  exact ⟨hid₂, hid₁, hbihol₁, hbihol₂, hbihol₂.isBiholomorphicEquiv⟩

/-- **Theorem 1.10 (`\label{theorem:uniqueness-retracts}`, `main.tex:498–504`)**: let
$D \subseteq E$ (`[FiniteDimensional ℂ E]`) be a Lempert domain, and let $M_1, M_2 \subseteq D$ be
two $k$-dimensional holomorphic retracts with $w \in M_1 \cap M_2$ and corresponding holomorphic
retractions $R_1, R_2$. If $R_1'(w)|_{T_w M_2} : T_w M_2 \to T_w M_1$ and
$R_2'(w)|_{T_w M_1} : T_w M_1 \to T_w M_2$ are mutually inverse, then $(R_1)|_{M_2} : M_2 \to M_1$
and $(R_2)|_{M_1} : M_1 \to M_2$ are mutually inverse biholomorphisms, so $M_1$ and $M_2$ are
biholomorphic. -/
theorem uniqueness_of_retracts_of_fderiv_inv [FiniteDimensional ℂ E]
    {k : ℕ} {D M₁ M₂ : Set E} (hD : IsLempertDomain D)
    {R₁ R₂ : E → E} (hR₁ : IsHolomorphicRetraction D R₁) (hM₁_eq : R₁ '' D = M₁)
    (hR₂ : IsHolomorphicRetraction D R₂) (hM₂_eq : R₂ '' D = M₂)
    (hM₁_sub : IsComplexSubmanifold k M₁) (hM₂_sub : IsComplexSubmanifold k M₂)
    {w : E} (hw₁ : w ∈ M₁) (hw₂ : w ∈ M₂)
    (hinv₁ : ∀ v ∈ tangentSpaceAt M₁ w, fderiv ℂ R₁ w (fderiv ℂ R₂ w v) = v)
    (hinv₂ : ∀ v ∈ tangentSpaceAt M₂ w, fderiv ℂ R₂ w (fderiv ℂ R₁ w v) = v) :
    LeftInvOn R₂ R₁ M₂ ∧ RightInvOn R₂ R₁ M₁ ∧
      Complex.IsBiholomorphicOn R₁ M₂ M₁ ∧ Complex.IsBiholomorphicOn R₂ M₁ M₂ ∧
      Complex.IsBiholomorphicEquiv M₁ M₂ := by
  have hM₁_D : M₁ ⊆ D := hM₁_eq ▸ hR₁.image_eq_fixedPointsOn.2.1
  have hM₂_D : M₂ ⊆ D := hM₂_eq ▸ hR₂.image_eq_fixedPointsOn.2.1
  have hR₁_w : R₁ w = w := hR₁.image_eq_fixedPointsOn.2.2 (hM₁_eq.symm ▸ hw₁)
  have hR₂_w : R₂ w = w := hR₂.image_eq_fixedPointsOn.2.2 (hM₂_eq.symm ▸ hw₂)
  have hsmall := caratheodory_small_ball_of_isLempertDomain hD (hM₁_D hw₁)
  have hr₁_diff : DifferentiableOn ℂ (R₁ ∘ R₂) D := hR₁.1.comp hR₂.1 hR₂.2.1
  have hr₂_diff : DifferentiableOn ℂ (R₂ ∘ R₁) D := hR₂.1.comp hR₁.1 hR₁.2.1
  have hr₁_maps : MapsTo (R₁ ∘ R₂) D M₁ := fun z hz ↦
    hM₁_eq ▸ mem_image_of_mem R₁ (hR₂.2.1 hz)
  have hr₂_maps : MapsTo (R₂ ∘ R₁) D M₂ := fun z hz ↦
    hM₂_eq ▸ mem_image_of_mem R₂ (hR₁.2.1 hz)
  have hR₁_at : HasFDerivAt R₁ (fderiv ℂ R₁ w) (R₂ w) := by
    rw [hR₂_w]; exact (hR₁.1.differentiableAt (hD.1.mem_nhds (hM₁_D hw₁))).hasFDerivAt
  have hR₂_at : HasFDerivAt R₂ (fderiv ℂ R₂ w) (R₁ w) := by
    rw [hR₁_w]; exact (hR₂.1.differentiableAt (hD.1.mem_nhds (hM₁_D hw₁))).hasFDerivAt
  have hr₁_fderiv : ∀ v ∈ tangentSpaceAt M₁ w, fderiv ℂ (R₁ ∘ R₂) w v = v := fun v hv ↦ by
    rw [(hR₁_at.comp w (by rwa [hR₁_w] at hR₂_at)).fderiv]
    exact hinv₁ v hv
  have hr₂_fderiv : ∀ v ∈ tangentSpaceAt M₂ w, fderiv ℂ (R₂ ∘ R₁) w v = v := fun v hv ↦ by
    rw [(hR₂_at.comp w (by rwa [hR₂_w] at hR₁_at)).fderiv]
    exact hinv₂ v hv
  have hid₁ : EqOn (R₁ ∘ R₂) id M₁ :=
    eqOn_id_of_retract_self_map hD.1 hD.2.1 hM₁_D hM₁_sub hw₁ hsmall
      hr₁_diff hr₁_maps (by simp [hR₁_w, hR₂_w]) hr₁_fderiv
  have hid₂ : EqOn (R₂ ∘ R₁) id M₂ :=
    eqOn_id_of_retract_self_map hD.1 hD.2.1 hM₂_D hM₂_sub hw₂ hsmall
      hr₂_diff hr₂_maps (by simp [hR₁_w, hR₂_w]) hr₂_fderiv
  have hmaps₁₂ : MapsTo R₁ M₂ M₁ := fun z hz ↦ hM₁_eq ▸ mem_image_of_mem R₁ (hM₂_D hz)
  have hmaps₂₁ : MapsTo R₂ M₁ M₂ := fun z hz ↦ hM₂_eq ▸ mem_image_of_mem R₂ (hM₁_D hz)
  have hbihol₁ : Complex.IsBiholomorphicOn R₁ M₂ M₁ :=
    Complex.IsBiholomorphicOn.of_inv (hR₁.1.mono hM₂_D) (hR₂.1.mono hM₁_D)
      hmaps₁₂ hmaps₂₁ hid₂ hid₁
  have hbihol₂ : Complex.IsBiholomorphicOn R₂ M₁ M₂ :=
    Complex.IsBiholomorphicOn.of_inv (hR₂.1.mono hM₁_D) (hR₁.1.mono hM₂_D)
      hmaps₂₁ hmaps₁₂ hid₁ hid₂
  exact ⟨hid₂, hid₁, hbihol₁, hbihol₂, hbihol₂.isBiholomorphicEquiv⟩

/-- **Remark 1.11 (`\label{remark:uniqueness-retracts}`, `main.tex:506–508`)**: if two
$k$-dimensional holomorphic retracts $M_1, M_2$ of a Lempert domain $D$ share $w \in M_1 \cap M_2$
and $T_w M_1 = T_w M_2$, then $(R_1)|_{M_2} : M_2 \to M_1$ and $(R_2)|_{M_1} : M_1 \to M_2$ are
mutually inverse biholomorphisms. -/
theorem uniqueness_of_retracts_of_eq_tangentSpaceAt [FiniteDimensional ℂ E]
    {k : ℕ} {D M₁ M₂ : Set E} (hD : IsLempertDomain D)
    {R₁ R₂ : E → E} (hR₁ : IsHolomorphicRetraction D R₁) (hM₁_eq : R₁ '' D = M₁)
    (hR₂ : IsHolomorphicRetraction D R₂) (hM₂_eq : R₂ '' D = M₂)
    (hM₁_sub : IsComplexSubmanifold k M₁) (hM₂_sub : IsComplexSubmanifold k M₂)
    {w : E} (hw₁ : w ∈ M₁) (hw₂ : w ∈ M₂)
    (htan : tangentSpaceAt M₁ w = tangentSpaceAt M₂ w) :
    LeftInvOn R₂ R₁ M₂ ∧ RightInvOn R₂ R₁ M₁ ∧
      Complex.IsBiholomorphicOn R₁ M₂ M₁ ∧ Complex.IsBiholomorphicOn R₂ M₁ M₂ ∧
      Complex.IsBiholomorphicEquiv M₁ M₂ := by
  have hfix₁ : ∀ v ∈ tangentSpaceAt M₁ w, fderiv ℂ R₁ w v = v := fun v hv ↦ by
    subst hM₁_eq
    exact fderiv_eq_self_of_mem_tangentSpaceAt_fixedPointsOn hD.1 hR₁.1
      (hR₁.image_eq_fixedPointsOn.1 ▸ hw₁) (hR₁.image_eq_fixedPointsOn.1 ▸ hv)
  have hfix₂ : ∀ v ∈ tangentSpaceAt M₂ w, fderiv ℂ R₂ w v = v := fun v hv ↦ by
    subst hM₂_eq
    exact fderiv_eq_self_of_mem_tangentSpaceAt_fixedPointsOn hD.1 hR₂.1
      (hR₂.image_eq_fixedPointsOn.1 ▸ hw₂) (hR₂.image_eq_fixedPointsOn.1 ▸ hv)
  exact uniqueness_of_retracts_of_fderiv_inv hD hR₁ hM₁_eq hR₂ hM₂_eq hM₁_sub hM₂_sub hw₁ hw₂
    (fun v hv ↦ by rw [hfix₂ v (htan ▸ hv), hfix₁ v hv])
    (fun v hv ↦ by rw [hfix₁ v (htan.symm ▸ hv), hfix₂ v hv])

/-- Bounded-domain version of Remark 1.11, applicable to any
bounded open connected domain $D \subseteq E$ without requiring $l_D = c_D$. -/
theorem uniqueness_of_retracts_of_eq_tangentSpaceAt_of_isBounded [FiniteDimensional ℂ E]
    {k : ℕ} {D M₁ M₂ : Set E} (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hD_bdd : Bornology.IsBounded D)
    {R₁ R₂ : E → E} (hR₁ : IsHolomorphicRetraction D R₁) (hM₁_eq : R₁ '' D = M₁)
    (hR₂ : IsHolomorphicRetraction D R₂) (hM₂_eq : R₂ '' D = M₂)
    (hM₁_sub : IsComplexSubmanifold k M₁) (hM₂_sub : IsComplexSubmanifold k M₂)
    {w : E} (hw₁ : w ∈ M₁) (hw₂ : w ∈ M₂)
    (htan : tangentSpaceAt M₁ w = tangentSpaceAt M₂ w) :
    LeftInvOn R₂ R₁ M₂ ∧ RightInvOn R₂ R₁ M₁ ∧
      Complex.IsBiholomorphicOn R₁ M₂ M₁ ∧ Complex.IsBiholomorphicOn R₂ M₁ M₂ ∧
      Complex.IsBiholomorphicEquiv M₁ M₂ := by
  have hfix₁ : ∀ v ∈ tangentSpaceAt M₁ w, fderiv ℂ R₁ w v = v := fun v hv ↦ by
    subst hM₁_eq
    exact fderiv_eq_self_of_mem_tangentSpaceAt_fixedPointsOn hD_open hR₁.1
      (hR₁.image_eq_fixedPointsOn.1 ▸ hw₁) (hR₁.image_eq_fixedPointsOn.1 ▸ hv)
  have hfix₂ : ∀ v ∈ tangentSpaceAt M₂ w, fderiv ℂ R₂ w v = v := fun v hv ↦ by
    subst hM₂_eq
    exact fderiv_eq_self_of_mem_tangentSpaceAt_fixedPointsOn hD_open hR₂.1
      (hR₂.image_eq_fixedPointsOn.1 ▸ hw₂) (hR₂.image_eq_fixedPointsOn.1 ▸ hv)
  exact uniqueness_of_retracts_of_fderiv_inv_of_isBounded hD_open hD_conn hD_bdd hR₁ hM₁_eq
    hR₂ hM₂_eq hM₁_sub hM₂_sub hw₁ hw₂
    (fun v hv ↦ by rw [hfix₂ v (htan ▸ hv), hfix₁ v hv])
    (fun v hv ↦ by rw [hfix₁ v (htan.symm ▸ hv), hfix₂ v hv])

/-- **Remark 1.8 (`\label{remark:reduction-retracts}`, `main.tex:475–476`)**: let $D \subseteq E$
(`[FiniteDimensional ℂ E]`) be a bounded balanced convex open domain, let $M = F '' D$ be a
holomorphic retract of $D$ passing through $0 \in M$, and let $R : E \to_L[\mathbb{C}] E$ be any
linear retraction on $D$ with image $(tangentSpaceAt M 0 : Set E) \cap D$ (such as $d_0 F$). Then
$R$ restricts to a biholomorphic bijection from $M$ onto $(tangentSpaceAt M 0 : Set E) \cap D$ with
inverse $F|_{(tangentSpaceAt M 0 : Set E) \cap D}$. -/
theorem isBiholomorphicOn_linearRetraction_of_balanced_convex [FiniteDimensional ℂ E]
    {D M : Set E} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hD_bal : Balanced ℂ D) (hD_conv : Convex ℝ D)
    {F : E → E} (hF : IsHolomorphicRetraction D F) (hM_eq : F '' D = M) (h0M : (0 : E) ∈ M)
    {R : E →L[ℂ] E} (hR : IsLinearRetractionOn D R)
    (hR_im : R '' D = (tangentSpaceAt M 0 : Set E) ∩ D) :
    LeftInvOn F R M ∧ RightInvOn F R ((tangentSpaceAt M 0 : Set E) ∩ D) ∧
      BijOn R M ((tangentSpaceAt M 0 : Set E) ∩ D) ∧
      Complex.IsBiholomorphicOn R M ((tangentSpaceAt M 0 : Set E) ∩ D) ∧
      Complex.IsBiholomorphicOn F ((tangentSpaceAt M 0 : Set E) ∩ D) M ∧
      kobayashiIndicatrix D 0 = D := by
  have h0D : (0 : E) ∈ D := (hM_eq ▸ hF.image_eq_fixedPointsOn.2.1) h0M
  have hD_conn : IsConnected D := ⟨⟨0, h0D⟩, hD_conv.isPreconnected⟩
  obtain ⟨k, -, hM_sub⟩ :=
    IsHolomorphicRetract.exists_isComplexSubmanifold hD_open hD_conn ⟨F, hF, hM_eq⟩
  let N := (tangentSpaceAt M 0 : Set E) ∩ D
  have h0N : (0 : E) ∈ N := ⟨Submodule.zero_mem _, h0D⟩
  obtain ⟨k', -, hN_sub⟩ := IsHolomorphicRetract.exists_isComplexSubmanifold hD_open hD_conn
    ⟨R, hR.isHolomorphicRetraction, hR_im⟩
  have htan_N : tangentSpaceAt N 0 = tangentSpaceAt M 0 := by
    have h0_im : (0 : E) ∈ R '' D := by rw [hR_im]; exact h0N
    have hrng := hR.isHolomorphicRetraction.tangentSpaceAt_eq_range_fderiv hD_open h0_im
    rw [hR_im, R.fderiv] at hrng
    rw [hrng]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hD_open 0 h0D
      by_cases hx0 : x = 0
      · simp [hx0]
      · let c : ℝ := δ / (2 * ‖x‖)
        have hc_pos : 0 < c := div_pos hδ_pos (mul_pos zero_lt_two (norm_pos_iff.mpr hx0))
        have hcx_D : ((c : ℂ) • x) ∈ D := by
          apply hball
          rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
          dsimp [c]; field_simp [norm_ne_zero_iff.mpr hx0]; linarith
        have hRcx : R ((c : ℂ) • x) ∈ N := by
          change R ((c : ℂ) • x) ∈ (tangentSpaceAt M 0 : Set E) ∩ D
          rw [← hR_im]
          exact mem_image_of_mem R hcx_D
        have hmem_V : ((c : ℂ) • R x) ∈ tangentSpaceAt M 0 := by
          rw [← map_smul]; exact hRcx.1
        have hinv := Submodule.smul_mem (tangentSpaceAt M 0) (c : ℂ)⁻¹ hmem_V
        rwa [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne')] at hinv
    · intro v hv
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hD_open 0 h0D
      by_cases hv0 : v = 0
      · exact ⟨0, by simp [hv0]⟩
      · let c : ℝ := δ / (2 * ‖v‖)
        have hc_pos : 0 < c := div_pos hδ_pos (mul_pos zero_lt_two (norm_pos_iff.mpr hv0))
        have hcv_D : ((c : ℂ) • v) ∈ D := by
          apply hball
          rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
          dsimp [c]; field_simp [norm_ne_zero_iff.mpr hv0]; linarith
        have hcv_N : ((c : ℂ) • v) ∈ N := ⟨Submodule.smul_mem _ _ hv, hcv_D⟩
        have hcv_im : ((c : ℂ) • v) ∈ R '' D := by rw [hR_im]; exact hcv_N
        have hfix_cv : R ((c : ℂ) • v) = (c : ℂ) • v :=
          hR.isHolomorphicRetraction.image_eq_fixedPointsOn.2.2 hcv_im
        refine ⟨v, ?_⟩
        calc (R : E →ₗ[ℂ] E) v = R ((c : ℂ)⁻¹ • ((c : ℂ) • v)) := by
              rw [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne')]; rfl
          _ = (c : ℂ)⁻¹ • R ((c : ℂ) • v) := map_smul R _ _
          _ = v := by rw [hfix_cv, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne')]
  have hk_eq : k' = k := by
    rw [← hN_sub.finrank_tangentSpaceAt h0N, ← hM_sub.finrank_tangentSpaceAt h0M, htan_N]
  subst hk_eq
  obtain ⟨hleft, hright, hbihol_F, hbihol_R, -⟩ :=
    uniqueness_of_retracts_of_eq_tangentSpaceAt_of_isBounded hD_open hD_conn hD_bdd
      hF hM_eq hR.isHolomorphicRetraction hR_im hM_sub hN_sub h0M h0N htan_N.symm
  exact ⟨hright, hleft, (Complex.isBiholomorphicOn_iff.mp hbihol_R).2.1, hbihol_R, hbihol_F,
    kobayashiIndicatrix_zero_eq_self_of_balanced_convex hD_open hD_bal hD_conv h0D⟩

end UniquenessOfRetracts

/-! ### 3. Extremal-Dimension Submanifold Lemmas ($k = 0$ and $k = \dim E$) -/

section ExtremalDimensions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Every connected $0$-dimensional complex submanifold $M \subseteq E$ is a singleton `{w₀}`. -/
theorem IsComplexSubmanifold.eq_singleton_of_zero {M : Set E} (hM : IsComplexSubmanifold 0 M) :
    ∃ w₀ : E, M = {w₀} := by
  obtain ⟨hM_conn, n, L, hSM⟩ := hM
  obtain ⟨w₀, hw₀⟩ := hM_conn.nonempty
  refine ⟨w₀, ?_⟩
  let S : Set M := {(⟨w₀, hw₀⟩ : M)}
  have hS_closed : IsClosed S := isClosed_singleton
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
    have hx_eq : x.1 = w₀ := congrArg Subtype.val (mem_singleton_iff.mp hx)
    subst hx_eq
    obtain ⟨e, hwe, he⟩ := hSM.exists_isAnalyticChart (L x.1) (mem_image_of_mem L x.2)
    have hnhds :=
      ((e.open_source.preimage L.continuous).preimage continuous_subtype_val).mem_nhds hwe
    filter_upwards [hnhds] with y hy
    have he_x : e (L x.1) = 0 := by
      ext i
      exact (he.mem_iff hwe).mp (mem_image_of_mem L x.2) i (Nat.zero_le _)
    have he_y : e (L y.1) = 0 := by
      ext i
      exact (he.mem_iff hy).mp (mem_image_of_mem L y.2) i (Nat.zero_le _)
    have hLy : L y.1 = L x.1 := by
      rw [← e.left_inv hy, he_y, ← he_x, e.left_inv hwe]
    exact mem_singleton_iff.mpr (Subtype.ext (L.injective hLy))
  have : PreconnectedSpace M := Subtype.preconnectedSpace hM_conn.isPreconnected
  have hS_univ : S = univ :=
    (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left (singleton_nonempty _).ne_empty
  refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.mpr hw₀)
  have hmem : (⟨y, hy⟩ : M) ∈ S := hS_univ ▸ mem_univ _
  exact mem_singleton_iff.mpr (congrArg Subtype.val (mem_singleton_iff.mp hmem))

/-- Every full-dimensional ($k = \mathrm{finrank}_{\mathbb{C}}\,E$) holomorphic retract $M$ of a
connected domain $D \subseteq E$ equals $D$. -/
theorem IsHolomorphicRetract.eq_self_of_finrank_eq
    {D M : Set E} (hD_conn : IsConnected D)
    (hM : IsHolomorphicRetract D M) (hM_sub : IsComplexSubmanifold (Module.finrank ℂ E) M) :
    M = D := by
  obtain ⟨R, hR, rfl⟩ := hM
  obtain ⟨hfix, hsub, -⟩ := hR.image_eq_fixedPointsOn
  rcases hM_sub with ⟨hM_conn, n, L, hSM⟩
  have hn_eq : Module.finrank ℂ E = n := by
    have h := L.toLinearEquiv.finrank_eq
    simpa [Module.finrank_fin_fun] using h
  let S : Set D := Subtype.val ⁻¹' (R '' D)
  have hS_closed : IsClosed S := by
    rw [show S = {x : D | R x.1 = x.1} by ext x; simp [S, hfix, x.2]]
    exact isClosed_eq (hR.1.continuousOn.comp_continuous continuous_subtype_val Subtype.prop)
      continuous_subtype_val
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
    obtain ⟨e, hxe, he⟩ := hSM.exists_isAnalyticChart (L x.1) (mem_image_of_mem L hx)
    have hnhds :=
      ((e.open_source.preimage L.continuous).preimage continuous_subtype_val).mem_nhds hxe
    filter_upwards [hnhds] with y hy
    have hLy : L y.1 ∈ L '' (R '' D) := (he.mem_iff hy).mpr fun i hi ↦ by
      exfalso; exact not_lt_of_ge (hn_eq ▸ hi) i.isLt
    rcases hLy with ⟨z, hz, hLz⟩
    change y.1 ∈ R '' D
    rwa [← L.injective hLz]
  obtain ⟨w₀, hw₀⟩ := hM_conn.nonempty
  have : PreconnectedSpace D := Subtype.preconnectedSpace hD_conn.isPreconnected
  have hS_univ : S = univ :=
    (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨⟨w₀, hsub hw₀⟩, hw₀⟩)
  exact Subset.antisymm hsub fun y hy ↦ show (⟨y, hy⟩ : D) ∈ S from hS_univ ▸ mem_univ _

end ExtremalDimensions

end Papers.arxiv_2406_18396
