module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aykut Has, Beyhan Yılmaz, "On non-Newtonian
   Helices in Multiplicative Euclidean Space", arXiv:2403.11282 (v1),
   https://arxiv.org/abs/2403.11282. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.Lancret
public import Papers.arxiv_2403_11282.SphericalIndicatrices

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Multiplicative General, Slant, Clad, and g-Clad Helices in $\mathbb{E}_*^3$

Formalizes Section 4.2 (Definitions 4.1–4.4, Theorems 4.11, 4.13, 4.15, 4.16, and Conclusion 1)
of Has & Yılmaz, *On non-Newtonian Helices in Multiplicative Euclidean Space*, `arXiv:2403.11282v1`.

## Main declarations

- `Papers.arxiv_2403_11282.IsMulGeneralHelix`,
  `Papers.arxiv_2403_11282.isMulGeneralHelix_iff_ratio_const`: multiplicative general helices
  (Definition 4.1) and Lancret's characterization $\tau /_* \kappa = c$ (Theorem 4.11).
- `Papers.arxiv_2403_11282.IsMulSlantHelix`,
  `Papers.arxiv_2403_11282.isMulSlantHelix_iff_mulSlantRatio_const`,
  `Papers.arxiv_2403_11282.mulSlantHelix_axis_decomposition`: multiplicative slant helices
  (Definition 4.2), characterization $\sigma(s) = \text{const}$ (Theorem 4.13, Eq. (12)), and
  axis decomposition (Eq. (18)).
- `Papers.arxiv_2403_11282.IsMulCladHelix`,
  `Papers.arxiv_2403_11282.isMulCladHelix_iff_mulCladRatio_const`: multiplicative clad helices
  (Definition 4.3) and characterization $\Gamma(s) = \text{const}$ (Theorem 4.15).
- `Papers.arxiv_2403_11282.IsMulGCladHelix`: multiplicative g-clad helices (Definition 4.4);
  see `GCladAndHierarchy.lean` for Theorem 4.16 and Conclusion 1.

## Formalization Notes

See `README.md#formalization-notes` for source notes on Theorem 4.15 (omitted $1/2$ exponent in
$\Gamma$), the proof of Theorem 4.13, and Examples 4.12, 4.14, and 4.17.
-/

public section

open Filter Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2403_11282

open RStar

section Definitions

/-- Definition 4.1: A multiplicative curve $\mathbf{x} : I \subset \mathbb{R}_* \to \mathbb{E}_*^3$
is a *multiplicative general helix* if its multiplicative tangent vector field makes a constant
multiplicative angle (equivalently, constant multiplicative inner product) with a fixed
multiplicative unit vector $\mathbf{v} \in \mathbb{E}_*^3$. -/
def IsMulGeneralHelix (x : RStar → EStar3) (I : Set RStar) : Prop :=
  ∃ v : EStar3, IsUnitStar v ∧ ∃ c : RStar, ∀ s ∈ I, innerStar (mulTangent x s) v = c

/-- Definition 4.2: A multiplicative curve $\mathbf{x} : I \subset \mathbb{R}_* \to \mathbb{E}_*^3$
is a *multiplicative slant helix* if its multiplicative principal normal vector field makes a
constant multiplicative angle (equivalently, constant multiplicative inner product) with a fixed
multiplicative unit vector $\mathbf{v} \in \mathbb{E}_*^3$. -/
def IsMulSlantHelix (x : RStar → EStar3) (I : Set RStar) : Prop :=
  ∃ v : EStar3, IsUnitStar v ∧ ∃ c : RStar, ∀ s ∈ I, innerStar (mulNormal x s) v = c

theorem isMulGeneralHelix_iff (x : RStar → EStar3) (I : Set RStar) :
    IsMulGeneralHelix x I ↔
      ∃ v : EStar3, IsUnitStar v ∧ ∃ c : RStar, ∀ s ∈ I, innerStar (mulTangent x s) v = c := by rfl

theorem isMulSlantHelix_iff (x : RStar → EStar3) (I : Set RStar) :
    IsMulSlantHelix x I ↔
      ∃ v : EStar3, IsUnitStar v ∧ ∃ c : RStar, ∀ s ∈ I, innerStar (mulNormal x s) v = c := by rfl

/-- Definition 4.3: A regular multiplicative curve $\mathbf{x}$ with
$\kappa \neq 0_*$ is a *multiplicative clad helix* if $\kappa(s) \neq 0_*$ on $I$ and its
multiplicative normal indicatrix $\mathbf{x}_n = \mathbf{n} : I \to \mathbb{S}_*^2$ is part of a
multiplicative general (cylindrical) helix on $\mathbb{S}_*^2$. -/
def IsMulCladHelix (x : RStar → EStar3) (I : Set RStar) : Prop :=
  (∀ s ∈ I, mulCurvature x s ≠ zeroStar) ∧
    ∃ v : EStar3, IsUnitStar v ∧ ∃ c : RStar,
      ∀ s ∈ I, innerStar (mulCurveTangent (normalIndicatrix x) s) v = c

theorem isMulCladHelix_iff (x : RStar → EStar3) (I : Set RStar) :
    IsMulCladHelix x I ↔
      (∀ s ∈ I, mulCurvature x s ≠ zeroStar) ∧
        ∃ v : EStar3, IsUnitStar v ∧ ∃ c : RStar,
          ∀ s ∈ I, innerStar (mulCurveTangent (normalIndicatrix x) s) v = c := by rfl

/-- Definition 4.4: A regular multiplicative curve $\mathbf{x}$ with
$\kappa \neq 0_*$ is a *multiplicative g-clad helix* if $\kappa(s) \neq 0_*$ on $I$ and its
multiplicative normal indicatrix $\mathbf{x}_n = \mathbf{n} : I \to \mathbb{S}_*^2$ is part of a
multiplicative slant helix on $\mathbb{S}_*^2$. -/
def IsMulGCladHelix (x : RStar → EStar3) (I : Set RStar) : Prop :=
  (∀ s ∈ I, mulCurvature x s ≠ zeroStar) ∧
    ∃ v : EStar3, IsUnitStar v ∧ ∃ c : RStar,
      ∀ s ∈ I, innerStar (mulCurveNormal (normalIndicatrix x) s) v = c

theorem isMulGCladHelix_iff (x : RStar → EStar3) (I : Set RStar) :
    IsMulGCladHelix x I ↔
      (∀ s ∈ I, mulCurvature x s ≠ zeroStar) ∧
        ∃ v : EStar3, IsUnitStar v ∧ ∃ c : RStar,
          ∀ s ∈ I, innerStar (mulCurveNormal (normalIndicatrix x) s) v = c := by rfl

theorem isMulGeneralHelix_iff_mulAngle_const {x : RStar → EStar3} {I : Set RStar}
    (hunit : IsUnitSpeedMulCurve x I) :
    IsMulGeneralHelix x I ↔
      ∃ v : EStar3, IsUnitStar v ∧ ∃ θ : RStar, ∀ s ∈ I, mulAngle (mulTangent x s) v = θ := by
  constructor
  · rintro ⟨v, hv, c, hc⟩
    exact ⟨v, hv, arccosStar c, fun s hs ↦ by rw [mulAngle_def, hc s hs]⟩
  · rintro ⟨v, hv, θ, hθ⟩
    refine ⟨v, hv, cosStar θ, fun s hs ↦ ?_⟩
    rw [← cosStar_mulAngle (mulTangent_isUnitStar hunit hs) hv, hθ s hs]

theorem isMulSlantHelix_iff_mulAngle_const {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 2)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ s ∈ I, mulCurvature x s ≠ zeroStar) :
    IsMulSlantHelix x I ↔
      ∃ v : EStar3, IsUnitStar v ∧ ∃ θ : RStar, ∀ s ∈ I, mulAngle (mulNormal x s) v = θ := by
  constructor
  · rintro ⟨v, hv, c, hc⟩
    exact ⟨v, hv, arccosStar c, fun s hs ↦ by rw [mulAngle_def, hc s hs]⟩
  · rintro ⟨v, hv, θ, hθ⟩
    refine ⟨v, hv, cosStar θ, fun s hs ↦ ?_⟩
    rw [← cosStar_mulAngle (mulNormal_isUnitStar hopen hsmooth hunit hs (hκ s hs)) hv, hθ s hs]

end Definitions

section Helpers

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma mulConst_iff_logPullback_const {g : RStar → RStar} {I : Set RStar} :
    (∃ c : RStar, ∀ s ∈ I, g s = c) ↔ ∃ r : ℝ, ∀ t ∈ logStar '' I, logPullback g t = r := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨logStar c, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [logPullback_logStar, hc s hs]
  · rintro ⟨r, hr⟩
    refine ⟨ofReal r, fun s hs ↦ ?_⟩
    apply logStar_injective
    rw [logStar_ofReal, ← logPullback_logStar, hr (logStar s) ⟨s, hs, rfl⟩]

private lemma apply_eq_of_hasDerivAt_zero_preconnected {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {U : Set ℝ} (hU : IsOpen U) (hconn : IsPreconnected U) {f : ℝ → G}
    (hf : ∀ s ∈ U, HasDerivAt f 0 s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U) :
    f t₁ = f t₂ := by
  refine hconn.ordConnected.convex.is_const_of_fderivWithin_eq_zero
    (fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen hU ht]
  ext
  simp [(hf t ht).deriv]

private lemma isGeneralizedHelixOn_iff_torsion_div_curvature_const {γ : ℝ → ℝ³} {U : Set ℝ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hγ : ContDiffOn ℝ 3 γ U)
    (hκ : ∀ t ∈ U, 0 < InnerProductGeometry.frenetCurvature γ t) :
    InnerProductGeometry.IsGeneralizedHelixOn γ U ↔
      ∃ r : ℝ, ∀ t ∈ U,
        InnerProductGeometry.frenetTorsion γ t / InnerProductGeometry.frenetCurvature γ t = r := by
  rw [InnerProductGeometry.isGeneralizedHelixOn_def]
  rcases U.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · constructor
    · intro _; exact ⟨0, fun _ h ↦ h.elim⟩
    · intro _
      refine ⟨toLp 2 ![1, 0, 0], ?_, 0, fun _ h ↦ h.elim⟩
      simp [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
  · refine ⟨fun ⟨u, hu1, c, hc⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
    · have hNu : ∀ s ∈ U, ⟪InnerProductGeometry.principalNormal γ s, u⟫ = 0 := fun s hs ↦ by
        obtain ⟨hregs, _⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hκ s hs)
        have hTs := InnerProductGeometry.hasDerivAt_curveTangent
          ((hγ.contDiffAt (hU.mem_nhds hs)).of_le (by norm_num)) hregs
        have hin : HasDerivAt (fun q ↦ ⟪InnerProductGeometry.curveTangent γ q, u⟫)
            ((‖deriv γ s‖ * InnerProductGeometry.frenetCurvature γ s) *
              ⟪InnerProductGeometry.principalNormal γ s, u⟫) s := by
          simpa [real_inner_smul_left] using hTs.inner ℝ (hasDerivAt_const s u)
        have h0 := hin.unique ((hasDerivAt_const s c).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU.mem_nhds hs) hc))
        exact (mul_eq_zero.mp h0).resolve_left
          (mul_pos (norm_pos_iff.mpr hregs) (hκ s hs)).ne'
      have hBu_has : ∀ s ∈ U,
          HasDerivAt (fun q ↦ ⟪InnerProductGeometry.curveBinormal γ q, u⟫) 0 s := fun s hs ↦ by
        obtain ⟨hregs, haccs⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hκ s hs)
        have hBs := InnerProductGeometry.hasDerivAt_curveBinormal
          (hγ.contDiffAt (hU.mem_nhds hs)) hregs haccs
        simpa [real_inner_smul_left, hNu s hs] using hBs.inner ℝ (hasDerivAt_const s u)
      let d : ℝ := ⟪InnerProductGeometry.curveBinormal γ t₀, u⟫
      have hBu_const : ∀ s ∈ U, ⟪InnerProductGeometry.curveBinormal γ s, u⟫ = d := fun s hs ↦
        apply_eq_of_hasDerivAt_zero_preconnected hU hconn hBu_has hs ht₀
      have hrel : ∀ s ∈ U,
          InnerProductGeometry.frenetTorsion γ s * d =
            c * InnerProductGeometry.frenetCurvature γ s := fun s hs ↦ by
        obtain ⟨hregs, haccs⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hκ s hs)
        have hNs := InnerProductGeometry.hasDerivAt_principalNormal
          (hγ.contDiffAt (hU.mem_nhds hs)) hregs haccs
        have hin : HasDerivAt (fun q ↦ ⟪InnerProductGeometry.principalNormal γ q, u⟫)
            (-(‖deriv γ s‖ * InnerProductGeometry.frenetCurvature γ s) *
                ⟪InnerProductGeometry.curveTangent γ s, u⟫ +
              (‖deriv γ s‖ * InnerProductGeometry.frenetTorsion γ s) *
                ⟪InnerProductGeometry.curveBinormal γ s, u⟫) s := by
          simpa [inner_add_left, real_inner_smul_left] using hNs.inner ℝ (hasDerivAt_const s u)
        have h0 := hin.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU.mem_nhds hs) hNu))
        rw [hc s hs, hBu_const s hs] at h0
        have hfactor : ‖deriv γ s‖ *
            (InnerProductGeometry.frenetTorsion γ s * d -
              c * InnerProductGeometry.frenetCurvature γ s) = 0 := by linarith
        linarith [(mul_eq_zero.mp hfactor).resolve_left (norm_ne_zero_iff.mpr hregs)]
      have hd_ne : d ≠ 0 := fun hd0 ↦ by
        have hc0 : c = 0 := by
          have h0 := hrel t₀ ht₀; rw [hd0, mul_zero] at h0
          exact (mul_eq_zero.mp h0.symm).resolve_right (hκ t₀ ht₀).ne'
        obtain ⟨hreg₀, hacc₀⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hκ t₀ ht₀)
        have hb := ((TauCeti.cross_orthonormal (InnerProductGeometry.norm_curveTangent hreg₀)
          (InnerProductGeometry.norm_principalNormal hacc₀)
          (InnerProductGeometry.inner_curveTangent_principalNormal γ t₀)).2.2.2 u).mp
          ((hc t₀ ht₀).trans hc0)
        have hu0 : u = 0 := by
          simpa [← InnerProductGeometry.curveBinormal_def, hNu t₀ ht₀,
            show ⟪InnerProductGeometry.curveBinormal γ t₀, u⟫ = 0 from hd0] using hb
        rw [hu0, norm_zero] at hu1; norm_num at hu1
      refine ⟨c / d, fun t ht ↦ ?_⟩
      have hκt : InnerProductGeometry.frenetCurvature γ t ≠ 0 := (hκ t ht).ne'
      have ht_rel := hrel t ht
      field_simp [hκt, hd_ne]; linarith
    · let α : ℝ := (Real.sqrt (1 + r ^ 2))⁻¹
      have h1r : 0 < 1 + r ^ 2 := by positivity
      let V : ℝ → ℝ³ := fun s ↦
        (α * r) • InnerProductGeometry.curveTangent γ s +
          α • InnerProductGeometry.curveBinormal γ s
      have hV_has : ∀ s ∈ U, HasDerivAt V 0 s := fun s hs ↦ by
        obtain ⟨hregs, haccs⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hκ s hs)
        have hγs := hγ.contDiffAt (hU.mem_nhds hs)
        have hTs := (InnerProductGeometry.hasDerivAt_curveTangent
          (hγs.of_le (by norm_num)) hregs).const_smul (α * r)
        have hBs := (InnerProductGeometry.hasDerivAt_curveBinormal hγs hregs haccs).const_smul α
        refine (hTs.add hBs).congr_deriv ?_
        rw [smul_smul, smul_smul, ← add_smul,
          (div_eq_iff (hκ s hs).ne').mp (hr s hs)]
        have hcoeff : α * r * (‖deriv γ s‖ * InnerProductGeometry.frenetCurvature γ s) +
            α * -(‖deriv γ s‖ * (r * InnerProductGeometry.frenetCurvature γ s)) = 0 := by
          ring
        rw [hcoeff, zero_smul]
      have hV_const : ∀ s ∈ U, V s = V t₀ := fun s hs ↦
        apply_eq_of_hasDerivAt_zero_preconnected hU hconn hV_has hs ht₀
      obtain ⟨hreg₀, hacc₀⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hκ t₀ ht₀)
      have hV_norm : ‖V t₀‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [one_pow, ← real_inner_self_eq_norm_sq]
        simp only [V, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, InnerProductGeometry.inner_curveTangent_curveBinormal,
          InnerProductGeometry.inner_curveBinormal_curveTangent]
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          InnerProductGeometry.norm_curveTangent hreg₀,
          InnerProductGeometry.norm_curveBinormal hreg₀ hacc₀]
        have hα2 : α ^ 2 * (1 + r ^ 2) = 1 := by
          dsimp [α]; rw [inv_pow, Real.sq_sqrt h1r.le, inv_mul_cancel₀ h1r.ne']
        linarith
      refine ⟨V t₀, hV_norm, α * r, fun t ht ↦ ?_⟩
      obtain ⟨hregt, _⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hκ t ht)
      rw [← hV_const t ht]
      simp only [V, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        InnerProductGeometry.norm_curveTangent hregt,
        InnerProductGeometry.inner_curveTangent_curveBinormal]
      ring

private lemma isGeneralizedHelixOn_of_toEuclidean_eq {v₀ : RStar → EStar3} {η : ℝ → ℝ³}
    {I : Set RStar}
    (hv₀ : ∀ s ∈ I, toEuclidean (v₀ s) = InnerProductGeometry.curveTangent η (logStar s)) :
    (∃ v : EStar3, IsUnitStar v ∧ ∃ c : RStar, ∀ s ∈ I, innerStar (v₀ s) v = c) ↔
      InnerProductGeometry.IsGeneralizedHelixOn η (logStar '' I) := by
  rw [InnerProductGeometry.isGeneralizedHelixOn_def]
  constructor
  · rintro ⟨v, hv, c, hc⟩
    refine ⟨toEuclidean v, (isUnitStar_iff_norm_toEuclidean v).mp hv, logStar c, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [← hv₀ s hs, ← logStar_innerStar_eq_inner, hc s hs]
  · rintro ⟨u, hu, r, hr⟩
    refine ⟨toEuclidean.symm u, ?_, ofReal r, fun s hs ↦ ?_⟩
    · rw [isUnitStar_iff_norm_toEuclidean, toEuclidean.apply_symm_apply]; exact hu
    · apply logStar_injective
      rw [logStar_innerStar_eq_inner, hv₀ s hs, toEuclidean.apply_symm_apply, logStar_ofReal]
      exact hr (logStar s) ⟨s, hs, rfl⟩

/-- Smoothness of the Euclidean Frenet frame and curvature-torsion ratio for any regular $C^n$
curve $\eta$ ($n \ge 3$) with strictly positive curvature on an open set $U$. -/
private lemma frenet_invariants_contDiffOn {n : ℕ} (hn : 3 ≤ n) {U : Set ℝ} (hU : IsOpen U)
    {η : ℝ → ℝ³} (hη : ContDiffOn ℝ n η U)
    (hκ : ∀ q ∈ U, 0 < InnerProductGeometry.frenetCurvature η q) :
    ContDiffOn ℝ (n - 1 : ℕ) (InnerProductGeometry.curveTangent η) U ∧
    ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.principalNormal η) U ∧
    ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.curveBinormal η) U ∧
    ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.frenetCurvature η) U ∧
    ContDiffOn ℝ (n - 3 : ℕ) (InnerProductGeometry.frenetTorsion η) U ∧
    ContDiffOn ℝ (n - 3 : ℕ)
      (fun q ↦ InnerProductGeometry.frenetTorsion η q /
        InnerProductGeometry.frenetCurvature η q) U := by
  have hd1 : ContDiffOn ℝ (n - 1 : ℕ) (deriv η) U :=
    hη.deriv_of_isOpen hU (by exact_mod_cast (show n - 1 + 1 ≤ n by omega))
  have hd2 : ContDiffOn ℝ (n - 2 : ℕ) (deriv (deriv η)) U :=
    hd1.deriv_of_isOpen hU (by exact_mod_cast (show n - 2 + 1 ≤ n - 1 by omega))
  have hreg : ∀ q ∈ U, deriv η q ≠ 0 := fun q hq ↦
    (InnerProductGeometry.frenetCurvature_pos_iff.mp (hκ q hq)).1
  have hacc : ∀ q ∈ U, InnerProductGeometry.curveNormalAccel η q ≠ 0 := fun q hq ↦
    (InnerProductGeometry.frenetCurvature_pos_iff.mp (hκ q hq)).2
  have hnorm_cd : ContDiffOn ℝ (n - 1 : ℕ) (fun q ↦ ‖deriv η q‖) U :=
    ContDiffOn.norm ℝ hd1 hreg
  have hT_cd : ContDiffOn ℝ (n - 1 : ℕ) (InnerProductGeometry.curveTangent η) U :=
    ((hnorm_cd.inv fun q hq ↦ norm_ne_zero_iff.mpr (hreg q hq)).smul hd1).congr fun q _ ↦ by
      rw [InnerProductGeometry.curveTangent_def]; rfl
  have hacc_cd : ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.curveNormalAccel η) U := by
    refine (hd2.sub ((((hnorm_cd.of_le (by exact_mod_cast (show n - 2 ≤ n - 1 by omega))).pow 2).inv
      fun q hq ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hreg q hq))).mul
      (ContDiffOn.inner ℝ hd2 (hd1.of_le (by exact_mod_cast (show n - 2 ≤ n - 1 by omega)))) |>.smul
      (hd1.of_le (by exact_mod_cast (show n - 2 ≤ n - 1 by omega))))).congr fun q _ ↦ ?_
    simp only [InnerProductGeometry.curveNormalAccel_def, Pi.inv_apply, smul_smul]; rfl
  have hk_cd : ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.frenetCurvature η) U := by
    refine ((ContDiffOn.norm ℝ hacc_cd hacc).div
      ((hnorm_cd.of_le (by exact_mod_cast (show n - 2 ≤ n - 1 by omega))).pow 2)
      fun q hq ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hreg q hq))).congr fun q _ ↦ ?_
    simp only [InnerProductGeometry.frenetCurvature_def, Pi.div_apply, div_eq_inv_mul]
  have hN_cd : ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.principalNormal η) U := by
    refine ((hk_cd.inv fun q hq ↦ (hκ q hq).ne').smul
      ((((hnorm_cd.of_le (by exact_mod_cast (show n - 2 ≤ n - 1 by omega))).pow 2).inv
        fun q hq ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hreg q hq))).smul hacc_cd)).congr
      fun q hq ↦ ?_
    simp only [InnerProductGeometry.principalNormal_def, smul_smul]
    congr 1
    simp only [InnerProductGeometry.frenetCurvature_def, Pi.mul_apply, Pi.inv_apply]
    field_simp [norm_ne_zero_iff.mpr (hacc q hq), norm_ne_zero_iff.mpr (hreg q hq)]
  have hB_cd : ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.curveBinormal η) U := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
    have hTc : ∀ i : Fin 3, ContDiffOn ℝ (n - 2 : ℕ)
        (fun q ↦ (InnerProductGeometry.curveTangent η q).ofLp i) U :=
      contDiffOn_pi.mp (e.contDiff.comp_contDiffOn
        (hT_cd.of_le (by exact_mod_cast (show n - 2 ≤ n - 1 by omega))))
    have hNc : ∀ i : Fin 3, ContDiffOn ℝ (n - 2 : ℕ)
        (fun q ↦ (InnerProductGeometry.principalNormal η q).ofLp i) U :=
      contDiffOn_pi.mp (e.contDiff.comp_contDiffOn hN_cd)
    have hpi : ContDiffOn ℝ (n - 2 : ℕ)
        (fun q ↦ ofLp (InnerProductGeometry.curveTangent η q) ⨯₃
          ofLp (InnerProductGeometry.principalNormal η q)) U := by
      rw [contDiffOn_pi]; intro i; fin_cases i
      · exact ((hTc 1).mul (hNc 2)).sub ((hTc 2).mul (hNc 1))
      · exact ((hTc 2).mul (hNc 0)).sub ((hTc 0).mul (hNc 2))
      · exact ((hTc 0).mul (hNc 1)).sub ((hTc 1).mul (hNc 0))
    have heq : (e.symm ∘ fun q ↦ ofLp (InnerProductGeometry.curveTangent η q) ⨯₃
        ofLp (InnerProductGeometry.principalNormal η q)) =
        InnerProductGeometry.curveBinormal η := by
      ext q; rw [Function.comp_apply, InnerProductGeometry.curveBinormal_def]; rfl
    rw [← heq]; exact e.symm.contDiff.comp_contDiffOn hpi
  have hdB : ContDiffOn ℝ (n - 3 : ℕ) (deriv (InnerProductGeometry.curveBinormal η)) U :=
    hB_cd.deriv_of_isOpen hU (by exact_mod_cast (show n - 3 + 1 ≤ n - 2 by omega))
  have hτ_cd : ContDiffOn ℝ (n - 3 : ℕ) (InnerProductGeometry.frenetTorsion η) U := by
    refine (((hnorm_cd.of_le (by exact_mod_cast (show n - 3 ≤ n - 1 by omega))).inv
      fun q hq ↦ norm_ne_zero_iff.mpr (hreg q hq)) |>.mul
      (ContDiffOn.inner ℝ hdB
        (hN_cd.of_le (by exact_mod_cast (show n - 3 ≤ n - 2 by omega))))).neg.congr fun q _ ↦ ?_
    simp only [InnerProductGeometry.frenetTorsion_def, Pi.inv_apply]; ring
  exact ⟨hT_cd, hN_cd, hB_cd, hk_cd, hτ_cd,
    hτ_cd.div (hk_cd.of_le (by exact_mod_cast (show n - 3 ≤ n - 2 by omega)))
      fun q hq ↦ (hκ q hq).ne'⟩

private lemma tangentIndicatrix_logCurve_smooth {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 4)
    (hunit : IsUnitSpeedMulCurve x I) :
    ContDiffOn ℝ 3 (logCurve (tangentIndicatrix x)) (logStar '' I) := by
  have hsm1 : IsMulSmoothOn x I 1 := hsmooth.of_le (by norm_num)
  have hγ : ContDiffOn ℝ 4 (logCurve x) (logStar '' I) := (isMulSmoothOn_iff x I 4).mp hsmooth
  have hcd1 : ContDiffOn ℝ 1 (logCurve x) (logStar '' I) := (isMulSmoothOn_iff x I 1).mp hsm1
  have hdiff1 : ∀ r ∈ I, DifferentiableAt ℝ (logCurve x) (logStar r) := fun r hr ↦
    (hcd1.differentiableOn one_ne_zero (logStar r) ⟨r, hr, rfl⟩).differentiableAt
      (hopen.mem_nhds ⟨r, hr, rfl⟩)
  have hγ_unit := (isUnitSpeedMulCurve_iff_logCurve hdiff1).mp hunit
  refine (hγ.deriv_of_isOpen hopen (by norm_num)).congr ?_
  rintro _ ⟨s, hs, rfl⟩
  rw [logCurve_logStar, tangentIndicatrix_apply,
    mulTangent_eq_mulCurveTangent hsm1 hopen hunit hs, toEuclidean_mulCurveTangent,
    InnerProductGeometry.curveTangent_def, hγ_unit (logStar s) ⟨s, hs, rfl⟩, inv_one, one_smul]

private lemma frenetCurvature_logCurve_pos {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsm2 : IsMulSmoothOn x I 2)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ s ∈ I, mulCurvature x s ≠ zeroStar) :
    ∀ q ∈ logStar '' I, 0 < InnerProductGeometry.frenetCurvature (logCurve x) q := by
  rintro _ ⟨r, hr, rfl⟩
  have hne : InnerProductGeometry.frenetCurvature (logCurve x) (logStar r) ≠ 0 := fun h0 ↦ by
    apply hκ r hr
    rw [mulCurvature_eq_mulCurveCurvature hopen hsm2 hunit hr]
    apply logStar_injective; rw [logStar_mulCurveCurvature, h0, logStar_zeroStar]
  exact lt_of_le_of_ne (InnerProductGeometry.frenetCurvature_nonneg _ _) hne.symm

private lemma normalIndicatrix_logCurve_smooth {n : ℕ} (hn : 3 ≤ n) {x : RStar → EStar3}
    {I : Set RStar} (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I n)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ s ∈ I, mulCurvature x s ≠ zeroStar) :
    ContDiffOn ℝ (n - 2 : ℕ) (logCurve (normalIndicatrix x)) (logStar '' I) := by
  have hsm2 : IsMulSmoothOn x I 2 := hsmooth.of_le (by exact_mod_cast (show 2 ≤ n by omega))
  have hγ : ContDiffOn ℝ n (logCurve x) (logStar '' I) := (isMulSmoothOn_iff x I n).mp hsmooth
  obtain ⟨_, hN_cd, _, _, _, _⟩ := frenet_invariants_contDiffOn hn hopen hγ
    (frenetCurvature_logCurve_pos hopen hsm2 hunit hκ)
  refine hN_cd.congr ?_
  rintro _ ⟨r, hr, rfl⟩
  rw [logCurve_logStar, normalIndicatrix_apply,
    mulNormal_eq_mulCurveNormal hopen hsm2 hunit hr, toEuclidean_mulCurveNormal]

end Helpers

section GeneralHelix

/-- Theorem 4.11 (Multiplicative Lancret theorem): A multiplicative curve
$\mathbf{x} : I \subset \mathbb{R}_* \to \mathbb{E}_*^3$ with $\kappa \neq 0_*$ is a multiplicative
general helix if and only if the ratio $f(s) = \tau(s) /_* \kappa(s)$ is constant. -/
theorem isMulGeneralHelix_iff_ratio_const {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hconn : IsPreconnected (logStar '' I))
    (hsmooth : IsMulSmoothOn x I 3) (hunit : IsUnitSpeedMulCurve x I)
    (hκ : ∀ s ∈ I, mulCurvature x s ≠ zeroStar) :
    IsMulGeneralHelix x I ↔ ∃ c : RStar, ∀ s ∈ I, mulTorsionCurvatureRatio x s = c := by
  have hsm1 : IsMulSmoothOn x I 1 := hsmooth.of_le (by norm_num)
  have hsm2 : IsMulSmoothOn x I 2 := hsmooth.of_le (by norm_num)
  have hhel : IsMulGeneralHelix x I ↔
      InnerProductGeometry.IsGeneralizedHelixOn (logCurve x) (logStar '' I) :=
    isGeneralizedHelixOn_of_toEuclidean_eq fun s hs ↦ by
      rw [mulTangent_eq_mulCurveTangent hsm1 hopen hunit hs, toEuclidean_mulCurveTangent]
  rw [hhel]
  have hκ_pos : ∀ t ∈ logStar '' I, 0 < InnerProductGeometry.frenetCurvature (logCurve x) t :=
    fun t ht ↦ frenetCurvature_logCurve_pos hopen hsm2 hunit hκ t ht
  rw [isGeneralizedHelixOn_iff_torsion_div_curvature_const hopen hconn
      ((isMulSmoothOn_iff x I 3).mp hsmooth) hκ_pos,
    mulConst_iff_logPullback_const]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [logPullback_logStar, logStar_mulTorsionCurvatureRatio,
      mulTorsion_eq_mulCurveTorsion hopen hsmooth hunit hs (hκ s hs), logStar_mulCurveTorsion,
      mulCurvature_eq_mulCurveCurvature hopen hsm2 hunit hs, logStar_mulCurveCurvature]
    exact hr (logStar s) ⟨s, hs, rfl⟩
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have h1 := hr (logStar s) ⟨s, hs, rfl⟩
    rw [logPullback_logStar, logStar_mulTorsionCurvatureRatio,
      mulTorsion_eq_mulCurveTorsion hopen hsmooth hunit hs (hκ s hs), logStar_mulCurveTorsion,
      mulCurvature_eq_mulCurveCurvature hopen hsm2 hunit hs, logStar_mulCurveCurvature] at h1
    exact h1

/-- Reciprocal form of Theorem 4.11 matching the paper's display $\kappa /_* \tau = c$ when
$\tau \neq 0_*$. -/
theorem isMulGeneralHelix_iff_curvature_div_torsion_const {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hconn : IsPreconnected (logStar '' I))
    (hsmooth : IsMulSmoothOn x I 3) (hunit : IsUnitSpeedMulCurve x I)
    (hκ : ∀ s ∈ I, mulCurvature x s ≠ zeroStar)
    (hτ : ∀ s ∈ I, mulTorsion x s ≠ zeroStar) :
    IsMulGeneralHelix x I ↔
      ∃ c : RStar, c ≠ zeroStar ∧
        ∀ s ∈ I, divStar (mulCurvature x s) (mulTorsion x s) = c := by
  rw [isMulGeneralHelix_iff_ratio_const hopen hconn hsmooth hunit hκ]
  constructor
  · rintro ⟨c, hc⟩
    rcases I.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · refine ⟨oneStar, fun h ↦ ?_, fun _ h ↦ h.elim⟩
      have hlog := congrArg logStar h
      rw [logStar_oneStar, logStar_zeroStar] at hlog
      exact one_ne_zero hlog
    · have hc_ne : c ≠ zeroStar := by
        rw [← hc s₀ hs₀]
        intro h0
        have hlog := congrArg logStar h0
        rw [logStar_mulTorsionCurvatureRatio, logStar_zeroStar] at hlog
        rcases div_eq_zero_iff.mp hlog with hτ0 | hκ0
        · exact hτ s₀ hs₀ (logStar_eq_zero_iff.mp hτ0)
        · exact hκ s₀ hs₀ (logStar_eq_zero_iff.mp hκ0)
      refine ⟨invStar c, ?_, fun s hs ↦ ?_⟩
      · intro hinv
        have hlog := congrArg logStar hinv
        rw [logStar_invStar, logStar_zeroStar, inv_eq_zero] at hlog
        exact hc_ne (logStar_eq_zero_iff.mp hlog)
      · have hcs := congrArg logStar (hc s hs)
        rw [logStar_mulTorsionCurvatureRatio] at hcs
        apply logStar_injective
        rw [logStar_divStar, logStar_invStar, ← hcs, inv_div]
  · rintro ⟨c, _, hc⟩
    refine ⟨invStar c, fun s hs ↦ ?_⟩
    have hcs := congrArg logStar (hc s hs)
    rw [logStar_divStar] at hcs
    apply logStar_injective
    rw [logStar_mulTorsionCurvatureRatio, logStar_invStar, ← hcs, inv_div]

end GeneralHelix

section SlantHelix

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Theorem 4.13 (Eq. (12)): A multiplicative curve $\mathbf{x} : I \subset \mathbb{R}_* \to
\mathbb{E}_*^3$ with $\kappa \neq 0_*$ is a multiplicative slant helix if and only if
$\sigma(s) = [\kappa^{2*}(s) /_* (\kappa^{2*}(s) +_* \tau^{2*}(s))^{\frac{3}{2}*}] \cdot_*
(\tau(s) /_* \kappa(s))^*$ is constant. -/
theorem isMulSlantHelix_iff_mulSlantRatio_const {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hconn : IsPreconnected (logStar '' I))
    (hsmooth : IsMulSmoothOn x I 4) (hunit : IsUnitSpeedMulCurve x I)
    (hκ : ∀ s ∈ I, mulCurvature x s ≠ zeroStar) :
    IsMulSlantHelix x I ↔ ∃ c : RStar, ∀ s ∈ I, mulSlantRatio x s = c := by
  set η := logCurve (tangentIndicatrix x)
  have hsm3 : IsMulSmoothOn x I 3 := hsmooth.of_le (by norm_num)
  have hhel : IsMulSlantHelix x I ↔ InnerProductGeometry.IsGeneralizedHelixOn η (logStar '' I) :=
    isGeneralizedHelixOn_of_toEuclidean_eq fun s hs ↦ by
      rw [← (tangentIndicatrix_frenet_vectors hopen hsm3 hunit hκ hs).1,
        toEuclidean_mulCurveTangent]
  rw [hhel]
  have hη_cd : ContDiffOn ℝ 3 η (logStar '' I) :=
    tangentIndicatrix_logCurve_smooth hopen hsmooth hunit
  have hκ_pos : ∀ t ∈ logStar '' I, 0 < InnerProductGeometry.frenetCurvature η t := by
    rintro _ ⟨s, hs, rfl⟩
    have h1 := congrArg logStar (tangentIndicatrix_curvatures hopen hsmooth hunit hκ hs).1
    rw [logStar_mulCurveCurvature, logStar_rpowStar, logStar_addStar, logStar_oneStar,
      logStar_powStar, ← Real.sqrt_eq_rpow] at h1
    rw [h1]; exact Real.sqrt_pos.mpr (by positivity)
  rw [isGeneralizedHelixOn_iff_torsion_div_curvature_const hopen hconn hη_cd hκ_pos,
    mulConst_iff_logPullback_const]
  have hratio : ∀ s ∈ I,
      InnerProductGeometry.frenetTorsion η (logStar s) /
        InnerProductGeometry.frenetCurvature η (logStar s) = logStar (mulSlantRatio x s) := by
    intro s hs
    obtain ⟨hκt, hτt⟩ := tangentIndicatrix_curvatures hopen hsmooth hunit hκ hs
    have hκt' := congrArg logStar hκt
    have hτt' := congrArg logStar hτt
    rw [logStar_mulCurveCurvature, logStar_rpowStar, logStar_addStar, logStar_oneStar,
      logStar_powStar, ← Real.sqrt_eq_rpow] at hκt'
    rw [logStar_mulCurveTorsion, logStar_mulStar, logStar_rpowStar, logStar_addStar,
      logStar_oneStar, logStar_powStar, ← Real.sqrt_eq_rpow] at hτt'
    rw [hκt', hτt']
    have hs0 : Real.sqrt (1 + logStar (mulTorsionCurvatureRatio x s) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hs0]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [logPullback_logStar, ← hratio s hs]; exact hr (logStar s) ⟨s, hs, rfl⟩
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [hratio s hs, ← logPullback_logStar]; exact hr (logStar s) ⟨s, hs, rfl⟩

/-- Pointwise axis vector decomposition (corrected Eq. (18) in the proof of Theorem 4.13):
when the multiplicative principal normal $\mathbf{n}(s)$ of a unit-speed curve $\mathbf{x}$ makes
a constant multiplicative angle $\theta$ ($\langle \mathbf{n}(s), \mathbf{v} \rangle_* =
\cos_* \theta$) with a fixed multiplicative unit vector $\mathbf{v}$, the binormal component
$c(s) = \langle \mathbf{b}(s), \mathbf{v} \rangle_*$ satisfies
$\langle \mathbf{t}(s), \mathbf{v} \rangle_* = (c(s) \cdot_* \tau(s)) /_* \kappa(s)$,
$\mathbf{v} = ((c(s) \cdot_* \tau(s)) /_* \kappa(s)) \cdot_* \mathbf{t}(s) +_* \cos_* \theta
\cdot_* \mathbf{n}(s) +_* c(s) \cdot_* \mathbf{b}(s)$, and
$c(s)^{2*} = (\kappa(s)^{2*} /_* (\kappa(s)^{2*} +_* \tau(s)^{2*})) \cdot_* \sin_*^{2*} \theta$.
Note that $c(s)$ varies with $s$ whenever $\cos_* \theta \neq 0_*$ and $\tau(s) \neq 0_*$. -/
theorem mulSlantHelix_axis_decomposition {x : RStar → EStar3} {I : Set RStar} {θ : RStar}
    {v : EStar3} (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 3)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ s ∈ I, mulCurvature x s ≠ zeroStar)
    (hv : IsUnitStar v) (hangle : ∀ s ∈ I, innerStar (mulNormal x s) v = cosStar θ) :
    let c := fun s ↦ innerStar (mulBinormal x s) v
    ∀ s ∈ I,
      innerStar (mulTangent x s) v =
        divStar (mulStar (c s) (mulTorsion x s)) (mulCurvature x s) ∧
      v = vecAddStar
        (vecAddStar
          (smulStar (divStar (mulStar (c s) (mulTorsion x s)) (mulCurvature x s)) (mulTangent x s))
          (smulStar (cosStar θ) (mulNormal x s)))
        (smulStar (c s) (mulBinormal x s)) ∧
      powStar (c s) 2 =
        mulStar (divStar (powStar (mulCurvature x s) 2)
          (addStar (powStar (mulCurvature x s) 2) (powStar (mulTorsion x s) 2)))
          (powStar (sinStar θ) 2) := by
  intro c
  have hsm1 : IsMulSmoothOn x I 1 := hsmooth.of_le (by norm_num)
  have hsm2 : IsMulSmoothOn x I 2 := hsmooth.of_le (by norm_num)
  set U := logStar '' I
  set γ := logCurve x
  set u := toEuclidean v
  have hmemU : ∀ s ∈ I, logStar s ∈ U := fun s hs ↦ ⟨s, hs, rfl⟩
  have hγ : ContDiffOn ℝ 3 γ U := (isMulSmoothOn_iff x I 3).mp hsmooth
  have hγ_unit : ∀ t ∈ U, ‖deriv γ t‖ = 1 := by
    refine (isUnitSpeedMulCurve_iff_logCurve fun r hr ↦ ?_).mp hunit
    have hcd1 : ContDiffOn ℝ 1 γ U := (isMulSmoothOn_iff x I 1).mp hsm1
    exact (hcd1.differentiableOn one_ne_zero (logStar r) ⟨r, hr, rfl⟩).differentiableAt
      (hopen.mem_nhds ⟨r, hr, rfl⟩)
  have hk_pos : ∀ t ∈ U, 0 < InnerProductGeometry.frenetCurvature γ t := fun t ht ↦
    frenetCurvature_logCurve_pos hopen hsm2 hunit hκ t ht
  have hNu : ∀ t ∈ U, ⟪InnerProductGeometry.principalNormal γ t, u⟫ = Real.cos (logStar θ) := by
    rintro _ ⟨r, hr, rfl⟩
    have h1 := congrArg logStar (hangle r hr)
    rwa [logStar_innerStar_eq_inner, mulNormal_eq_mulCurveNormal hopen hsm2 hunit hr,
      toEuclidean_mulCurveNormal, logStar_cosStar] at h1
  have hT_eq : ∀ s ∈ I, innerStar (mulTangent x s) v =
      divStar (mulStar (c s) (mulTorsion x s)) (mulCurvature x s) := by
    intro s hs
    have ht : logStar s ∈ U := hmemU s hs
    obtain ⟨hreg, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hk_pos (logStar s) ht)
    have hN_at := InnerProductGeometry.hasDerivAt_principalNormal
      (hγ.contDiffAt (hopen.mem_nhds ht)) hreg hacc
    have hconst_d := ((hasDerivAt_const (logStar s) (Real.cos (logStar θ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds ht) hNu)).deriv
    have hN_d := (hN_at.inner ℝ (hasDerivAt_const (logStar s) u)).deriv
    rw [inner_zero_right, zero_add, hγ_unit (logStar s) ht, one_mul, one_mul, inner_add_left,
      neg_smul, inner_neg_left, real_inner_smul_left, real_inner_smul_left] at hN_d
    rw [hN_d] at hconst_d
    have hk_ne : InnerProductGeometry.frenetCurvature γ (logStar s) ≠ 0 :=
      (hk_pos (logStar s) ht).ne'
    have hBu : ⟪InnerProductGeometry.curveBinormal γ (logStar s), u⟫ = logStar (c s) := by
      dsimp only [c]
      rw [logStar_innerStar_eq_inner, mulBinormal_eq_mulCurveBinormal hopen hsm2 hunit hs,
        toEuclidean_mulCurveBinormal]
    apply logStar_injective
    rw [logStar_innerStar_eq_inner, mulTangent_eq_mulCurveTangent hsm1 hopen hunit hs,
      toEuclidean_mulCurveTangent, logStar_divStar, logStar_mulStar,
      mulTorsion_eq_mulCurveTorsion hopen hsmooth hunit hs (hκ s hs), logStar_mulCurveTorsion,
      mulCurvature_eq_mulCurveCurvature hopen hsm2 hunit hs, logStar_mulCurveCurvature, ← hBu]
    dsimp only [γ, u] at hconst_d hBu hk_ne ⊢
    field_simp [hk_ne]; linarith
  have hdecomp : ∀ s ∈ I, v = vecAddStar
      (vecAddStar
        (smulStar (divStar (mulStar (c s) (mulTorsion x s)) (mulCurvature x s)) (mulTangent x s))
        (smulStar (cosStar θ) (mulNormal x s)))
      (smulStar (c s) (mulBinormal x s)) := by
    intro s hs
    have ht : logStar s ∈ U := hmemU s hs
    obtain ⟨hreg, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hk_pos (logStar s) ht)
    have hT_n := InnerProductGeometry.norm_curveTangent hreg
    have hN_n := InnerProductGeometry.norm_principalNormal hacc
    have hB_n := InnerProductGeometry.norm_curveBinormal hreg hacc
    have hTN := InnerProductGeometry.inner_curveTangent_principalNormal γ (logStar s)
    have hTB := InnerProductGeometry.inner_curveTangent_curveBinormal γ (logStar s)
    have hNB := InnerProductGeometry.inner_principalNormal_curveBinormal γ (logStar s)
    have hNT : ⟪InnerProductGeometry.principalNormal γ (logStar s),
        InnerProductGeometry.curveTangent γ (logStar s)⟫ = 0 := by rw [real_inner_comm, hTN]
    have hBT : ⟪InnerProductGeometry.curveBinormal γ (logStar s),
        InnerProductGeometry.curveTangent γ (logStar s)⟫ = 0 := by rw [real_inner_comm, hTB]
    have hBN : ⟪InnerProductGeometry.curveBinormal γ (logStar s),
        InnerProductGeometry.principalNormal γ (logStar s)⟫ = 0 := by rw [real_inner_comm, hNB]
    let d : ℝ³ := u -
      (⟪InnerProductGeometry.curveTangent γ (logStar s), u⟫ •
        InnerProductGeometry.curveTangent γ (logStar s) +
      ⟪InnerProductGeometry.principalNormal γ (logStar s), u⟫ •
        InnerProductGeometry.principalNormal γ (logStar s) +
      ⟪InnerProductGeometry.curveBinormal γ (logStar s), u⟫ •
        InnerProductGeometry.curveBinormal γ (logStar s))
    have hdT : ⟪d, InnerProductGeometry.curveTangent γ (logStar s)⟫ = 0 := by
      dsimp only [d]; rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hT_n, hNT, hBT,
        real_inner_comm u (InnerProductGeometry.curveTangent γ (logStar s))]
      ring
    have hdN : ⟪d, InnerProductGeometry.principalNormal γ (logStar s)⟫ = 0 := by
      dsimp only [d]; rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hN_n, hTN, hBN,
        real_inner_comm u (InnerProductGeometry.principalNormal γ (logStar s))]
      ring
    have hdB : ⟪d, InnerProductGeometry.curveBinormal γ (logStar s)⟫ = 0 := by
      dsimp only [d]; rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hB_n, hTB, hNB,
        real_inner_comm u (InnerProductGeometry.curveBinormal γ (logStar s))]
      ring
    have hparseval :
        ⟪InnerProductGeometry.curveTangent γ (logStar s), u⟫ ^ 2 +
          ⟪InnerProductGeometry.principalNormal γ (logStar s), u⟫ ^ 2 +
          ⟪InnerProductGeometry.curveBinormal γ (logStar s), u⟫ ^ 2 = ⟪u, u⟫ := by
      have h1 : ⟪InnerProductGeometry.curveTangent γ (logStar s),
          InnerProductGeometry.curveTangent γ (logStar s)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hT_n, one_pow]
      have h2 : ⟪InnerProductGeometry.principalNormal γ (logStar s),
          InnerProductGeometry.principalNormal γ (logStar s)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hN_n, one_pow]
      have hBdef := InnerProductGeometry.curveBinormal_def γ (logStar s)
      have h3 := hTN
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, hBdef,
        crossProduct] at h1 h2 h3 ⊢
      simp only [dotProduct, Fin.sum_univ_three, LinearMap.mk₂_apply, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two] at h1 h2 h3 ⊢
      set T := InnerProductGeometry.curveTangent γ (logStar s)
      set N := InnerProductGeometry.principalNormal γ (logStar s)
      linear_combination
        ((N.ofLp 0 ^ 2 + N.ofLp 1 ^ 2 + N.ofLp 2 ^ 2) *
          (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2) -
          (N.ofLp 0 * u.ofLp 0 + N.ofLp 1 * u.ofLp 1 + N.ofLp 2 * u.ofLp 2) ^ 2) * h1 +
        ((u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2) -
          (T.ofLp 0 * u.ofLp 0 + T.ofLp 1 * u.ofLp 1 + T.ofLp 2 * u.ofLp 2) ^ 2) * h2 +
        (2 * (T.ofLp 0 * u.ofLp 0 + T.ofLp 1 * u.ofLp 1 + T.ofLp 2 * u.ofLp 2) *
          (N.ofLp 0 * u.ofLp 0 + N.ofLp 1 * u.ofLp 1 + N.ofLp 2 * u.ofLp 2) -
          (T.ofLp 0 * N.ofLp 0 + T.ofLp 1 * N.ofLp 1 + T.ofLp 2 * N.ofLp 2) *
            (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2)) * h3
    have hd_zero : d = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
      have hdu : ⟪d, u⟫ =
          ⟪u, u⟫ - (⟪InnerProductGeometry.curveTangent γ (logStar s), u⟫ ^ 2 +
            ⟪InnerProductGeometry.principalNormal γ (logStar s), u⟫ ^ 2 +
            ⟪InnerProductGeometry.curveBinormal γ (logStar s), u⟫ ^ 2) := by
        dsimp only [d]; rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_left]; ring
      conv_lhs => rhs; dsimp only [d]
      rw [inner_sub_right, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, hdT, hdN, hdB, hdu, hparseval]
      ring
    apply toEuclidean.injective
    change u = _
    rw [toEuclidean_vecAddStar, toEuclidean_vecAddStar, toEuclidean_smulStar, toEuclidean_smulStar,
      toEuclidean_smulStar, ← hT_eq s hs, ← hangle s hs,
      logStar_innerStar_eq_inner, logStar_innerStar_eq_inner, logStar_innerStar_eq_inner,
      mulTangent_eq_mulCurveTangent hsm1 hopen hunit hs,
      mulNormal_eq_mulCurveNormal hopen hsm2 hunit hs,
      mulBinormal_eq_mulCurveBinormal hopen hsm2 hunit hs,
      toEuclidean_mulCurveTangent, toEuclidean_mulCurveNormal, toEuclidean_mulCurveBinormal]
    exact sub_eq_zero.mp hd_zero
  intro s hs
  refine ⟨hT_eq s hs, hdecomp s hs, ?_⟩
  have ht : logStar s ∈ U := hmemU s hs
  obtain ⟨hreg, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hk_pos (logStar s) ht)
  have hT_n := InnerProductGeometry.norm_curveTangent hreg
  have hN_n := InnerProductGeometry.norm_principalNormal hacc
  have hB_n := InnerProductGeometry.norm_curveBinormal hreg hacc
  have hTN := InnerProductGeometry.inner_curveTangent_principalNormal γ (logStar s)
  have hTB := InnerProductGeometry.inner_curveTangent_curveBinormal γ (logStar s)
  have hNB := InnerProductGeometry.inner_principalNormal_curveBinormal γ (logStar s)
  have hNT : ⟪InnerProductGeometry.principalNormal γ (logStar s),
      InnerProductGeometry.curveTangent γ (logStar s)⟫ = 0 := by rw [real_inner_comm, hTN]
  have hBT : ⟪InnerProductGeometry.curveBinormal γ (logStar s),
      InnerProductGeometry.curveTangent γ (logStar s)⟫ = 0 := by rw [real_inner_comm, hTB]
  have hBN : ⟪InnerProductGeometry.curveBinormal γ (logStar s),
      InnerProductGeometry.principalNormal γ (logStar s)⟫ = 0 := by rw [real_inner_comm, hNB]
  dsimp only [γ] at hT_n hN_n hB_n hTN hTB hNB hNT hBT hBN
  have hnorm1 : ‖toEuclidean v‖ ^ 2 = 1 := by
    rw [(isUnitStar_iff_norm_toEuclidean v).mp hv, one_pow]
  nth_rw 1 [hdecomp s hs] at hnorm1
  simp only [toEuclidean_vecAddStar, toEuclidean_smulStar,
    mulTangent_eq_mulCurveTangent hsm1 hopen hunit hs,
    mulNormal_eq_mulCurveNormal hopen hsm2 hunit hs,
    mulBinormal_eq_mulCurveBinormal hopen hsm2 hunit hs,
    toEuclidean_mulCurveTangent, toEuclidean_mulCurveNormal, toEuclidean_mulCurveBinormal,
    ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hTN, hTB, hNT, hNB, hBT, hBN] at hnorm1
  simp only [real_inner_self_eq_norm_sq, hT_n, hN_n, hB_n] at hnorm1
  apply logStar_injective
  rw [logStar_divStar, logStar_mulStar, logStar_cosStar] at hnorm1
  rw [logStar_powStar, logStar_mulStar, logStar_divStar, logStar_addStar,
    logStar_powStar, logStar_powStar, logStar_powStar, logStar_sinStar]
  have hk0 : logStar (mulCurvature x s) ≠ 0 := fun h ↦ hκ s hs (logStar_eq_zero_iff.mp h)
  have hsum0 : logStar (mulCurvature x s) ^ 2 + logStar (mulTorsion x s) ^ 2 ≠ 0 := by positivity
  rw [Real.sin_sq (logStar θ)]
  field_simp [hk0, hsum0] at hnorm1 ⊢
  linarith

end SlantHelix

section CladAndGCladHelix

/-- Theorem 4.15: A multiplicative naturally parametrized curve
$\mathbf{x} : I \subset \mathbb{R}_* \to \mathbb{E}_*^3$ with $\kappa \neq 0_*$ is a
multiplicative clad helix if and only if
$\Gamma(s) = \sigma^*(s) /_* (\kappa(s) \cdot_* (e +_* f^{2*}(s))^{\frac{1}{2}*} \cdot_*
(e +_* \sigma^{2*}(s))^{\frac{3}{2}*})$ is constant. -/
theorem isMulCladHelix_iff_mulCladRatio_const {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hconn : IsPreconnected (logStar '' I))
    (hsmooth : IsMulSmoothOn x I 5) (hunit : IsUnitSpeedMulCurve x I)
    (hκ : ∀ s ∈ I, mulCurvature x s ≠ zeroStar) :
    IsMulCladHelix x I ↔ ∃ c : RStar, ∀ s ∈ I, mulCladRatio x s = c := by
  set η := logCurve (normalIndicatrix x)
  have hhel : IsMulCladHelix x I ↔ InnerProductGeometry.IsGeneralizedHelixOn η (logStar '' I) := by
    rw [isMulCladHelix_iff, and_iff_right hκ]
    exact isGeneralizedHelixOn_of_toEuclidean_eq fun s _ ↦ toEuclidean_mulCurveTangent _ _
  rw [hhel]
  have hη_cd : ContDiffOn ℝ 3 η (logStar '' I) :=
    normalIndicatrix_logCurve_smooth (by norm_num : 3 ≤ 5) hopen hsmooth hunit hκ
  have hκ_pos : ∀ t ∈ logStar '' I, 0 < InnerProductGeometry.frenetCurvature η t := by
    rintro _ ⟨s, hs, rfl⟩
    have h1 := congrArg logStar (normalIndicatrix_curvatures hopen hsmooth hunit hκ hs).1
    rw [logStar_mulCurveCurvature, logStar_rpowStar, logStar_addStar, logStar_oneStar,
      logStar_powStar, ← Real.sqrt_eq_rpow] at h1
    rw [h1]; exact Real.sqrt_pos.mpr (by positivity)
  rw [isGeneralizedHelixOn_iff_torsion_div_curvature_const hopen hconn hη_cd hκ_pos,
    mulConst_iff_logPullback_const]
  have hratio : ∀ s ∈ I,
      InnerProductGeometry.frenetTorsion η (logStar s) /
        InnerProductGeometry.frenetCurvature η (logStar s) = logStar (mulCladRatio x s) := by
    intro s hs
    have h1 := congrArg logStar (normalIndicatrix_curvatures hopen hsmooth hunit hκ hs).2.2
    rwa [logStar_divStar, logStar_mulCurveTorsion, logStar_mulCurveCurvature] at h1
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [logPullback_logStar, ← hratio s hs]; exact hr (logStar s) ⟨s, hs, rfl⟩
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [hratio s hs, ← logPullback_logStar]; exact hr (logStar s) ⟨s, hs, rfl⟩

/-- Differentiability of $f(s) = \tau(s) /_* \kappa(s)$ for a $C_*^4$ unit-speed curve with
$\kappa \neq 0_*$. -/
theorem mulDifferentiableAt_mulTorsionCurvatureRatio {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 4)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ s ∈ I, mulCurvature x s ≠ zeroStar)
    {s : RStar} (hs : s ∈ I) :
    MulDifferentiableAt (mulTorsionCurvatureRatio x) s := by
  have hsm2 : IsMulSmoothOn x I 2 := hsmooth.of_le (by norm_num)
  have hsm3 : IsMulSmoothOn x I 3 := hsmooth.of_le (by norm_num)
  have hγ : ContDiffOn ℝ 4 (logCurve x) (logStar '' I) := (isMulSmoothOn_iff x I 4).mp hsmooth
  obtain ⟨_, _, _, _, _, hg_cd⟩ := frenet_invariants_contDiffOn (by norm_num : 3 ≤ 4) hopen hγ
    (frenetCurvature_logCurve_pos hopen hsm2 hunit hκ)
  have hev : logPullback (mulTorsionCurvatureRatio x) =ᶠ[nhds (logStar s)]
      fun q ↦ InnerProductGeometry.frenetTorsion (logCurve x) q /
        InnerProductGeometry.frenetCurvature (logCurve x) q := by
    filter_upwards [hopen.mem_nhds ⟨s, hs, rfl⟩] with q hq
    rcases hq with ⟨r, hr, rfl⟩
    rw [logPullback_logStar, logStar_mulTorsionCurvatureRatio,
      mulTorsion_eq_mulCurveTorsion hopen hsm3 hunit hr (hκ r hr), logStar_mulCurveTorsion,
      mulCurvature_eq_mulCurveCurvature hopen hsm2 hunit hr, logStar_mulCurveCurvature]
  rw [mulDifferentiableAt_iff]
  exact ((hg_cd.differentiableOn one_ne_zero (logStar s) ⟨s, hs, rfl⟩).differentiableAt
    (hopen.mem_nhds ⟨s, hs, rfl⟩)).congr_of_eventuallyEq hev

/-- Differentiability of $\sigma(s)$ for a $C_*^5$ unit-speed curve with $\kappa \neq 0_*$. -/
theorem mulDifferentiableAt_mulSlantRatio {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 5)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ s ∈ I, mulCurvature x s ≠ zeroStar)
    {s : RStar} (hs : s ∈ I) :
    MulDifferentiableAt (mulSlantRatio x) s := by
  have hsm4 : IsMulSmoothOn x I 4 := hsmooth.of_le (by norm_num)
  have hsm2 : IsMulSmoothOn x I 2 := hsmooth.of_le (by norm_num)
  have hsm3 : IsMulSmoothOn x I 3 := hsmooth.of_le (by norm_num)
  have hγ : ContDiffOn ℝ 5 (logCurve x) (logStar '' I) := (isMulSmoothOn_iff x I 5).mp hsmooth
  have hκ_pos := frenetCurvature_logCurve_pos hopen hsm2 hunit hκ
  obtain ⟨_, _, _, hk_cd, _, hf_cd⟩ := frenet_invariants_contDiffOn (by norm_num : 3 ≤ 5) hopen hγ
    hκ_pos
  set f₀ : ℝ → ℝ := fun q ↦ InnerProductGeometry.frenetTorsion (logCurve x) q /
    InnerProductGeometry.frenetCurvature (logCurve x) q
  have hf_lp : ∀ q ∈ logStar '' I, logPullback (mulTorsionCurvatureRatio x) q = f₀ q := by
    rintro _ ⟨r, hr, rfl⟩
    rw [logPullback_logStar, logStar_mulTorsionCurvatureRatio,
      mulTorsion_eq_mulCurveTorsion hopen hsm3 hunit hr (hκ r hr), logStar_mulCurveTorsion,
      mulCurvature_eq_mulCurveCurvature hopen hsm2 hunit hr, logStar_mulCurveCurvature]
  have hdf_cd : ContDiffOn ℝ 1 (deriv f₀) (logStar '' I) :=
    hf_cd.deriv_of_isOpen hopen (by norm_num)
  have hlam_cd : ContDiffOn ℝ 2 (fun q ↦ Real.sqrt (1 + f₀ q ^ 2)) (logStar '' I) :=
    ((contDiffOn_const (c := (1 : ℝ))).add (hf_cd.pow 2)).sqrt fun _ _ ↦ by positivity
  have hσ_cd : ContDiffOn ℝ 1
      (fun q ↦ deriv f₀ q /
        (InnerProductGeometry.frenetCurvature (logCurve x) q *
          Real.sqrt (1 + f₀ q ^ 2) ^ 3)) (logStar '' I) :=
    hdf_cd.div ((hk_cd.of_le (by norm_num)).mul ((hlam_cd.of_le (by norm_num)).pow 3))
      fun q hq ↦ mul_ne_zero (hκ_pos q hq).ne'
        (pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne')
  have hev_σ : logPullback (mulSlantRatio x) =ᶠ[nhds (logStar s)]
      fun q ↦ deriv f₀ q /
        (InnerProductGeometry.frenetCurvature (logCurve x) q *
          Real.sqrt (1 + f₀ q ^ 2) ^ 3) := by
    filter_upwards [hopen.mem_nhds ⟨s, hs, rfl⟩] with q hq
    rcases hq with ⟨r, hr, rfl⟩
    have hev_f : logPullback (mulTorsionCurvatureRatio x) =ᶠ[nhds (logStar r)] f₀ :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨r, hr, rfl⟩) hf_lp
    rw [logPullback_logStar, logStar_mulSlantRatio,
      logStar_mulStarDeriv (mulDifferentiableAt_mulTorsionCurvatureRatio hopen hsm4 hunit hκ hr),
      Filter.EventuallyEq.deriv_eq hev_f, mulCurvature_eq_mulCurveCurvature hopen hsm2 hunit hr,
      logStar_mulCurveCurvature, ← logPullback_logStar, hf_lp (logStar r) ⟨r, hr, rfl⟩]
    have hpos : 0 < 1 + f₀ (logStar r) ^ 2 := by positivity
    have hr3 : (1 + f₀ (logStar r) ^ 2) ^ ((3 : ℝ) / 2) =
        Real.sqrt (1 + f₀ (logStar r) ^ 2) ^ 3 := by
      rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hpos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt (1 + f₀ (logStar r) ^ 2) ^ 2 = 1 + f₀ (logStar r) ^ 2 :=
        Real.sq_sqrt hpos.le
      calc (1 + f₀ (logStar r) ^ 2) * Real.sqrt (1 + f₀ (logStar r) ^ 2)
          = Real.sqrt (1 + f₀ (logStar r) ^ 2) ^ 2 * Real.sqrt (1 + f₀ (logStar r) ^ 2) := by
              rw [hsq]
        _ = Real.sqrt (1 + f₀ (logStar r) ^ 2) ^ 3 := by ring
    rw [hr3]
  rw [mulDifferentiableAt_iff]
  exact ((hσ_cd.differentiableOn one_ne_zero (logStar s) ⟨s, hs, rfl⟩).differentiableAt
    (hopen.mem_nhds ⟨s, hs, rfl⟩)).congr_of_eventuallyEq hev_σ

end CladAndGCladHelix

end Papers.arxiv_2403_11282
