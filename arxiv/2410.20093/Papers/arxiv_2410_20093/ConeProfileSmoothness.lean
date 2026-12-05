module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Existence of a
   solution to the scattering problem for the ultrahyperbolic equation", arXiv:2410.20093 (v1),
   https://arxiv.org/abs/2410.20093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2410_20093.AuxiliaryDecay
public import Papers.arxiv_2410_20093.AuxiliaryLemmas
public import Papers.arxiv_2410_20093.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Smoothness of the Cone Profile Associated with Scattering Data

Regularity hypothesis `IsAdmissibleScatteringData`, definition of the reconstructed cone profile
`coneProfileOfScattering`, commutation of spherical partial derivatives with the regular inverse
Fourier transform, and joint `C^∞` smoothness of `twoSphereParamExt (coneProfileOfScattering f)` on
`(ℝ^d \ {0}) × (ℝ^n \ {0}) × (0, ∞)` in Maxim N. Demchenko, *Existence of a solution to the
scattering problem for the ultrahyperbolic equation*, `arXiv:2410.20093v1` (in Lean with standard
axioms).

## Main declarations

* `Papers.«arxiv-2410.20093».IsAdmissibleScatteringData`: joint `C^∞` smoothness and uniform
  power-law derivative decay hypothesis on scattering data `f : S^{d-1} → S^{n-1} → ℝ → ℂ`.
* `Papers.«arxiv-2410.20093».coneProfileOfScattering`: the cone profile `A(ζ, σ, r)` reconstructed
  from scattering data `f` via eq. `(\ref{Af})` on `r > 0`.
* `Papers.«arxiv-2410.20093».contDiffOn_twoSphereParamExt_coneProfileOfScattering`: joint `C^∞`
  smoothness of `twoSphereParamExt (coneProfileOfScattering f)` on
  `(ℝ^d \ {0}) × (ℝ^n \ {0}) × (0, ∞)`.

## Source correspondence

Section 2 of `main.tex` (`arXiv:2410.20093v1`):
* Section 2, conditions `(\ref{f-reg1})`–`(\ref{f-reg2})`: `IsAdmissibleScatteringData`.
* Section 2, equation `(\ref{Af})` (lines 315–326): `coneProfileOfScattering`,
  `contDiffOn_twoSphereParamExt_coneProfileOfScattering`.
-/

public section

open Asymptotics Filter LineDeriv MeasureTheory Metric Set Topology
open scoped FourierTransform NNReal Real

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕊[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

namespace Papers.arxiv_2410_20093

/-- Regularity and decay hypothesis for scattering data `f : S^{d-1} → S^{n-1} → ℝ → ℂ`
corresponding to conditions `(\ref{f-reg1})`–`(\ref{f-reg2})` in Demchenko (2024). -/
def IsAdmissibleScatteringData {d n : ℕ} (ε : ℝ) (f : 𝕊[d] → 𝕊[n] → ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ (twoSphereParamExt f)
      ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ) ∧
    (∀ (α : (Fin d → ℕ) × (Fin n → ℕ)) (θ : 𝕊[d]) (ω : 𝕊[n]),
      Tendsto (fun p : ℝ ↦ twoSpherePartialDeriv α (fun ζ σ ↦ f ζ σ p) θ ω) atTop (𝓝 0) ∧
        Tendsto (fun p : ℝ ↦ twoSpherePartialDeriv α (fun ζ σ ↦ f ζ σ p) θ ω) atBot (𝓝 0)) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (α : (Fin d → ℕ) × (Fin n → ℕ)), ∃ C : ℝ,
      ∀ (θ : 𝕊[d]) (ω : 𝕊[n]) (p : ℝ),
        ‖iteratedDeriv k (fun q : ℝ ↦ twoSpherePartialDeriv α (fun ζ σ ↦ f ζ σ q) θ ω) p‖ ≤
          C / (1 + |p|) ^ ((k : ℝ) + ε))

/-- Unfolding equivalence for `IsAdmissibleScatteringData`. -/
@[simp, grind =] theorem isAdmissibleScatteringData_iff {d n : ℕ} (ε : ℝ)
    (f : 𝕊[d] → 𝕊[n] → ℝ → ℂ) :
    IsAdmissibleScatteringData ε f ↔
      ContDiffOn ℝ ∞ (twoSphereParamExt f)
        ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ) ∧
      (∀ (α : (Fin d → ℕ) × (Fin n → ℕ)) (θ : 𝕊[d]) (ω : 𝕊[n]),
        Tendsto (fun p : ℝ ↦ twoSpherePartialDeriv α (fun ζ σ ↦ f ζ σ p) θ ω) atTop (𝓝 0) ∧
          Tendsto (fun p : ℝ ↦ twoSpherePartialDeriv α (fun ζ σ ↦ f ζ σ p) θ ω) atBot (𝓝 0)) ∧
      (∀ (k : ℕ), 1 ≤ k → ∀ (α : (Fin d → ℕ) × (Fin n → ℕ)), ∃ C : ℝ,
        ∀ (θ : 𝕊[d]) (ω : 𝕊[n]) (p : ℝ),
          ‖iteratedDeriv k (fun q : ℝ ↦ twoSpherePartialDeriv α (fun ζ σ ↦ f ζ σ q) θ ω) p‖ ≤
            C / (1 + |p|) ^ ((k : ℝ) + ε)) := by rfl

/-- The cone profile `A(ζ, σ, r)` reconstructed from scattering data `f` via eq. `(\ref{Af})` in
Demchenko (2024):
`A(ζ, σ, r) = (2π)^{N/2 + 1} e^{i π (d - n) / 4} r^{N/2 - 1} (f(ζ, σ, ·))̌(r)` on `r > 0`. -/
noncomputable def coneProfileOfScattering {d n : ℕ} (f : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (ζ : 𝕊[d]) (σ : 𝕊[n]) (r : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
    ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
    regularInvFourier (fun p : ℝ ↦ f ζ σ p) r

/-- Definitional formula for `coneProfileOfScattering`. -/
theorem coneProfileOfScattering_def {d n : ℕ} (f : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (ζ : 𝕊[d]) (σ : 𝕊[n]) (r : ℝ) :
    coneProfileOfScattering f ζ σ r =
      (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
        ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
        regularInvFourier (fun p : ℝ ↦ f ζ σ p) r := by rfl

/-- Canonical list of coordinate directions in `𝔼[d] × 𝔼[n]` corresponding to multi-index `α`. -/
noncomputable def twoSphereDirList {d n : ℕ} (α : (Fin d → ℕ) × (Fin n → ℕ)) :
    List (𝔼[d] × 𝔼[n]) :=
  ((List.finRange d).flatMap fun i ↦
    List.replicate (α.1 i) (EuclideanSpace.single i 1, (0 : 𝔼[n]))) ++
  ((List.finRange n).flatMap fun j ↦
    List.replicate (α.2 j) ((0 : 𝔼[d]), EuclideanSpace.single j 1))

private lemma inv_norm_smul_mem_sphere {d : ℕ} {x : 𝔼[d]} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ 𝕊[d] := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Iterated coordinate partial derivatives on `𝕊[d] × 𝕊[n]` coincide with `List.foldr` of
directional derivatives along `twoSphereDirList α`. -/
lemma twoSpherePartialDeriv_eq_foldr {d n : ℕ} (α : (Fin d → ℕ) × (Fin n → ℕ))
    (g : 𝕊[d] → 𝕊[n] → ℂ) (θ : 𝕊[d]) (ω : 𝕊[n]) :
    twoSpherePartialDeriv α g θ ω =
      (twoSphereDirList α).foldr (fun v H z ↦ lineDeriv ℝ H z v)
        (twoSphereHomogExt g) ((θ : 𝔼[d]), (ω : 𝔼[n])) := by
  have hrep : ∀ (m' : ℕ) (v : 𝔼[d] × 𝔼[n]) (X : 𝔼[d] × 𝔼[n] → ℂ),
      (List.replicate m' v).foldr (fun u H w ↦ lineDeriv ℝ H w u) X =
        (fun H w ↦ lineDeriv ℝ H w v)^[m'] X := fun m' v X ↦ by
    induction m' with
    | zero => rfl
    | succ m' ih => simp [List.replicate_succ, Function.iterate_succ_apply', ih]
  have hflat : ∀ {ι : Type} (l : List ι) (m' : ι → ℕ) (dir : ι → 𝔼[d] × 𝔼[n])
      (X : 𝔼[d] × 𝔼[n] → ℂ),
      (l.flatMap fun i ↦ List.replicate (m' i) (dir i)).foldr
          (fun u H w ↦ lineDeriv ℝ H w u) X =
        l.foldr (fun i G ↦ (fun H w ↦ lineDeriv ℝ H w (dir i))^[m' i] G) X := by
    intro ι l m' dir X; induction l with
    | nil => rfl
    | cons i is ih => rw [List.flatMap_cons, List.foldr_append, ih, List.foldr_cons, hrep]
  rw [twoSpherePartialDeriv_def, prodEuclidPartialDeriv_def]
  dsimp only [twoSphereDirList]
  rw [List.foldr_append, hflat (List.finRange n) α.2
    (fun j ↦ ((0 : 𝔼[d]), EuclideanSpace.single j 1)) (twoSphereHomogExt g)]
  exact (congrFun (hflat (List.finRange d) α.1
    (fun i ↦ (EuclideanSpace.single i 1, (0 : 𝔼[n])))
    ((List.finRange n).foldr (fun j G ↦ (fun H xy ↦
        lineDeriv ℝ H xy (0, EuclideanSpace.single j 1))^[α.2 j] G)
      (twoSphereHomogExt g))) ((θ : 𝔼[d]), (ω : 𝔼[n]))).symm

/-- Local equality on a neighborhood implies equality of iterated directional derivatives. -/
lemma lineDeriv_foldr_congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ds : List E) (G₁ G₂ : E → F) {x : E} (h : G₁ =ᶠ[𝓝 x] G₂) :
    ds.foldr (fun v H z ↦ lineDeriv ℝ H z v) G₁ x =
      ds.foldr (fun v H z ↦ lineDeriv ℝ H z v) G₂ x := by
  induction ds generalizing x with
  | nil => exact h.eq_of_nhds
  | cons v ds ih =>
    have hev : (fun z ↦ ds.foldr (fun w H u ↦ lineDeriv ℝ H u w) G₁ z) =ᶠ[𝓝 x]
        fun z ↦ ds.foldr (fun w H u ↦ lineDeriv ℝ H u w) G₂ z := by
      obtain ⟨s, hF, hs_open, hs_mem⟩ := _root_.eventually_nhds_iff.mp h
      refine _root_.eventually_nhds_iff.mpr ⟨s, fun z hz ↦ ?_, hs_open, hs_mem⟩
      exact ih (_root_.eventually_nhds_iff.mpr ⟨s, hF, hs_open, hz⟩)
    dsimp only [List.foldr_cons]
    exact hev.lineDeriv_eq

private lemma lineDeriv_param_comm {d n : ℕ} {V : Set (𝔼[d] × 𝔼[n])} (hV_open : IsOpen V)
    (F : (𝔼[d] × 𝔼[n]) × ℝ → ℂ) (v : 𝔼[d] × 𝔼[n])
    (hF : ContDiffOn ℝ ∞ F (V ×ˢ Set.univ)) (p : ℝ) {xy : 𝔼[d] × 𝔼[n]} (hxy : xy ∈ V) :
    lineDeriv ℝ (fun z : 𝔼[d] × 𝔼[n] ↦ F (z, p)) xy v =
      lineDeriv ℝ F (xy, p) (v, 0) := by
  have hU_open : IsOpen (V ×ˢ (Set.univ : Set ℝ)) := hV_open.prod isOpen_univ
  have hd : HasFDerivAt F (fderiv ℝ F (xy, p)) (xy, p) :=
    ((hF.differentiableOn (by simp)).differentiableAt
      (hU_open.mem_nhds ⟨hxy, mem_univ p⟩)).hasFDerivAt
  let ι_p : (𝔼[d] × 𝔼[n]) → (𝔼[d] × 𝔼[n]) × ℝ := fun z ↦ (z, p)
  have hι : HasFDerivAt ι_p (ContinuousLinearMap.inl ℝ (𝔼[d] × 𝔼[n]) ℝ) xy :=
    (hasFDerivAt_id xy).prodMk (hasFDerivAt_const p xy)
  have hcomp := hd.comp xy hι
  change lineDeriv ℝ (F ∘ ι_p) xy v = _
  rw [(hcomp.hasLineDerivAt v).lineDeriv, (hd.hasLineDerivAt (v, 0)).lineDeriv]
  simp [ContinuousLinearMap.inl_apply]

private lemma lineDeriv_foldr_param_comm {d n : ℕ} {V : Set (𝔼[d] × 𝔼[n])} (hV_open : IsOpen V)
    (ds : List (𝔼[d] × 𝔼[n])) (F : (𝔼[d] × 𝔼[n]) × ℝ → ℂ)
    (hF : ContDiffOn ℝ ∞ F (V ×ˢ Set.univ)) :
    (∀ (p : ℝ) {xy : 𝔼[d] × 𝔼[n]}, xy ∈ V →
      ds.foldr (fun v G z ↦ lineDeriv ℝ G z v) (fun z ↦ F (z, p)) xy =
        ds.foldr (fun v G zrp ↦ lineDeriv ℝ G zrp (v, 0)) F (xy, p)) ∧
    ContDiffOn ℝ ∞ (ds.foldr (fun v G zrp ↦ lineDeriv ℝ G zrp (v, 0)) F) (V ×ˢ Set.univ) := by
  have hU_open : IsOpen (V ×ˢ (Set.univ : Set ℝ)) := hV_open.prod isOpen_univ
  induction ds with
  | nil => exact ⟨fun _ _ _ ↦ rfl, hF⟩
  | cons v ds ih =>
    obtain ⟨heq_ds, hcd_ds⟩ := ih
    have hcd_next : ContDiffOn ℝ ∞
        (fun zrp ↦ lineDeriv ℝ (ds.foldr (fun w G zrp' ↦ lineDeriv ℝ G zrp' (w, 0)) F) zrp
          (v, 0)) (V ×ˢ Set.univ) :=
      ((hcd_ds.fderiv_of_isOpen hU_open le_rfl).clm_apply contDiffOn_const).congr
        fun zrp hzrp ↦ ((hcd_ds.differentiableOn (by simp)).differentiableAt
          (hU_open.mem_nhds hzrp)).lineDeriv_eq_fderiv
    refine ⟨fun p xy hxy ↦ ?_, hcd_next⟩
    dsimp only [List.foldr_cons]
    have hev : (fun z ↦ ds.foldr (fun w G z' ↦ lineDeriv ℝ G z' w) (fun z' ↦ F (z', p)) z) =ᶠ[𝓝 xy]
        fun z ↦ ds.foldr (fun w G zrp ↦ lineDeriv ℝ G zrp (w, 0)) F (z, p) :=
      Filter.eventuallyEq_of_mem (hV_open.mem_nhds hxy) fun z hz ↦ heq_ds p hz
    rw [hev.lineDeriv_eq, lineDeriv_param_comm hV_open _ v hcd_ds p hxy]

private lemma contDiffOn_lineDeriv_foldr_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV_open : IsOpen V) (ds : List E) {H : E → ℂ} (hH : ContDiffOn ℝ ∞ H V) :
    ContDiffOn ℝ ∞ (ds.foldr (fun u G w ↦ lineDeriv ℝ G w u) H) V := by
  induction ds with
  | nil => exact hH
  | cons u ds ih =>
    exact ((ih.fderiv_of_isOpen hV_open le_rfl).clm_apply contDiffOn_const).congr
      fun w hw ↦ ((ih.differentiableOn (by simp)).differentiableAt
        (hV_open.mem_nhds hw)).lineDeriv_eq_fderiv

private lemma twoSphereParamExt_partialDeriv_contDiffOn {d n : ℕ}
    {g : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ (twoSphereParamExt g)
      ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ))
    (α : (Fin d → ℕ) × (Fin n → ℕ)) :
    ContDiffOn ℝ ∞
      (twoSphereParamExt (fun ζ σ p ↦ twoSpherePartialDeriv α (fun ζ' σ' ↦ g ζ' σ' p) ζ σ))
      ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ) := by
  let V : Set (𝔼[d] × 𝔼[n]) := ({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ
  have hV_open : IsOpen V := isOpen_compl_singleton.prod isOpen_compl_singleton
  let U : Set ((𝔼[d] × 𝔼[n]) × ℝ) := V ×ˢ Set.univ
  obtain ⟨heq_ds, hcd_ds⟩ := lineDeriv_foldr_param_comm hV_open
    (twoSphereDirList α) (twoSphereParamExt g) hg
  let unitMap : ((𝔼[d] × 𝔼[n]) × ℝ) → ((𝔼[d] × 𝔼[n]) × ℝ) := fun xyp ↦
    ((‖xyp.1.1‖⁻¹ • xyp.1.1, ‖xyp.1.2‖⁻¹ • xyp.1.2), xyp.2)
  have hunit_cd : ContDiffOn ℝ ∞ unitMap U := by
    have hfst1 : ContDiffOn ℝ ∞ (fun xyp : (𝔼[d] × 𝔼[n]) × ℝ ↦ xyp.1.1) U :=
      (contDiffOn_fst (𝕜 := ℝ)).fst
    have hfst2 : ContDiffOn ℝ ∞ (fun xyp : (𝔼[d] × 𝔼[n]) × ℝ ↦ xyp.1.2) U :=
      (contDiffOn_fst (𝕜 := ℝ)).snd
    have hcdx : ContDiffOn ℝ ∞ (fun xyp : (𝔼[d] × 𝔼[n]) × ℝ ↦ ‖xyp.1.1‖⁻¹ • xyp.1.1) U :=
      ((ContDiffOn.norm ℝ hfst1 (fun _ hx ↦ hx.1.1)).inv
        (fun _ hx ↦ norm_ne_zero_iff.mpr hx.1.1)).smul hfst1
    have hcdy : ContDiffOn ℝ ∞ (fun xyp : (𝔼[d] × 𝔼[n]) × ℝ ↦ ‖xyp.1.2‖⁻¹ • xyp.1.2) U :=
      ((ContDiffOn.norm ℝ hfst2 (fun _ hx ↦ hx.1.2)).inv
        (fun _ hx ↦ norm_ne_zero_iff.mpr hx.1.2)).smul hfst2
    exact (hcdx.prodMk hcdy).prodMk (contDiffOn_snd (𝕜 := ℝ))
  have hunit_mem : MapsTo unitMap U U := by
    rintro ⟨⟨x, y⟩, p⟩ ⟨⟨hx, hy⟩, _⟩
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · exact norm_ne_zero_iff.mp (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]; exact one_ne_zero)
    · exact norm_ne_zero_iff.mp (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]; exact one_ne_zero)
  refine (hcd_ds.comp hunit_cd hunit_mem).congr fun ⟨⟨x, y⟩, p⟩ ⟨⟨hx, hy⟩, _⟩ ↦ ?_
  have hx_norm : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hy_norm : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hxy_unit : (‖x‖⁻¹ • x, ‖y‖⁻¹ • y) ∈ V :=
    ⟨norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero),
      norm_ne_zero_iff.mp (by rw [hy_norm]; exact one_ne_zero)⟩
  dsimp only [Function.comp_apply, unitMap]
  rw [← heq_ds p hxy_unit, twoSphereParamExt_def, twoSphereHomogExt_of_ne_zero _ hx hy]
  have h_eval_homog : (fun z : 𝔼[d] × 𝔼[n] ↦ twoSphereParamExt g (z, p)) =
      twoSphereHomogExt (fun ζ' σ' ↦ g ζ' σ' p) := by
    funext z; rw [twoSphereParamExt_def]
  rw [h_eval_homog]
  dsimp only
  exact twoSpherePartialDeriv_eq_foldr α (fun ζ' σ' ↦ g ζ' σ' p)
    ⟨‖x‖⁻¹ • x, inv_norm_smul_mem_sphere hx⟩
    ⟨‖y‖⁻¹ • y, inv_norm_smul_mem_sphere hy⟩

/-- Slice regularity and decay bounds for `p ↦ ∂_{ζ, σ}^α f(θ, ω, p)`. -/
lemma isAdmissibleScatteringData_slice {d n : ℕ} {ε : ℝ}
    {f : 𝕊[d] → 𝕊[n] → ℝ → ℂ} (hf : IsAdmissibleScatteringData ε f)
    (α : (Fin d → ℕ) × (Fin n → ℕ)) (θ : 𝕊[d]) (ω : 𝕊[n]) :
    ContDiff ℝ ∞ (fun p : ℝ ↦ twoSpherePartialDeriv α (fun ζ σ ↦ f ζ σ p) θ ω) ∧
      Tendsto (fun p : ℝ ↦ twoSpherePartialDeriv α (fun ζ σ ↦ f ζ σ p) θ ω) atTop (𝓝 0) ∧
      Tendsto (fun p : ℝ ↦ twoSpherePartialDeriv α (fun ζ σ ↦ f ζ σ p) θ ω) atBot (𝓝 0) ∧
      ∃ C : ℕ → ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p : ℝ,
        ‖iteratedDeriv k (fun q : ℝ ↦ twoSpherePartialDeriv α (fun ζ σ ↦ f ζ σ q) θ ω) p‖ ≤
          C k / (1 + |p|) ^ ((k : ℝ) + ε) := by
  have h_pd_cd := twoSphereParamExt_partialDeriv_contDiffOn hf.1 α
  have hθ_ne : (θ : 𝔼[d]) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp θ.2]; exact one_ne_zero)
  have hω_ne : (ω : 𝔼[n]) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp ω.2]; exact one_ne_zero)
  have hsm : ContDiff ℝ ∞ (fun p : ℝ ↦ twoSpherePartialDeriv α (fun ζ σ ↦ f ζ σ p) θ ω) := by
    refine contDiff_iff_contDiffAt.mpr fun p ↦ ?_
    exact ((h_pd_cd.comp ((contDiff_const (c := ((θ : 𝔼[d]), (ω : 𝔼[n])))).prodMk
      contDiff_id).contDiffOn
      (fun q _ ↦ ⟨⟨hθ_ne, hω_ne⟩, mem_univ _⟩)).contDiffAt
      (isOpen_univ.mem_nhds (mem_univ p))).congr_of_eventuallyEq
      (.of_forall fun q ↦ by simp only [Function.comp_apply, id_eq, twoSphereParamExt_coe])
  have hC_ex : ∀ k : ℕ, ∃ B : ℝ, 1 ≤ k → ∀ (θ' : 𝕊[d]) (ω' : 𝕊[n]) (p : ℝ),
      ‖iteratedDeriv k (fun q : ℝ ↦ twoSpherePartialDeriv α (fun ζ σ ↦ f ζ σ q) θ' ω') p‖ ≤
        B / (1 + |p|) ^ ((k : ℝ) + ε) := fun k ↦
    if hk : 1 ≤ k then
      let ⟨B, hB⟩ := hf.2.2 k hk α
      ⟨B, fun _ ↦ hB⟩
    else ⟨0, fun h ↦ absurd h hk⟩
  choose C hC using hC_ex
  refine ⟨hsm, (hf.2.1 α θ ω).1, (hf.2.1 α θ ω).2, C, fun k hk p ↦ hC k hk θ ω p⟩

private lemma contDiffOn_iteratedDeriv_p_twoSphereParamExt {d n : ℕ}
    {g : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ (twoSphereParamExt g)
      ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ)) (M : ℕ) :
    ContDiffOn ℝ ∞ (fun xyp : (𝔼[d] × 𝔼[n]) × ℝ ↦
        iteratedDeriv M (fun q : ℝ ↦ twoSphereParamExt g (xyp.1, q)) xyp.2)
      ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ) := by
  let U : Set ((𝔼[d] × 𝔼[n]) × ℝ) := (({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ
  have hU_open : IsOpen U := (isOpen_compl_singleton.prod isOpen_compl_singleton).prod isOpen_univ
  let e_p : (𝔼[d] × 𝔼[n]) × ℝ := (0, 1)
  have h_deriv_p : ∀ (F : (𝔼[d] × 𝔼[n]) × ℝ → ℂ) (hF : ContDiffOn ℝ ∞ F U)
      {xy : 𝔼[d] × 𝔼[n]} (hxy : xy ∈ ({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) (p : ℝ),
      deriv (fun q : ℝ ↦ F (xy, q)) p = lineDeriv ℝ F (xy, p) e_p := by
    intro F hF xy hxy p
    have hd : HasFDerivAt F (fderiv ℝ F (xy, p)) (xy, p) :=
      ((hF.differentiableOn (by simp)).differentiableAt
        (hU_open.mem_nhds ⟨hxy, mem_univ p⟩)).hasFDerivAt
    have hι : HasDerivAt (fun q : ℝ ↦ (xy, q)) e_p p :=
      (hasDerivAt_const p xy).prodMk (hasDerivAt_id p)
    have hcomp := hd.comp_hasDerivAt p hι
    change deriv (F ∘ Prod.mk xy) p = _
    rw [hcomp.deriv, (hd.hasLineDerivAt e_p).lineDeriv]
  induction M with
  | zero => simpa [iteratedDeriv_zero] using hg
  | succ M ih =>
    have hcd_next : ContDiffOn ℝ ∞
        (fun xyp : (𝔼[d] × 𝔼[n]) × ℝ ↦
          lineDeriv ℝ (fun zrp ↦ iteratedDeriv M (fun q ↦ twoSphereParamExt g (zrp.1, q)) zrp.2)
            xyp e_p) U :=
      ((ih.fderiv_of_isOpen hU_open le_rfl).clm_apply contDiffOn_const).congr
        fun zrp hzrp ↦ ((ih.differentiableOn (by simp)).differentiableAt
          (hU_open.mem_nhds hzrp)).lineDeriv_eq_fderiv
    refine hcd_next.congr fun ⟨xy, p⟩ ⟨hxy, _⟩ ↦ ?_
    rw [iteratedDeriv_succ]
    exact h_deriv_p _ ih hxy p

private lemma twoSpherePartialDeriv_comm_deriv_p {d n : ℕ}
    {g : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ (twoSphereParamExt g)
      ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ))
    (α : (Fin d → ℕ) × (Fin n → ℕ)) (θ : 𝕊[d]) (ω : 𝕊[n]) (p : ℝ) :
    twoSpherePartialDeriv α (fun ζ σ ↦ deriv (fun q : ℝ ↦ g ζ σ q) p) θ ω =
      deriv (fun q : ℝ ↦ twoSpherePartialDeriv α (fun ζ σ ↦ g ζ σ q) θ ω) p := by
  let V : Set (𝔼[d] × 𝔼[n]) := ({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ
  have hV_open : IsOpen V := isOpen_compl_singleton.prod isOpen_compl_singleton
  let U : Set ((𝔼[d] × 𝔼[n]) × ℝ) := V ×ˢ Set.univ
  have hU_open : IsOpen U := hV_open.prod isOpen_univ
  let e_p : (𝔼[d] × 𝔼[n]) × ℝ := (0, 1)
  let ds := twoSphereDirList α
  have h_comm_list : ∀ (ds' : List (𝔼[d] × 𝔼[n])) (F : (𝔼[d] × 𝔼[n]) × ℝ → ℂ),
      ContDiffOn ℝ ∞ F U →
      ∀ (q : ℝ) {xy : 𝔼[d] × 𝔼[n]} (hxy : xy ∈ V),
      ds'.foldr (fun v H z ↦ lineDeriv ℝ H z v)
          (fun z ↦ deriv (fun t : ℝ ↦ F (z, t)) q) xy =
        deriv (fun t : ℝ ↦ ds'.foldr (fun v H z ↦ lineDeriv ℝ H z v)
          (fun z ↦ F (z, t)) xy) q := by
    intro ds'; induction ds' with
    | nil => intro F _ q xy _; rfl
    | cons v ds' ih =>
      intro F hF q xy hxy
      let G : (𝔼[d] × 𝔼[n]) × ℝ → ℂ := fun zt ↦
        ds'.foldr (fun v' H z ↦ lineDeriv ℝ H z v') (fun z ↦ F (z, zt.2)) zt.1
      have hG_cd : ContDiffOn ℝ ∞ G U := by
        obtain ⟨heq0, hcd0⟩ := lineDeriv_foldr_param_comm hV_open ds' F hF
        exact hcd0.congr fun ⟨xy', t⟩ ⟨hxy', _⟩ ↦ heq0 t hxy'
      have hev_inner : (fun z ↦ ds'.foldr (fun v' H z' ↦ lineDeriv ℝ H z' v')
            (fun z' ↦ deriv (fun t : ℝ ↦ F (z', t)) q) z) =ᶠ[𝓝 xy]
          fun z ↦ deriv (fun t : ℝ ↦ G (z, t)) q :=
        Filter.eventuallyEq_of_mem (hV_open.mem_nhds hxy) fun z hz ↦ ih F hF q hz
      dsimp only [List.foldr_cons]
      rw [hev_inner.lineDeriv_eq]
      have hG_at : ContDiffAt ℝ 2 G (xy, q) :=
        (hG_cd.contDiffAt (hU_open.mem_nhds ⟨hxy, mem_univ q⟩)).of_le (by simp)
      have h_lhs : lineDeriv ℝ (fun z ↦ deriv (fun t : ℝ ↦ G (z, t)) q) xy v =
          fderiv ℝ (fderiv ℝ G) (xy, q) (v, 0) e_p := by
        have h_eq1 : (fun z ↦ deriv (fun t : ℝ ↦ G (z, t)) q) =ᶠ[𝓝 xy]
            fun z ↦ fderiv ℝ G (z, q) e_p := by
          filter_upwards [hV_open.mem_nhds hxy] with z hz
          have hd : HasFDerivAt G (fderiv ℝ G (z, q)) (z, q) :=
            ((hG_cd.differentiableOn (by simp)).differentiableAt
              (hU_open.mem_nhds ⟨hz, mem_univ q⟩)).hasFDerivAt
          have hι : HasDerivAt (fun t : ℝ ↦ (z, t)) e_p q :=
            (hasDerivAt_const q z).prodMk (hasDerivAt_id q)
          exact (hd.comp_hasDerivAt q hι).deriv
        have h_f2 : HasFDerivAt (fun zt ↦ fderiv ℝ G zt e_p)
            ((ContinuousLinearMap.apply ℝ ℂ e_p).comp (fderiv ℝ (fderiv ℝ G) (xy, q))) (xy, q) :=
          (ContinuousLinearMap.apply ℝ ℂ e_p).hasFDerivAt.comp (xy, q)
            ((hG_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
        have hι_z : HasFDerivAt (fun z ↦ (z, q))
            (ContinuousLinearMap.inl ℝ (𝔼[d] × 𝔼[n]) ℝ) xy :=
          (hasFDerivAt_id xy).prodMk (hasFDerivAt_const q xy)
        rw [h_eq1.lineDeriv_eq]
        change lineDeriv ℝ ((fun zt ↦ fderiv ℝ G zt e_p) ∘ fun z ↦ (z, q)) xy v = _
        rw [((h_f2.comp xy hι_z).hasLineDerivAt v).lineDeriv]
        simp [ContinuousLinearMap.inl_apply]
      have h_rhs : deriv (fun t ↦ lineDeriv ℝ (fun z ↦ G (z, t)) xy v) q =
          fderiv ℝ (fderiv ℝ G) (xy, q) e_p (v, 0) := by
        have h_eq2 : (fun t ↦ lineDeriv ℝ (fun z ↦ G (z, t)) xy v) =ᶠ[𝓝 q]
            fun t ↦ fderiv ℝ G (xy, t) (v, 0) := by
          filter_upwards with t
          have hd : HasFDerivAt G (fderiv ℝ G (xy, t)) (xy, t) :=
            ((hG_cd.differentiableOn (by simp)).differentiableAt
              (hU_open.mem_nhds ⟨hxy, mem_univ t⟩)).hasFDerivAt
          let ι_t : (𝔼[d] × 𝔼[n]) → (𝔼[d] × 𝔼[n]) × ℝ := fun z ↦ (z, t)
          have hι : HasFDerivAt ι_t (ContinuousLinearMap.inl ℝ (𝔼[d] × 𝔼[n]) ℝ) xy :=
            (hasFDerivAt_id xy).prodMk (hasFDerivAt_const t xy)
          have hcomp := hd.comp xy hι
          change lineDeriv ℝ (G ∘ ι_t) xy v = _
          rw [(hcomp.hasLineDerivAt v).lineDeriv]
          simp [ContinuousLinearMap.inl_apply]
        have h_f2 : HasFDerivAt ((ContinuousLinearMap.apply ℝ ℂ (v, 0)) ∘ fderiv ℝ G)
            ((ContinuousLinearMap.apply ℝ ℂ (v, 0)).comp (fderiv ℝ (fderiv ℝ G) (xy, q)))
            (xy, q) :=
          ((ContinuousLinearMap.apply ℝ ℂ (v, 0)).hasFDerivAt).comp (xy, q)
            ((hG_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
        have hι_t : HasDerivAt (fun t ↦ (xy, t)) e_p q :=
          (hasDerivAt_const q xy).prodMk (hasDerivAt_id q)
        rw [h_eq2.deriv_eq]
        change deriv (((ContinuousLinearMap.apply ℝ ℂ (v, 0)) ∘ fderiv ℝ G) ∘ Prod.mk xy) q = _
        rw [(h_f2.comp_hasDerivAt q hι_t).deriv]
        simp
      rw [h_lhs, h_rhs]
      exact (hG_at.isSymmSndFDerivAt (by norm_num)).eq (v, 0) e_p
  have hθ_ne : (θ : 𝔼[d]) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp θ.2]; exact one_ne_zero)
  have hω_ne : (ω : 𝔼[n]) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp ω.2]; exact one_ne_zero)
  have hθωV : ((θ : 𝔼[d]), (ω : 𝔼[n])) ∈ V := ⟨hθ_ne, hω_ne⟩
  have h_deriv_eval : ∀ z ∈ V,
      deriv (fun q : ℝ ↦ twoSphereParamExt g (z, q)) p =
        twoSphereHomogExt (fun ζ σ ↦ deriv (fun q : ℝ ↦ g ζ σ q) p) z := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hfun : (fun q : ℝ ↦ twoSphereParamExt g ((x, y), q)) =
        fun q : ℝ ↦ g ⟨‖x‖⁻¹ • x, inv_norm_smul_mem_sphere hx⟩
          ⟨‖y‖⁻¹ • y, inv_norm_smul_mem_sphere hy⟩ q := by
      funext q; rw [twoSphereParamExt_def, twoSphereHomogExt_of_ne_zero _ hx hy]
    rw [hfun, twoSphereHomogExt_of_ne_zero _ hx hy]
  have h_ev_deriv : (fun z ↦ twoSphereHomogExt (fun ζ σ ↦ deriv (fun q ↦ g ζ σ q) p) z) =ᶠ[
      𝓝 ((θ : 𝔼[d]), (ω : 𝔼[n]))]
      fun z ↦ deriv (fun q ↦ twoSphereParamExt g (z, q)) p :=
    Filter.eventuallyEq_of_mem (hV_open.mem_nhds hθωV) fun z hz ↦ (h_deriv_eval z hz).symm
  have h_lhs_ds :
      twoSpherePartialDeriv α (fun ζ σ ↦ deriv (fun q ↦ g ζ σ q) p) θ ω =
      ds.foldr (fun v H z ↦ lineDeriv ℝ H z v)
        (fun z ↦ deriv (fun t : ℝ ↦ twoSphereParamExt g (z, t)) p) ((θ : 𝔼[d]), (ω : 𝔼[n])) := by
    rw [twoSpherePartialDeriv_eq_foldr, ← lineDeriv_foldr_congr ds _ _ h_ev_deriv]
  have h_rhs_ds :
      (fun q : ℝ ↦ twoSpherePartialDeriv α (fun ζ σ ↦ g ζ σ q) θ ω) =
      fun q : ℝ ↦ ds.foldr (fun v H z ↦ lineDeriv ℝ H z v)
        (fun z ↦ twoSphereParamExt g (z, q)) ((θ : 𝔼[d]), (ω : 𝔼[n])) := by
    funext q
    rw [twoSpherePartialDeriv_eq_foldr]
    have h_ev : (fun z : 𝔼[d] × 𝔼[n] ↦ twoSphereParamExt g (z, q)) =
        twoSphereHomogExt (fun ζ σ ↦ g ζ σ q) := by
      funext z; rw [twoSphereParamExt_def]
    rw [h_ev]
  rw [h_lhs_ds, h_rhs_ds]
  exact h_comm_list ds (twoSphereParamExt g) hg p hθωV

private lemma twoSpherePartialDeriv_comm_iteratedDeriv_p {d n : ℕ}
    {g : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ (twoSphereParamExt g)
      ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ))
    (M : ℕ) (α : (Fin d → ℕ) × (Fin n → ℕ)) (θ : 𝕊[d]) (ω : 𝕊[n]) (p : ℝ) :
    twoSpherePartialDeriv α (fun ζ σ ↦ iteratedDeriv M (fun q : ℝ ↦ g ζ σ q) p) θ ω =
      iteratedDeriv M (fun q : ℝ ↦ twoSpherePartialDeriv α (fun ζ σ ↦ g ζ σ q) θ ω) p := by
  induction M generalizing g p with
  | zero => simp [iteratedDeriv_zero]
  | succ M ih =>
    let dg : 𝕊[d] → 𝕊[n] → ℝ → ℂ := fun ζ σ q ↦ deriv (fun t ↦ g ζ σ t) q
    have hdg_cd : ContDiffOn ℝ ∞ (twoSphereParamExt dg)
        ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ) := by
      have hcd1 := contDiffOn_iteratedDeriv_p_twoSphereParamExt hg 1
      refine hcd1.congr fun ⟨⟨x, y⟩, q⟩ ⟨⟨hx, hy⟩, _⟩ ↦ ?_
      rw [twoSphereParamExt_def, twoSphereHomogExt_of_ne_zero _ hx hy]
      have hfun : (fun t : ℝ ↦ twoSphereParamExt g ((x, y), t)) =
          fun t : ℝ ↦ g ⟨‖x‖⁻¹ • x, inv_norm_smul_mem_sphere hx⟩
            ⟨‖y‖⁻¹ • y, inv_norm_smul_mem_sphere hy⟩ t := by
        funext t; rw [twoSphereParamExt_def, twoSphereHomogExt_of_ne_zero _ hx hy]
      rw [iteratedDeriv_one, hfun]
    have h_step : ∀ q : ℝ,
        twoSpherePartialDeriv α (fun ζ σ ↦ iteratedDeriv M (fun t ↦ dg ζ σ t) q) θ ω =
          iteratedDeriv M (fun t ↦ twoSpherePartialDeriv α (fun ζ σ ↦ dg ζ σ t) θ ω) q :=
      fun q ↦ ih hdg_cd q
    have h_eq2 : (fun q : ℝ ↦ twoSpherePartialDeriv α (fun ζ σ ↦ dg ζ σ q) θ ω) =
        fun q : ℝ ↦ deriv (fun t ↦ twoSpherePartialDeriv α (fun ζ σ ↦ g ζ σ t) θ ω) q := by
      funext q; exact twoSpherePartialDeriv_comm_deriv_p hg α θ ω q
    calc twoSpherePartialDeriv α (fun ζ σ ↦ iteratedDeriv (M + 1) (fun t ↦ g ζ σ t) p) θ ω
        = twoSpherePartialDeriv α (fun ζ σ ↦ iteratedDeriv M (fun t ↦ dg ζ σ t) p) θ ω := by
          refine congrArg (fun φ ↦ twoSpherePartialDeriv α φ θ ω) ?_
          funext ζ σ; exact congrFun iteratedDeriv_succ' p
      _ = iteratedDeriv M (fun t ↦ twoSpherePartialDeriv α (fun ζ σ ↦ dg ζ σ t) θ ω) p :=
          h_step p
      _ = iteratedDeriv M (fun t ↦ deriv (fun q ↦
            twoSpherePartialDeriv α (fun ζ σ ↦ g ζ σ q) θ ω) t) p := by
          rw [h_eq2]
      _ = iteratedDeriv (M + 1) (fun q ↦ twoSpherePartialDeriv α (fun ζ σ ↦ g ζ σ q) θ ω) p :=
          (congrFun (iteratedDeriv_succ'
            (f := fun q ↦ twoSpherePartialDeriv α (fun ζ σ ↦ g ζ σ q) θ ω) (n := M)) p).symm

private lemma contDiffOn_iteratedFDeriv_comp_right {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : G →L[ℝ] E) {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) :
    ∀ (m : ℕ) {x : G}, g x ∈ U →
      iteratedFDeriv ℝ m (f ∘ g) x =
        (iteratedFDeriv ℝ m f (g x)).compContinuousLinearMap (fun _ ↦ g)
  | 0, _, _ => by ext vs; simp
  | m + 1, x, hx => by
    ext vs
    have hfg_on : ContDiffOn ℝ ∞ (f ∘ g) (g ⁻¹' U) :=
      hf.comp g.contDiff.contDiffOn (Set.mapsTo_preimage g U)
    have hgU_open : IsOpen (g ⁻¹' U) := hU.preimage g.continuous
    have hdiff_fg : DifferentiableAt ℝ (iteratedFDeriv ℝ m (f ∘ g)) x := by
      have hd_w := (hfg_on.differentiableOn_iteratedFDerivWithin
        (by exact_mod_cast WithTop.coe_lt_top m : (m : WithTop ℕ∞) < ∞)
        hgU_open.uniqueDiffOn).differentiableAt (hgU_open.mem_nhds hx)
      have hev_w : iteratedFDerivWithin ℝ m (f ∘ g) (g ⁻¹' U) =ᶠ[𝓝 x]
          iteratedFDeriv ℝ m (f ∘ g) :=
        Filter.eventuallyEq_of_mem (hgU_open.mem_nhds hx)
          fun z hz ↦ iteratedFDerivWithin_of_isOpen m hgU_open hz
      exact hev_w.differentiableAt_iff.mp hd_w
    have hdiff_f : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) (g x) := by
      have hd_w := (hf.differentiableOn_iteratedFDerivWithin
        (by exact_mod_cast WithTop.coe_lt_top m : (m : WithTop ℕ∞) < ∞)
        hU.uniqueDiffOn).differentiableAt (hU.mem_nhds hx)
      have hev_w : iteratedFDerivWithin ℝ m f U =ᶠ[𝓝 (g x)] iteratedFDeriv ℝ m f :=
        Filter.eventuallyEq_of_mem (hU.mem_nhds hx)
          fun y hy ↦ iteratedFDerivWithin_of_isOpen m hU hy
      exact hev_w.differentiableAt_iff.mp hd_w
    have hev_eq : (fun z ↦ iteratedFDeriv ℝ m (f ∘ g) z (Fin.tail vs)) =ᶠ[𝓝 x]
        fun z ↦ (iteratedFDeriv ℝ m f (g z)).compContinuousLinearMap (fun _ ↦ g) (Fin.tail vs) := by
      filter_upwards [hgU_open.mem_nhds hx] with z hz
      rw [contDiffOn_iteratedFDeriv_comp_right g hU hf m hz]
    let Lcomp : (E [×m]→L[ℝ] F) →L[ℝ] (G [×m]→L[ℝ] F) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ g)
    have hd : HasFDerivAt
        (fun z ↦ (iteratedFDeriv ℝ m f (g z)).compContinuousLinearMap (fun _ ↦ g))
        (Lcomp.comp ((fderiv ℝ (iteratedFDeriv ℝ m f) (g x)).comp g)) x :=
      Lcomp.hasFDerivAt.comp x ((hdiff_f.hasFDerivAt).comp x g.hasFDerivAt)
    have hd_app : HasFDerivAt
        (fun z ↦ (iteratedFDeriv ℝ m f (g z)).compContinuousLinearMap (fun _ ↦ g) (Fin.tail vs))
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ G) F (Fin.tail vs)).comp
          (Lcomp.comp ((fderiv ℝ (iteratedFDeriv ℝ m f) (g x)).comp g))) x :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ G) F (Fin.tail vs)).hasFDerivAt.comp x hd
    rw [hdiff_fg.iteratedFDeriv_succ_apply_left', hev_eq.fderiv_eq, hd_app.fderiv]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [hdiff_f.iteratedFDeriv_succ_apply_left']
    have hd_rhs : HasFDerivAt
        (fun y ↦ (iteratedFDeriv ℝ m f y) (Fin.tail fun i ↦ g (vs i)))
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) F
          (Fin.tail fun i ↦ g (vs i))).comp
          (fderiv ℝ (iteratedFDeriv ℝ m f) (g x))) (g x) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) F
        (Fin.tail fun i ↦ g (vs i))).hasFDerivAt.comp (g x) hdiff_f.hasFDerivAt
    rw [hd_rhs.fderiv]
    simp [Lcomp, Fin.tail_def]

private lemma continuous_iteratedFDeriv_fst_of_contDiffOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E} (hW : IsOpen W) {K : E × ℝ → F}
    (hK : ContDiffOn ℝ ∞ K (W ×ˢ Set.univ))
    {x : E} (hx : x ∈ W) (j : ℕ) :
    Continuous (fun p : ℝ ↦ iteratedFDeriv ℝ j (fun z : E ↦ K (z, p)) x) := by
  let inl_clm : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
  have h_eq_inl : ∀ p : ℝ, iteratedFDeriv ℝ j (fun z : E ↦ K (z, p)) x =
      (iteratedFDeriv ℝ j K (x, p)).compContinuousLinearMap (fun _ : Fin j ↦ inl_clm) := by
    intro p
    have h_fun_eq : (fun z : E ↦ K (z, p)) = (fun w : E × ℝ ↦ K (w + (0, p))) ∘ inl_clm := by
      funext z; simp [inl_clm]
    have h_shift_cd : ContDiffOn ℝ ∞ (fun w : E × ℝ ↦ K (w + (0, p)))
        ((fun w : E × ℝ ↦ w + (0, p)) ⁻¹' (W ×ˢ Set.univ)) :=
      hK.comp (contDiff_id.add contDiff_const).contDiffOn (Set.mapsTo_preimage _ _)
    have h_shift_open : IsOpen ((fun w : E × ℝ ↦ w + (0, p)) ⁻¹' (W ×ˢ Set.univ)) :=
      (hW.prod isOpen_univ).preimage (continuous_id.add continuous_const)
    have h_shift_mem : inl_clm x ∈ ((fun w : E × ℝ ↦ w + (0, p)) ⁻¹' (W ×ˢ Set.univ)) := by
      simp [inl_clm, hx]
    have h_clm := contDiffOn_iteratedFDeriv_comp_right inl_clm h_shift_open h_shift_cd j h_shift_mem
    have h_shift : iteratedFDeriv ℝ j (fun w : E × ℝ ↦ K (w + (0, p))) (x, 0) =
        iteratedFDeriv ℝ j K (x, p) := by
      rw [iteratedFDeriv_comp_add_right]
      simp
    rw [h_fun_eq, h_clm, show inl_clm x = (x, 0) from rfl, h_shift]
  have h_joint_cont : ContinuousOn (fun zp : E × ℝ ↦ iteratedFDeriv ℝ j K zp) (W ×ˢ Set.univ) :=
    (hK.continuousOn_iteratedFDerivWithin
      (WithTop.coe_le_coe.mpr le_top : ((j : ℕ) : WithTop ℕ∞) ≤ ∞)
      (hW.prod isOpen_univ).uniqueDiffOn).congr fun zp hzp ↦
        (iteratedFDerivWithin_of_isOpen j (hW.prod isOpen_univ) hzp).symm
  have h_slice_cont : Continuous (fun p : ℝ ↦ iteratedFDeriv ℝ j K (x, p)) :=
    (continuousOn_iff_continuous_domRestrict.mp h_joint_cont).comp
      (Continuous.subtype_mk (continuous_const.prodMk continuous_id) fun p ↦ ⟨hx, mem_univ p⟩)
  have h_comp : Continuous (fun p : ℝ ↦
      (iteratedFDeriv ℝ j K (x, p)).compContinuousLinearMap (fun _ : Fin j ↦ inl_clm)) :=
    (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin j ↦ inl_clm)).continuous.comp h_slice_cont
  exact h_comp.congr fun p ↦ (h_eq_inl p).symm

private lemma hasFTaylorSeries_invFourierLine_param_M {d n : ℕ} {ε : ℝ}
    {f : 𝕊[d] → 𝕊[n] → ℝ → ℂ} (hε₀ : 0 < ε) (hf : IsAdmissibleScatteringData ε f)
    (m M : ℕ) (hM : m + 1 ≤ M) :
    ContDiffOn ℝ m (fun xyr : (𝔼[d] × 𝔼[n]) × ℝ ↦
        invFourierLine (iteratedDeriv M (fun q : ℝ ↦ twoSphereParamExt f (xyr.1, q))) xyr.2)
      ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ) := by
  let U : Set ((𝔼[d] × 𝔼[n]) × ℝ) := (({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ
  let V : Set (𝔼[d] × 𝔼[n]) := ({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ
  have hV_open : IsOpen V := isOpen_compl_singleton.prod isOpen_compl_singleton
  let g_M : (𝔼[d] × 𝔼[n]) → ℝ → ℂ := fun xy p ↦
    iteratedDeriv M (fun q : ℝ ↦ twoSphereParamExt f (xy, q)) p
  have hgM_cd : ContDiffOn ℝ ∞ (fun xyp : (𝔼[d] × 𝔼[n]) × ℝ ↦ g_M xyp.1 xyp.2) U :=
    contDiffOn_iteratedDeriv_p_twoSphereParamExt hf.1 M
  refine contDiffOn_of_locally_contDiffOn fun ⟨⟨x₀, y₀⟩, r₀⟩ ⟨⟨hx₀, hy₀⟩, _⟩ ↦ ?_
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  let r_sph : ℝ := min (‖x₀‖ / 2) (‖y₀‖ / 2)
  have hr_sph_pos : 0 < r_sph := lt_min (half_pos hx₀_pos) (half_pos hy₀_pos)
  let W : Set ((𝔼[d] × 𝔼[n]) × ℝ) :=
    (Metric.ball x₀ (‖x₀‖ / 2) ×ˢ Metric.ball y₀ (‖y₀‖ / 2)) ×ˢ Set.univ
  have hW_open : IsOpen W := (Metric.isOpen_ball.prod Metric.isOpen_ball).prod isOpen_univ
  have hW_mem : ((x₀, y₀), r₀) ∈ W := ⟨⟨Metric.mem_ball_self (half_pos hx₀_pos),
    Metric.mem_ball_self (half_pos hy₀_pos)⟩, mem_univ _⟩
  have hW_sub : W ⊆ U := by
    intro ⟨⟨x, y⟩, r⟩ ⟨⟨hx, hy⟩, _⟩
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · intro h0; rw [Metric.mem_ball, h0, dist_zero_left] at hx; linarith
    · intro h0; rw [Metric.mem_ball, h0, dist_zero_left] at hy; linarith
  have hW_rsph : ∀ xyr ∈ W, r_sph ≤ ‖xyr.1.1‖ ∧ r_sph ≤ ‖xyr.1.2‖ := by
    intro ⟨⟨x, y⟩, r⟩ ⟨⟨hx, hy⟩, _⟩
    have hx_ge : ‖x₀‖ / 2 ≤ ‖x‖ := by
      have h := norm_sub_norm_le x₀ x
      rw [← dist_eq_norm, dist_comm] at h
      linarith [Metric.mem_ball.mp hx]
    have hy_ge : ‖y₀‖ / 2 ≤ ‖y‖ := by
      have h := norm_sub_norm_le y₀ y
      rw [← dist_eq_norm, dist_comm] at h
      linarith [Metric.mem_ball.mp hy]
    exact ⟨(min_le_left _ _).trans hx_ge, (min_le_right _ _).trans hy_ge⟩
  refine ⟨W, hW_open, hW_mem, ?_⟩
  let fM : 𝕊[d] → 𝕊[n] → ℝ → ℂ := fun ζ σ p ↦ iteratedDeriv M (fun q ↦ f ζ σ q) p
  have hgM_homog : ∀ (p : ℝ) (xy : 𝔼[d] × 𝔼[n]), xy ∈ V →
      g_M xy p = twoSphereHomogExt (fun ζ σ ↦ fM ζ σ p) xy := by
    intro p ⟨x, y⟩ ⟨hx, hy⟩
    have hfun : (fun q : ℝ ↦ twoSphereParamExt f ((x, y), q)) =
        fun q : ℝ ↦ f ⟨‖x‖⁻¹ • x, inv_norm_smul_mem_sphere hx⟩
          ⟨‖y‖⁻¹ • y, inv_norm_smul_mem_sphere hy⟩ q := by
      funext q; rw [twoSphereParamExt_def, twoSphereHomogExt_of_ne_zero _ hx hy]
    dsimp only [g_M, fM]
    rw [hfun, twoSphereHomogExt_of_ne_zero _ hx hy]
  have hfM_cd : ∀ p : ℝ, ContDiffOn ℝ ∞ (twoSphereHomogExt (fun ζ σ ↦ fM ζ σ p)) V := by
    intro p
    refine (hgM_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun xy hxy ↦ ⟨hxy, mem_univ p⟩).congr fun xy hxy ↦ ?_
    exact (hgM_homog p xy hxy).symm
  have hfM_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ (α : (Fin d → ℕ) × (Fin n → ℕ)), multiIndexOrder α ≤ m →
      ∀ (θ : 𝕊[d]) (ω : 𝕊[n]) (p : ℝ),
        ‖twoSpherePartialDeriv α (fun ζ σ ↦ fM ζ σ p) θ ω‖ ≤
          B / (1 + |p|) ^ ((M : ℝ) + ε) := by
    have hM1 : 1 ≤ M := by omega
    choose C_fn hC_fn using fun α : (Fin d → ℕ) × (Fin n → ℕ) ↦ hf.2.2 M hM1 α
    let S_fin : Finset ((Fin d → ℕ) × (Fin n → ℕ)) :=
      (Finset.range (m + 1)).biUnion (prodMultiIndices d n)
    let B : ℝ := ∑ α ∈ S_fin, max (C_fn α) 0
    refine ⟨B, Finset.sum_nonneg fun _ _ ↦ le_max_right _ _, fun α hα θ ω p ↦ ?_⟩
    have hα_mem : α ∈ S_fin := Finset.mem_biUnion.mpr
      ⟨multiIndexOrder α, Finset.mem_range.mpr (Nat.lt_succ_of_le hα),
        mem_prodMultiIndices.mpr rfl⟩
    rw [twoSpherePartialDeriv_comm_iteratedDeriv_p hf.1 M α θ ω p]
    refine (hC_fn α θ ω p).trans ?_
    exact div_le_div_of_nonneg_right ((le_max_left (C_fn α) 0).trans
      (Finset.single_le_sum (fun β _ ↦ le_max_right (C_fn β) 0) hα_mem)) (by positivity)
  obtain ⟨B, hB_nn, hB⟩ := hfM_bd
  let K : ((𝔼[d] × 𝔼[n]) × ℝ) → ℝ → ℂ := fun xyr p ↦
    (2 * Real.pi : ℂ)⁻¹ * (Complex.exp (Complex.I * (p : ℂ) * (xyr.2 : ℂ)) * g_M xyr.1 p)
  have hK_eq : ∀ xyr ∈ W, invFourierLine (fun q ↦ g_M xyr.1 q) xyr.2 = ∫ p : ℝ, K xyr p :=
    fun xyr _ ↦ by dsimp only [K]; rw [invFourierLine_def, integral_const_mul]
  have hK_cd : ∀ p : ℝ, ContDiffOn ℝ m (fun xyr ↦ K xyr p) W := fun p ↦ by
    have he : ContDiffOn ℝ ∞ (fun xyr : (𝔼[d] × 𝔼[n]) × ℝ ↦
        Complex.exp (Complex.I * (p : ℂ) * (xyr.2 : ℂ))) W :=
      (Complex.contDiff_exp.comp (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp contDiff_snd))).contDiffOn
    have hg : ContDiffOn ℝ ∞ (fun xyr : (𝔼[d] × 𝔼[n]) × ℝ ↦ g_M xyr.1 p) W :=
      hgM_cd.comp (contDiff_fst.prodMk contDiff_const).contDiffOn
        fun xyr hx ↦ ⟨(hW_sub hx).1, mem_univ p⟩
    exact (contDiffOn_const.mul (he.mul hg)).of_le (mod_cast le_top)
  let p_K := fun (xyr : (𝔼[d] × 𝔼[n]) × ℝ) (p : ℝ) (j : ℕ) ↦
    iteratedFDeriv ℝ j (fun z ↦ K z p) xyr
  have hK_bound_j : ∀ j : ℕ, j ≤ m → ∃ D_j : ℝ, 0 ≤ D_j ∧
      ∀ xyr ∈ W, ∀ p : ℝ, ‖p_K xyr p j‖ ≤ D_j / (1 + |p|) ^ (1 + ε) := fun j hj ↦ by
    let D_j : ℝ := (2 * Real.pi)⁻¹ * ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * (twoSphereHomogBoundConst d n (j - i) r_sph * B)
    have hD_nn : 0 ≤ D_j := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (twoSphereHomogBoundConst_nonneg d n (j - i) hr_sph_pos.le) hB_nn))
    refine ⟨D_j, hD_nn, fun xyr hx p ↦ ?_⟩
    let e_p : ((𝔼[d] × 𝔼[n]) × ℝ) → ℂ := fun z ↦ Complex.exp (Complex.I * (p : ℂ) * (z.2 : ℂ))
    let H_p : ((𝔼[d] × 𝔼[n]) × ℝ) → ℂ := fun z ↦ g_M z.1 p
    have he_cd : ContDiffOn ℝ ∞ e_p W :=
      (Complex.contDiff_exp.comp (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp contDiff_snd))).contDiffOn
    have hH_cd : ContDiffOn ℝ ∞ H_p W :=
      hgM_cd.comp (contDiff_fst.prodMk contDiff_const).contDiffOn
        fun z hz ↦ ⟨(hW_sub hz).1, mem_univ p⟩
    have he_norm : ∀ i : ℕ, ‖iteratedFDeriv ℝ i e_p xyr‖ ≤ |p| ^ i := fun i ↦ by
      let L_p : ((𝔼[d] × 𝔼[n]) × ℝ) →L[ℝ] ℂ :=
        (Complex.I * (p : ℂ)) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ (𝔼[d] × 𝔼[n]) ℝ))
      have hLp_eq : e_p = fun z ↦ Complex.exp (L_p z) := by
        funext z; dsimp only [e_p, L_p]; simp [smul_eq_mul]
      have hLp_norm : ‖L_p‖ ≤ |p| := by
        refine ContinuousLinearMap.opNorm_le_bound L_p (abs_nonneg p) fun ⟨u, t⟩ ↦ ?_
        dsimp only [L_p]
        change ‖(Complex.I * (p : ℂ)) • ((t : ℂ))‖ ≤ |p| * ‖(u, t)‖
        rw [smul_eq_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (le_max_right ‖u‖ ‖t‖) (abs_nonneg p)
      have hg_deriv : ∀ z : (𝔼[d] × 𝔼[n]) × ℝ,
          HasFDerivAt (fun w ↦ Complex.exp (L_p w)) (Complex.exp (L_p z) • L_p) z := fun z ↦ by
        have h_exp : HasFDerivAt Complex.exp (ContinuousLinearMap.smulRight
            (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L_p z))) (L_p z) :=
          (Complex.hasDerivAt_exp (L_p z)).hasFDerivAt
        refine ((h_exp.restrictScalars ℝ).comp z L_p.hasFDerivAt).congr_fderiv ?_
        exact ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul, mul_comm]
      have hg_it : ∀ (m' : ℕ) (z : (𝔼[d] × 𝔼[n]) × ℝ)
          (vs : Fin m' → (𝔼[d] × 𝔼[n]) × ℝ),
          iteratedFDeriv ℝ m' (fun w ↦ Complex.exp (L_p w)) z vs =
            Complex.exp (L_p z) * ∏ idx : Fin m', L_p (vs idx) := by
        intro m'; induction m' with
        | zero => intro z vs; simp
        | succ m' ihm =>
          intro z vs
          have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m' (fun w ↦ Complex.exp (L_p w))) z :=
            (Complex.contDiff_exp.comp L_p.contDiff).differentiable_iteratedFDeriv
              (by exact_mod_cast WithTop.coe_lt_top m' : (m' : WithTop ℕ∞) < ∞) z
          rw [hdiff.iteratedFDeriv_succ_apply_left']
          have hcongr : (fun w ↦ iteratedFDeriv ℝ m' (fun w' ↦ Complex.exp (L_p w')) w
                (Fin.tail vs)) =
              fun w ↦ Complex.exp (L_p w) * ∏ idx : Fin m', L_p (Fin.tail vs idx) :=
            funext fun w ↦ ihm w (Fin.tail vs)
          rw [hcongr]
          have hd : HasFDerivAt
              (fun w ↦ Complex.exp (L_p w) * ∏ idx : Fin m', L_p (Fin.tail vs idx))
              ((∏ idx : Fin m', L_p (Fin.tail vs idx)) • (Complex.exp (L_p z) • L_p)) z :=
            ((hg_deriv z).mul_const _).congr_fderiv
              (ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul, mul_comm])
          rw [hd.fderiv]
          simp only [smul_apply, smul_eq_mul, Fin.tail]
          rw [Fin.prod_univ_succ]; ring
      have hexp1 : ‖Complex.exp (L_p xyr)‖ = 1 := by
        dsimp only [L_p]
        change ‖Complex.exp ((Complex.I * (p : ℂ)) • (xyr.2 : ℂ))‖ = 1
        rw [smul_eq_mul, show (Complex.I * (p : ℂ)) * (xyr.2 : ℂ) =
          ((p * xyr.2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have hprod_Lp : ∀ (k : ℕ) (ws : Fin k → (𝔼[d] × 𝔼[n]) × ℝ),
          (∏ idx : Fin k, ‖L_p (ws idx)‖) ≤ ∏ idx : Fin k, |p| * ‖ws idx‖ := by
        intro k; induction k with
        | zero => intro ws; simp
        | succ k ihk =>
          intro ws
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
          exact mul_le_mul
            ((L_p.le_opNorm _).trans (mul_le_mul_of_nonneg_right hLp_norm (norm_nonneg _)))
            (ihk (fun idx ↦ ws idx.succ)) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (mul_nonneg (abs_nonneg p) (norm_nonneg _))
      change ‖iteratedFDeriv ℝ i (fun z ↦ Complex.exp (L_p z)) xyr‖ ≤ |p| ^ i
      refine ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg (abs_nonneg p) i) fun vs ↦ ?_
      rw [hg_it, norm_mul, hexp1, one_mul, norm_prod]
      calc (∏ idx : Fin i, ‖L_p (vs idx)‖)
          ≤ ∏ idx : Fin i, |p| * ‖vs idx‖ := hprod_Lp i vs
        _ = |p| ^ i * ∏ idx : Fin i, ‖vs idx‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hH_norm : ∀ m' : ℕ, m' ≤ j →
        ‖iteratedFDeriv ℝ m' H_p xyr‖ ≤
          twoSphereHomogBoundConst d n m' r_sph * (B / (1 + |p|) ^ ((M : ℝ) + ε)) := by
      intro m' hm'
      let Pr : ((𝔼[d] × 𝔼[n]) × ℝ) →L[ℝ] (𝔼[d] × 𝔼[n]) := ContinuousLinearMap.fst ℝ (𝔼[d] × 𝔼[n]) ℝ
      have hPr_norm : ‖Pr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound Pr zero_le_one fun ⟨u, t⟩ ↦
        by simp [Pr]
      have hev_H : H_p =ᶠ[𝓝 xyr] (twoSphereHomogExt (fun ζ σ ↦ fM ζ σ p)) ∘ Pr := by
        filter_upwards [hW_open.mem_nhds hx] with z hz
        dsimp only [H_p, Function.comp_apply, Pr]
        exact hgM_homog p z.1 (hW_sub hz).1
      rw [(hev_H.iteratedFDeriv ℝ m').eq_of_nhds]
      have h_clm := contDiffOn_iteratedFDeriv_comp_right Pr hV_open (hfM_cd p) m' (hW_sub hx).1
      have hxrs := hW_rsph xyr hx
      have h2sp_bd : ‖iteratedFDeriv ℝ m' (twoSphereHomogExt (fun ζ σ ↦ fM ζ σ p)) (Pr xyr)‖ ≤
          twoSphereHomogBoundConst d n m' r_sph * (B / (1 + |p|) ^ ((M : ℝ) + ε)) :=
        norm_iteratedFDeriv_twoSphereHomogExt_le (hfM_cd p)
          (fun α hα θ ω ↦ hB α ((hα.trans hm').trans hj) θ ω p)
          hr_sph_pos hxrs.1 hxrs.2 le_rfl
      calc ‖iteratedFDeriv ℝ m' ((twoSphereHomogExt (fun ζ σ ↦ fM ζ σ p)) ∘ Pr) xyr‖
          ≤ ‖iteratedFDeriv ℝ m' (twoSphereHomogExt (fun ζ σ ↦ fM ζ σ p)) (Pr xyr)‖ *
              ‖Pr‖ ^ m' := by
            rw [h_clm]
            exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
              (mul_le_mul_of_nonneg_left (by simp [Finset.prod_const]) (norm_nonneg _))
        _ ≤ (twoSphereHomogBoundConst d n m' r_sph * (B / (1 + |p|) ^ ((M : ℝ) + ε))) * 1 ^ m' :=
            mul_le_mul h2sp_bd ((pow_le_one₀ (norm_nonneg Pr) hPr_norm).trans_eq (one_pow m').symm)
              (pow_nonneg (norm_nonneg Pr) m')
              (mul_nonneg (twoSphereHomogBoundConst_nonneg d n m' hr_sph_pos.le) (by positivity))
        _ = twoSphereHomogBoundConst d n m' r_sph * (B / (1 + |p|) ^ ((M : ℝ) + ε)) := by
            rw [one_pow, mul_one]
    have hK_fun : (fun z ↦ K z p) = (2 * Real.pi : ℂ)⁻¹ • (fun z ↦ e_p z * H_p z) := by
      funext z; simp [K, e_p, H_p, smul_eq_mul]
    rw [show p_K xyr p j = iteratedFDeriv ℝ j (fun z ↦ K z p) xyr from rfl, hK_fun,
      ← iteratedFDerivWithin_of_isOpen j hW_open hx,
      iteratedFDerivWithin_const_smul_apply (f := fun z ↦ e_p z * H_p z)
        (((he_cd.mul hH_cd).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt hx)
        hW_open.uniqueDiffOn hx,
      norm_smul, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
    have hmul_le := norm_iteratedFDerivWithin_mul_le he_cd hH_cd hW_open.uniqueDiffOn hx
      (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤))
    have h_inner_le : ‖iteratedFDerivWithin ℝ j (fun z ↦ e_p z * H_p z) W xyr‖ ≤
        (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (twoSphereHomogBoundConst d n (j - i) r_sph * B)) / (1 + |p|) ^ (1 + ε) := by
      have hpow_le : (1 + |p|) ^ j / (1 + |p|) ^ ((M : ℝ) + ε) ≤ 1 / (1 + |p|) ^ (1 + ε) := by
        have hle_exp : (j : ℝ) + (1 + ε) ≤ (M : ℝ) + ε := by
          have h1 : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (Nat.add_le_add_right hj 1).trans hM
          linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
          ← Real.rpow_natCast (1 + |p|) j, ← Real.rpow_add (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p]) hle_exp
      have h_sum1 : ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i e_p W xyr‖ *
            ‖iteratedFDerivWithin ℝ (j - i) H_p W xyr‖ ≤
          ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (1 + |p|) ^ j *
            (twoSphereHomogBoundConst d n (j - i) r_sph * (B / (1 + |p|) ^ ((M : ℝ) + ε))) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [iteratedFDerivWithin_of_isOpen i hW_open hx,
          iteratedFDerivWithin_of_isOpen (j - i) hW_open hx]
        have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 : ‖iteratedFDeriv ℝ i e_p xyr‖ ≤ (1 + |p|) ^ j :=
          (he_norm i).trans ((pow_le_pow_left₀ (abs_nonneg p) (by linarith) i).trans
            (pow_le_pow_right₀ (by linarith [abs_nonneg p]) hi_le))
        have h2 := hH_norm (j - i) (Nat.sub_le j i)
        gcongr
      refine hmul_le.trans (h_sum1.trans ?_)
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hnn : 0 ≤ (j.choose i : ℝ) * (twoSphereHomogBoundConst d n (j - i) r_sph * B) :=
        mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (twoSphereHomogBoundConst_nonneg d n (j - i) hr_sph_pos.le) hB_nn)
      calc (j.choose i : ℝ) * (1 + |p|) ^ j *
              (twoSphereHomogBoundConst d n (j - i) r_sph * (B / (1 + |p|) ^ ((M : ℝ) + ε)))
          = ((j.choose i : ℝ) * (twoSphereHomogBoundConst d n (j - i) r_sph * B)) *
              ((1 + |p|) ^ j / (1 + |p|) ^ ((M : ℝ) + ε)) := by ring
        _ ≤ ((j.choose i : ℝ) * (twoSphereHomogBoundConst d n (j - i) r_sph * B)) *
              (1 / (1 + |p|) ^ (1 + ε)) := mul_le_mul_of_nonneg_left hpow_le hnn
        _ = (j.choose i : ℝ) * (twoSphereHomogBoundConst d n (j - i) r_sph * B) /
              (1 + |p|) ^ (1 + ε) := by ring
    dsimp only [D_j]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h_inner_le (by positivity)
  choose D_fn hD_fn_nn hD_fn_bd using fun j : {j : ℕ // j ≤ m} ↦ hK_bound_j j.1 j.2
  let bound_m : ℕ → ℝ → ℝ := fun j p ↦
    if hj : j ≤ m then D_fn ⟨j, hj⟩ / (1 + |p|) ^ (1 + ε) else 0
  have hbound_int : ∀ j : ℕ, (j : WithTop ℕ∞) ≤ m → Integrable (bound_m j) volume := by
    intro j hj
    have hj' : j ≤ m := by exact_mod_cast hj
    have hnn : ∀ p : ℝ, 0 ≤ D_fn ⟨j, hj'⟩ / (1 + |p|) ^ (1 + ε) := fun p ↦
      div_nonneg (hD_fn_nn ⟨j, hj'⟩) (Real.rpow_nonneg (by positivity) _)
    have hC : Integrable (fun p : ℝ ↦ ((D_fn ⟨j, hj'⟩ / (1 + |p|) ^ (1 + ε) : ℝ) : ℂ)) volume :=
      integrable_of_rpow_bound hε₀
        (Complex.continuous_ofReal.comp (continuous_const.div
          ((continuous_const.add continuous_abs).rpow_const fun q : ℝ ↦
            Or.inl (by dsimp only [Pi.add_apply]; linarith [abs_nonneg q]))
          fun q : ℝ ↦ (Real.rpow_pos_of_pos (by dsimp only [Pi.add_apply]; linarith [abs_nonneg q])
            _).ne')).aestronglyMeasurable
        fun p ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hnn p)]
    exact hC.norm.congr (.of_forall fun p ↦ by
      dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg (hnn p)]; simp [bound_m, hj'])
  have hp_meas : ∀ xyr ∈ W, ∀ j : ℕ, (j : WithTop ℕ∞) ≤ m →
      AEStronglyMeasurable (fun p : ℝ ↦ p_K xyr p j) volume := by
    intro xyr hx j _
    have hK_joint : ContDiffOn ℝ ∞ (fun zp : ((𝔼[d] × 𝔼[n]) × ℝ) × ℝ ↦ K zp.1 zp.2)
        (W ×ˢ Set.univ) := by
      have he : ContDiffOn ℝ ∞ (fun zp : ((𝔼[d] × 𝔼[n]) × ℝ) × ℝ ↦
          Complex.exp (Complex.I * (zp.2 : ℂ) * (zp.1.2 : ℂ))) (W ×ˢ Set.univ) :=
        (Complex.contDiff_exp.comp ((contDiff_const.mul
          (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul
            (Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)))).contDiffOn
      have hg : ContDiffOn ℝ ∞ (fun zp : ((𝔼[d] × 𝔼[n]) × ℝ) × ℝ ↦ g_M zp.1.1 zp.2)
          (W ×ˢ Set.univ) :=
        hgM_cd.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
          fun zp hzp ↦ ⟨(hW_sub hzp.1).1, mem_univ _⟩
      exact contDiffOn_const.mul (he.mul hg)
    exact (continuous_iteratedFDeriv_fst_of_contDiffOn hW_open hK_joint hx j).aestronglyMeasurable
  have hp_bound : ∀ᵐ p ∂volume, ∀ xyr ∈ W, ∀ j : ℕ, (j : WithTop ℕ∞) ≤ m →
      ‖p_K xyr p j‖ ≤ bound_m j p :=
    .of_forall fun p xyr hx j hj ↦ by
      have hj' : j ≤ m := by exact_mod_cast hj
      simp only [bound_m, hj', ↓reduceDIte]
      exact hD_fn_bd ⟨j, hj'⟩ xyr hx p
  have htaylor := hasFTaylorSeriesUpToOn_integral_of_le_bound hW_open hp_meas hp_bound
    hbound_int (.of_forall fun p ↦
      (ContDiffOn.ftaylorSeriesWithin (hK_cd p) hW_open.uniqueDiffOn).congr_series
        fun j _ xyr hx ↦ iteratedFDerivWithin_of_isOpen j hW_open hx)
  exact (htaylor.contDiffOn.congr fun xyr hx ↦ hK_eq xyr hx).mono Set.inter_subset_right

private lemma regularInvFourier_eq_pow_mul_invFourierLine_slice {d n : ℕ} {ε : ℝ}
    {f : 𝕊[d] → 𝕊[n] → ℝ → ℂ} (hε₀ : 0 < ε) (hf : IsAdmissibleScatteringData ε f)
    {M : ℕ} (hM : 1 ≤ M) (θ : 𝕊[d]) (ω : 𝕊[n]) {r : ℝ} (hr : r ≠ 0) :
    regularInvFourier (fun p : ℝ ↦ f θ ω p) r =
      (Complex.I / (r : ℂ)) ^ M *
        invFourierLine (iteratedDeriv M (fun q : ℝ ↦ f θ ω q)) r := by
  have hsl := isAdmissibleScatteringData_slice hf (0, 0) θ ω
  simp only [twoSpherePartialDeriv_zero] at hsl
  obtain ⟨hf_sm, _, _, C_fn, hC⟩ := hsl
  have hC0 : ∀ k : Fin (M + 1), ∃ B : ℝ, ∀ p : ℝ,
      1 ≤ k.1 → ‖iteratedDeriv k.1 (fun q : ℝ ↦ f θ ω q) p‖ ≤ B / (1 + |p|) ^ ((k.1 : ℝ) + ε) :=
    fun k ↦ if hk : 1 ≤ k.1 then ⟨max (C_fn k.1) 0, fun p _ ↦ (hC k.1 hk p).trans
      (div_le_div_of_nonneg_right (le_max_left _ 0) (by positivity))⟩
    else ⟨0, fun _ h ↦ absurd h hk⟩
  choose C0 hC0 using hC0
  let C_max : ℝ := ∑ k : Fin (M + 1), max (C0 k) 0
  have hf_bd : ∀ k : ℕ, 1 ≤ k → k ≤ M → ∀ p : ℝ,
      ‖iteratedDeriv k (fun q : ℝ ↦ f θ ω q) p‖ ≤ C_max / (1 + |p|) ^ ((k : ℝ) + ε) := by
    intro k hk1 hkM p
    let kf : Fin (M + 1) := ⟨k, Nat.lt_succ_of_le hkM⟩
    refine (hC0 kf p hk1).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact (le_max_left _ 0).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (C0 j) 0) (Finset.mem_univ kf))
  let C_top : ℝ := max C_max (max (C_fn (M + 1)) 0)
  have hC1 : 0 ≤ C_top := le_max_of_le_right (le_max_right _ 0)
  have hf_bd' : ∀ k : ℕ, 1 ≤ k → k ≤ M + 1 → ∀ p : ℝ,
      ‖iteratedDeriv k (fun q : ℝ ↦ f θ ω q) p‖ ≤ C_top / (1 + |p|) ^ ((k : ℝ) + ε) := by
    intro k hk1 hkM p
    by_cases hk : k ≤ M
    · exact (hf_bd k hk1 hk p).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    · obtain rfl : k = M + 1 := by omega
      exact (hC (M + 1) (by omega) p).trans
        (div_le_div_of_nonneg_right ((le_max_left _ 0).trans (le_max_right _ _)) (by positivity))
  have hM_iter : ∀ j : ℕ, 1 ≤ j → j ≤ M →
      regularInvFourier (fun p : ℝ ↦ f θ ω p) r =
        (Complex.I / (r : ℂ)) ^ j *
          invFourierLine (iteratedDeriv j (fun q : ℝ ↦ f θ ω q)) r := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base => intro _; rw [regularInvFourier_of_ne_zero _ hr, iteratedDeriv_one, pow_one]
    | succ j hj1 ih =>
      intro hjM
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.sub_add_cancel hj1).symm⟩
      have h_step := regularInvFourier_deriv_eq (C1 := C_top) (C2 := C_top) hε₀
        ((contDiff_iteratedDeriv_of_infty m hf_sm).of_le (by simp))
        (fun p ↦ by
          rw [← iteratedDeriv_succ]
          exact (hf_bd' (m + 1) (Nat.succ_pos m) (by omega) p).trans
            (div_le_div_of_nonneg_left hC1 (by positivity)
              (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p])
                (by
                  have hm_le : (1 : ℝ) + ε ≤ (m : ℝ) + 1 + ε := by
                    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
                  convert hm_le using 1; push_cast; ring))))
        (fun p ↦ by
          rw [show iteratedDeriv 2 (iteratedDeriv m (fun p : ℝ ↦ f θ ω p)) p =
              iteratedDeriv (m + 2) (fun p : ℝ ↦ f θ ω p) p by
            simp only [iteratedDeriv_succ, iteratedDeriv_zero]]
          exact (hf_bd' (m + 2) (by omega) (by omega) p).trans
            (div_le_div_of_nonneg_left hC1 (by positivity)
              (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p])
                (by have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; push_cast; linarith))))
        r hr
      rw [regularInvFourier_of_ne_zero _ hr, regularInvFourier_of_ne_zero _ hr,
        ← iteratedDeriv_succ, ← iteratedDeriv_succ] at h_step
      have h_rec : invFourierLine (iteratedDeriv (m + 1) (fun q : ℝ ↦ f θ ω q)) r =
          (Complex.I / (r : ℂ)) *
            invFourierLine (iteratedDeriv (m + 1 + 1) (fun q : ℝ ↦ f θ ω q)) r := by
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
        calc invFourierLine (iteratedDeriv (m + 1) (fun q : ℝ ↦ f θ ω q)) r
            = (-Complex.I * (r : ℂ) *
                ((Complex.I / (r : ℂ)) *
                  invFourierLine (iteratedDeriv (m + 1) (fun q : ℝ ↦ f θ ω q)) r)) := by
              field_simp [hrC]; rw [Complex.I_sq]; ring
          _ = (Complex.I / (r : ℂ)) *
                invFourierLine (iteratedDeriv (m + 1 + 1) (fun q : ℝ ↦ f θ ω q)) r := h_step.symm
      rw [ih (Nat.le_of_succ_le hjM), h_rec, pow_succ]; ring
  exact hM_iter M hM le_rfl

/-- Joint `C^∞` smoothness of `(x, y, r) ↦ regularInvFourier (twoSphereParamExt f ((x, y), ·)) r`
on `(𝔼[d] \ {0}) × (𝔼[n] \ {0}) × (0, ∞)`. -/
lemma regularInvFourier_param_contDiffOn {d n : ℕ} {ε : ℝ}
    {f : 𝕊[d] → 𝕊[n] → ℝ → ℂ} (hε₀ : 0 < ε) (hf : IsAdmissibleScatteringData ε f) :
    ContDiffOn ℝ ∞ (fun xyr : (𝔼[d] × 𝔼[n]) × ℝ ↦
        regularInvFourier (fun p : ℝ ↦ twoSphereParamExt f (xyr.1, p)) xyr.2)
      ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.Ioi (0 : ℝ)) := by
  let U : Set ((𝔼[d] × 𝔼[n]) × ℝ) :=
    (({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.Ioi (0 : ℝ)
  rw [contDiffOn_iff_forall_nat_le]
  intro m _
  let M : ℕ := m + 1
  have h_inv_cd : ContDiffOn ℝ m (fun xyr : (𝔼[d] × 𝔼[n]) × ℝ ↦
      invFourierLine (iteratedDeriv M (fun q : ℝ ↦ twoSphereParamExt f (xyr.1, q))) xyr.2) U :=
    (hasFTaylorSeries_invFourierLine_param_M hε₀ hf m M le_rfl).mono
      (fun ⟨⟨x, y⟩, r⟩ ⟨⟨hx, hy⟩, _⟩ ↦ ⟨⟨hx, hy⟩, mem_univ _⟩)
  have h_pow_cd : ContDiffOn ℝ m (fun xyr : (𝔼[d] × 𝔼[n]) × ℝ ↦
      (Complex.I / (xyr.2 : ℂ)) ^ M) U := by
    have h1 : ContDiffOn ℝ ∞ (fun xyr : (𝔼[d] × 𝔼[n]) × ℝ ↦
        Complex.I * (((xyr.2 : ℝ)⁻¹ : ℝ) : ℂ)) U :=
      contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((contDiffOn_snd (𝕜 := ℝ)).inv fun _ hx ↦ hx.2.ne'))
    refine ((h1.pow M).of_le (mod_cast le_top)).congr fun xyr _ ↦ ?_
    simp [div_eq_mul_inv]
  refine (h_pow_cd.mul h_inv_cd).congr fun ⟨⟨x, y⟩, r⟩ ⟨⟨hx, hy⟩, hr⟩ ↦ ?_
  dsimp only [M]
  let θ : 𝕊[d] := ⟨‖x‖⁻¹ • x, inv_norm_smul_mem_sphere hx⟩
  let ω : 𝕊[n] := ⟨‖y‖⁻¹ • y, inv_norm_smul_mem_sphere hy⟩
  have hfun : (fun q : ℝ ↦ twoSphereParamExt f ((x, y), q)) = fun q : ℝ ↦ f θ ω q := by
    funext q; rw [twoSphereParamExt_def, twoSphereHomogExt_of_ne_zero _ hx hy]
  rw [hfun]
  exact regularInvFourier_eq_pow_mul_invFourierLine_slice hε₀ hf (Nat.succ_pos m) θ ω hr.ne'

private lemma lineDeriv_invFourierLine_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV_open : IsOpen V) {ε : ℝ} (hε₀ : 0 < ε) (G : E × ℝ → ℂ)
    (hG_cd : ContDiffOn ℝ ∞ G (V ×ˢ Set.univ))
    (hG_bd : ∀ z₀ ∈ V, ∃ δ > 0, ∃ B ≥ 0, Metric.ball z₀ δ ⊆ V ∧ ∀ z ∈ Metric.ball z₀ δ, ∀ p : ℝ,
      ‖G (z, p)‖ ≤ B / (1 + |p|) ^ (1 + ε) ∧
      ‖fderiv ℝ (fun w ↦ G (w, p)) z‖ ≤ B / (1 + |p|) ^ (1 + ε))
    (v z : E) (hz : z ∈ V) (r : ℝ) :
    lineDeriv ℝ (fun w ↦ invFourierLine (fun p ↦ G (w, p)) r) z v =
      invFourierLine (fun p ↦ lineDeriv ℝ (fun w ↦ G (w, p)) z v) r := by
  have hU_open : IsOpen (V ×ˢ (Set.univ : Set ℝ)) := hV_open.prod isOpen_univ
  obtain ⟨δ, hδ_pos, B, hB_nn, hB_sub, hB_bd⟩ := hG_bd z hz
  by_cases hv : v = 0
  · subst hv; simp [lineDeriv_zero, invFourierLine_def]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let δt : ℝ := δ / (2 * ‖v‖)
  have hδt_pos : 0 < δt := by positivity
  let γ : ℝ → E := fun t ↦ z + t • v
  have hγ_mem : ∀ t ∈ Metric.ball (0 : ℝ) δt, γ t ∈ Metric.ball z δ := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [Metric.mem_ball, dist_eq_norm, show γ t - z = t • v by simp [γ], norm_smul,
      Real.norm_eq_abs]
    calc |t| * ‖v‖ < δt * ‖v‖ := mul_lt_mul_of_pos_right ht hv_pos
      _ = δ / 2 := by dsimp only [δt]; field_simp [hv_pos.ne']
      _ < δ := half_lt_self hδ_pos
  let F : ℝ → ℝ → ℂ := fun t p ↦ Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * G (γ t, p)
  let F' : ℝ → ℝ → ℂ := fun t p ↦
    Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * lineDeriv ℝ (fun w ↦ G (w, p)) (γ t) v
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) volume := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδt_pos] with t ht
    have hGc : Continuous (fun p : ℝ ↦ G (γ t, p)) :=
      (continuousOn_iff_continuous_domRestrict.mp hG_cd.continuousOn).comp
        (Continuous.subtype_mk (continuous_const.prodMk continuous_id)
          fun p ↦ ⟨hB_sub (hγ_mem t ht), mem_univ p⟩)
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hGc.aestronglyMeasurable
  have hF_int : Integrable (F 0) volume := by
    have hGc : Continuous (fun p : ℝ ↦ G (γ 0, p)) :=
      (continuousOn_iff_continuous_domRestrict.mp hG_cd.continuousOn).comp
        (Continuous.subtype_mk (continuous_const.prodMk continuous_id)
          fun p : ℝ ↦ ⟨by simpa [γ] using hz, mem_univ p⟩)
    have hG0 := integrable_of_rpow_bound hε₀ hGc.aestronglyMeasurable
      (fun p ↦ by simpa [γ] using (hB_bd z (Metric.mem_ball_self hδ_pos) p).1)
    exact integrable_cexp_mul_decay hG0 r
  have hG_diff : DifferentiableOn ℝ G (V ×ˢ Set.univ) := hG_cd.differentiableOn (by simp)
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    have h_eq : F' 0 = fun p : ℝ ↦
        Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * fderiv ℝ G (z, p) (v, 0) := by
      funext p
      dsimp only [F', γ]; simp only [zero_smul, add_zero]
      have hd : HasFDerivAt G (fderiv ℝ G (z, p)) (z, p) :=
        (hG_diff.differentiableAt (hU_open.mem_nhds ⟨hz, mem_univ p⟩)).hasFDerivAt
      let ι_p : E → E × ℝ := fun w ↦ (w, p)
      have hι : HasFDerivAt ι_p (ContinuousLinearMap.inl ℝ E ℝ) z :=
        (hasFDerivAt_id z).prodMk (hasFDerivAt_const p z)
      have hcomp := hd.comp z hι
      change _ = Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * (fderiv ℝ G (z, p)) (v, 0)
      rw [show lineDeriv ℝ (fun w ↦ G (w, p)) z v = lineDeriv ℝ (G ∘ ι_p) z v from rfl,
        (hcomp.hasLineDerivAt v).lineDeriv]
      simp [ContinuousLinearMap.inl_apply]
    rw [h_eq]
    have hfc_cont : Continuous (fun p : ℝ ↦ fderiv ℝ G (z, p) (v, 0)) := by
      have hfderiv_cont : ContinuousOn (fderiv ℝ G) (V ×ˢ Set.univ) :=
        hG_cd.continuousOn_fderiv_of_isOpen hU_open (by simp)
      exact (ContinuousLinearMap.apply ℝ ℂ (v, 0)).continuous.comp
        ((continuousOn_iff_continuous_domRestrict.mp hfderiv_cont).comp
          (Continuous.subtype_mk (continuous_const.prodMk continuous_id)
            fun p ↦ ⟨hz, mem_univ p⟩))
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hfc_cont.aestronglyMeasurable
  let bound_f : ℝ → ℝ := fun p ↦ (B * ‖v‖) / (1 + |p|) ^ (1 + ε)
  have hnn : ∀ p : ℝ, 0 ≤ (B * ‖v‖) / (1 + |p|) ^ (1 + ε) := fun p ↦
    div_nonneg (mul_nonneg hB_nn (norm_nonneg v)) (Real.rpow_nonneg (by positivity) _)
  have hbound_int : Integrable bound_f volume := by
    have hC : Integrable (fun p : ℝ ↦ (((B * ‖v‖) / (1 + |p|) ^ (1 + ε) : ℝ) : ℂ)) volume :=
      integrable_of_rpow_bound hε₀
        (Complex.continuous_ofReal.comp (continuous_const.div
          ((continuous_const.add continuous_abs).rpow_const fun q : ℝ ↦
            Or.inl (by dsimp only [Pi.add_apply]; linarith [abs_nonneg q]))
          fun q : ℝ ↦ (Real.rpow_pos_of_pos
            (by dsimp only [Pi.add_apply]; linarith [abs_nonneg q]) _).ne')).aestronglyMeasurable
        fun p ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hnn p)]
    exact hC.norm.congr (.of_forall fun p ↦ by
      dsimp only [bound_f]; rw [Complex.norm_real, Real.norm_of_nonneg (hnn p)])
  have hd_w_all : ∀ (p : ℝ) {t : ℝ}, t ∈ Metric.ball (0 : ℝ) δt →
      DifferentiableAt ℝ (fun w ↦ G (w, p)) (γ t) := by
    intro p t ht
    have hd : HasFDerivAt G (fderiv ℝ G (γ t, p)) (γ t, p) :=
      (hG_diff.differentiableAt (hU_open.mem_nhds ⟨hB_sub (hγ_mem t ht), mem_univ p⟩)).hasFDerivAt
    exact (hd.comp (γ t)
      ((hasFDerivAt_id (γ t)).prodMk (hasFDerivAt_const p (γ t)))).differentiableAt
  have h_bound_norm : ∀ᵐ p ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) δt, ‖F' t p‖ ≤ bound_f p := by
    refine .of_forall fun p t ht ↦ ?_
    dsimp only [F', bound_f]
    rw [norm_mul, show Complex.I * (p : ℂ) * (r : ℂ) = ((p * r : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul,
      (hd_w_all p ht).lineDeriv_eq_fderiv]
    calc ‖fderiv ℝ (fun w ↦ G (w, p)) (γ t) v‖
        ≤ ‖fderiv ℝ (fun w ↦ G (w, p)) (γ t)‖ * ‖v‖ := (fderiv ℝ _ _).le_opNorm v
      _ ≤ (B / (1 + |p|) ^ (1 + ε)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (hB_bd (γ t) (hγ_mem t ht) p).2 (norm_nonneg v)
      _ = (B * ‖v‖) / (1 + |p|) ^ (1 + ε) := by ring
  have h_diff : ∀ᵐ p ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) δt,
      HasDerivAt (fun s ↦ F s p) (F' t p) t := by
    refine .of_forall fun p t ht ↦ ?_
    have hγ_d : HasDerivAt γ v t := by
      simpa [γ] using (hasDerivAt_id t).smul_const v |>.const_add z
    refine ((hd_w_all p ht).hasFDerivAt.comp_hasDerivAt t hγ_d |>.const_mul
      (Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)))).congr_deriv ?_
    dsimp only [F']; rw [(hd_w_all p ht).lineDeriv_eq_fderiv]
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 hδt_pos)
    hF_meas hF_int hF'_meas h_bound_norm hbound_int h_diff).2
  have h_fun_eq : (fun s : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, F s p) =
      fun s : ℝ ↦ invFourierLine (fun p ↦ G (γ s, p)) r := by
    funext s; dsimp only [F]; rw [invFourierLine_def]
  have h_val_eq : (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, F' 0 p =
      invFourierLine (fun p ↦ lineDeriv ℝ (fun w ↦ G (w, p)) z v) r := by
    dsimp only [F', γ]; simp only [zero_smul, add_zero]; rw [invFourierLine_def]
  have h_line_int : HasLineDerivAt ℝ (fun w ↦ invFourierLine (fun p ↦ G (w, p)) r)
      (invFourierLine (fun p ↦ lineDeriv ℝ (fun w ↦ G (w, p)) z v) r) z v := by
    change HasDerivAt (fun s : ℝ ↦ invFourierLine (fun p ↦ G (γ s, p)) r) _ 0
    rw [← h_fun_eq, ← h_val_eq]; exact hd_int.const_mul (2 * Real.pi : ℂ)⁻¹
  exact h_line_int.lineDeriv

/-- Commutation of spherical partial derivatives `twoSpherePartialDeriv α` with
`regularInvFourier` at any `r > 0`. -/
lemma regularInvFourier_partialDeriv_swap {d n : ℕ} {ε : ℝ}
    {f : 𝕊[d] → 𝕊[n] → ℝ → ℂ} (hε₀ : 0 < ε) (_hε₁ : ε < 1)
    (hf : IsAdmissibleScatteringData ε f) (α : (Fin d → ℕ) × (Fin n → ℕ)) :
    ∀ (θ : 𝕊[d]) (ω : 𝕊[n]) {r : ℝ}, 0 < r →
      twoSpherePartialDeriv α (fun ζ σ ↦ regularInvFourier (fun p ↦ f ζ σ p) r) θ ω =
        regularInvFourier (fun p : ℝ ↦ twoSpherePartialDeriv α (fun ζ σ ↦ f ζ σ p) θ ω) r := by
  let V : Set (𝔼[d] × 𝔼[n]) := ({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ
  have hV_open : IsOpen V := isOpen_compl_singleton.prod isOpen_compl_singleton
  let U : Set ((𝔼[d] × 𝔼[n]) × ℝ) := V ×ˢ Set.univ
  have h_comm_line := lineDeriv_invFourierLine_comm hV_open hε₀
  let deriv_p_ext : (𝔼[d] × 𝔼[n]) × ℝ → ℂ := fun zp ↦
    deriv (fun q : ℝ ↦ twoSphereParamExt f (zp.1, q)) zp.2
  have hdp_cd : ContDiffOn ℝ ∞ deriv_p_ext U := by
    refine (contDiffOn_iteratedDeriv_p_twoSphereParamExt hf.1 1).congr fun zp _ ↦ ?_
    rw [iteratedDeriv_one]
  have h_ds_cd_bd : ∀ (ds' : List (𝔼[d] × 𝔼[n])),
      ContDiffOn ℝ ∞ (fun zp : (𝔼[d] × 𝔼[n]) × ℝ ↦
        ds'.foldr (fun v H z ↦ lineDeriv ℝ H z v) (fun z ↦ deriv_p_ext (z, zp.2)) zp.1) U ∧
      (∀ z₀ ∈ V, ∃ δ > 0, ∃ B ≥ 0, Metric.ball z₀ δ ⊆ V ∧ ∀ z ∈ Metric.ball z₀ δ, ∀ p : ℝ,
        ‖ds'.foldr (fun v H w ↦ lineDeriv ℝ H w v) (fun w ↦ deriv_p_ext (w, p)) z‖ ≤
          B / (1 + |p|) ^ (1 + ε) ∧
        ‖fderiv ℝ (fun w ↦ ds'.foldr (fun v H u ↦ lineDeriv ℝ H u v)
          (fun u ↦ deriv_p_ext (u, p)) w) z‖ ≤ B / (1 + |p|) ^ (1 + ε)) := by
    intro ds'
    let f1 : 𝕊[d] → 𝕊[n] → ℝ → ℂ := fun ζ σ p ↦ deriv (fun q ↦ f ζ σ q) p
    have hdp_homog : ∀ (p : ℝ) (w : 𝔼[d] × 𝔼[n]), w ∈ V →
        deriv_p_ext (w, p) = twoSphereHomogExt (fun ζ σ ↦ f1 ζ σ p) w := by
      intro p ⟨x, y⟩ ⟨hx, hy⟩
      have hfun : (fun q : ℝ ↦ twoSphereParamExt f ((x, y), q)) =
          fun q : ℝ ↦ f ⟨‖x‖⁻¹ • x, inv_norm_smul_mem_sphere hx⟩
            ⟨‖y‖⁻¹ • y, inv_norm_smul_mem_sphere hy⟩ q := by
        funext q; rw [twoSphereParamExt_def, twoSphereHomogExt_of_ne_zero _ hx hy]
      dsimp only [deriv_p_ext, f1]
      rw [hfun, twoSphereHomogExt_of_ne_zero _ hx hy]
    have hf1_cd : ∀ p : ℝ, ContDiffOn ℝ ∞ (twoSphereHomogExt (fun ζ σ ↦ f1 ζ σ p)) V := fun p ↦
      (hdp_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun w hw ↦ ⟨hw, mem_univ p⟩).congr fun w hw ↦ (hdp_homog p w hw).symm
    obtain ⟨heq_ds', hcd_ds'⟩ := lineDeriv_foldr_param_comm hV_open ds' deriv_p_ext hdp_cd
    refine ⟨hcd_ds'.congr fun ⟨xy, p⟩ ⟨hxy, _⟩ ↦ heq_ds' p hxy, ?_⟩
    intro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
    let δ : ℝ := min (‖x₀‖ / 2) (‖y₀‖ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hx₀_pos) (half_pos hy₀_pos)
    have hball_sub : Metric.ball (x₀, y₀) δ ⊆ V := by
      rintro ⟨x, y⟩ hxy
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hxy
      refine ⟨?_, ?_⟩
      · intro h0; rw [h0, dist_zero_left] at hxy; linarith [min_le_left (‖x₀‖ / 2) (‖y₀‖ / 2)]
      · intro h0; rw [h0, dist_zero_left] at hxy; linarith [min_le_right (‖x₀‖ / 2) (‖y₀‖ / 2)]
    have hball_ge : ∀ z ∈ Metric.ball (x₀, y₀) δ, δ ≤ ‖z.1‖ ∧ δ ≤ ‖z.2‖ := by
      rintro ⟨x, y⟩ hxy
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hxy
      have hx_ge : ‖x₀‖ / 2 ≤ ‖x‖ := by
        have h1 := norm_sub_norm_le x₀ x; rw [← dist_eq_norm, dist_comm] at h1
        linarith [hxy.1, min_le_left (‖x₀‖ / 2) (‖y₀‖ / 2)]
      have hy_ge : ‖y₀‖ / 2 ≤ ‖y‖ := by
        have h1 := norm_sub_norm_le y₀ y; rw [← dist_eq_norm, dist_comm] at h1
        linarith [hxy.2, min_le_right (‖x₀‖ / 2) (‖y₀‖ / 2)]
      exact ⟨(min_le_left _ _).trans hx_ge, (min_le_right _ _).trans hy_ge⟩
    let M_ord : ℕ := ds'.length + 1
    choose C_fn hC_fn using fun α0 : (Fin d → ℕ) × (Fin n → ℕ) ↦ hf.2.2 1 le_rfl α0
    let S_fin : Finset ((Fin d → ℕ) × (Fin n → ℕ)) :=
      (Finset.range (M_ord + 1)).biUnion (prodMultiIndices d n)
    let B₀ : ℝ := ∑ α0 ∈ S_fin, max (C_fn α0) 0
    have hB₀_nn : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    have hf1_bd : ∀ α0 : (Fin d → ℕ) × (Fin n → ℕ), multiIndexOrder α0 ≤ M_ord →
        ∀ (θ : 𝕊[d]) (ω : 𝕊[n]) (p : ℝ),
          ‖twoSpherePartialDeriv α0 (fun ζ σ ↦ f1 ζ σ p) θ ω‖ ≤ B₀ / (1 + |p|) ^ (1 + ε) := by
      intro α0 hα0 θ ω p
      have hα_mem : α0 ∈ S_fin := Finset.mem_biUnion.mpr
        ⟨multiIndexOrder α0, Finset.mem_range.mpr (Nat.lt_succ_of_le hα0),
          mem_prodMultiIndices.mpr rfl⟩
      dsimp only [f1]
      rw [twoSpherePartialDeriv_comm_deriv_p hf.1 α0 θ ω p, ← iteratedDeriv_one]
      refine (hC_fn α0 θ ω p).trans ?_
      rw [Nat.cast_one]
      exact div_le_div_of_nonneg_right ((le_max_left (C_fn α0) 0).trans
        (Finset.single_le_sum (fun β _ ↦ le_max_right (C_fn β) 0) hα_mem)) (by positivity)
    have hdiff_it_open : ∀ {F : 𝔼[d] × 𝔼[n] → ℂ}, ContDiffOn ℝ ∞ F V → ∀ (k : ℕ) {z}, z ∈ V →
        DifferentiableAt ℝ (iteratedFDeriv ℝ k F) z := by
      intro F hF k z hz
      have hd_w := (hF.differentiableOn_iteratedFDerivWithin
        (by exact_mod_cast WithTop.coe_lt_top k : (k : WithTop ℕ∞) < ∞)
        hV_open.uniqueDiffOn).differentiableAt (hV_open.mem_nhds hz)
      have hev_w : iteratedFDerivWithin ℝ k F V =ᶠ[𝓝 z] iteratedFDeriv ℝ k F :=
        Filter.eventuallyEq_of_mem (hV_open.mem_nhds hz)
          fun w hw ↦ iteratedFDerivWithin_of_isOpen k hV_open hw
      exact hev_w.differentiableAt_iff.mp hd_w
    have h_fold_le_iteratedFDeriv : ∀ (ds0 : List (𝔼[d] × 𝔼[n])) (F : 𝔼[d] × 𝔼[n] → ℂ),
        ContDiffOn ℝ ∞ F V → ∀ z ∈ V,
        ds0.foldr (fun v H w ↦ lineDeriv ℝ H w v) F z =
          iteratedFDeriv ℝ ds0.length F z (fun k : Fin ds0.length ↦ ds0.get k) := by
      intro ds0; induction ds0 with
      | nil => intro F _ z _; simp [List.foldr_nil, iteratedFDeriv_zero_apply]
      | cons v ds0 ih0 =>
        intro F hF z hz
        have hev : (fun w ↦ ds0.foldr (fun u H w' ↦ lineDeriv ℝ H w' u) F w) =ᶠ[𝓝 z]
            fun w ↦ iteratedFDeriv ℝ ds0.length F w (fun k : Fin ds0.length ↦ ds0.get k) :=
          Filter.eventuallyEq_of_mem (hV_open.mem_nhds hz) fun w hw ↦ ih0 F hF w hw
        dsimp only [List.foldr_cons]
        rw [hev.lineDeriv_eq]
        have hdiff_it := hdiff_it_open hF ds0.length hz
        let eval_args : (𝔼[d] × 𝔼[n] [×ds0.length]→L[ℝ] ℂ) →L[ℝ] ℂ :=
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin ds0.length ↦ 𝔼[d] × 𝔼[n]) ℂ
            (fun k : Fin ds0.length ↦ ds0.get k)
        have h_clm_eq : HasFDerivAt
            (fun w ↦ iteratedFDeriv ℝ ds0.length F w (fun k : Fin ds0.length ↦ ds0.get k))
            (eval_args.comp (fderiv ℝ (iteratedFDeriv ℝ ds0.length F) z)) z :=
          eval_args.hasFDerivAt.comp z hdiff_it.hasFDerivAt
        rw [(h_clm_eq.hasLineDerivAt v).lineDeriv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
          eval_args, List.length_cons]
        let args0 : Fin (ds0.length + 1) → 𝔼[d] × 𝔼[n] :=
          Fin.cons (α := fun _ ↦ 𝔼[d] × 𝔼[n]) v (fun k ↦ ds0.get k)
        have h_succ0 := hdiff_it.iteratedFDeriv_succ_apply_left' (m := args0)
        have htail0 : Fin.tail args0 = fun k : Fin ds0.length ↦ ds0.get k :=
          funext fun k ↦ by simp [args0, Fin.tail]
        have hcons0 : (fun k : Fin (ds0.length + 1) ↦ (v :: ds0).get k) = args0 := by
          funext k; cases k using Fin.cases <;> simp [args0]
        simp only [args0, Fin.cons_zero] at h_succ0
        rw [htail0, h_clm_eq.fderiv] at h_succ0
        rw [hcons0]
        simpa [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
          eval_args, args0] using h_succ0.symm
    have h_fderiv_le : ∀ (z : 𝔼[d] × 𝔼[n]) (hz : z ∈ Metric.ball (x₀, y₀) δ) (p : ℝ),
        ‖ds'.foldr (fun v H w ↦ lineDeriv ℝ H w v) (fun w ↦ deriv_p_ext (w, p)) z‖ ≤
          ((∏ k : Fin ds'.length, ‖ds'.get k‖) *
            (twoSphereHomogBoundConst d n ds'.length δ * B₀)) / (1 + |p|) ^ (1 + ε) ∧
        ‖fderiv ℝ (fun w ↦ ds'.foldr (fun v H u ↦ lineDeriv ℝ H u v)
          (fun u ↦ deriv_p_ext (u, p)) w) z‖ ≤
          ((∏ k : Fin ds'.length, ‖ds'.get k‖) *
            (twoSphereHomogBoundConst d n (ds'.length + 1) δ * B₀)) / (1 + |p|) ^ (1 + ε) := by
      intro z hz p
      have hzV : z ∈ V := hball_sub hz
      have hF_cd : ContDiffOn ℝ ∞ (fun w ↦ deriv_p_ext (w, p)) V :=
        hdp_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun w hw ↦ ⟨hw, mem_univ p⟩
      have hev_hF : (fun w ↦ deriv_p_ext (w, p)) =ᶠ[𝓝 z]
          twoSphereHomogExt (fun ζ σ ↦ f1 ζ σ p) :=
        Filter.eventuallyEq_of_mem (hV_open.mem_nhds hzV) fun w hw ↦ hdp_homog p w hw
      have hz_rs := hball_ge z hz
      constructor
      · rw [h_fold_le_iteratedFDeriv ds' _ hF_cd z hzV,
          (hev_hF.iteratedFDeriv ℝ ds'.length).eq_of_nhds]
        have hbd1 := norm_iteratedFDeriv_twoSphereHomogExt_le (hf1_cd p)
          (fun α0 hα0 θ ω ↦ hf1_bd α0 (hα0.trans (Nat.le_succ _)) θ ω p)
          hδ_pos hz_rs.1 hz_rs.2 le_rfl
        have h_op :=
          (iteratedFDeriv ℝ ds'.length (twoSphereHomogExt (fun ζ σ ↦ f1 ζ σ p)) z).le_opNorm
            (fun k : Fin ds'.length ↦ ds'.get k)
        calc ‖iteratedFDeriv ℝ ds'.length (twoSphereHomogExt (fun ζ σ ↦ f1 ζ σ p)) z
                (fun k : Fin ds'.length ↦ ds'.get k)‖
            ≤ ‖iteratedFDeriv ℝ ds'.length (twoSphereHomogExt (fun ζ σ ↦ f1 ζ σ p)) z‖ *
                ∏ k : Fin ds'.length, ‖ds'.get k‖ := h_op
          _ ≤ (twoSphereHomogBoundConst d n ds'.length δ * (B₀ / (1 + |p|) ^ (1 + ε))) *
                ∏ k : Fin ds'.length, ‖ds'.get k‖ :=
              mul_le_mul_of_nonneg_right hbd1 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          _ = ((∏ k : Fin ds'.length, ‖ds'.get k‖) *
                (twoSphereHomogBoundConst d n ds'.length δ * B₀)) / (1 + |p|) ^ (1 + ε) := by
              ring
      · have hev_f : (fun w ↦ ds'.foldr (fun v H u ↦ lineDeriv ℝ H u v)
              (fun u ↦ deriv_p_ext (u, p)) w) =ᶠ[𝓝 z]
            fun w ↦ iteratedFDeriv ℝ ds'.length (twoSphereHomogExt (fun ζ σ ↦ f1 ζ σ p)) w
              (fun k : Fin ds'.length ↦ ds'.get k) := by
          filter_upwards [hV_open.mem_nhds hzV] with w hw
          rw [h_fold_le_iteratedFDeriv ds' _ hF_cd w hw]
          have hev_w : (fun u ↦ deriv_p_ext (u, p)) =ᶠ[𝓝 w]
              twoSphereHomogExt (fun ζ σ ↦ f1 ζ σ p) :=
            Filter.eventuallyEq_of_mem (hV_open.mem_nhds hw) fun u hu ↦ hdp_homog p u hu
          rw [(hev_w.iteratedFDeriv ℝ ds'.length).eq_of_nhds]
        rw [hev_f.fderiv_eq]
        have hdiff_it := hdiff_it_open (hf1_cd p) ds'.length hzV
        let eval_args : (𝔼[d] × 𝔼[n] [×ds'.length]→L[ℝ] ℂ) →L[ℝ] ℂ :=
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin ds'.length ↦ 𝔼[d] × 𝔼[n]) ℂ
            (fun k : Fin ds'.length ↦ ds'.get k)
        have h_clm_eq : HasFDerivAt
            (fun w ↦ iteratedFDeriv ℝ ds'.length (twoSphereHomogExt (fun ζ σ ↦ f1 ζ σ p)) w
              (fun k : Fin ds'.length ↦ ds'.get k))
            (eval_args.comp
              (fderiv ℝ (iteratedFDeriv ℝ ds'.length
                (twoSphereHomogExt (fun ζ σ ↦ f1 ζ σ p))) z)) z :=
          eval_args.hasFDerivAt.comp z hdiff_it.hasFDerivAt
        rw [h_clm_eq.fderiv]
        have h_bnd_nn : 0 ≤ ((∏ k : Fin ds'.length, ‖ds'.get k‖) *
            (twoSphereHomogBoundConst d n (ds'.length + 1) δ * B₀)) / (1 + |p|) ^ (1 + ε) :=
          div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (mul_nonneg (twoSphereHomogBoundConst_nonneg d n (ds'.length + 1) hδ_pos.le) hB₀_nn))
            (Real.rpow_nonneg (by positivity) _)
        refine ContinuousLinearMap.opNorm_le_bound _ h_bnd_nn fun v ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply, eval_args]
        let args_cons : Fin (ds'.length + 1) → 𝔼[d] × 𝔼[n] :=
          Fin.cons (α := fun _ ↦ 𝔼[d] × 𝔼[n]) v (fun k ↦ ds'.get k)
        have h_succ := hdiff_it.iteratedFDeriv_succ_apply_left' (m := args_cons)
        have htail : Fin.tail args_cons = fun k : Fin ds'.length ↦ ds'.get k :=
          funext fun k ↦ by simp [args_cons, Fin.tail]
        simp only [args_cons, Fin.cons_zero] at h_succ
        rw [htail, h_clm_eq.fderiv] at h_succ
        have heq_f : fderiv ℝ (iteratedFDeriv ℝ ds'.length
              (twoSphereHomogExt (fun ζ σ ↦ f1 ζ σ p))) z v
              (fun k : Fin ds'.length ↦ ds'.get k) =
            iteratedFDeriv ℝ (ds'.length + 1) (twoSphereHomogExt (fun ζ σ ↦ f1 ζ σ p)) z
              args_cons := by
          simpa [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
            eval_args, args_cons] using h_succ.symm
        rw [heq_f]
        have h_op := (iteratedFDeriv ℝ (ds'.length + 1)
          (twoSphereHomogExt (fun ζ σ ↦ f1 ζ σ p)) z).le_opNorm args_cons
        have hbd2 := norm_iteratedFDeriv_twoSphereHomogExt_le (hf1_cd p)
          (fun α0 hα0 θ ω ↦ hf1_bd α0 hα0 θ ω p) hδ_pos hz_rs.1 hz_rs.2 le_rfl
        have hprod_fin : (∏ k : Fin (ds'.length + 1), ‖args_cons k‖) =
            ‖v‖ * ∏ k : Fin ds'.length, ‖ds'.get k‖ := by
          simp only [args_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        calc ‖iteratedFDeriv ℝ (ds'.length + 1) (twoSphereHomogExt (fun ζ σ ↦ f1 ζ σ p)) z
                args_cons‖
            ≤ ‖iteratedFDeriv ℝ (ds'.length + 1) (twoSphereHomogExt (fun ζ σ ↦ f1 ζ σ p)) z‖ *
                ∏ k : Fin (ds'.length + 1), ‖args_cons k‖ := h_op
          _ = ‖iteratedFDeriv ℝ (ds'.length + 1) (twoSphereHomogExt (fun ζ σ ↦ f1 ζ σ p)) z‖ *
                (‖v‖ * ∏ k : Fin ds'.length, ‖ds'.get k‖) := by rw [hprod_fin]
          _ ≤ (twoSphereHomogBoundConst d n (ds'.length + 1) δ * (B₀ / (1 + |p|) ^ (1 + ε))) *
                (‖v‖ * ∏ k : Fin ds'.length, ‖ds'.get k‖) :=
              mul_le_mul_of_nonneg_right hbd2 (mul_nonneg (norm_nonneg _)
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
          _ = (((∏ k : Fin ds'.length, ‖ds'.get k‖) *
                (twoSphereHomogBoundConst d n (ds'.length + 1) δ * B₀)) /
                (1 + |p|) ^ (1 + ε)) * ‖v‖ := by ring
    let B_tot := (∏ k : Fin ds'.length, ‖ds'.get k‖) *
      (max (twoSphereHomogBoundConst d n ds'.length δ)
        (twoSphereHomogBoundConst d n (ds'.length + 1) δ) * B₀)
    have hB_tot_nn : 0 ≤ B_tot := mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (mul_nonneg (le_max_of_le_left
        (twoSphereHomogBoundConst_nonneg d n ds'.length hδ_pos.le)) hB₀_nn)
    refine ⟨δ, hδ_pos, B_tot, hB_tot_nn, hball_sub, fun z hz p ↦ ?_⟩
    obtain ⟨h1, h2⟩ := h_fderiv_le z hz p
    refine ⟨h1.trans (div_le_div_of_nonneg_right ?_ (by positivity)),
      h2.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
    · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hB₀_nn)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) hB₀_nn)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  let ds := twoSphereDirList α
  have h_ds_swap : ∀ (ds' : List (𝔼[d] × 𝔼[n])) {r : ℝ} (hr : 0 < r) {xy : 𝔼[d] × 𝔼[n]}
      (hxy : xy ∈ V),
      ds'.foldr (fun v H z ↦ lineDeriv ℝ H z v)
          (fun z ↦ regularInvFourier (fun p : ℝ ↦ twoSphereParamExt f (z, p)) r) xy =
        (Complex.I / (r : ℂ)) * invFourierLine (fun p : ℝ ↦
          ds'.foldr (fun v H z ↦ lineDeriv ℝ H z v)
            (fun z ↦ deriv_p_ext (z, p)) xy) r := by
    intro ds' r hr
    induction ds' with
    | nil =>
      intro ⟨x, y⟩ ⟨hx, hy⟩
      simp only [List.foldr_nil]
      let θ' : 𝕊[d] := ⟨‖x‖⁻¹ • x, inv_norm_smul_mem_sphere hx⟩
      let ω' : 𝕊[n] := ⟨‖y‖⁻¹ • y, inv_norm_smul_mem_sphere hy⟩
      have hfun : (fun p : ℝ ↦ twoSphereParamExt f ((x, y), p)) = fun p : ℝ ↦ f θ' ω' p := by
        funext p; rw [twoSphereParamExt_def, twoSphereHomogExt_of_ne_zero _ hx hy]
      rw [hfun, regularInvFourier_of_ne_zero _ hr.ne']
      congr 1; simp [deriv_p_ext, hfun]
    | cons v ds' ih =>
      intro xy hxy
      obtain ⟨hcd_ds', hbd_ds'⟩ := h_ds_cd_bd ds'
      have hev : (fun z ↦ ds'.foldr (fun u H w ↦ lineDeriv ℝ H w u)
            (fun w ↦ regularInvFourier (fun p ↦ twoSphereParamExt f (w, p)) r) z) =ᶠ[𝓝 xy]
          fun z ↦ (Complex.I / (r : ℂ)) * invFourierLine (fun p ↦
            ds'.foldr (fun u H w ↦ lineDeriv ℝ H w u) (fun w ↦ deriv_p_ext (w, p)) z) r :=
        Filter.eventuallyEq_of_mem (hV_open.mem_nhds hxy) fun z hz ↦ ih hz
      dsimp only [List.foldr_cons]
      rw [hev.lineDeriv_eq]
      have hdiff_inv : DifferentiableAt ℝ (fun z ↦ invFourierLine (fun p ↦
          ds'.foldr (fun u H w ↦ lineDeriv ℝ H w u) (fun w ↦ deriv_p_ext (w, p)) z) r) xy := by
        have h_reg_cd : ContDiffOn ℝ ∞ (fun z : 𝔼[d] × 𝔼[n] ↦
            regularInvFourier (fun p ↦ twoSphereParamExt f (z, p)) r) V :=
          (regularInvFourier_param_contDiffOn hε₀ hf).comp
            (contDiff_id.prodMk contDiff_const).contDiffOn fun z hz ↦ ⟨hz, hr⟩
        have h_ds_reg_cd := contDiffOn_lineDeriv_foldr_open hV_open ds' h_reg_cd
        have hrC : (Complex.I / (r : ℂ)) ≠ 0 :=
          div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
        have h_inv_eq : (fun z ↦ invFourierLine (fun p ↦
              ds'.foldr (fun u H w ↦ lineDeriv ℝ H w u) (fun w ↦ deriv_p_ext (w, p)) z) r) =ᶠ[𝓝 xy]
            fun z ↦ (Complex.I / (r : ℂ))⁻¹ * ds'.foldr (fun u H w ↦ lineDeriv ℝ H w u)
              (fun w ↦ regularInvFourier (fun p ↦ twoSphereParamExt f (w, p)) r) z := by
          filter_upwards [hV_open.mem_nhds hxy] with z hz
          rw [ih hz, ← mul_assoc, inv_mul_cancel₀ hrC, one_mul]
        exact (h_inv_eq.differentiableAt_iff).mpr
          (((h_ds_reg_cd.differentiableOn (by simp)).differentiableAt
            (hV_open.mem_nhds hxy)).const_mul _)
      have h_scale_line : lineDeriv ℝ (fun z ↦ (Complex.I / (r : ℂ)) * invFourierLine (fun p ↦
            ds'.foldr (fun u H w ↦ lineDeriv ℝ H w u) (fun w ↦ deriv_p_ext (w, p)) z) r) xy v =
          (Complex.I / (r : ℂ)) * lineDeriv ℝ (fun z ↦ invFourierLine (fun p ↦
            ds'.foldr (fun u H w ↦ lineDeriv ℝ H w u) (fun w ↦ deriv_p_ext (w, p)) z) r) xy v := by
        have h_hd := (hdiff_inv.hasFDerivAt.const_mul (Complex.I / (r : ℂ))).hasLineDerivAt v
        rw [h_hd.lineDeriv, smul_apply, smul_eq_mul, ← hdiff_inv.lineDeriv_eq_fderiv]
      rw [h_scale_line, h_comm_line _ hcd_ds' hbd_ds' v xy hxy r]
  intro θ ω r hr
  have hθ_ne : (θ : 𝔼[d]) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp θ.2]; exact one_ne_zero)
  have hω_ne : (ω : 𝔼[n]) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp ω.2]; exact one_ne_zero)
  have hθωV : ((θ : 𝔼[d]), (ω : 𝔼[n])) ∈ V := ⟨hθ_ne, hω_ne⟩
  have hev_lhs : twoSphereHomogExt (fun ζ σ ↦ regularInvFourier (fun p ↦ f ζ σ p) r) =ᶠ[
      𝓝 ((θ : 𝔼[d]), (ω : 𝔼[n]))]
      fun z ↦ regularInvFourier (fun p ↦ twoSphereParamExt f (z, p)) r := by
    filter_upwards [hV_open.mem_nhds hθωV] with ⟨x, y⟩ ⟨hx, hy⟩
    rw [twoSphereHomogExt_of_ne_zero _ hx hy]
    congr 1; funext p; rw [twoSphereParamExt_def, twoSphereHomogExt_of_ne_zero _ hx hy]
  rw [twoSpherePartialDeriv_eq_foldr, lineDeriv_foldr_congr (twoSphereDirList α) _ _ hev_lhs]
  change ds.foldr (fun v H z ↦ lineDeriv ℝ H z v)
    (fun z ↦ regularInvFourier (fun p ↦ twoSphereParamExt f (z, p)) r) ((θ : 𝔼[d]), (ω : 𝔼[n])) = _
  rw [h_ds_swap ds hr hθωV, regularInvFourier_of_ne_zero _ hr.ne']
  congr 1; congr 1; funext p
  have hev_rhs : (fun z ↦ deriv_p_ext (z, p)) =ᶠ[𝓝 ((θ : 𝔼[d]), (ω : 𝔼[n]))]
      twoSphereHomogExt (fun ζ σ ↦ deriv (fun q ↦ f ζ σ q) p) := by
    filter_upwards [hV_open.mem_nhds hθωV] with ⟨x, y⟩ ⟨hx, hy⟩
    have hfun : (fun q : ℝ ↦ twoSphereParamExt f ((x, y), q)) = fun q : ℝ ↦
        f ⟨‖x‖⁻¹ • x, inv_norm_smul_mem_sphere hx⟩
          ⟨‖y‖⁻¹ • y, inv_norm_smul_mem_sphere hy⟩ q := by
      funext q; rw [twoSphereParamExt_def, twoSphereHomogExt_of_ne_zero _ hx hy]
    dsimp only [deriv_p_ext]; rw [hfun, twoSphereHomogExt_of_ne_zero _ hx hy]
  rw [lineDeriv_foldr_congr ds _ _ hev_rhs,
    ← twoSpherePartialDeriv_eq_foldr α (fun ζ σ ↦ deriv (fun q ↦ f ζ σ q) p) θ ω,
    twoSpherePartialDeriv_comm_deriv_p hf.1 α θ ω p]

/-- Joint `C^∞` smoothness on `(ℝ^d \ {0}) × (ℝ^n \ {0}) × (0, ∞)` of
`twoSphereParamExt (coneProfileOfScattering f)` for admissible scattering data `f`. -/
theorem contDiffOn_twoSphereParamExt_coneProfileOfScattering {d n : ℕ} {ε : ℝ}
    {f : 𝕊[d] → 𝕊[n] → ℝ → ℂ} (hε₀ : 0 < ε) (hf : IsAdmissibleScatteringData ε f) :
    ContDiffOn ℝ ∞ (twoSphereParamExt (coneProfileOfScattering f))
      ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.Ioi (0 : ℝ)) := by
  have h_fac : ContDiffOn ℝ ∞ (fun xyr : (𝔼[d] × 𝔼[n]) × ℝ ↦
      (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
        ((xyr.2 ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ))
      ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.Ioi (0 : ℝ)) :=
    contDiffOn_const.mul ((Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_snd (𝕜 := ℝ)).rpow_const_of_ne fun _ hx ↦ hx.2.ne')))
  refine (h_fac.mul (regularInvFourier_param_contDiffOn hε₀ hf)).congr
    fun ⟨⟨x, y⟩, r⟩ ⟨⟨hx, hy⟩, _⟩ ↦ ?_
  dsimp only []
  rw [twoSphereParamExt_def, twoSphereHomogExt_of_ne_zero _ hx hy, coneProfileOfScattering_def]
  congr 1; congr 1; funext p; rw [twoSphereParamExt_def, twoSphereHomogExt_of_ne_zero _ hx hy]

end Papers.arxiv_2410_20093
