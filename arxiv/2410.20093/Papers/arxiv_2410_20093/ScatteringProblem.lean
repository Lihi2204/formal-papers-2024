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

public import Papers.arxiv_2410_20093.AuxiliaryDecay
public import Papers.arxiv_2410_20093.AuxiliaryLemmas
public import Papers.arxiv_2410_20093.ConeProfileDecay
public import Papers.arxiv_2410_20093.ConeProfileSmoothness
public import Papers.arxiv_2410_20093.ConeScattering
public import Papers.arxiv_2410_20093.ConeSolution
public import Papers.arxiv_2410_20093.Defs
public import Papers.arxiv_2410_20093.HilbertFourier
public import Papers.arxiv_2410_20093.StationaryPhase

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Main Theorems for the Ultrahyperbolic Scattering Problem

Main existence and direct scattering theorems under standard Lean axioms for Maxim N. Demchenko,
*Existence of a solution to the scattering problem for the ultrahyperbolic equation*,
`arXiv:2410.20093v1`:
* `IsConeProfile`: regularity and rapid-decay condition `(\ref{U-cond-pointwise})` for
  cone-supported spectral densities `A(ζ, σ, r)` on `S^{d-1} × S^{n-1} × (0, ∞)`;
* `thm_U_class`: direct scattering theorem (`\label{thm-U-class}`), establishing that every cone
  profile `A` satisfying `(\ref{U-cond-pointwise})` generates a `C^∞`-smooth solution
  `u = coneSolution A` to `(Δ_y - Δ_x) u = 0` (`\label{eqn}`) with ray asymptotics
  `(\ref{scat-data})` governed by `f = coneScatteringAmplitude A` (`\label{fUR}`), where
  `f ∈ C^∞(S^{d-1} × S^{n-1} × ℝ)`, `f(θ, ω, ·) ∈ L^q(ℝ)` for all `1/ε < q ≤ ∞` (`\label{fLq}`),
  and `f(-θ, -ω, p) = (H^{d-n} f(θ, ω, ·))(-p)` (`\label{f-hilbert}`);
* `thm_exist`: inverse scattering existence theorem (`\label{thm-exist}`), constructing a
  `C^∞`-smooth solution `u` to `(Δ_y - Δ_x) u = 0` with prescribed scattering data `f` satisfying
  `(\ref{f-reg1})`–`(\ref{f-hilbert})` via the spectral profile `A = coneProfileOfScattering f`
  (`eq. (\ref{Af})`);
* `antipodal_hilbert_iff_wave3d`: specialization of `(\ref{f-hilbert})` in the 3D wave case
  `d = 3, n = 1` to `f(-θ, -ω, p) = -f(θ, ω, -p)`;
* `nondegenerate_scattering_witness`: concrete non-zero analytic witness inhabiting all hypotheses
  and conclusions of `thm_U_class` and `thm_exist` for `d = 2, n = 2` and `0 < ε ≤ 1/2`.

## Main declarations

* `Papers.«arxiv-2410.20093».IsConeProfile`, `isConeProfile_iff`
* `Papers.«arxiv-2410.20093».thm_U_class`
* `Papers.«arxiv-2410.20093».isConeProfile_coneProfileOfScattering`
* `Papers.«arxiv-2410.20093».coneScatteringAmplitude_coneProfileOfScattering_eq`
* `Papers.«arxiv-2410.20093».thm_exist`
* `Papers.«arxiv-2410.20093».antipodal_hilbert_iff_wave3d`
* `Papers.«arxiv-2410.20093».radialConeProfile`, `radialConeProfile_isConeProfile`,
  `nondegenerate_scattering_witness`

## Source correspondence

Sections 1–2 of `main.tex` (`arXiv:2410.20093v1`):
* Section 1 (`\label{thm-exist}`, `\label{f-reg1}`, `\label{f-reg2}`, `\label{f-hilbert}`,
  lines 123–155): `thm_exist`, `antipodal_hilbert_iff_wave3d`.
* Section 2 (`\label{U-cond-pointwise}`, `\label{thm-U-class}`, `\label{fUR}`, `\label{U-line}`,
  `\label{fLq}`, `\label{Af}`, lines 208–333): `IsConeProfile`, `thm_U_class`,
  `isConeProfile_coneProfileOfScattering`, `coneScatteringAmplitude_coneProfileOfScattering_eq`.

## Formalization notes

None in Theorems 1 and 2 (`\label{thm-exist}`, `\label{thm-U-class}`).
-/

public section

open Asymptotics Filter InnerProductSpace LineDeriv MeasureTheory Metric Set Topology
open scoped ENNReal FourierTransform NNReal Real RealInnerProductSpace

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕊[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

namespace Papers.arxiv_2410_20093

/-- Regularity and rapid-decay condition `(\ref{U-cond-pointwise})` on a cone-supported spectral
profile `A : S^{d-1} → S^{n-1} → ℝ → ℂ` for `0 < ε ≤ 1/2`: `A` extends smoothly to
`(ℝ^d \ {0}) × (ℝ^n \ {0}) × (0, ∞)` and satisfies
`‖∂_r^k ∂_{ζ, σ}^α A(ζ, σ, r)‖ ≤ C_{ℓ, k, α} r^{N/2 - k - 2 + ε} (1 + r)^{-ℓ}` for `r > 0`. -/
def IsConeProfile {d n : ℕ} (ε : ℝ) (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ (twoSphereParamExt A)
      ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.Ioi (0 : ℝ)) ∧
    ∀ (ℓ k : ℕ) (α : (Fin d → ℕ) × (Fin n → ℕ)), ∃ C : ℝ,
      ∀ (ζ : 𝕊[d]) (σ : 𝕊[n]) {r : ℝ}, 0 < r →
        ‖iteratedDeriv k (fun t : ℝ ↦ twoSpherePartialDeriv α (fun ζ' σ' ↦ A ζ' σ' t) ζ σ) r‖ ≤
          C * r ^ (((d + n : ℝ) / 2) - (k : ℝ) - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ))

/-- Unfolding equivalence for `IsConeProfile`. -/
@[simp, grind =] theorem isConeProfile_iff {d n : ℕ} (ε : ℝ) (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ) :
    IsConeProfile ε A ↔
      ContDiffOn ℝ ∞ (twoSphereParamExt A)
        ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.Ioi (0 : ℝ)) ∧
      ∀ (ℓ k : ℕ) (α : (Fin d → ℕ) × (Fin n → ℕ)), ∃ C : ℝ,
        ∀ (ζ : 𝕊[d]) (σ : 𝕊[n]) {r : ℝ}, 0 < r →
          ‖iteratedDeriv k (fun t : ℝ ↦ twoSpherePartialDeriv α (fun ζ' σ' ↦ A ζ' σ' t) ζ σ) r‖ ≤
            C * r ^ (((d + n : ℝ) / 2) - (k : ℝ) - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ)) := by rfl

private lemma ae_ne_zero_real : ∀ᵐ r : ℝ ∂volume, r ≠ 0 :=
  ae_iff.mpr (by simp)

private lemma sphere_coe_ne_zero {d : ℕ} (θ : 𝕊[d]) : (θ : 𝔼[d]) ≠ 0 := by
  intro h0
  have h1 := mem_sphere_zero_iff_norm.mp θ.2
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

private lemma twoSphereParamExt_sphere_eq {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (ζ : 𝕊[d]) (σ : 𝕊[n]) (r : ℝ) :
    twoSphereParamExt A (((ζ : 𝔼[d]), (σ : 𝔼[n])), r) = A ζ σ r := by
  have hζ := sphere_coe_ne_zero ζ
  have hσ := sphere_coe_ne_zero σ
  rw [twoSphereParamExt_def, twoSphereHomogExt_of_ne_zero _ hζ hσ]
  have hζ1 : (⟨‖(ζ : 𝔼[d])‖⁻¹ • (ζ : 𝔼[d]), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hζ)]⟩ : 𝕊[d]) = ζ := by
    ext; simp [mem_sphere_zero_iff_norm.mp ζ.2]
  have hσ1 : (⟨‖(σ : 𝔼[n])‖⁻¹ • (σ : 𝔼[n]), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hσ)]⟩ : 𝕊[n]) = σ := by
    ext; simp [mem_sphere_zero_iff_norm.mp σ.2]
  rw [hζ1, hσ1]

private lemma isConeProfile_aux_hypotheses {d n : ℕ} {ε : ℝ} {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hA : IsConeProfile ε A) :
    ContinuousOn (fun p : (𝕊[d] × 𝕊[n]) × ℝ ↦ A p.1.1 p.1.2 p.2) (Set.univ ×ˢ Set.Ioi 0) ∧
      (∀ ℓ : ℕ, ∃ C : ℝ, ∀ ζ σ, ∀ r : ℝ, 0 < r →
        ‖A ζ σ r‖ ≤ C * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ))) := by
  rw [isConeProfile_iff] at hA
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun p : (𝕊[d] × 𝕊[n]) × ℝ ↦
        twoSphereParamExt A (((p.1.1 : 𝔼[d]), (p.1.2 : 𝔼[n])), p.2)) (Set.univ ×ˢ Set.Ioi 0) := by
      refine hA.1.continuousOn.comp ?_ fun p hp ↦
        ⟨⟨Set.mem_compl_singleton_iff.mpr (sphere_coe_ne_zero p.1.1),
          Set.mem_compl_singleton_iff.mpr (sphere_coe_ne_zero p.1.2)⟩, hp.2⟩
      exact ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
        continuous_snd |>.continuousOn
    exact hcont.congr fun p _ ↦ (twoSphereParamExt_sphere_eq A p.1.1 p.1.2 p.2).symm
  · intro ℓ
    obtain ⟨C, hC⟩ := hA.2 ℓ 0 (0, 0)
    refine ⟨C, fun ζ σ r hr ↦ ?_⟩
    have h0 := hC ζ σ hr
    simp only [iteratedDeriv_zero, twoSpherePartialDeriv_zero, Nat.cast_zero, sub_zero] at h0
    exact h0.trans_eq (by push_cast; rfl)

/-- **Theorem 2** (`\label{thm-U-class}` of Demchenko 2024): every cone-supported profile `A`
satisfying condition `(\ref{U-cond-pointwise})` for `0 < ε ≤ 1/2` (`d, n ≥ 1`) defines a
`C^∞`-smooth solution `u = coneSolution A` to the ultrahyperbolic equation `(\ref{eqn})`
exhibiting ray scattering asymptotics `(\ref{scat-data})` with amplitude
`f = coneScatteringAmplitude A` (`eq. (\ref{fUR})`), such that `f` is `C^∞`-smooth on
`S^{d-1} × S^{n-1} × ℝ`, `f(θ, ω, ·) ∈ L^q(ℝ)` for all `1 / ε < q ≤ ∞` (`eq. (\ref{fLq})`),
and `f(-θ, -ω, p) = (H^{d-n} f(θ, ω, ·))(-p)` (`eq. (\ref{f-hilbert})`). -/
theorem thm_U_class {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ} (hA : IsConeProfile ε A) :
    IsSmoothUltrahyperbolicSolution (coneSolution A) ∧
      HasScatteringAsymptotics ε (coneSolution A) (coneScatteringAmplitude A) ∧
      ContDiffOn ℝ ∞ (twoSphereParamExt (coneScatteringAmplitude A))
        ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.univ) ∧
      (∀ (θ : 𝕊[d]) (ω : 𝕊[n]) {q : ℝ≥0∞}, ENNReal.ofReal (1 / ε) < q →
        MemLp (coneScatteringAmplitude A θ ω) q volume) ∧
      (∀ (θ : 𝕊[d]) (ω : 𝕊[n]) (p : ℝ),
        coneScatteringAmplitude A (-θ) (-ω) p =
          hilbertTransformIter ((d : ℤ) - (n : ℤ)) (coneScatteringAmplitude A θ ω) (-p)) := by
  obtain ⟨hA_joint, hA_bound⟩ := isConeProfile_aux_hypotheses hA
  rw [isConeProfile_iff] at hA
  have hA_smooth_slice : ∀ r : ℝ, 0 < r →
      ContDiffOn ℝ ∞ (twoSphereHomogExt (fun ζ σ ↦ A ζ σ r))
        (({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) := by
    intro r hr
    have hmap : ContDiff ℝ ∞ (fun z : 𝔼[d] × 𝔼[n] ↦ (z, r)) :=
      contDiff_id.prodMk contDiff_const
    exact (hA.1.comp hmap.contDiffOn fun z hz ↦ ⟨hz, hr⟩).congr fun z _ ↦
      (twoSphereParamExt_def A (z, r)).symm
  have hA_joint_deriv : ∀ α : (Fin d → ℕ) × (Fin n → ℕ),
      ContinuousOn (fun p : (𝕊[d] × 𝕊[n]) × ℝ ↦
        twoSpherePartialDeriv α (fun ζ σ ↦ A ζ σ p.2) p.1.1 p.1.2)
        (Set.univ ×ˢ Set.Ioi 0) := by
    intro α
    let V : Set (𝔼[d] × 𝔼[n]) := ({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ
    have hV_open : IsOpen V := isOpen_compl_singleton.prod isOpen_compl_singleton
    have hIoi_open : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
    have h_step_cd : ∀ {G : (𝔼[d] × 𝔼[n]) × ℝ → ℂ} (v : 𝔼[d] × 𝔼[n]),
        ContDiffOn ℝ ∞ G (V ×ˢ Set.Ioi (0 : ℝ)) →
        ContDiffOn ℝ ∞ (fun y : (𝔼[d] × 𝔼[n]) × ℝ ↦ lineDeriv ℝ G y (v, (0 : ℝ)))
          (V ×ˢ Set.Ioi (0 : ℝ)) := by
      intro G v hG
      have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ G (V ×ˢ Set.Ioi (0 : ℝ))) (V ×ˢ Set.Ioi (0 : ℝ)) :=
        ContDiffOn.fderivWithin hG (hV_open.prod hIoi_open).uniqueDiffOn (by norm_num)
      refine (h1.clm_apply (contDiffOn_const (c := (v, (0 : ℝ))))).congr fun y hy ↦ ?_
      rw [fderivWithin_of_isOpen (hV_open.prod hIoi_open) hy]
      have hG_diff : DifferentiableOn ℝ G (V ×ˢ Set.Ioi (0 : ℝ)) :=
        hG.differentiableOn (by simp)
      have hy_nhds : (V ×ˢ Set.Ioi (0 : ℝ)) ∈ 𝓝 y := (hV_open.prod hIoi_open).mem_nhds hy
      exact (hG_diff.differentiableAt hy_nhds).lineDeriv_eq_fderiv (v := (v, (0 : ℝ)))
    have h_iter_cd : ∀ (m : ℕ) (v : 𝔼[d] × 𝔼[n]) {G : (𝔼[d] × 𝔼[n]) × ℝ → ℂ},
        ContDiffOn ℝ ∞ G (V ×ˢ Set.Ioi (0 : ℝ)) →
        ContDiffOn ℝ ∞ ((fun H y ↦ lineDeriv ℝ H y (v, (0 : ℝ)))^[m] G)
          (V ×ˢ Set.Ioi (0 : ℝ)) := by
      intro m v; induction m with
      | zero => intro G hG; exact hG
      | succ m ih =>
        intro G hG
        rw [Function.iterate_succ_apply']
        exact h_step_cd v (ih hG)
    have h_fold_cd : ∀ {ι : Type} (l : List ι) (m' : ι → ℕ) (dir : ι → 𝔼[d] × 𝔼[n])
        {G : (𝔼[d] × 𝔼[n]) × ℝ → ℂ},
        ContDiffOn ℝ ∞ G (V ×ˢ Set.Ioi (0 : ℝ)) →
        ContDiffOn ℝ ∞
          (List.foldr (fun i H ↦ (fun J y ↦ lineDeriv ℝ J y (dir i, (0 : ℝ)))^[m' i] H) G l)
          (V ×ˢ Set.Ioi (0 : ℝ)) := by
      intro ι l m' dir; induction l with
      | nil => intro G hG; exact hG
      | cons i is ih =>
        intro G hG
        dsimp only [List.foldr_cons]
        exact h_iter_cd (m' i) (dir i) (ih hG)
    have h_iter_eq : ∀ (m : ℕ) (v : 𝔼[d] × 𝔼[n]) (G : (𝔼[d] × 𝔼[n]) × ℝ → ℂ)
        (w : 𝔼[d] × 𝔼[n]) (r : ℝ), w ∈ V →
        (fun H x ↦ lineDeriv ℝ H x v)^[m] (fun x ↦ G (x, r)) w =
          (fun H y ↦ lineDeriv ℝ H y (v, (0 : ℝ)))^[m] G (w, r) := by
      intro m v G; induction m with
      | zero => intro w r _; rfl
      | succ m ih =>
        intro w r hw
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hcont_t : ContinuousAt (fun t : ℝ ↦ w + t • v) 0 :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        have hmem_t : (fun t : ℝ ↦ w + t • v) ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
          hcont_t.preimage_mem_nhds (by simpa using hV_open.mem_nhds hw)
        have hev_t : (fun t : ℝ ↦ (fun H x ↦ lineDeriv ℝ H x v)^[m]
            (fun x ↦ G (x, r)) (w + t • v)) =ᶠ[𝓝 0]
            fun t : ℝ ↦ (fun H y ↦ lineDeriv ℝ H y (v, (0 : ℝ)))^[m] G
              ((w, r) + t • (v, (0 : ℝ))) := by
          filter_upwards [hmem_t] with t ht
          have hpt : ((w, r) + t • (v, (0 : ℝ))) = (w + t • v, r) := by
            ext <;> simp [Prod.smul_mk]
          rw [hpt]
          exact ih (w + t • v) r ht
        change deriv (fun t : ℝ ↦ (fun H x ↦ lineDeriv ℝ H x v)^[m]
            (fun x ↦ G (x, r)) (w + t • v)) 0 =
          deriv (fun t : ℝ ↦ (fun H y ↦ lineDeriv ℝ H y (v, (0 : ℝ)))^[m] G
            ((w, r) + t • (v, (0 : ℝ)))) 0
        exact hev_t.deriv_eq
    have h_fold_eq' : ∀ {ι : Type} (l : List ι) (m' : ι → ℕ) (dir : ι → 𝔼[d] × 𝔼[n])
        (G : (𝔼[d] × 𝔼[n]) × ℝ → ℂ) (w : 𝔼[d] × 𝔼[n]) (r : ℝ), w ∈ V →
        List.foldr (fun i H ↦ (fun J x ↦ lineDeriv ℝ J x (dir i))^[m' i] H)
          (fun x ↦ G (x, r)) l w =
          List.foldr (fun i H ↦ (fun J y ↦ lineDeriv ℝ J y (dir i, (0 : ℝ)))^[m' i] H)
            G l (w, r) := by
      intro ι l m' dir G; induction l with
      | nil => intro w r _; rfl
      | cons i is ih =>
        intro w r hw
        dsimp only [List.foldr_cons]
        have hev_fn : (fun H x ↦ lineDeriv ℝ H x (dir i))^[m' i]
            (List.foldr (fun j H ↦ (fun J x ↦ lineDeriv ℝ J x (dir j))^[m' j] H)
              (fun x ↦ G (x, r)) is) w =
            (fun H x ↦ lineDeriv ℝ H x (dir i))^[m' i]
              (fun x ↦ List.foldr (fun j H ↦ (fun J y ↦ lineDeriv ℝ J y (dir j, (0 : ℝ)))^[m' j] H)
                G is (x, r)) w := by
          have h_iter_nhds : ∀ (k : ℕ) (u : 𝔼[d] × 𝔼[n]) {F₁ F₂ : 𝔼[d] × 𝔼[n] → ℂ}
              {z : 𝔼[d] × 𝔼[n]}, F₁ =ᶠ[𝓝 z] F₂ →
              (fun H x ↦ lineDeriv ℝ H x u)^[k] F₁ =ᶠ[𝓝 z]
                (fun H x ↦ lineDeriv ℝ H x u)^[k] F₂ := by
            intro k u; induction k with
            | zero => intro F₁ F₂ z h; exact h
            | succ k ihk =>
              intro F₁ F₂ z h
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              obtain ⟨s, hs_mem, hs_eq⟩ := Filter.eventuallyEq_iff_exists_mem.mp (ihk h)
              obtain ⟨t, ht_sub, ht_open, hz_mem⟩ := _root_.mem_nhds_iff.mp hs_mem
              filter_upwards [ht_open.mem_nhds hz_mem] with x hx
              exact (Filter.eventuallyEq_iff_exists_mem.mpr
                ⟨t, ht_open.mem_nhds hx, hs_eq.mono ht_sub⟩).lineDeriv_eq
          refine (h_iter_nhds (m' i) (dir i) ?_).eq_of_nhds
          filter_upwards [hV_open.mem_nhds hw] with x hx using ih x r hx
        rw [hev_fn, h_iter_eq (m' i) (dir i) _ w r hw]
    have hpd_cd : ContDiffOn ℝ ∞ (fun q : (𝔼[d] × 𝔼[n]) × ℝ ↦
        prodEuclidPartialDeriv α (fun z ↦ twoSphereParamExt A (z, q.2)) q.1)
        (V ×ˢ Set.Ioi (0 : ℝ)) := by
      have h_inner := h_fold_cd (List.finRange n) α.2
        (fun j ↦ ((0 : 𝔼[d]), EuclideanSpace.single j 1)) hA.1
      have h_outer := h_fold_cd (List.finRange d) α.1
        (fun i ↦ (EuclideanSpace.single i 1, (0 : 𝔼[n]))) h_inner
      refine h_outer.congr ?_
      rintro ⟨w, r⟩ ⟨hw, _⟩
      rw [prodEuclidPartialDeriv_def]
      have h1 : List.foldr
          (fun j H ↦ (fun J x ↦ lineDeriv ℝ J x ((0 : 𝔼[d]), EuclideanSpace.single j 1))^[α.2 j] H)
          (fun z ↦ twoSphereParamExt A (z, r)) (List.finRange n) =ᶠ[𝓝 w]
          fun z ↦ List.foldr
            (fun j H ↦ (fun J y ↦ lineDeriv ℝ J y
              (((0 : 𝔼[d]), EuclideanSpace.single j 1), (0 : ℝ)))^[α.2 j] H)
            (twoSphereParamExt A) (List.finRange n) (z, r) := by
        filter_upwards [hV_open.mem_nhds hw] with z hz
        exact h_fold_eq' (List.finRange n) α.2
          (fun j ↦ ((0 : 𝔼[d]), EuclideanSpace.single j 1)) (twoSphereParamExt A) z r hz
      have h_iter_nhds : ∀ (k : ℕ) (u : 𝔼[d] × 𝔼[n]) {F₁ F₂ : 𝔼[d] × 𝔼[n] → ℂ}
          {z : 𝔼[d] × 𝔼[n]}, F₁ =ᶠ[𝓝 z] F₂ →
          (fun H x ↦ lineDeriv ℝ H x u)^[k] F₁ =ᶠ[𝓝 z]
            (fun H x ↦ lineDeriv ℝ H x u)^[k] F₂ := by
        intro k u; induction k with
        | zero => intro F₁ F₂ z h; exact h
        | succ k ihk =>
          intro F₁ F₂ z h
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          obtain ⟨s, hs_mem, hs_eq⟩ := Filter.eventuallyEq_iff_exists_mem.mp (ihk h)
          obtain ⟨t, ht_sub, ht_open, hz_mem⟩ := _root_.mem_nhds_iff.mp hs_mem
          filter_upwards [ht_open.mem_nhds hz_mem] with x hx
          exact (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨t, ht_open.mem_nhds hx, hs_eq.mono ht_sub⟩).lineDeriv_eq
      have h_fold_nhds : ∀ {ι : Type} (l : List ι) (m' : ι → ℕ) (dir : ι → 𝔼[d] × 𝔼[n])
          {F₁ F₂ : 𝔼[d] × 𝔼[n] → ℂ} {z : 𝔼[d] × 𝔼[n]}, F₁ =ᶠ[𝓝 z] F₂ →
          List.foldr (fun i H ↦ (fun J x ↦ lineDeriv ℝ J x (dir i))^[m' i] H) F₁ l =ᶠ[𝓝 z]
            List.foldr (fun i H ↦ (fun J x ↦ lineDeriv ℝ J x (dir i))^[m' i] H) F₂ l := by
        intro ι l m' dir; induction l with
        | nil => intro F₁ F₂ z h; exact h
        | cons i is ih =>
          intro F₁ F₂ z h
          dsimp only [List.foldr_cons]
          exact h_iter_nhds (m' i) (dir i) (ih h)
      rw [(h_fold_nhds (List.finRange d) α.1
        (fun i ↦ (EuclideanSpace.single i 1, (0 : 𝔼[n]))) h1).eq_of_nhds,
        h_fold_eq' (List.finRange d) α.1
          (fun i ↦ (EuclideanSpace.single i 1, (0 : 𝔼[n]))) _ w r hw]
    have hmap_cont : Continuous (fun p : (𝕊[d] × 𝕊[n]) × ℝ ↦
        (((p.1.1 : 𝔼[d]), (p.1.2 : 𝔼[n])), p.2)) :=
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
        continuous_snd
    refine (ContinuousOn.comp (s := Set.univ ×ˢ Set.Ioi (0 : ℝ)) (t := V ×ˢ Set.Ioi (0 : ℝ))
      hpd_cd.continuousOn hmap_cont.continuousOn fun p hp ↦
      ⟨⟨Set.mem_compl_singleton_iff.mpr (sphere_coe_ne_zero p.1.1),
        Set.mem_compl_singleton_iff.mpr (sphere_coe_ne_zero p.1.2)⟩, hp.2⟩).congr ?_
    intro p _
    dsimp only [Function.comp_apply]
    rw [twoSpherePartialDeriv_def]
    congr 1; funext z; exact (twoSphereParamExt_def A (z, p.2)).symm
  have hA_bound_α : ∀ ℓ : ℕ, ∀ α : (Fin d → ℕ) × (Fin n → ℕ), ∃ C : ℝ, ∀ ζ σ, ∀ r : ℝ, 0 < r →
      ‖twoSpherePartialDeriv α (fun ζ' σ' ↦ A ζ' σ' r) ζ σ‖ ≤
        C * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ)) := by
    intro ℓ α
    obtain ⟨C, hC⟩ := hA.2 ℓ 0 α
    refine ⟨C, fun ζ σ r hr ↦ ?_⟩
    have h0 := hC ζ σ hr
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at h0
    exact h0.trans_eq (by push_cast; rfl)
  have hA_slice_cont : ∀ (θ : 𝕊[d]) (ω : 𝕊[n]), ContinuousOn (fun r : ℝ ↦ A θ ω r) (Set.Ioi 0) :=
    fun θ ω ↦ hA_joint.comp (((continuous_const (y := (θ, ω))).prodMk continuous_id).continuousOn)
      fun r hr ↦ ⟨Set.mem_univ _, hr⟩
  exact ⟨isSmoothUltrahyperbolicSolution_coneSolution hd hn hε₀ hε₁ hA_joint hA_bound,
    coneSolution_hasScatteringAsymptotics hd hn hε₀ hε₁ hA.1 hA.2,
    contDiffOn_twoSphereParamExt_coneScatteringAmplitude hε₀ hε₁ hA_smooth_slice hA_joint_deriv
      hA_bound_α,
    fun θ ω {q} hq ↦ memLp_coneScatteringAmplitude hε₀ hε₁ hA_slice_cont hA_bound θ ω hq,
    fun θ ω p ↦ coneScatteringAmplitude_neg_eq hε₀ hε₁ hA_slice_cont hA_bound θ ω p⟩

/-- The reconstructed cone profile `coneProfileOfScattering f` (`eq. (\ref{Af})`) satisfies
`IsConeProfile ε` whenever `f` satisfies `IsAdmissibleScatteringData ε f` (`0 < ε ≤ 1/2`). -/
theorem isConeProfile_coneProfileOfScattering {d n : ℕ} {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    {f : 𝕊[d] → 𝕊[n] → ℝ → ℂ} (hf : IsAdmissibleScatteringData ε f) :
    IsConeProfile ε (coneProfileOfScattering f) := by
  have hε_lt1 : ε < 1 := lt_of_le_of_lt hε₁ (by norm_num)
  rw [isConeProfile_iff]
  exact ⟨contDiffOn_twoSphereParamExt_coneProfileOfScattering hε₀ hf,
    fun ℓ k α ↦ norm_iteratedDeriv_twoSpherePartialDeriv_coneProfileOfScattering_le
      hε₀ hε_lt1 hf ℓ k α⟩

/-- Exact spectral inversion `coneScatteringAmplitude (coneProfileOfScattering f) = f`
(`eq. (\ref{Af})` substituted into `eq. (\ref{fUR})`) under `IsAdmissibleScatteringData ε f` and
the antipodal Hilbert symmetry `(\ref{f-hilbert})`. -/
theorem coneScatteringAmplitude_coneProfileOfScattering_eq {d n : ℕ}
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    {f : 𝕊[d] → 𝕊[n] → ℝ → ℂ} (hf : IsAdmissibleScatteringData ε f)
    (hhilbert : ∀ (θ : 𝕊[d]) (ω : 𝕊[n]) (p : ℝ),
      f (-θ) (-ω) p = hilbertTransformIter ((d : ℤ) - (n : ℤ)) (f θ ω) (-p)) :
    coneScatteringAmplitude (coneProfileOfScattering f) = f := by
  have hε_lt1 : ε < 1 := lt_of_le_of_lt hε₁ (by norm_num)
  funext θ ω p
  let g : ℝ → ℂ := fun q ↦ twoSpherePartialDeriv (0, 0) (fun ζ σ ↦ f ζ σ q) θ ω
  let g_anti : ℝ → ℂ := fun q ↦ twoSpherePartialDeriv (0, 0) (fun ζ σ ↦ f ζ σ q) (-θ) (-ω)
  let V : ℝ → ℂ := regularInvFourier g
  let V_anti : ℝ → ℂ := regularInvFourier g_anti
  have hg_eq : ∀ q : ℝ, g q = f θ ω q := fun q ↦ by
    dsimp only [g]; rw [twoSpherePartialDeriv_zero]
  have hga_eq : ∀ q : ℝ, g_anti q = f (-θ) (-ω) q := fun q ↦ by
    dsimp only [g_anti]; rw [twoSpherePartialDeriv_zero]
  have hsl := isAdmissibleScatteringData_slice hf (0, 0) θ ω
  have hsl_anti := isAdmissibleScatteringData_slice hf (0, 0) (-θ) (-ω)
  obtain ⟨C_sl, hC_sl⟩ := hsl.2.2.2
  obtain ⟨C_sla, hC_sla⟩ := hsl_anti.2.2.2
  obtain ⟨_, _, hbd_V, hV_int, hg_rec⟩ :=
    lemma_V_eps_high_order_final hε₀ hε_lt1 hsl.1 hsl.2.1 hsl.2.2.1 C_sl hC_sl
  obtain ⟨_, _, _, hVa_int, hga_rec⟩ :=
    lemma_V_eps_high_order_final hε₀ hε_lt1 hsl_anti.1 hsl_anti.2.1 hsl_anti.2.2.1 C_sla hC_sla
  have hV_meas : AEStronglyMeasurable V volume := hV_int.1
  have hV_decay : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ r : ℝ, r ≠ 0 →
      ‖V r‖ ≤ C * |r| ^ (-1 + ε) * (1 + |r|) ^ (-(ℓ : ℝ)) := fun ℓ ↦ by
    obtain ⟨C, _, hC⟩ := hbd_V ℓ 0
    refine ⟨C, fun r hr ↦ ?_⟩
    have h0 := hC r hr
    simp only [iteratedDeriv_zero, Nat.cast_zero] at h0
    refine h0.trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg (abs_nonneg r),
      ← Real.rpow_neg (by positivity : 0 ≤ 1 + |r|), ← mul_assoc]
    congr 2; ring
  let m : ℤ := (d : ℤ) - (n : ℤ)
  let W_m : ℝ → ℂ := fun r ↦
    if r = 0 then 0 else (Complex.I * (Real.sign r : ℂ)) ^ m * V r
  let W_flip : ℝ → ℂ := fun r ↦ W_m (-r)
  have hWm_int : Integrable W_m volume := by
    refine hV_int.norm.mono' ?_ ?_
    · have hsign_meas : Measurable Real.sign :=
        Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
          (Measurable.ite (measurableSet_lt measurable_const measurable_id)
            measurable_const measurable_const)
      have hbase : Measurable fun r : ℝ ↦ Complex.I * (Real.sign r : ℂ) :=
        measurable_const.mul (Complex.continuous_ofReal.measurable.comp hsign_meas)
      have hmul : AEStronglyMeasurable
          (fun r : ℝ ↦ (Complex.I * (Real.sign r : ℂ)) ^ m * V r) volume :=
        ((hbase.pow_const m).aestronglyMeasurable).mul hV_meas
      refine hmul.congr ?_
      filter_upwards [ae_ne_zero_real] with r (hr : r ≠ 0)
      simp [W_m, hr]
    · filter_upwards with r
      dsimp only [W_m, V, g]
      split_ifs with hr
      · simp
      · rw [norm_mul, norm_zpow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        rcases lt_or_gt_of_ne hr with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
  have hWflip_int : Integrable W_flip volume := hWm_int.comp_neg
  have hF_eq : ∀ q : ℝ, fourierLine V_anti q = fourierLine W_flip q := by
    intro q
    have hg_fun : g = fourierLine V := (funext hg_rec).symm
    have hf_eq_g : (fun s : ℝ ↦ f θ ω s) = g := (funext hg_eq).symm
    have hh1 : g_anti q = hilbertTransformIter m (fourierLine V) (-q) := by
      rw [hga_eq q, ← hg_fun, ← hf_eq_g]; exact hhilbert θ ω q
    have hga_val : fourierLine V_anti q = g_anti q := hga_rec q
    rw [hga_val, hh1, hilbertTransformIter_fourierLine hε₀ hε₁ hV_meas hV_decay m (-q),
      fourierLine_def, fourierLine_def]
    have hswap := Measure.integral_comp_mul_left
      (fun r : ℝ ↦ Complex.exp (-Complex.I * (r : ℂ) * (q : ℂ)) * W_flip r) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hswap
    rw [← hswap]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    dsimp only [W_flip, W_m]
    rw [neg_neg]
    congr 2; push_cast; ring
  have hVa_ae : V_anti =ᵐ[volume] W_flip := by
    have hreg_flip : IsRegularInvFourier (fourierLine V_anti) W_flip := by
      have heq : fourierLine V_anti = fourierLine W_flip := funext hF_eq
      rw [heq]; exact isRegularInvFourier_fourierLine_of_integrable hWflip_int
    exact (isRegularInvFourier_fourierLine_of_integrable hVa_int).ae_eq hreg_flip
  have hspec_ae : coneScatteringSpectrum (coneProfileOfScattering f) θ ω =ᵐ[volume] V := by
    have hVa_neg_ae : ∀ᵐ r : ℝ ∂volume, V_anti (-r) = W_flip (-r) :=
      hVa_ae.comp_tendsto
        (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
    filter_upwards [ae_ne_zero_real, hVa_neg_ae] with r (hr : r ≠ 0) hVa_neg
    rcases lt_or_gt_of_ne hr with hrneg | hrpos
    · have hnr_pos : 0 < -r := neg_pos.mpr hrneg
      rw [coneScatteringSpectrum_of_neg _ θ ω hrneg, coneProfileOfScattering_def]
      have hVa_eq : V_anti (-r) =
          (Complex.I * (Real.sign r : ℂ)) ^ m * V r := by
        have h1 : V_anti (-r) = W_flip (-r) := hVa_neg
        dsimp only [W_flip, W_m] at h1
        rw [neg_neg, ite_eq_right_iff.mpr fun h ↦ absurd h hr] at h1
        exact h1
      have hreg_anti_eq : regularInvFourier (fun q : ℝ ↦ f (-θ) (-ω) q) (-r) = V_anti (-r) := by
        dsimp only [V_anti]; congr 1; funext q; exact (hga_eq q).symm
      rw [hreg_anti_eq, hVa_eq, Real.sign_of_neg hrneg]
      have h2pi_cancel : (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
          (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add Real.two_pi_pos,
          show -((d + n : ℝ) / 2) - 1 + (((d + n : ℝ) / 2) + 1) = 0 by ring,
          Real.rpow_zero, Complex.ofReal_one]
      have hr_cancel : (((-r) ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
          (((-r) ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add hnr_pos,
          show -((d + n : ℝ) / 2) + 1 + (((d + n : ℝ) / 2) - 1) = 0 by ring,
          Real.rpow_zero, Complex.ofReal_one]
      have hphase_I :
          Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) =
          Complex.I ^ m := by
        have hI : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
        rw [← Complex.exp_add]
        conv_rhs => rw [hI]; exact (Complex.exp_int_mul _ _).symm
        congr 1; dsimp only [m]; push_cast; ring
      have hI_cancel : Complex.I ^ m * (Complex.I * ((-1 : ℝ) : ℂ)) ^ m = 1 := by
        rw [← mul_zpow]
        have h1 : Complex.I * (Complex.I * ((-1 : ℝ) : ℂ)) = 1 := by
          push_cast; rw [← mul_assoc, Complex.I_mul_I]; ring
        rw [h1, one_zpow]
      calc (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
              (((-r) ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
              ((((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
                (((-r) ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
                ((Complex.I * ((-1 : ℝ) : ℂ)) ^ m * V r))
          = ((((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
              (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2) + 1) : ℝ) : ℂ)) *
              ((((-r) ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
                (((-r) ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ)) *
              ((Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ))) *
                (Complex.I * ((-1 : ℝ) : ℂ)) ^ m) * V r := by ring
        _ = 1 * 1 * (Complex.I ^ m * (Complex.I * ((-1 : ℝ) : ℂ)) ^ m) * V r := by
              rw [h2pi_cancel, hr_cancel, hphase_I]
        _ = V r := by rw [hI_cancel]; ring
    · rw [coneScatteringSpectrum_of_pos _ θ ω hrpos, coneProfileOfScattering_def]
      have hreg_eq : regularInvFourier (fun q : ℝ ↦ f θ ω q) r = V r := by
        dsimp only [V]; congr 1; funext q; exact (hg_eq q).symm
      rw [hreg_eq]
      have h2pi_cancel : (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
          (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add Real.two_pi_pos,
          show -((d + n : ℝ) / 2) - 1 + (((d + n : ℝ) / 2) + 1) = 0 by ring,
          Real.rpow_zero, Complex.ofReal_one]
      have hr_cancel : ((r ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
          ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add hrpos,
          show -((d + n : ℝ) / 2) + 1 + (((d + n : ℝ) / 2) - 1) = 0 by ring,
          Real.rpow_zero, Complex.ofReal_one]
      have hphase_cancel :
          Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        have h0 : Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ) +
            Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero]
      calc (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
              ((r ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
              ((((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
                ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) * V r)
          = ((((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
              (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2) + 1) : ℝ) : ℂ)) *
              (((r ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
                ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ))) * V r := by
            ring
        _ = 1 * 1 * 1 * V r := by rw [h2pi_cancel, hr_cancel, hphase_cancel]
        _ = V r := by ring
  rw [coneScatteringAmplitude_eq_fourierLine, fourierLine_def]
  have hint_eq : (∫ r : ℝ, Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) *
        coneScatteringSpectrum (coneProfileOfScattering f) θ ω r) =
      ∫ r : ℝ, Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * V r := by
    refine integral_congr_ae ?_
    filter_upwards [hspec_ae] with r hr
    rw [hr]
  rw [hint_eq, ← fourierLine_def, hg_rec p, twoSpherePartialDeriv_zero]

/-- **Theorem 1** (`\label{thm-exist}` of Demchenko 2024): for any `d, n ≥ 1`, `0 < ε ≤ 1/2`, and
scattering data `f : S^{d-1} → S^{n-1} → ℝ → ℂ` satisfying the regularity/decay conditions
`(\ref{f-reg1})`–`(\ref{f-reg2})` (`IsAdmissibleScatteringData ε f`) and the antipodal Hilbert
transform symmetry `f(-θ, -ω, p) = (H^{d-n} f(θ, ω, ·))(-p)` (`(\ref{f-hilbert})`), there exists
a `C^∞`-smooth solution `u` to `(Δ_y - Δ_x) u = 0` (`\label{eqn}`) exhibiting the far-field
scattering asymptotics `(\ref{scat-data})` with data `f`. -/
theorem thm_exist {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    {f : 𝕊[d] → 𝕊[n] → ℝ → ℂ} (hf : IsAdmissibleScatteringData ε f)
    (hhilbert : ∀ (θ : 𝕊[d]) (ω : 𝕊[n]) (p : ℝ),
      f (-θ) (-ω) p = hilbertTransformIter ((d : ℤ) - (n : ℤ)) (f θ ω) (-p)) :
    ∃ u : 𝔼[d] × 𝔼[n] → ℂ,
      IsSmoothUltrahyperbolicSolution u ∧ HasScatteringAsymptotics ε u f := by
  let A := coneProfileOfScattering f
  have hA : IsConeProfile ε A := isConeProfile_coneProfileOfScattering hε₀ hε₁ hf
  obtain ⟨hsol, hasymp, _, _, _⟩ := thm_U_class hd hn hε₀ hε₁ hA
  refine ⟨coneSolution A, hsol, ?_⟩
  rwa [coneScatteringAmplitude_coneProfileOfScattering_eq hε₀ hε₁ hf hhilbert] at hasymp

/-- Specialization of the antipodal Hilbert condition `(\ref{f-hilbert})` to the 3-dimensional wave
equation (`d = 3`, `n = 1`, `main.tex` lines 145–151): under `IsAdmissibleScatteringData ε f`
(`0 < ε ≤ 1/2`), `(\ref{f-hilbert})` holds if and only if `f(-θ, -ω, p) = -f(θ, ω, -p)`. -/
theorem antipodal_hilbert_iff_wave3d {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    {f : 𝕊[3] → 𝕊[1] → ℝ → ℂ} (hf : IsAdmissibleScatteringData ε f) :
    (∀ (θ : 𝕊[3]) (ω : 𝕊[1]) (p : ℝ),
      f (-θ) (-ω) p = hilbertTransformIter ((3 : ℤ) - (1 : ℤ)) (f θ ω) (-p)) ↔
    (∀ (θ : 𝕊[3]) (ω : 𝕊[1]) (p : ℝ),
      f (-θ) (-ω) p = -f θ ω (-p)) := by
  have hε_lt1 : ε < 1 := lt_of_le_of_lt hε₁ (by norm_num)
  have hH2 : ∀ (θ : 𝕊[3]) (ω : 𝕊[1]) (p : ℝ),
      hilbertTransformIter ((3 : ℤ) - (1 : ℤ)) (f θ ω) (-p) = -f θ ω (-p) := by
    intro θ ω p
    let g : ℝ → ℂ := fun q ↦ twoSpherePartialDeriv (0, 0) (fun ζ σ ↦ f ζ σ q) θ ω
    let V : ℝ → ℂ := regularInvFourier g
    have hg_eq : ∀ q : ℝ, g q = f θ ω q := fun q ↦ by
      dsimp only [g]; rw [twoSpherePartialDeriv_zero]
    have hsl := isAdmissibleScatteringData_slice hf (0, 0) θ ω
    obtain ⟨C_sl, hC_sl⟩ := hsl.2.2.2
    obtain ⟨_, _, hbd_V, hV_int, hg_rec⟩ :=
      lemma_V_eps_high_order_final hε₀ hε_lt1 hsl.1 hsl.2.1 hsl.2.2.1 C_sl hC_sl
    have hV_meas : AEStronglyMeasurable V volume := hV_int.1
    have hV_decay : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ r : ℝ, r ≠ 0 →
        ‖V r‖ ≤ C * |r| ^ (-1 + ε) * (1 + |r|) ^ (-(ℓ : ℝ)) := fun ℓ ↦ by
      obtain ⟨C, _, hC⟩ := hbd_V ℓ 0
      refine ⟨C, fun r hr ↦ ?_⟩
      have h0 := hC r hr
      simp only [iteratedDeriv_zero, Nat.cast_zero] at h0
      refine h0.trans_eq ?_
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg (abs_nonneg r),
        ← Real.rpow_neg (by positivity : 0 ≤ 1 + |r|), ← mul_assoc]
      congr 2; ring
    have hg_fun : g = fourierLine V := (funext hg_rec).symm
    have hfg : f θ ω = g := funext fun q ↦ (hg_eq q).symm
    rw [hfg, hg_fun,
      hilbertTransformIter_fourierLine hε₀ hε₁ hV_meas hV_decay ((3 : ℤ) - (1 : ℤ)) (-p),
      fourierLine_def, fourierLine_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_real] with r (hr : r ≠ 0)
    simp only [hr, ↓reduceIte, show ((3 : ℤ) - (1 : ℤ)) = (2 : ℤ) by norm_num, zpow_two]
    have hsq : (Complex.I * (Real.sign r : ℂ)) * (Complex.I * (Real.sign r : ℂ)) = -1 := by
      rcases lt_or_gt_of_ne hr with h | h
      · simp [Real.sign_of_neg h]
      · simp [Real.sign_of_pos h]
    rw [hsq]; ring
  exact ⟨fun h θ ω p ↦ (h θ ω p).trans (hH2 θ ω p),
    fun h θ ω p ↦ (h θ ω p).trans (hH2 θ ω p).symm⟩

/-- Concrete radial cone profile `A₀(ζ, σ, r) = r^{N/2 - 2 + ε} e^{-r}`
on `S^{d-1} × S^{n-1} × ℝ`. -/
noncomputable def radialConeProfile {d n : ℕ} (ε : ℝ)
    (_ζ : 𝕊[d]) (_σ : 𝕊[n]) (r : ℝ) : ℂ :=
  ((r ^ (((d + n : ℝ) / 2) - 2 + ε) * Real.exp (-r) : ℝ) : ℂ)

/-- Definitional formula for `radialConeProfile`. -/
theorem radialConeProfile_def {d n : ℕ} (ε : ℝ) (ζ : 𝕊[d]) (σ : 𝕊[n]) (r : ℝ) :
    radialConeProfile ε ζ σ r =
      ((r ^ (((d + n : ℝ) / 2) - 2 + ε) * Real.exp (-r) : ℝ) : ℂ) := by rfl

/-- The explicit radial cone profile `radialConeProfile ε` satisfies `IsConeProfile ε` for all
`d, n` and `ε : ℝ`. -/
theorem radialConeProfile_isConeProfile {d n : ℕ} (ε : ℝ) :
    IsConeProfile ε (radialConeProfile (d := d) (n := n) ε) := by
  let a : ℝ := ((d + n : ℝ) / 2) - 2 + ε
  let g : ℝ → ℝ := fun r ↦ r ^ a * Real.exp (-r)
  have hg_cd : ContDiffOn ℝ ∞ g (Set.Ioi (0 : ℝ)) := by
    have h1 : ContDiffOn ℝ ∞ (fun r : ℝ ↦ r ^ a) (Set.Ioi (0 : ℝ)) :=
      (contDiffOn_id (𝕜 := ℝ)).rpow_const_of_ne fun _ (hr : 0 < _) ↦ hr.ne'
    have h2 : ContDiffOn ℝ ∞ (fun r : ℝ ↦ Real.exp (-r)) (Set.Ioi (0 : ℝ)) :=
      (Real.contDiff_exp.comp contDiff_neg).contDiffOn
    exact h1.mul h2
  have hparam_eq : Set.EqOn (twoSphereParamExt (radialConeProfile (d := d) (n := n) ε))
      (fun xyp : (𝔼[d] × 𝔼[n]) × ℝ ↦ ((g xyp.2 : ℝ) : ℂ))
      ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.Ioi (0 : ℝ)) := by
    rintro ⟨⟨x, y⟩, r⟩ ⟨⟨hx, hy⟩, _⟩
    rw [twoSphereParamExt_def, twoSphereHomogExt_of_ne_zero _ hx hy, radialConeProfile_def]
  rw [isConeProfile_iff]
  refine ⟨?_, ?_⟩
  · have h_snd : ContDiffOn ℝ ∞ (fun xyp : (𝔼[d] × 𝔼[n]) × ℝ ↦ g xyp.2)
        ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.Ioi (0 : ℝ)) :=
      hg_cd.comp contDiffOn_snd fun _ h ↦ h.2
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn h_snd).congr hparam_eq
  · intro ℓ k α
    by_cases hα : α = (0, 0)
    · subst hα
      have h_poly : ∀ j : ℕ, ∃ P : Polynomial ℝ, ∀ r : ℝ, 0 < r →
          iteratedDeriv j g r = P.eval r * r ^ (a - (j : ℝ)) * Real.exp (-r) := by
        intro j
        induction j with
        | zero =>
          refine ⟨(1 : Polynomial ℝ), fun r _ ↦ ?_⟩
          simp [g, iteratedDeriv_zero]
        | succ j ih =>
          obtain ⟨P, hP⟩ := ih
          let Q : Polynomial ℝ :=
            Polynomial.X * Polynomial.derivative P +
              Polynomial.C (a - (j : ℝ)) * P - Polynomial.X * P
          refine ⟨Q, fun r hr ↦ ?_⟩
          have hev : iteratedDeriv j g =ᶠ[𝓝 r]
              fun t : ℝ ↦ P.eval t * t ^ (a - (j : ℝ)) * Real.exp (-t) := by
            filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht using hP t ht
          have hdP : HasDerivAt (fun t : ℝ ↦ P.eval t) (P.derivative.eval r) r := P.hasDerivAt r
          have hdr : HasDerivAt (fun t : ℝ ↦ t ^ (a - (j : ℝ)))
              ((a - (j : ℝ)) * r ^ (a - (j : ℝ) - 1)) r :=
            ((hasDerivAt_id r).rpow_const (Or.inl hr.ne')).congr_deriv (by simp)
          have hde : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-r)) r :=
            ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)).congr_deriv (by ring)
          have hd_tot := (hdP.mul hdr).mul hde
          have h_deriv_eq : deriv (fun t : ℝ ↦ P.eval t * t ^ (a - (j : ℝ)) * Real.exp (-t)) r =
              ((P.derivative.eval r * r ^ (a - (j : ℝ)) +
                P.eval r * ((a - (j : ℝ)) * r ^ (a - (j : ℝ) - 1))) * Real.exp (-r) +
              P.eval r * r ^ (a - (j : ℝ)) * -Real.exp (-r)) := hd_tot.deriv
          rw [iteratedDeriv_succ, hev.deriv_eq, h_deriv_eq]
          have hr_pow : r * r ^ (a - (j : ℝ) - 1) = r ^ (a - (j : ℝ)) := by
            calc r * r ^ (a - (j : ℝ) - 1)
                = r ^ (1 : ℝ) * r ^ (a - (j : ℝ) - 1) := by rw [Real.rpow_one]
              _ = r ^ (1 + (a - (j : ℝ) - 1)) := (Real.rpow_add hr _ _).symm
              _ = r ^ (a - (j : ℝ)) := by congr 1; ring
          have hr_sub : a - ((j + 1 : ℕ) : ℝ) = a - (j : ℝ) - 1 := by push_cast; ring
          simp only [Q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_X, Polynomial.eval_C, hr_sub]
          linear_combination (P.derivative.eval r - P.eval r) * Real.exp (-r) * hr_pow.symm
      obtain ⟨P, hP⟩ := h_poly k
      let M : ℕ := P.natDegree + ℓ
      let B_coeff : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|
      have hB_nn : 0 ≤ B_coeff := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      let C : ℝ := B_coeff * (Real.exp 1 * (M.factorial : ℝ))
      refine ⟨C, fun ζ σ r hr ↦ ?_⟩
      have h_it_eq : iteratedDeriv k
          (fun t : ℝ ↦ twoSpherePartialDeriv (0, 0)
            (fun ζ' σ' ↦ radialConeProfile (d := d) (n := n) ε ζ' σ' t) ζ σ) r =
          ((iteratedDeriv k g r : ℝ) : ℂ) := by
        have hfn : (fun t : ℝ ↦ twoSpherePartialDeriv (0, 0)
            (fun ζ' σ' ↦ radialConeProfile (d := d) (n := n) ε ζ' σ' t) ζ σ) =
            fun t : ℝ ↦ ((g t : ℝ) : ℂ) := by
          funext t; rw [twoSpherePartialDeriv_zero]; rfl
        rw [hfn]
        have h_ofReal : ∀ (m : ℕ) {t : ℝ}, 0 < t →
            iteratedDeriv m (fun s : ℝ ↦ ((g s : ℝ) : ℂ)) t =
              ((iteratedDeriv m g t : ℝ) : ℂ) := by
          intro m; induction m with
          | zero => intro t _; simp [iteratedDeriv_zero]
          | succ m ih =>
            intro t ht
            have hev : iteratedDeriv m (fun s : ℝ ↦ ((g s : ℝ) : ℂ)) =ᶠ[𝓝 t]
                fun s : ℝ ↦ ((iteratedDeriv m g s : ℝ) : ℂ) := by
              filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using ih hs
            have hd : DifferentiableAt ℝ (iteratedDeriv m g) t := by
              obtain ⟨Pm, hPm⟩ := h_poly m
              have hev_m : iteratedDeriv m g =ᶠ[𝓝 t]
                  fun s : ℝ ↦ Pm.eval s * s ^ (a - (m : ℝ)) * Real.exp (-s) := by
                filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using hPm s hs
              have hd_expr : DifferentiableAt ℝ
                  (fun s : ℝ ↦ Pm.eval s * s ^ (a - (m : ℝ)) * Real.exp (-s)) t :=
                ((Pm.differentiableAt).mul
                  ((differentiableAt_id.rpow_const (Or.inl ht.ne')))).mul
                  (Real.differentiableAt_exp.comp t differentiable_neg.differentiableAt)
              exact hd_expr.congr_of_eventuallyEq hev_m
            have h1 : HasDerivAt (fun s : ℝ ↦ ((iteratedDeriv m g s : ℝ) : ℂ))
                (deriv (iteratedDeriv m g) t • Complex.ofRealCLM 1) t :=
              (Complex.ofRealCLM.hasDerivAt (x := iteratedDeriv m g t)).scomp t hd.hasDerivAt
            have h1' : HasDerivAt (fun s : ℝ ↦ ((iteratedDeriv m g s : ℝ) : ℂ))
                ((deriv (iteratedDeriv m g) t : ℝ) : ℂ) t := by
              simpa [Complex.real_smul] using h1
            rw [iteratedDeriv_succ, hev.deriv_eq, h1'.deriv, iteratedDeriv_succ]
        exact h_ofReal k hr
      rw [h_it_eq, Complex.norm_real, Real.norm_eq_abs, hP r hr, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hr.le _), abs_of_nonneg (Real.exp_nonneg _)]
      have hP_le : |P.eval r| ≤ B_coeff * (1 + r) ^ P.natDegree := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [abs_mul, abs_pow, abs_of_nonneg hr.le]
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ hr.le (by linarith) i).trans
            (pow_le_pow_right₀ (by linarith) hi_le)) (abs_nonneg _)
      have hexp_le : (1 + r) ^ M * Real.exp (-r) ≤ Real.exp 1 * (M.factorial : ℝ) := by
        have h1r_nn : 0 ≤ 1 + r := by linarith
        have hsum_le : (1 + r) ^ M / (M.factorial : ℝ) ≤ Real.exp (1 + r) := by
          have hterm := Finset.single_le_sum
            (f := fun m : ℕ ↦ (1 + r) ^ m / (m.factorial : ℝ))
            (fun m _ ↦ div_nonneg (pow_nonneg h1r_nn m) (Nat.cast_nonneg _))
            (Finset.mem_range.mpr (Nat.lt_succ_self M))
          exact hterm.trans (Real.sum_le_exp_of_nonneg h1r_nn (M + 1))
        have hfact_pos : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
        have hpow_le : (1 + r) ^ M ≤ Real.exp (1 + r) * (M.factorial : ℝ) :=
          (div_le_iff₀ hfact_pos).mp hsum_le
        calc (1 + r) ^ M * Real.exp (-r)
            ≤ (Real.exp (1 + r) * (M.factorial : ℝ)) * Real.exp (-r) :=
              mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
          _ = (Real.exp (1 + r) * Real.exp (-r)) * (M.factorial : ℝ) := by ring
          _ = Real.exp 1 * (M.factorial : ℝ) := by
              rw [← Real.exp_add, show 1 + r + -r = 1 by ring]
      have h1r_pos : 0 < 1 + r := by linarith
      have hr_exp : r ^ (a - (k : ℝ)) = r ^ (((d + n : ℝ) / 2) - (k : ℝ) - 2 + ε) := by
        dsimp only [a]; congr 1; ring
      rw [hr_exp, Real.rpow_neg h1r_pos.le, Real.rpow_natCast]
      calc |P.eval r| * r ^ (((d + n : ℝ) / 2) - (k : ℝ) - 2 + ε) * Real.exp (-r)
          ≤ (B_coeff * (1 + r) ^ P.natDegree) *
              r ^ (((d + n : ℝ) / 2) - (k : ℝ) - 2 + ε) * Real.exp (-r) := by gcongr
        _ = B_coeff * r ^ (((d + n : ℝ) / 2) - (k : ℝ) - 2 + ε) *
              (((1 + r) ^ P.natDegree * (1 + r) ^ ℓ) * Real.exp (-r)) * ((1 + r) ^ ℓ)⁻¹ := by
            have hcancel : (1 + r) ^ ℓ * ((1 + r) ^ ℓ)⁻¹ = 1 :=
              mul_inv_cancel₀ (pow_ne_zero ℓ h1r_pos.ne')
            linear_combination B_coeff * (1 + r) ^ P.natDegree *
              r ^ (((d + n : ℝ) / 2) - (k : ℝ) - 2 + ε) * Real.exp (-r) * hcancel.symm
        _ = B_coeff * r ^ (((d + n : ℝ) / 2) - (k : ℝ) - 2 + ε) *
              ((1 + r) ^ M * Real.exp (-r)) * ((1 + r) ^ ℓ)⁻¹ := by
            rw [← pow_add]
        _ ≤ B_coeff * r ^ (((d + n : ℝ) / 2) - (k : ℝ) - 2 + ε) *
              (Real.exp 1 * (M.factorial : ℝ)) * ((1 + r) ^ ℓ)⁻¹ := by gcongr
        _ = C * r ^ (((d + n : ℝ) / 2) - (k : ℝ) - 2 + ε) * ((1 + r) ^ ℓ)⁻¹ := by
            dsimp only [C]; ring
    · refine ⟨0, fun ζ σ r hr ↦ ?_⟩
      have hzero : (fun t : ℝ ↦ twoSpherePartialDeriv α
          (fun ζ' σ' ↦ radialConeProfile (d := d) (n := n) ε ζ' σ' t) ζ σ) = 0 := by
        funext t
        let x₀ : 𝔼[d] × 𝔼[n] := ((ζ : 𝔼[d]), (σ : 𝔼[n]))
        have hev_const : twoSphereHomogExt
            (fun ζ' σ' ↦ radialConeProfile (d := d) (n := n) ε ζ' σ' t) =ᶠ[𝓝 x₀]
            fun _ : 𝔼[d] × 𝔼[n] ↦ ((g t : ℝ) : ℂ) := by
          have hopen : IsOpen (({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) :=
            isOpen_compl_singleton.prod isOpen_compl_singleton
          have hmem : x₀ ∈ ({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ :=
            ⟨Set.mem_compl_singleton_iff.mpr (sphere_coe_ne_zero ζ),
              Set.mem_compl_singleton_iff.mpr (sphere_coe_ne_zero σ)⟩
          filter_upwards [hopen.mem_nhds hmem] with ⟨x, y⟩ ⟨hx, hy⟩
          rw [twoSphereHomogExt_of_ne_zero _ hx hy, radialConeProfile_def]
        have h_ld_congr : ∀ {H₁ H₂ : 𝔼[d] × 𝔼[n] → ℂ} {y : 𝔼[d] × 𝔼[n]}
            (v : 𝔼[d] × 𝔼[n]), H₁ =ᶠ[𝓝 y] H₂ →
            (fun z ↦ lineDeriv ℝ H₁ z v) =ᶠ[𝓝 y] (fun z ↦ lineDeriv ℝ H₂ z v) := by
          intro H₁ H₂ y v h
          obtain ⟨s, hs_mem, hs_eq⟩ := Filter.eventuallyEq_iff_exists_mem.mp h
          obtain ⟨u, hu_sub, hu_open, hy_mem⟩ := _root_.mem_nhds_iff.mp hs_mem
          filter_upwards [hu_open.mem_nhds hy_mem] with z hz
          exact (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨u, hu_open.mem_nhds hz, hs_eq.mono hu_sub⟩).lineDeriv_eq
        have h_iter_congr : ∀ (m : ℕ) (v : 𝔼[d] × 𝔼[n]) {H₁ H₂ : 𝔼[d] × 𝔼[n] → ℂ}
            {y : 𝔼[d] × 𝔼[n]}, H₁ =ᶠ[𝓝 y] H₂ →
            (fun H xy ↦ lineDeriv ℝ H xy v)^[m] H₁ =ᶠ[𝓝 y]
              (fun H xy ↦ lineDeriv ℝ H xy v)^[m] H₂ := by
          intro m v; induction m with
          | zero => intro H₁ H₂ y h; exact h
          | succ m ih =>
            intro H₁ H₂ y h
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            exact h_ld_congr v (ih h)
        have h_fold_congr : ∀ {ι : Type} (l : List ι) (m' : ι → ℕ) (dir : ι → 𝔼[d] × 𝔼[n])
            {H₁ H₂ : 𝔼[d] × 𝔼[n] → ℂ} {y : 𝔼[d] × 𝔼[n]}, H₁ =ᶠ[𝓝 y] H₂ →
            l.foldr (fun i G ↦ (fun H xy ↦ lineDeriv ℝ H xy (dir i))^[m' i] G) H₁ =ᶠ[𝓝 y]
              l.foldr (fun i G ↦ (fun H xy ↦ lineDeriv ℝ H xy (dir i))^[m' i] G) H₂ := by
          intro ι l m' dir; induction l with
          | nil => intro H₁ H₂ y h; exact h
          | cons i is ih =>
            intro H₁ H₂ y h
            simp only [List.foldr_cons]
            exact h_iter_congr (m' i) (dir i) (ih h)
        have h_iter_zero : ∀ (m : ℕ) (v : 𝔼[d] × 𝔼[n]),
            (fun H xy ↦ lineDeriv ℝ H xy v)^[m] (0 : 𝔼[d] × 𝔼[n] → ℂ) = 0 := by
          intro m v; induction m with
          | zero => rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply', ih]
            funext xy; simp [lineDeriv]
        have h_iter_const : ∀ (m : ℕ) (v : 𝔼[d] × 𝔼[n]) (c : ℂ), m ≠ 0 →
            (fun H xy ↦ lineDeriv ℝ H xy v)^[m] (fun _ : 𝔼[d] × 𝔼[n] ↦ c) = 0 := by
          intro m v c hm
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
          rw [Function.iterate_succ_apply]
          have h1 : (fun xy : 𝔼[d] × 𝔼[n] ↦ lineDeriv ℝ (fun _ ↦ c) xy v) = 0 := by
            funext xy; simp [lineDeriv]
          rw [h1, h_iter_zero]
        have h_fold_zero_fun : ∀ {ι : Type} (l : List ι) (m' : ι → ℕ) (dir : ι → 𝔼[d] × 𝔼[n]),
            l.foldr (fun i G ↦ (fun H xy ↦ lineDeriv ℝ H xy (dir i))^[m' i] G)
              (0 : 𝔼[d] × 𝔼[n] → ℂ) = 0 := by
          intro ι l m' dir; induction l with
          | nil => rfl
          | cons i is ih => simp [List.foldr_cons, ih, h_iter_zero]
        have h_fold_const : ∀ {ι : Type} (l : List ι) (m' : ι → ℕ) (dir : ι → 𝔼[d] × 𝔼[n])
            (c : ℂ),
            l.foldr (fun i G ↦ (fun H xy ↦ lineDeriv ℝ H xy (dir i))^[m' i] G)
              (fun _ ↦ c) =
              if ∃ i ∈ l, m' i ≠ 0 then 0 else fun _ ↦ c := by
          intro ι l m' dir c; induction l with
          | nil => simp
          | cons i is ih =>
            simp only [List.foldr_cons, ih, List.mem_cons, exists_eq_or_imp]
            by_cases his : ∃ j ∈ is, m' j ≠ 0
            · simp [his, h_iter_zero]
            · simp only [his, or_false, ↓reduceIte]
              by_cases hi : m' i ≠ 0
              · simp [hi, h_iter_const (m' i) (dir i) c hi]
              · simp [not_ne_iff.mp hi]
        rw [twoSpherePartialDeriv_def, prodEuclidPartialDeriv_def]
        have hev_all := h_fold_congr (List.finRange d) α.1
          (fun i ↦ (EuclideanSpace.single i 1, (0 : 𝔼[n])))
          (h_fold_congr (List.finRange n) α.2
            (fun j ↦ ((0 : 𝔼[d]), EuclideanSpace.single j 1)) hev_const)
        rw [hev_all.eq_of_nhds,
          h_fold_const (List.finRange n) α.2
            (fun j ↦ ((0 : 𝔼[d]), EuclideanSpace.single j 1)) ((g t : ℝ) : ℂ)]
        by_cases hn_nz : ∃ j ∈ List.finRange n, α.2 j ≠ 0
        · simp only [hn_nz, ↓reduceIte, h_fold_zero_fun]; rfl
        · simp only [hn_nz, ↓reduceIte, h_fold_const]
          have hd_nz : ∃ i ∈ List.finRange d, α.1 i ≠ 0 := by
            by_contra hd_all
            apply hα
            ext i
            · by_contra hi; exact hd_all ⟨i, List.mem_finRange i, hi⟩
            · by_contra hj; exact hn_nz ⟨i, List.mem_finRange i, hj⟩
          simp only [hd_nz, ↓reduceIte]; rfl
      rw [hzero]
      have h0_eq : ∀ (m : ℕ) (s : ℝ), iteratedDeriv m (0 : ℝ → ℂ) s = 0 := by
        intro m; induction m with
        | zero => intro s; simp
        | succ m ih =>
          intro s
          rw [iteratedDeriv_succ, show iteratedDeriv m (0 : ℝ → ℂ) = 0 from funext ih]
          change deriv (fun _ : ℝ ↦ (0 : ℂ)) s = 0
          rw [deriv_const']
      rw [h0_eq k r, norm_zero]
      positivity

/-- Concrete non-degenerate witness for `thm_U_class` in genuine ultrahyperbolic signature
`d = 2, n = 2` (`0 < ε ≤ 1/2`): `A₀ = radialConeProfile ε` generates a `C^∞` non-zero solution
`u₀ = coneSolution A₀` to `(Δ_y - Δ_x) u₀ = 0` whose scattering amplitude
`f₀ = coneScatteringAmplitude A₀` satisfies all conclusions of Theorem 2 (`\label{thm-U-class}`)
and is strictly non-zero (`f₀ θ ω 0 ≠ 0`). -/
theorem nondegenerate_scattering_witness {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (θ : 𝕊[2]) (ω : 𝕊[2]) :
    let A₀ := radialConeProfile (d := 2) (n := 2) ε
    let u₀ := coneSolution A₀
    let f₀ := coneScatteringAmplitude A₀
    IsConeProfile ε A₀ ∧
      IsSmoothUltrahyperbolicSolution u₀ ∧
      HasScatteringAsymptotics ε u₀ f₀ ∧
      (∀ (θ' : 𝕊[2]) (ω' : 𝕊[2]) (p : ℝ),
        f₀ (-θ') (-ω') p = hilbertTransformIter ((2 : ℤ) - (2 : ℤ)) (f₀ θ' ω') (-p)) ∧
      f₀ θ ω 0 ≠ 0 := by
  dsimp only
  let A₀ := radialConeProfile (d := 2) (n := 2) ε
  have hA₀ : IsConeProfile ε A₀ := radialConeProfile_isConeProfile ε
  obtain ⟨hsol, hasymp, _, _, hhilb⟩ := thm_U_class (by decide) (by decide) hε₀ hε₁ hA₀
  refine ⟨hA₀, hsol, hasymp, hhilb, ?_⟩
  have h_int_slice : ∀ (ζ : 𝕊[2]) (σ : 𝕊[2]),
      IntegrableOn (fun r : ℝ ↦ ((r ^ (-((2 + 2 : ℝ) / 2) + 1) : ℝ) : ℂ) * A₀ ζ σ r)
        (Set.Ioi 0) volume := by
    intro ζ σ
    have hgamma : IntegrableOn (fun r : ℝ ↦ ((Real.exp (-r) * r ^ (ε - 1) : ℝ) : ℂ))
        (Set.Ioi 0) volume :=
      Complex.ofRealCLM.integrable_comp (Real.GammaIntegral_convergent hε₀)
    refine hgamma.congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
    dsimp only [A₀]
    rw [radialConeProfile_def, ← Complex.ofReal_mul, ← mul_assoc, ← Real.rpow_add hr,
      mul_comm (Real.exp (-r))]
    congr 2; push_cast; ring
  have hspec_int : Integrable (coneScatteringSpectrum A₀ θ ω) volume :=
    integrable_coneScatteringSpectrum_of_integrableOn (h_int_slice θ ω) (h_int_slice (-θ) (-ω))
  rw [coneScatteringAmplitude_eq_setIntegral_Ioi hspec_int 0]
  have hint_gamma : (∫ r in Set.Ioi (0 : ℝ), ((r ^ (-((2 + 2 : ℝ) / 2) + 1) : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * (r : ℂ) * (0 : ℂ)) * A₀ θ ω r +
        Complex.I ^ ((2 : ℤ) - (2 : ℤ)) *
          Complex.exp (Complex.I * (r : ℂ) * (0 : ℂ)) * A₀ (-θ) (-ω) r)) =
      (2 : ℂ) * ((Real.Gamma ε : ℝ) : ℂ) := by
    have hfun : Set.EqOn
        (fun r : ℝ ↦ ((r ^ (-((2 + 2 : ℝ) / 2) + 1) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (r : ℂ) * (0 : ℂ)) * A₀ θ ω r +
            Complex.I ^ ((2 : ℤ) - (2 : ℤ)) *
              Complex.exp (Complex.I * (r : ℂ) * (0 : ℂ)) * A₀ (-θ) (-ω) r))
        (fun r : ℝ ↦ (2 : ℂ) * ((Real.exp (-r) * r ^ (ε - 1) : ℝ) : ℂ))
        (Set.Ioi (0 : ℝ)) := by
      intro r (hr : 0 < r)
      simp only [mul_zero, Complex.exp_zero, one_mul, sub_self, zpow_zero, A₀,
        radialConeProfile_def]
      rw [← Complex.ofReal_add, ← Complex.ofReal_mul]
      norm_num
      rw [← two_mul (↑(r ^ ε) * Complex.exp (-↑r)),
        mul_left_comm (↑(r ^ (-1 : ℝ)) : ℂ), ← mul_assoc (↑(r ^ (-1 : ℝ)) : ℂ),
        ← Complex.ofReal_mul, ← Real.rpow_add hr, mul_comm (Complex.exp (-↑r))]
      congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul]
    congr 1
    have hcomm := Complex.ofRealCLM.integral_comp_comm (Real.GammaIntegral_convergent hε₀)
    change ∫ r in Set.Ioi (0 : ℝ), Complex.ofRealCLM (Real.exp (-r) * r ^ (ε - 1)) = _
    rw [hcomm, Real.Gamma_eq_integral hε₀]; rfl
  norm_num at hint_gamma ⊢
  rw [hint_gamma]
  simp only [mul_eq_zero, two_ne_zero, false_or]
  exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hε₀).ne'

end Papers.arxiv_2410_20093
