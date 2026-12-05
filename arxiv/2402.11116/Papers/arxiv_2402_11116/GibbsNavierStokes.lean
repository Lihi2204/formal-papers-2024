module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azeddine Zaidni, Philip J Morrison, Saad
   Benjelloun, "Thermodynamically consistent Cahn-Hilliard-Navier-Stokes equations using the
   metriplectic dynamics formalism", arXiv:2402.11116 (v1), https://arxiv.org/abs/2402.11116.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11116.GibbsEuler
public import Papers.arxiv_2402_11116.OnsagerFluxes

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Gibbs–Navier–Stokes Metriplectic Dynamics, Strong PDEs, and Physical Fluxes

This module formalizes the Gibbs–Navier–Stokes (GNS) dissipative vector field, integration
by parts, strong PDEs, physical fluxes, and Onsager flux-affinity bridges from Sections 2.1,
2.3.3, and 2.4.2 of `arXiv:2402.11116v1`
under standard Lean axioms. Thermodynamic laws, Section 2.4.2 entropy/affinity identities, and
global balance laws appear in `Papers.arxiv_2402_11116.GibbsNavierStokesBalance`.

1. **Dissipative vector field and integration by parts**: `gnsDissipativeField`, its continuity
   `continuousPhaseFieldOn_gnsDissipativeField`, Gauss–Green boundary-flux integration by parts
   `gnsFourBracketFromDerivs_eq_l2Pairing_sub_boundaryFlux`, weak test-variation integration by
   parts `gnsFourBracketFromDerivs_eq_l2Pairing`, and zero-flux compact smooth domain integration
   by parts `gnsFourBracketFromDerivs_eq_l2Pairing_of_isCompactSmoothDomain`.
2. **GNS evolution and strong PDEs** (`\eqref{Dpvt}`–`\eqref{Dpst}`): `gnsTotalField`, weak and
   strong equivalence `gns_evolution_weak_eq` / `gns_evolution_weak_iff`, and componentwise PDEs
   `gns_velocity_eq`, `gns_density_eq`, `gns_conc_eq`, `gns_entropy_eq`.
3. **Physical fluxes, entropy production, and Onsager bridges** (`\eqref{eneryflux}`–
   `\eqref{entropy1}`): `gnsFluxC`, `gnsFluxM`, `gnsFluxE`, `gnsFluxS`, `gnsEntropyProd`,
   `gnsEntropyProd_nonneg`, `gns_dissipative_energy_identity`, and exact matches with
   `onsagerFluxC`, `onsagerFluxM`, `onsagerFluxE`.

## Main declarations

- `Papers.arxiv_2402_11116.gnsDissipativeField`, `Papers.arxiv_2402_11116.gnsTotalField`
- `Papers.arxiv_2402_11116.gnsFourBracketFromDerivs_eq_l2Pairing`,
  `Papers.arxiv_2402_11116.gnsFourBracketFromDerivs_eq_l2Pairing_sub_boundaryFlux`
- `Papers.arxiv_2402_11116.gns_evolution_weak_iff`,
  `Papers.arxiv_2402_11116.gns_velocity_eq`, `Papers.arxiv_2402_11116.gns_entropy_eq`
- `Papers.arxiv_2402_11116.gnsFluxC`, `Papers.arxiv_2402_11116.gnsFluxM`,
  `Papers.arxiv_2402_11116.gnsFluxE`, `Papers.arxiv_2402_11116.gnsFluxS`,
  `Papers.arxiv_2402_11116.gnsEntropyProd`,
  `Papers.arxiv_2402_11116.gns_dissipative_energy_identity`

## Source correspondence

- `main.tex` (`arXiv:2402.11116v1`):
  - `\label{ssec:SIDescription}`, `\label{eneryflux}`–`\label{entropy1}` (lines 435–460).
  - `\label{sssec:GNS}`, `\label{Dpvt}`–`\label{Dpst}` (lines 875–909).
  - `\label{ssec:fandf}`, `\label{L1}`–`\label{L3}` (lines 1062–1079).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_11116

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

/-! ### Shared Calculus and Regularity Helpers -/

private lemma gradient_const_apply (c : ℝ) (x : Space3) :
    ∇ (fun _ : Space3 ↦ c) x = 0 := by
  apply ext_inner_right ℝ; intro w; rw [inner_gradient_left]; simp

private lemma contDiffOn_sum_fin3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {s : Set Space3} {f : Fin 3 → Space3 → E}
    (hf : ∀ i : Fin 3, ContDiffOn ℝ k (f i) s) :
    ContDiffOn ℝ k (fun x ↦ ∑ i : Fin 3, f i x) s := by
  refine (((hf 0).add (hf 1)).add (hf 2)).congr fun x _ ↦ ?_
  simp [Fin.sum_univ_three]

private lemma continuousOn_sum_fin3 {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {s : Set Space3} {f : Fin 3 → Space3 → E}
    (hf : ∀ i : Fin 3, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin 3, f i x) s := by
  refine (((hf 0).add (hf 1)).add (hf 2)).congr fun x _ ↦ ?_
  simp [Fin.sum_univ_three]

private lemma gradient_eq_sum_fderiv (f : Space3 → ℝ) (x : Space3) :
    ∇ f x = ∑ i : Fin 3, fderiv ℝ f x (stdBasis3 i) • stdBasis3 i := by
  conv_lhs => rw [← sum_stdBasis3_smul (∇ f x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_stdBasis3_right (∇ f x) i, inner_gradient_left]

private lemma contDiffOn_adjoint_of_contDiffOn {k : WithTop ℕ∞} {Ω : Set Space3}
    {T : Space3 → Space3 →L[ℝ] Space3} (hT : ContDiffOn ℝ k T Ω) :
    ContDiffOn ℝ k (fun y ↦ (T y).adjoint) Ω := by
  let adjCLM : (Space3 →L[ℝ] Space3) →L[ℝ] (Space3 →L[ℝ] Space3) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  exact adjCLM.contDiff.comp_contDiffOn hT

private lemma continuousOn_divTensor_of_contDiffOn {Ω : Set Space3} (hΩ : IsOpen Ω)
    {T : Space3 → Space3 →L[ℝ] Space3} (hT : ContDiffOn ℝ 1 T Ω) :
    ContinuousOn (divTensor T) Ω := by
  have heq : ∀ x ∈ Ω, divTensor T x =
      ∑ i : Fin 3, fderivWithin ℝ (fun y ↦ T y (stdBasis3 i)) Ω x (stdBasis3 i) := by
    intro x hx
    rw [divTensor_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [fderivWithin_of_isOpen hΩ hx]
  refine ContinuousOn.congr (continuousOn_sum_fin3 fun i ↦ ?_) heq
  have hTi : ContDiffOn ℝ 1 (fun y ↦ T y (stdBasis3 i)) Ω :=
    hT.clm_apply (contDiffOn_const (c := stdBasis3 i))
  exact (hTi.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl).clm_apply continuousOn_const

private lemma contDiffOn_thermo_two {u : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1}) :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ tempFromU u q.1 q.2.1 q.2.2) {q | 0 < q.1} ∧
      ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ pressFromU u q.1 q.2.1 q.2.2) {q | 0 < q.1} ∧
      ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ chemPotFromU u q.1 q.2.1 q.2.2) {q | 0 < q.1} := by
  let S : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1}
  have hfd : ContDiffOn ℝ 2 (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2)) S :=
    hu.fderiv_of_isOpen isOpen_posFst (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hdiff : ∀ q ∈ S, DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) q :=
    fun q hq ↦ (hu.contDiffAt (isOpen_posFst.mem_nhds hq)).differentiableAt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · refine (hfd.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ), (0 : ℝ))))).congr
      fun q hq ↦ ?_
    simpa using (fderiv_internalEnergy_apply (Set.mem_ofPred_eq.mp hq).ne'
      (hdiff q hq) (0, 1, 0)).symm
  · refine ((contDiffOn_fst.pow 2).mul
      (hfd.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ), (0 : ℝ)))))).congr
      fun q hq ↦ ?_
    have h := fderiv_internalEnergy_apply (Set.mem_ofPred_eq.mp hq).ne' (hdiff q hq) (1, 0, 0)
    simp only [mul_one, mul_zero, add_zero] at h
    rw [h]
    field_simp [(Set.mem_ofPred_eq.mp hq).ne']
  · refine (hfd.clm_apply (contDiffOn_const (c := ((0 : ℝ), (0 : ℝ), (1 : ℝ))))).congr
      fun q hq ↦ ?_
    simpa using (fderiv_internalEnergy_apply (Set.mem_ofPred_eq.mp hq).ne'
      (hdiff q hq) (0, 0, 1)).symm

/-- Monotonicity of `SmoothPhaseFieldOn k Ω ψ` in the regularity order `k`. -/
theorem smoothPhaseFieldOn_of_le {k l : WithTop ℕ∞} (hkl : k ≤ l) {Ω : Set Space3}
    {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn l Ω ψ) : SmoothPhaseFieldOn k Ω ψ := by
  rcases (smoothPhaseFieldOn_iff l Ω ψ).mp hψ with ⟨h1, h2, h3, h4⟩
  exact (smoothPhaseFieldOn_iff k Ω ψ).mpr
    ⟨h1.of_le hkl, h2.of_le hkl, h3.of_le hkl, h4.of_le hkl⟩

/-- `C¹` regularity of `∇f` on an open set `Ω` for `C²` scalar `f`. -/
theorem contDiffOn_gradient_of_contDiffOn {Ω : Set Space3} (hΩ : IsOpen Ω)
    {f : Space3 → ℝ} (hf : ContDiffOn ℝ 2 f Ω) : ContDiffOn ℝ 1 (∇ f) Ω := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) Ω :=
    hf.fderiv_of_isOpen hΩ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  refine (contDiffOn_sum_fin3 (f := fun i x ↦ fderiv ℝ f x (stdBasis3 i) • stdBasis3 i)
    fun i ↦ (hfd.clm_apply (contDiffOn_const (c := stdBasis3 i))).smul
      (contDiffOn_const (c := stdBasis3 i))).congr fun x _ ↦ ?_
  exact gradient_eq_sum_fderiv f x

/-- `C¹` regularity of the viscous stress tensor `Λ : ∇v` on open `Ω` for `C¹` `η, ζ` and `C²`
velocity `v`. -/
theorem contDiffOn_viscousStress_of_contDiffOn {Ω : Set Space3} (hΩ : IsOpen Ω)
    {η ζ : Space3 → ℝ} {v : Space3 → Space3}
    (hη : ContDiffOn ℝ 1 η Ω) (hζ : ContDiffOn ℝ 1 ζ Ω) (hv : ContDiffOn ℝ 2 v Ω) :
    ContDiffOn ℝ 1 (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) Ω := by
  have hA : ContDiffOn ℝ 1 (fderiv ℝ v) Ω :=
    hv.fderiv_of_isOpen hΩ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hA_adj : ContDiffOn ℝ 1 (fun y ↦ (fderiv ℝ v y).adjoint) Ω :=
    contDiffOn_adjoint_of_contDiffOn hA
  have htr : ContDiffOn ℝ 1 (fun y ↦ LinearMap.trace ℝ Space3 (fderiv ℝ v y).toLinearMap) Ω := by
    refine (contDiffOn_sum_fin3 (f := fun i y ↦ ⟪stdBasis3 i, fderiv ℝ v y (stdBasis3 i)⟫)
      fun i ↦ (contDiffOn_const (c := stdBasis3 i)).inner ℝ
        (hA.clm_apply (contDiffOn_const (c := stdBasis3 i)))).congr fun y _ ↦ ?_
    rw [trace_eq_frobeniusInner_id, frobeniusInner_def]
    simp only [ContinuousLinearMap.id_apply]
  have hid : ContDiffOn ℝ 1 (fun _ : Space3 ↦ ContinuousLinearMap.id ℝ Space3) Ω :=
    contDiffOn_const
  refine (((hη.smul (((hA.add hA_adj).sub
    ((contDiffOn_const (c := (2 / 3 : ℝ))).smul (htr.smul hid))))).add
    (hζ.smul (htr.smul hid)))).congr fun y _ ↦ ?_
  rw [viscousStress_def]
  rfl

/-- `C²` regularity of velocity `v`, chemical potential `μ`, temperature `T`, and pressure `p` on
`Ω` for `C²` `ψ` with `0 < ρ` and `C³` `u`. -/
theorem contDiffOn_geHamiltonianDeriv_and_press {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3}
    {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1}) :
    ContDiffOn ℝ 2 (geHamiltonianDeriv u ψ).1 Ω ∧
      ContDiffOn ℝ 2 (geHamiltonianDeriv u ψ).2.2.1 Ω ∧
      ContDiffOn ℝ 2 (geHamiltonianDeriv u ψ).2.2.2 Ω ∧
      ContDiffOn ℝ 2 (fun x ↦ pressFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x)
        (ψ.2.2.1 x / ψ.2.1 x)) Ω := by
  rcases (smoothPhaseFieldOn_iff 2 Ω ψ).mp hψ with ⟨hd1, hd2, hd3, hd4⟩
  rcases contDiffOn_thermo_two hu with ⟨hT, hp, hμ⟩
  have hρne : ∀ x ∈ Ω, ψ.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  have hv : ContDiffOn ℝ 2 (geHamiltonianDeriv u ψ).1 Ω :=
    (((contDiffOn_const (c := (1 : ℝ))).div hd2 hρne).smul hd1).congr fun x _ ↦
      geHamiltonianDeriv_fst u ψ x
  let qMap : Space3 → ℝ × ℝ × ℝ := fun x ↦ (ψ.2.1 x, ψ.2.2.2 x / ψ.2.1 x, ψ.2.2.1 x / ψ.2.1 x)
  have hq : ContDiffOn ℝ 2 qMap Ω :=
    hd2.prodMk ((hd4.div hd2 hρne).prodMk (hd3.div hd2 hρne))
  have hqS : Set.MapsTo qMap Ω {q : ℝ × ℝ × ℝ | 0 < q.1} := fun x hx ↦ hρ x hx
  exact ⟨hv,
    (hμ.comp hq hqS).congr fun x _ ↦ geHamiltonianDeriv_snd_snd_fst u ψ x,
    (hT.comp hq hqS).congr fun x _ ↦ geHamiltonianDeriv_snd_snd_snd u ψ x,
    hp.comp hq hqS⟩

/-- `C¹` regularity of thermodynamic pressure `p` on `Ω` for `C¹` `ψ` with `0 < ρ` and
`C²` `u`. -/
theorem contDiffOn_press_one {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} {ψ : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 1 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1}) :
    ContDiffOn ℝ 1 (fun x ↦ pressFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x)
      (ψ.2.2.1 x / ψ.2.1 x)) Ω := by
  rcases (smoothPhaseFieldOn_iff 1 Ω ψ).mp hψ with ⟨_, hd2, hd3, hd4⟩
  let S : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1}
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2)) S :=
    hu.fderiv_of_isOpen isOpen_posFst (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hdiff : ∀ q ∈ S, DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) q :=
    fun q hq ↦ (hu.contDiffAt (isOpen_posFst.mem_nhds hq)).differentiableAt (by norm_num)
  have hp : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ pressFromU u q.1 q.2.1 q.2.2) S := by
    refine ((contDiffOn_fst.pow 2).mul
      (hfd.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ), (0 : ℝ)))))).congr
      fun q hq ↦ ?_
    have h := fderiv_internalEnergy_apply (Set.mem_ofPred_eq.mp hq).ne' (hdiff q hq) (1, 0, 0)
    simp only [mul_one, mul_zero, add_zero] at h
    rw [h]
    field_simp [(Set.mem_ofPred_eq.mp hq).ne']
  have hρne : ∀ x ∈ Ω, ψ.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  let qMap : Space3 → ℝ × ℝ × ℝ := fun x ↦ (ψ.2.1 x, ψ.2.2.2 x / ψ.2.1 x, ψ.2.2.1 x / ψ.2.1 x)
  have hq : ContDiffOn ℝ 1 qMap Ω :=
    hd2.prodMk ((hd4.div hd2 hρne).prodMk (hd3.div hd2 hρne))
  exact hp.comp hq fun x hx ↦ hρ x hx

/-- `C¹` regularity of volumetric energy density `e` on `Ω` for `C¹` `ψ` with `0 < ρ` and
`C¹` `u`. -/
theorem contDiffOn_energyDensity_one {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} {ψ : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 1 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1}) :
    ContDiffOn ℝ 1 (fun x ↦ energyDensity u (ψ.1 x) (ψ.2.1 x) (ψ.2.2.1 x) (ψ.2.2.2 x)) Ω := by
  rcases (smoothPhaseFieldOn_iff 1 Ω ψ).mp hψ with ⟨hd1, hd2, hd3, hd4⟩
  have hρne : ∀ x ∈ Ω, ψ.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  let qMap : Space3 → ℝ × ℝ × ℝ := fun x ↦ (ψ.2.1 x, ψ.2.2.2 x / ψ.2.1 x, ψ.2.2.1 x / ψ.2.1 x)
  have hq : ContDiffOn ℝ 1 qMap Ω :=
    hd2.prodMk ((hd4.div hd2 hρne).prodMk (hd3.div hd2 hρne))
  have hkin : ContDiffOn ℝ 1 (fun x ↦ ⟪ψ.1 x, ψ.1 x⟫ / (2 * ψ.2.1 x)) Ω :=
    (hd1.inner ℝ hd1).div ((contDiffOn_const (c := (2 : ℝ))).mul hd2) fun x hx ↦
      mul_ne_zero two_ne_zero (hρne x hx)
  have hpot : ContDiffOn ℝ 1 (fun x ↦ ψ.2.1 x * u (qMap x).1 (qMap x).2.1 (qMap x).2.2) Ω :=
    hd2.mul (hu.comp hq fun x hx ↦ hρ x hx)
  refine (hkin.add hpot).congr fun x _ ↦ ?_
  rw [energyDensity_def, real_inner_self_eq_norm_sq]

/-- Negation commutes with `TauCeti.PDE.divVec`. -/
theorem divVec_neg_fun (F : Space3 → Space3) (x : Space3) :
    TauCeti.PDE.divVec (fun y ↦ -F y) x = -TauCeti.PDE.divVec F x := by
  rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ),
    TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfd : fderiv ℝ (fun y ↦ -F y) x = -fderiv ℝ F x := by
    change fderiv ℝ (-F) x = -fderiv ℝ F x; exact fderiv_neg
  rw [hfd, neg_apply, inner_neg_left]

private lemma hasVariationalDerivOn_l2Pairing {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψ δψ : PhaseSpace} (hψ : ContinuousPhaseFieldOn Ω ψ) (hδ : IsTestVariation Ω δψ) :
    HasVariationalDerivOn Ω (fun φ ↦ l2Pairing Ω φ δψ) ψ δψ := by
  rcases (isTestVariation_iff Ω δψ).mp hδ with ⟨hd1, hd2, hd3, hd4, _⟩
  rw [hasVariationalDerivOn_iff]
  refine ⟨(continuousPhaseFieldOn_iff Ω δψ).mpr
    ⟨hd1.continuous.continuousOn, hd2.continuous.continuousOn,
      hd3.continuous.continuousOn, hd4.continuous.continuousOn⟩, fun η hη ↦ ?_⟩
  rcases (isTestVariation_iff Ω η).mp hη with ⟨he1, he2, he3, he4, _⟩
  have hηc : ContinuousPhaseFieldOn Ω η := (continuousPhaseFieldOn_iff Ω η).mpr
    ⟨he1.continuous.continuousOn, he2.continuous.continuousOn,
      he3.continuous.continuousOn, he4.continuous.continuousOn⟩
  have hlin : (fun ε : ℝ ↦ l2Pairing Ω (ψ + ε • η) δψ) =
      fun ε ↦ l2Pairing Ω ψ δψ + ε * l2Pairing Ω δψ η := by
    ext ε
    have hεc : ContinuousPhaseFieldOn Ω (ε • η) := (continuousPhaseFieldOn_iff Ω _).mpr
      ⟨he1.continuous.continuousOn.const_smul ε, he2.continuous.continuousOn.const_smul ε,
       he3.continuous.continuousOn.const_smul ε, he4.continuous.continuousOn.const_smul ε⟩
    rw [l2Pairing_add_left hΩ hψ hεc hδ, l2Pairing_smul_left, l2Pairing_comm Ω η δψ]
  rw [hlin]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (l2Pairing Ω δψ η)).const_add (l2Pairing Ω ψ δψ)

/-! ### 1. GNS Dissipative Vector Field and Integration by Parts -/

/-- Dissipative part `(∇·(Λ:∇v), 0, ∇·(D∇μ), ∇·(κ/T ∇T) + ṡ^{prod})` of the GNS time
derivative vector field on `PhaseSpace`. -/
def gnsDissipativeField (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) : PhaseSpace :=
  (fun x ↦ divTensor (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x,
   0,
   fun x ↦ TauCeti.PDE.divVec (fun y ↦ D y (∇ μ y)) x,
   fun x ↦ TauCeti.PDE.divVec (fun y ↦ (1 / T y) • κ y (∇ T y)) x +
     (1 / T x ^ 2) * ⟪∇ T x, κ x (∇ T x)⟫ +
     (1 / T x) * frobeniusInner (fderiv ℝ v x) (viscousStress (η x) (ζ x) (fderiv ℝ v x)) +
     (1 / T x) * ⟪∇ μ x, D x (∇ μ x)⟫)

theorem gnsDissipativeField_def (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) :
    gnsDissipativeField η ζ κ D T v μ =
      (fun x ↦ divTensor (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x,
       0,
       fun x ↦ TauCeti.PDE.divVec (fun y ↦ D y (∇ μ y)) x,
       fun x ↦ TauCeti.PDE.divVec (fun y ↦ (1 / T y) • κ y (∇ T y)) x +
         (1 / T x ^ 2) * ⟪∇ T x, κ x (∇ T x)⟫ +
         (1 / T x) * frobeniusInner (fderiv ℝ v x) (viscousStress (η x) (ζ x) (fderiv ℝ v x)) +
         (1 / T x) * ⟪∇ μ x, D x (∇ μ x)⟫) := by
  rfl

@[simp, grind =]
theorem gnsDissipativeField_fst (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (x : Space3) :
    (gnsDissipativeField η ζ κ D T v μ).1 x =
      divTensor (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x := by
  rfl

@[simp, grind =]
theorem gnsDissipativeField_snd_fst (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (x : Space3) :
    (gnsDissipativeField η ζ κ D T v μ).2.1 x = 0 := by
  rfl

@[simp, grind =]
theorem gnsDissipativeField_snd_snd_fst (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (x : Space3) :
    (gnsDissipativeField η ζ κ D T v μ).2.2.1 x =
      TauCeti.PDE.divVec (fun y ↦ D y (∇ μ y)) x := by
  rfl

@[simp, grind =]
theorem gnsDissipativeField_snd_snd_snd (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (x : Space3) :
    (gnsDissipativeField η ζ κ D T v μ).2.2.2 x =
      TauCeti.PDE.divVec (fun y ↦ (1 / T y) • κ y (∇ T y)) x +
        (1 / T x ^ 2) * ⟪∇ T x, κ x (∇ T x)⟫ +
        (1 / T x) * frobeniusInner (fderiv ℝ v x) (viscousStress (η x) (ζ x) (fderiv ℝ v x)) +
        (1 / T x) * ⟪∇ μ x, D x (∇ μ x)⟫ := by
  rfl

/-- Continuity of `gnsDissipativeField` on an open set `Ω` for `C¹` transport coefficients
`η, ζ, κ, D`, `C²` state fields `T, v, μ`, and nonvanishing temperature `T`. -/
theorem continuousPhaseFieldOn_gnsDissipativeField {Ω : Set Space3} (hΩ : IsOpen Ω)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3}
    {T : Space3 → ℝ} {v : Space3 → Space3} {μ : Space3 → ℝ}
    (hη : ContDiffOn ℝ 1 η Ω) (hζ : ContDiffOn ℝ 1 ζ Ω)
    (hκ : ContDiffOn ℝ 1 κ Ω) (hD : ContDiffOn ℝ 1 D Ω)
    (hT : ContDiffOn ℝ 2 T Ω) (hv : ContDiffOn ℝ 2 v Ω) (hμ : ContDiffOn ℝ 2 μ Ω)
    (hT0 : ∀ x ∈ Ω, T x ≠ 0) :
    ContinuousPhaseFieldOn Ω (gnsDissipativeField η ζ κ D T v μ) := by
  have hΛ : ContDiffOn ℝ 1 (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) Ω :=
    contDiffOn_viscousStress_of_contDiffOn hΩ hη hζ hv
  have hgradT : ContDiffOn ℝ 1 (∇ T) Ω := contDiffOn_gradient_of_contDiffOn hΩ hT
  have hgradμ : ContDiffOn ℝ 1 (∇ μ) Ω := contDiffOn_gradient_of_contDiffOn hΩ hμ
  have hA : ContDiffOn ℝ 1 (fderiv ℝ v) Ω :=
    hv.fderiv_of_isOpen hΩ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hT1 : ContDiffOn ℝ 1 T Ω := hT.of_le (by norm_num)
  have hκT : ContDiffOn ℝ 1 (fun y ↦ (1 / T y) • κ y (∇ T y)) Ω :=
    ((contDiffOn_const (c := (1 : ℝ))).div hT1 hT0).smul (hκ.clm_apply hgradT)
  have hDμ : ContDiffOn ℝ 1 (fun y ↦ D y (∇ μ y)) Ω := hD.clm_apply hgradμ
  have h1 : ContinuousOn (gnsDissipativeField η ζ κ D T v μ).1 Ω :=
    continuousOn_divTensor_of_contDiffOn hΩ hΛ
  have h2 : ContinuousOn (gnsDissipativeField η ζ κ D T v μ).2.1 Ω := continuousOn_const
  have h3 : ContinuousOn (gnsDissipativeField η ζ κ D T v μ).2.2.1 Ω :=
    continuousOn_divVec_of_contDiffOn hΩ hDμ
  have hfrob : ContinuousOn
      (fun x ↦ frobeniusInner (fderiv ℝ v x) (viscousStress (η x) (ζ x) (fderiv ℝ v x))) Ω := by
    refine (continuousOn_sum_fin3
      (f := fun i x ↦ ⟪fderiv ℝ v x (stdBasis3 i),
        viscousStress (η x) (ζ x) (fderiv ℝ v x) (stdBasis3 i)⟫)
      fun i ↦ (hA.continuousOn.clm_apply continuousOn_const).inner
        (hΛ.continuousOn.clm_apply continuousOn_const)).congr fun x _ ↦ ?_
    rw [frobeniusInner_def]
  have hinvT : ContinuousOn (fun x ↦ 1 / T x) Ω :=
    continuousOn_const.div hT1.continuousOn hT0
  have h4 : ContinuousOn (gnsDissipativeField η ζ κ D T v μ).2.2.2 Ω :=
    (((continuousOn_divVec_of_contDiffOn hΩ hκT).add
      ((continuousOn_const.div (hT1.continuousOn.pow 2) fun x hx ↦ pow_ne_zero 2 (hT0 x hx)).mul
        (hgradT.continuousOn.inner (hκ.continuousOn.clm_apply hgradT.continuousOn)))).add
      (hinvT.mul hfrob)).add
      (hinvT.mul (hgradμ.continuousOn.inner hDμ.continuousOn))
  exact (continuousPhaseFieldOn_iff Ω _).mpr ⟨h1, h2, h3, h4⟩

private lemma gnsFourBracketDensity_ibp_pointwise
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (gH : Space3 → ℝ)
    (ξo : PhaseSpace) {x : Space3} (hT0 : T x ≠ 0)
    (hΛ : DifferentiableAt ℝ (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x)
    (hDμ : DifferentiableAt ℝ (fun y ↦ D y (∇ μ y)) x)
    (hκT : DifferentiableAt ℝ (fun y ↦ (1 / T y) • κ y (∇ T y)) x)
    (hξ1 : DifferentiableAt ℝ ξo.1 x) (hξ3 : DifferentiableAt ℝ ξo.2.2.1 x)
    (hξ4 : DifferentiableAt ℝ ξo.2.2.2 x) :
    gnsFourBracketDensity η ζ κ D T x ξo (v, gH, μ, T) (0, 0, 0, 1) (v, gH, μ, T) =
      (⟪(gnsDissipativeField η ζ κ D T v μ).1 x, ξo.1 x⟫ +
        (gnsDissipativeField η ζ κ D T v μ).2.1 x * ξo.2.1 x +
        (gnsDissipativeField η ζ κ D T v μ).2.2.1 x * ξo.2.2.1 x +
        (gnsDissipativeField η ζ κ D T v μ).2.2.2 x * ξo.2.2.2 x) -
      TauCeti.PDE.divVec (fun y ↦
        (viscousStress (η y) (ζ y) (fderiv ℝ v y)).adjoint (ξo.1 y) +
        ξo.2.2.1 y • D y (∇ μ y) +
        (ξo.2.2.2 y / T y) • κ y (∇ T y)) x := by
  have hadj : DifferentiableAt ℝ
      (fun y ↦ (viscousStress (η y) (ζ y) (fderiv ℝ v y)).adjoint (ξo.1 y)) x := by
    change DifferentiableAt ℝ
      (fun y ↦ (ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
        (viscousStress (η y) (ζ y) (fderiv ℝ v y))) (ξo.1 y)) x
    exact ((ContinuousLinearMap.differentiableAt _).comp x hΛ).clm_apply hξ1
  have hD_smul : DifferentiableAt ℝ (fun y ↦ ξo.2.2.1 y • D y (∇ μ y)) x := hξ3.smul hDμ
  have hκ_smul : DifferentiableAt ℝ (fun y ↦ ξo.2.2.2 y • ((1 / T y) • κ y (∇ T y))) x :=
    hξ4.smul hκT
  have hsum1 : DifferentiableAt ℝ (fun y ↦
      (viscousStress (η y) (ζ y) (fderiv ℝ v y)).adjoint (ξo.1 y) +
        ξo.2.2.1 y • D y (∇ μ y)) x := hadj.add hD_smul
  have hflux_eq :
      (fun y ↦ (viscousStress (η y) (ζ y) (fderiv ℝ v y)).adjoint (ξo.1 y) +
          ξo.2.2.1 y • D y (∇ μ y) + (ξo.2.2.2 y / T y) • κ y (∇ T y)) =
        fun y ↦ ((viscousStress (η y) (ζ y) (fderiv ℝ v y)).adjoint (ξo.1 y) +
          ξo.2.2.1 y • D y (∇ μ y)) + ξo.2.2.2 y • ((1 / T y) • κ y (∇ T y)) := by
    ext y
    rw [smul_smul, mul_one_div]
  have hdiv_all :
      TauCeti.PDE.divVec (fun y ↦
          (viscousStress (η y) (ζ y) (fderiv ℝ v y)).adjoint (ξo.1 y) +
          ξo.2.2.1 y • D y (∇ μ y) + (ξo.2.2.2 y / T y) • κ y (∇ T y)) x =
        (frobeniusInner (fderiv ℝ ξo.1 x) (viscousStress (η x) (ζ x) (fderiv ℝ v x)) +
          ⟪ξo.1 x, divTensor (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x⟫) +
        (⟪∇ ξo.2.2.1 x, D x (∇ μ x)⟫ +
          ξo.2.2.1 x * TauCeti.PDE.divVec (fun y ↦ D y (∇ μ y)) x) +
        (⟪∇ ξo.2.2.2 x, (1 / T x) • κ x (∇ T x)⟫ +
          ξo.2.2.2 x * TauCeti.PDE.divVec (fun y ↦ (1 / T y) • κ y (∇ T y)) x) := by
    rw [hflux_eq, TauCeti.PDE.divVec_add hsum1 hκ_smul,
      TauCeti.PDE.divVec_add hadj hD_smul, divVec_adjoint_apply hΛ hξ1,
      TauCeti.PDE.divVec_smul_fun hξ3 hDμ, TauCeti.PDE.divVec_smul_fun hξ4 hκT]
  have hfd0 : fderiv ℝ (0 : Space3 → Space3) x = 0 := by simp
  rw [hdiv_all, gnsFourBracketDensity_def, gnsDissipativeField_fst,
    gnsDissipativeField_snd_fst, gnsDissipativeField_snd_snd_fst,
    gnsDissipativeField_snd_snd_snd]
  dsimp only
  change (1 / T x) *
      (frobeniusInner (T x • fderiv ℝ ξo.1 x - ξo.2.2.2 x • fderiv ℝ v x)
          (viscousStress (η x) (ζ x)
            (T x • fderiv ℝ (0 : Space3 → Space3) x - 1 • fderiv ℝ v x)) +
        (1 / T x) * ⟪T x • ∇ ξo.2.2.2 x - ξo.2.2.2 x • ∇ T x,
          κ x (T x • ∇ (fun _ : Space3 ↦ (1 : ℝ)) x - 1 • ∇ T x)⟫ +
        ⟪T x • ∇ ξo.2.2.1 x - ξo.2.2.2 x • ∇ μ x,
          D x (T x • ∇ (0 : Space3 → ℝ) x - 1 • ∇ μ x)⟫) = _
  rw [hfd0, gradient_const_apply 1 x, show ∇ (0 : Space3 → ℝ) x = 0 from gradient_const_apply 0 x]
  simp only [smul_zero, zero_sub, one_smul, frobeniusInner_sub_left, frobeniusInner_smul_left,
    (neg_one_smul ℝ (fderiv ℝ v x)).symm, viscousStress_smul, frobeniusInner_smul_right,
    map_neg, inner_neg_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (ξo.1 x)]
  field_simp [hT0]
  ring

/-- Gauss–Green boundary-flux integration by parts for the GNS 4-bracket on a compact
smooth-boundary domain `Ω ⊆ W`:
`(ξo, H; S, H) = ⟨gnsDissipativeField, ξo⟩ - ∫_{∂Ω} flux(ξo) · n`. -/
theorem gnsFourBracketFromDerivs_eq_l2Pairing_sub_boundaryFlux {Ω W : Set Space3}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3}
    {T : Space3 → ℝ} {v : Space3 → Space3} {μ : Space3 → ℝ} {ξo : PhaseSpace}
    (hη : ContDiffOn ℝ 1 η W) (hζ : ContDiffOn ℝ 1 ζ W)
    (hκ : ContDiffOn ℝ 1 κ W) (hD : ContDiffOn ℝ 1 D W)
    (hT : ContDiffOn ℝ 2 T W) (hv : ContDiffOn ℝ 2 v W) (hμ : ContDiffOn ℝ 2 μ W)
    (hT0 : ∀ x ∈ W, T x ≠ 0) (hξo : SmoothPhaseFieldOn 1 W ξo) (gH : Space3 → ℝ) :
    gnsFourBracketFromDerivs Ω η ζ κ D T ξo (v, gH, μ, T) (0, 0, 0, 1) (v, gH, μ, T) =
      l2Pairing Ω (gnsDissipativeField η ζ κ D T v μ) ξo -
        ∫ x, ⟪(viscousStress (η x) (ζ x) (fderiv ℝ v x)).adjoint (ξo.1 x) +
          ξo.2.2.1 x • D x (∇ μ x) + (ξo.2.2.2 x / T x) • κ x (∇ T x),
          TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ ∂TauCeti.PDE.surfaceMeasure Ω := by
  have hΛ_cd : ContDiffOn ℝ 1 (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) W :=
    contDiffOn_viscousStress_of_contDiffOn hW hη hζ hv
  have hgradT_cd : ContDiffOn ℝ 1 (∇ T) W := contDiffOn_gradient_of_contDiffOn hW hT
  have hgradμ_cd : ContDiffOn ℝ 1 (∇ μ) W := contDiffOn_gradient_of_contDiffOn hW hμ
  have hT1 : ContDiffOn ℝ 1 T W := hT.of_le (by norm_num)
  have hκT_cd : ContDiffOn ℝ 1 (fun y ↦ (1 / T y) • κ y (∇ T y)) W :=
    ((contDiffOn_const (c := (1 : ℝ))).div hT1 hT0).smul (hκ.clm_apply hgradT_cd)
  have hDμ_cd : ContDiffOn ℝ 1 (fun y ↦ D y (∇ μ y)) W := hD.clm_apply hgradμ_cd
  rcases (smoothPhaseFieldOn_iff 1 W ξo).mp hξo with ⟨hξ1, hξ2, hξ3, hξ4⟩
  let flux : Space3 → Space3 := fun y ↦
    (viscousStress (η y) (ζ y) (fderiv ℝ v y)).adjoint (ξo.1 y) +
      ξo.2.2.1 y • D y (∇ μ y) + (ξo.2.2.2 y / T y) • κ y (∇ T y)
  have hflux_cd : ContDiffOn ℝ 1 flux W := by
    have h1 : ContDiffOn ℝ 1
        (fun y ↦ (viscousStress (η y) (ζ y) (fderiv ℝ v y)).adjoint (ξo.1 y)) W :=
      (contDiffOn_adjoint_of_contDiffOn hΛ_cd).clm_apply hξ1
    have h2 : ContDiffOn ℝ 1 (fun y ↦ ξo.2.2.1 y • D y (∇ μ y)) W := hξ3.smul hDμ_cd
    have h3 : ContDiffOn ℝ 1 (fun y ↦ (ξo.2.2.2 y / T y) • κ y (∇ T y)) W :=
      (hξ4.div hT1 hT0).smul (hκ.clm_apply hgradT_cd)
    exact (h1.add h2).add h3
  have hDiss_cont := continuousPhaseFieldOn_gnsDissipativeField hW hη hζ hκ hD hT hv hμ hT0
  rcases (continuousPhaseFieldOn_iff W _).mp hDiss_cont with ⟨hc1, hc2, hc3, hc4⟩
  let g1 : Space3 → ℝ := fun x ↦
    ⟪(gnsDissipativeField η ζ κ D T v μ).1 x, ξo.1 x⟫ +
      (gnsDissipativeField η ζ κ D T v μ).2.1 x * ξo.2.1 x +
      (gnsDissipativeField η ζ κ D T v μ).2.2.1 x * ξo.2.2.1 x +
      (gnsDissipativeField η ζ κ D T v μ).2.2.2 x * ξo.2.2.2 x
  have hg1_int : IntegrableOn g1 Ω volume :=
    ((((hc1.inner hξ1.continuousOn).add (hc2.mul hξ2.continuousOn)).add
      (hc3.mul hξ3.continuousOn)).add
      (hc4.mul hξ4.continuousOn)).mono hsub |>.integrableOn_compact hΩ.isCompact
  have hdiv_int : IntegrableOn (TauCeti.PDE.divVec flux) Ω volume :=
    ((continuousOn_divVec_of_contDiffOn hW hflux_cd).mono hsub).integrableOn_compact hΩ.isCompact
  have hgg := TauCeti.PDE.gaussGreen_outward (by omega : 2 ≤ 3) hΩ hW hsub hflux_cd
  have heq : ∀ x ∈ Ω,
      gnsFourBracketDensity η ζ κ D T x ξo (v, gH, μ, T) (0, 0, 0, 1) (v, gH, μ, T) =
        g1 x - TauCeti.PDE.divVec flux x := fun x hx ↦ by
    have hxW := hsub hx
    have hU := hW.mem_nhds hxW
    exact gnsFourBracketDensity_ibp_pointwise η ζ κ D T v μ gH ξo (hT0 x hxW)
      ((hΛ_cd.contDiffAt hU).differentiableAt one_ne_zero)
      ((hDμ_cd.contDiffAt hU).differentiableAt one_ne_zero)
      ((hκT_cd.contDiffAt hU).differentiableAt one_ne_zero)
      ((hξ1.contDiffAt hU).differentiableAt one_ne_zero)
      ((hξ3.contDiffAt hU).differentiableAt one_ne_zero)
      ((hξ4.contDiffAt hU).differentiableAt one_ne_zero)
  rw [gnsFourBracketFromDerivs_def, setIntegral_congr_fun hΩ.isClosed.measurableSet heq,
    integral_sub hg1_int hdiv_int, hgg, l2Pairing_def]

/-- Weak integration-by-parts identity for the GNS 4-bracket on open `Ω` against a compactly
supported smooth test variation `δψ`:
`(δψ, H; S, H) = ⟨gnsDissipativeField, δψ⟩`. -/
theorem gnsFourBracketFromDerivs_eq_l2Pairing {Ω : Set Space3} (hΩ : IsOpen Ω)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3}
    {T : Space3 → ℝ} {v : Space3 → Space3} {μ : Space3 → ℝ} {δψ : PhaseSpace}
    (hη : ContDiffOn ℝ 1 η Ω) (hζ : ContDiffOn ℝ 1 ζ Ω)
    (hκ : ContDiffOn ℝ 1 κ Ω) (hD : ContDiffOn ℝ 1 D Ω)
    (hT : ContDiffOn ℝ 2 T Ω) (hv : ContDiffOn ℝ 2 v Ω) (hμ : ContDiffOn ℝ 2 μ Ω)
    (hT0 : ∀ x ∈ Ω, T x ≠ 0) (hδ : IsTestVariation Ω δψ) (gH : Space3 → ℝ) :
    gnsFourBracketFromDerivs Ω η ζ κ D T δψ (v, gH, μ, T) (0, 0, 0, 1) (v, gH, μ, T) =
      l2Pairing Ω (gnsDissipativeField η ζ κ D T v μ) δψ := by
  have hδ_c := hδ
  rcases (isTestVariation_iff Ω δψ).mp hδ with
    ⟨hd1, _, hd3, hd4, hk1, _, hk3, hk4, hs1, _, hs3, hs4⟩
  let K : Set Space3 := tsupport δψ.1 ∪ tsupport δψ.2.2.1 ∪ tsupport δψ.2.2.2
  have hK_comp : IsCompact K := (hk1.isCompact.union hk3.isCompact).union hk4.isCompact
  have hK_closed : IsClosed K :=
    ((isClosed_tsupport _).union (isClosed_tsupport _)).union (isClosed_tsupport _)
  have hK_sub : K ⊆ Ω := Set.union_subset (Set.union_subset hs1 hs3) hs4
  have hΛ_cd : ContDiffOn ℝ 1 (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) Ω :=
    contDiffOn_viscousStress_of_contDiffOn hΩ hη hζ hv
  have hgradT_cd : ContDiffOn ℝ 1 (∇ T) Ω := contDiffOn_gradient_of_contDiffOn hΩ hT
  have hgradμ_cd : ContDiffOn ℝ 1 (∇ μ) Ω := contDiffOn_gradient_of_contDiffOn hΩ hμ
  have hT1 : ContDiffOn ℝ 1 T Ω := hT.of_le (by norm_num)
  have hκT_cd : ContDiffOn ℝ 1 (fun y ↦ (1 / T y) • κ y (∇ T y)) Ω :=
    ((contDiffOn_const (c := (1 : ℝ))).div hT1 hT0).smul (hκ.clm_apply hgradT_cd)
  have hDμ_cd : ContDiffOn ℝ 1 (fun y ↦ D y (∇ μ y)) Ω := hD.clm_apply hgradμ_cd
  let flux : Space3 → Space3 := fun y ↦
    (viscousStress (η y) (ζ y) (fderiv ℝ v y)).adjoint (δψ.1 y) +
      δψ.2.2.1 y • D y (∇ μ y) + (δψ.2.2.2 y / T y) • κ y (∇ T y)
  have hflux_zero : ∀ x ∉ K, flux x = 0 := fun x hx ↦ by
    have h1 := image_eq_zero_of_notMem_tsupport (f := δψ.1) fun h ↦ hx (Or.inl (Or.inl h))
    have h3 := image_eq_zero_of_notMem_tsupport (f := δψ.2.2.1) fun h ↦ hx (Or.inl (Or.inr h))
    have h4 := image_eq_zero_of_notMem_tsupport (f := δψ.2.2.2) fun h ↦ hx (Or.inr h)
    simp [flux, h1, h3, h4]
  have hflux_cd : ContDiff ℝ 1 flux := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hxK : x ∈ K
    · have hxΩ : x ∈ Ω := hK_sub hxK
      have hU := hΩ.mem_nhds hxΩ
      have h1 : ContDiffAt ℝ 1
          (fun y ↦ (viscousStress (η y) (ζ y) (fderiv ℝ v y)).adjoint (δψ.1 y)) x :=
        ((contDiffOn_adjoint_of_contDiffOn hΛ_cd).contDiffAt hU).clm_apply
          ((hd1.of_le (by simp)).contDiffAt)
      have h2 : ContDiffAt ℝ 1 (fun y ↦ δψ.2.2.1 y • D y (∇ μ y)) x :=
        ((hd3.of_le (by simp)).contDiffAt).smul (hDμ_cd.contDiffAt hU)
      have h3 : ContDiffAt ℝ 1 (fun y ↦ (δψ.2.2.2 y / T y) • κ y (∇ T y)) x :=
        (((hd4.of_le (by simp)).contDiffAt.div (hT1.contDiffAt hU) (hT0 x hxΩ))).smul
          ((hκ.clm_apply hgradT_cd).contDiffAt hU)
      exact (h1.add h2).add h3
    · refine (contDiffAt_const (c := (0 : Space3))).congr_of_eventuallyEq ?_
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hxK] with y hy
      simp [hflux_zero y hy]
  have hflux_supp : tsupport flux ⊆ K := by
    refine closure_minimal (fun x hx ↦ ?_) hK_closed
    by_contra hxK
    exact hx (hflux_zero x hxK)
  have hflux_cs : HasCompactSupport flux :=
    hK_comp.of_isClosed_subset (isClosed_tsupport _) hflux_supp
  have hdiv_cs : HasCompactSupport (TauCeti.PDE.divVec flux) := by
    refine hflux_cs.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport flux))
    by_contra hnx
    have hev : flux =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport flux).isOpen_compl.mem_nhds hnx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have h0 : TauCeti.PDE.divVec (0 : Space3 → Space3) x = 0 := by
      rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)]; simp
    exact hx (by rw [divVec_congr_eventuallyEq3 hev, h0])
  have hg1_int := integrableOn_l2Pairing_integrand hΩ
    (continuousPhaseFieldOn_gnsDissipativeField hΩ hη hζ hκ hD hT hv hμ hT0) hδ_c
  have hdiv_int : IntegrableOn (TauCeti.PDE.divVec flux) Ω volume :=
    ((TauCeti.PDE.continuous_divVec hflux_cd).integrable_of_hasCompactSupport
      hdiv_cs).integrableOn
  have hdiv_zero : ∫ x in Ω, TauCeti.PDE.divVec flux x = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ ?_]
    · exact TauCeti.PDE.integral_divVec_eq_zero hflux_cd hflux_cs
    · have hev : flux =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds fun h ↦ hxΩ (hK_sub h)] with y hy
        exact hflux_zero y hy
      have h0 : TauCeti.PDE.divVec (0 : Space3 → Space3) x = 0 := by
        rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)]; simp
      rw [divVec_congr_eventuallyEq3 hev, h0]
  have heq : ∀ x ∈ Ω,
      gnsFourBracketDensity η ζ κ D T x δψ (v, gH, μ, T) (0, 0, 0, 1) (v, gH, μ, T) =
        (⟪(gnsDissipativeField η ζ κ D T v μ).1 x, δψ.1 x⟫ +
          (gnsDissipativeField η ζ κ D T v μ).2.1 x * δψ.2.1 x +
          (gnsDissipativeField η ζ κ D T v μ).2.2.1 x * δψ.2.2.1 x +
          (gnsDissipativeField η ζ κ D T v μ).2.2.2 x * δψ.2.2.2 x) -
        TauCeti.PDE.divVec flux x := fun x hx ↦ by
    have hU := hΩ.mem_nhds hx
    exact gnsFourBracketDensity_ibp_pointwise η ζ κ D T v μ gH δψ (hT0 x hx)
      ((hΛ_cd.contDiffAt hU).differentiableAt one_ne_zero)
      ((hDμ_cd.contDiffAt hU).differentiableAt one_ne_zero)
      ((hκT_cd.contDiffAt hU).differentiableAt one_ne_zero)
      (hd1.differentiable (by simp) x) (hd3.differentiable (by simp) x)
      (hd4.differentiable (by simp) x)
  rw [gnsFourBracketFromDerivs_def, setIntegral_congr_fun hΩ.measurableSet heq,
    integral_sub hg1_int hdiv_int, hdiv_zero, sub_zero, l2Pairing_def]

/-- Smooth-boundary integration by parts for the GNS 4-bracket on a compact smooth-boundary
domain `Ω ⊆ W` when all dissipative boundary fluxes vanish on `frontier Ω`:
`(ξo, H; S, H) = ⟨gnsDissipativeField, ξo⟩`. -/
theorem gnsFourBracketFromDerivs_eq_l2Pairing_of_isCompactSmoothDomain
    {Ω W : Set Space3} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3}
    {T : Space3 → ℝ} {v : Space3 → Space3} {μ : Space3 → ℝ} {ξo : PhaseSpace}
    (hη : ContDiffOn ℝ 1 η W) (hζ : ContDiffOn ℝ 1 ζ W)
    (hκ : ContDiffOn ℝ 1 κ W) (hD : ContDiffOn ℝ 1 D W)
    (hT : ContDiffOn ℝ 2 T W) (hv : ContDiffOn ℝ 2 v W) (hμ : ContDiffOn ℝ 2 μ W)
    (hT0 : ∀ x ∈ W, T x ≠ 0) (hξo : SmoothPhaseFieldOn 1 W ξo) (gH : Space3 → ℝ)
    (hbc : ∀ x ∈ frontier Ω,
      viscousStress (η x) (ζ x) (fderiv ℝ v x) (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) = 0 ∧
      ⟪D x (∇ μ x), TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0 ∧
      ⟪κ x (∇ T x), TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0) :
    gnsFourBracketFromDerivs Ω η ζ κ D T ξo (v, gH, μ, T) (0, 0, 0, 1) (v, gH, μ, T) =
      l2Pairing Ω (gnsDissipativeField η ζ κ D T v μ) ξo := by
  rw [gnsFourBracketFromDerivs_eq_l2Pairing_sub_boundaryFlux hΩ hW hsub hη hζ hκ hD hT hv hμ hT0
    hξo gH]
  have hzero : ∀ x : Space3,
      ⟪(viscousStress (η x) (ζ x) (fderiv ℝ v x)).adjoint (ξo.1 x) +
        ξo.2.2.1 x • D x (∇ μ x) + (ξo.2.2.2 x / T x) • κ x (∇ T x),
        TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0 := fun x ↦ by
    by_cases hx : x ∈ frontier Ω
    · rcases hbc x hx with ⟨hb1, hb2, hb3⟩
      rw [inner_add_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left, hb1,
        inner_zero_right, real_inner_smul_left, hb2, mul_zero, real_inner_smul_left, hb3,
        mul_zero, zero_add, zero_add]
    · have hx' : x ∉ frontier (interior Ω) := by rwa [hΩ.frontier_interior]
      rw [TauCeti.PDE.boundaryOutwardUnitNormal_of_notMem_frontier hx', inner_zero_right]
  rw [integral_congr_ae (Filter.Eventually.of_forall hzero), integral_zero, sub_zero]

/-! ### 2. GNS Evolution Equations and Strong PDEs (`\eqref{Dpvt}`–`\eqref{Dpst}`) -/

/-- Congruence of `gnsFourBracket` with `gnsFourBracketFromDerivs` under `HasVariationalDerivOn`
on an open domain `Ω`. -/
theorem gnsFourBracket_eq_of_hasVariationalDerivOn {Ω : Set Space3} (hΩ : IsOpen Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ)
    {F K G N : PhaseSpace → ℝ} {ψ ξF ξK ξG ξN : PhaseSpace}
    (hF : HasVariationalDerivOn Ω F ψ ξF) (hK : HasVariationalDerivOn Ω K ψ ξK)
    (hG : HasVariationalDerivOn Ω G ψ ξG) (hN : HasVariationalDerivOn Ω N ψ ξN) :
    gnsFourBracket Ω η ζ κ D T F K G N ψ =
      gnsFourBracketFromDerivs Ω η ζ κ D T ξF ξK ξG ξN := by
  rw [gnsFourBracket_def, gnsFourBracketFromDerivs_def, gnsFourBracketFromDerivs_def]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
  have heF := hF.eventuallyEq_of_mem hΩ hx
  have heK := hK.eventuallyEq_of_mem hΩ hx
  have heG := hG.eventuallyEq_of_mem hΩ hx
  have heN := hN.eventuallyEq_of_mem hΩ hx
  have hFσ := (hF.variationalDeriv_eq_on hΩ x hx).2.2.2
  have hKσ := (hK.variationalDeriv_eq_on hΩ x hx).2.2.2
  have hGσ := (hG.variationalDeriv_eq_on hΩ x hx).2.2.2
  have hNσ := (hN.variationalDeriv_eq_on hΩ x hx).2.2.2
  simp only [gnsFourBracketDensity_def, hFσ, hKσ, hGσ, hNσ,
    heF.1.fderiv_eq, heK.1.fderiv_eq, heG.1.fderiv_eq, heN.1.fderiv_eq,
    gradient_congr_eventuallyEq heF.2.2.1, gradient_congr_eventuallyEq heK.2.2.1,
    gradient_congr_eventuallyEq heG.2.2.1, gradient_congr_eventuallyEq heN.2.2.1,
    gradient_congr_eventuallyEq heF.2.2.2, gradient_congr_eventuallyEq heK.2.2.2,
    gradient_congr_eventuallyEq heG.2.2.2, gradient_congr_eventuallyEq heN.2.2.2]

/-- Total GNS evolution vector field `J(ψ)(δH/δψ) + gnsDissipativeField` on `PhaseSpace`. -/
def gnsTotalField (u : ℝ → ℝ → ℝ → ℝ) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (ψ : PhaseSpace) : PhaseSpace :=
  geHamiltonianField ψ (geHamiltonianDeriv u ψ) +
    gnsDissipativeField η ζ κ D (geHamiltonianDeriv u ψ).2.2.2
      (geHamiltonianDeriv u ψ).1 (geHamiltonianDeriv u ψ).2.2.1

theorem gnsTotalField_def (u : ℝ → ℝ → ℝ → ℝ) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (ψ : PhaseSpace) :
    gnsTotalField u η ζ κ D ψ =
      geHamiltonianField ψ (geHamiltonianDeriv u ψ) +
        gnsDissipativeField η ζ κ D (geHamiltonianDeriv u ψ).2.2.2
          (geHamiltonianDeriv u ψ).1 (geHamiltonianDeriv u ψ).2.2.1 := by
  rfl

@[simp, grind =]
theorem gnsTotalField_fst (u : ℝ → ℝ → ℝ → ℝ) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (ψ : PhaseSpace) (x : Space3) :
    (gnsTotalField u η ζ κ D ψ).1 x =
      (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).1 x +
        (gnsDissipativeField η ζ κ D (geHamiltonianDeriv u ψ).2.2.2
          (geHamiltonianDeriv u ψ).1 (geHamiltonianDeriv u ψ).2.2.1).1 x := by
  rfl

@[simp, grind =]
theorem gnsTotalField_snd_fst (u : ℝ → ℝ → ℝ → ℝ) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (ψ : PhaseSpace) (x : Space3) :
    (gnsTotalField u η ζ κ D ψ).2.1 x =
      (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.1 x := by
  simp [gnsTotalField_def]

@[simp, grind =]
theorem gnsTotalField_snd_snd_fst (u : ℝ → ℝ → ℝ → ℝ) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (ψ : PhaseSpace) (x : Space3) :
    (gnsTotalField u η ζ κ D ψ).2.2.1 x =
      (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.2.1 x +
        (gnsDissipativeField η ζ κ D (geHamiltonianDeriv u ψ).2.2.2
          (geHamiltonianDeriv u ψ).1 (geHamiltonianDeriv u ψ).2.2.1).2.2.1 x := by
  rfl

@[simp, grind =]
theorem gnsTotalField_snd_snd_snd (u : ℝ → ℝ → ℝ → ℝ) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (ψ : PhaseSpace) (x : Space3) :
    (gnsTotalField u η ζ κ D ψ).2.2.2 x =
      (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.2.2 x +
        (gnsDissipativeField η ζ κ D (geHamiltonianDeriv u ψ).2.2.2
          (geHamiltonianDeriv u ψ).1 (geHamiltonianDeriv u ψ).2.2.1).2.2.2 x := by
  rfl

/-- Continuity of `gnsTotalField u η ζ κ D ψ` on open `Ω` for `C³` `u`, `C²` `ψ` with `0 < ρ`,
nonvanishing `T`, and `C¹` transport coefficients `η, ζ, κ, D`. -/
theorem continuousPhaseFieldOn_gnsTotalField {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3} {ψ : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hT0 : ∀ x ∈ Ω, (geHamiltonianDeriv u ψ).2.2.2 x ≠ 0)
    (hη : ContDiffOn ℝ 1 η Ω) (hζ : ContDiffOn ℝ 1 ζ Ω)
    (hκ : ContDiffOn ℝ 1 κ Ω) (hD : ContDiffOn ℝ 1 D Ω) :
    ContinuousPhaseFieldOn Ω (gnsTotalField u η ζ κ D ψ) := by
  have hψ1 : SmoothPhaseFieldOn 1 Ω ψ := smoothPhaseFieldOn_of_le (by norm_num) hψ
  have hu2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1} :=
    hu.of_le (by norm_num)
  have hId := continuousPhaseFieldOn_geHamiltonianField hΩ hψ1
    (smoothPhaseFieldOn_geHamiltonianDeriv hψ1 hρ hu2)
  rcases contDiffOn_geHamiltonianDeriv_and_press hψ hρ hu with ⟨hv, hμ, hT, _⟩
  have hDiss := continuousPhaseFieldOn_gnsDissipativeField hΩ hη hζ hκ hD hT hv hμ hT0
  rcases (continuousPhaseFieldOn_iff Ω _).mp hId with ⟨hId1, hId2, hId3, hId4⟩
  rcases (continuousPhaseFieldOn_iff Ω _).mp hDiss with ⟨hD1, hD2, hD3, hD4⟩
  exact (continuousPhaseFieldOn_iff Ω _).mpr
    ⟨hId1.add hD1, hId2.add hD2, hId3.add hD3, hId4.add hD4⟩

/-- Weak GNS metriplectic evolution identity:
`{o, H} + (o, H; S, H) = ⟨gnsTotalField, ξo⟩` for any observable `o` with compactly supported
smooth test derivative `ξo` on open `Ω`. -/
theorem gns_evolution_weak_eq {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3} {ψ : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hT0 : ∀ x ∈ Ω, (geHamiltonianDeriv u ψ).2.2.2 x ≠ 0)
    (hη : ContDiffOn ℝ 1 η Ω) (hζ : ContDiffOn ℝ 1 ζ Ω)
    (hκ : ContDiffOn ℝ 1 κ Ω) (hD : ContDiffOn ℝ 1 D Ω)
    (hintH : IntegrableOn (fun x ↦ energyDensity u (ψ.1 x) (ψ.2.1 x) (ψ.2.2.1 x) (ψ.2.2.2 x))
      Ω volume)
    (hintS : IntegrableOn ψ.2.2.2 Ω volume)
    {o : PhaseSpace → ℝ} {ξo : PhaseSpace} (ho : HasVariationalDerivOn Ω o ψ ξo)
    (hto : IsTestVariation Ω ξo) :
    gePoissonBracket Ω o (geHamiltonian u Ω) ψ +
        gnsFourBracket Ω η ζ κ D (geHamiltonianDeriv u ψ).2.2.2
          o (geHamiltonian u Ω) (geEntropy Ω) (geHamiltonian u Ω) ψ =
      l2Pairing Ω (gnsTotalField u η ζ κ D ψ) ξo := by
  have hψ1 : SmoothPhaseFieldOn 1 Ω ψ := smoothPhaseFieldOn_of_le (by norm_num) hψ
  have hu2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1} :=
    hu.of_le (by norm_num)
  rcases (smoothPhaseFieldOn_iff 1 Ω ψ).mp hψ1 with ⟨hs1, hs2, hs3, hs4⟩
  have hψc : ContinuousPhaseFieldOn Ω ψ := (continuousPhaseFieldOn_iff Ω ψ).mpr
    ⟨hs1.continuousOn, hs2.continuousOn, hs3.continuousOn, hs4.continuousOn⟩
  have hH := hasVariationalDerivOn_geHamiltonian hΩ hψc hρ (hu.of_le (by norm_num)) hintH
  have hS := hasVariationalDerivOn_geEntropy hintS
  have hId_eq := ge_evolution_weak_eq hΩ hψ1 hρ hu2 hintH ho hto
  rcases contDiffOn_geHamiltonianDeriv_and_press hψ hρ hu with ⟨hv, hμ, hT, _⟩
  have hDiss_eq :
      gnsFourBracket Ω η ζ κ D (geHamiltonianDeriv u ψ).2.2.2
          o (geHamiltonian u Ω) (geEntropy Ω) (geHamiltonian u Ω) ψ =
        l2Pairing Ω (gnsDissipativeField η ζ κ D (geHamiltonianDeriv u ψ).2.2.2
          (geHamiltonianDeriv u ψ).1 (geHamiltonianDeriv u ψ).2.2.1) ξo := by
    rw [gnsFourBracket_eq_of_hasVariationalDerivOn hΩ η ζ κ D _ ho hH hS hH]
    exact gnsFourBracketFromDerivs_eq_l2Pairing hΩ hη hζ hκ hD hT hv hμ hT0 hto
      (geHamiltonianDeriv u ψ).2.1
  have hId_cont := continuousPhaseFieldOn_geHamiltonianField hΩ hψ1
    (smoothPhaseFieldOn_geHamiltonianDeriv hψ1 hρ hu2)
  have hDiss_cont := continuousPhaseFieldOn_gnsDissipativeField hΩ hη hζ hκ hD hT hv hμ hT0
  rw [hId_eq, hDiss_eq, ← l2Pairing_add_left hΩ hId_cont hDiss_cont hto, gnsTotalField_def]

/-- Weak-to-strong equivalence for the GNS evolution equations: a continuous time derivative
`ψt` satisfies `⟨ψt, ξo⟩ = {o, H} + (o, H; S, H)` for all test observables `(o, ξo)` on open `Ω`
iff `ψt = gnsTotalField u η ζ κ D ψ` pointwise on `Ω`. -/
theorem gns_evolution_weak_iff {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3} {ψ ψt : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 2 Ω ψ) (hψt : ContinuousPhaseFieldOn Ω ψt)
    (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hT0 : ∀ x ∈ Ω, (geHamiltonianDeriv u ψ).2.2.2 x ≠ 0)
    (hη : ContDiffOn ℝ 1 η Ω) (hζ : ContDiffOn ℝ 1 ζ Ω)
    (hκ : ContDiffOn ℝ 1 κ Ω) (hD : ContDiffOn ℝ 1 D Ω)
    (hintH : IntegrableOn (fun x ↦ energyDensity u (ψ.1 x) (ψ.2.1 x) (ψ.2.2.1 x) (ψ.2.2.2 x))
      Ω volume)
    (hintS : IntegrableOn ψ.2.2.2 Ω volume) :
    (∀ (o : PhaseSpace → ℝ) (ξo : PhaseSpace),
        HasVariationalDerivOn Ω o ψ ξo → IsTestVariation Ω ξo →
          l2Pairing Ω ψt ξo =
            gePoissonBracket Ω o (geHamiltonian u Ω) ψ +
              gnsFourBracket Ω η ζ κ D (geHamiltonianDeriv u ψ).2.2.2
                o (geHamiltonian u Ω) (geEntropy Ω) (geHamiltonian u Ω) ψ) ↔
      ∀ x ∈ Ω, ψt.1 x = (gnsTotalField u η ζ κ D ψ).1 x ∧
        ψt.2.1 x = (gnsTotalField u η ζ κ D ψ).2.1 x ∧
        ψt.2.2.1 x = (gnsTotalField u η ζ κ D ψ).2.2.1 x ∧
        ψt.2.2.2 x = (gnsTotalField u η ζ κ D ψ).2.2.2 x := by
  have hψ1 : SmoothPhaseFieldOn 1 Ω ψ := smoothPhaseFieldOn_of_le (by norm_num) hψ
  rcases (smoothPhaseFieldOn_iff 1 Ω ψ).mp hψ1 with ⟨hs1, hs2, hs3, hs4⟩
  have hψc : ContinuousPhaseFieldOn Ω ψ := (continuousPhaseFieldOn_iff Ω ψ).mpr
    ⟨hs1.continuousOn, hs2.continuousOn, hs3.continuousOn, hs4.continuousOn⟩
  have hXc := continuousPhaseFieldOn_gnsTotalField hΩ hψ hρ hu hT0 hη hζ hκ hD
  rcases (continuousPhaseFieldOn_iff Ω ψt).mp hψt with ⟨ht1, ht2, ht3, ht4⟩
  rcases (continuousPhaseFieldOn_iff Ω _).mp hXc with ⟨hx1, hx2, hx3, hx4⟩
  constructor
  · intro hev
    have hdiff_c : ContinuousPhaseFieldOn Ω (ψt - gnsTotalField u η ζ κ D ψ) :=
      (continuousPhaseFieldOn_iff Ω _).mpr ⟨ht1.sub hx1, ht2.sub hx2, ht3.sub hx3, ht4.sub hx4⟩
    have hz := eq_zero_on_of_l2Pairing_eq_zero hΩ hdiff_c fun δψ hδ ↦ by
      rw [l2Pairing_sub_left hΩ hψt hXc hδ,
        hev _ _ (hasVariationalDerivOn_l2Pairing hΩ hψc hδ) hδ,
        gns_evolution_weak_eq hΩ hψ hρ hu hT0 hη hζ hκ hD hintH hintS
          (hasVariationalDerivOn_l2Pairing hΩ hψc hδ) hδ,
        sub_self]
    intro x hx
    rcases hz x hx with ⟨e1, e2, e3, e4⟩
    exact ⟨sub_eq_zero.mp e1, sub_eq_zero.mp e2, sub_eq_zero.mp e3, sub_eq_zero.mp e4⟩
  · intro hpt o ξo ho hto
    rw [gns_evolution_weak_eq hΩ hψ hρ hu hT0 hη hζ hκ hD hintH hintS ho hto]
    exact l2Pairing_congr_on hΩ (fun x hx ↦ (hpt x hx).1) (fun x hx ↦ (hpt x hx).2.1)
      (fun x hx ↦ (hpt x hx).2.2.1) (fun x hx ↦ (hpt x hx).2.2.2) ξo

/-- GNS velocity PDE (`\eqref{Dpvt}`):
`∂_t v = -v · ∇v - (1/ρ) ∇p + (1/ρ) ∇ · (Λ : ∇v)`. -/
theorem gns_velocity_eq {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    {x : Space3} (hx : x ∈ Ω) :
    (1 / ψ.2.1 x) • ((gnsTotalField u η ζ κ D ψ).1 x -
        (gnsTotalField u η ζ κ D ψ).2.1 x • (geHamiltonianDeriv u ψ).1 x) =
      -fderiv ℝ (geHamiltonianDeriv u ψ).1 x ((geHamiltonianDeriv u ψ).1 x) -
        (1 / ψ.2.1 x) • ∇ (fun y ↦ pressFromU u (ψ.2.1 y) (ψ.2.2.2 y / ψ.2.1 y)
          (ψ.2.2.1 y / ψ.2.1 y)) x +
        (1 / ψ.2.1 x) • divTensor
          (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ (geHamiltonianDeriv u ψ).1 y)) x := by
  rw [gnsTotalField_fst, gnsTotalField_snd_fst, gnsDissipativeField_fst, add_sub_right_comm,
    smul_add, ge_velocity_eq hΩ hψ hρ hu hx, neg_add, ← sub_eq_add_neg]

/-- GNS mass continuity PDE (`\eqref{Dprt}`): `∂_t ρ = -v · ∇ρ - ρ ∇ · v`. -/
theorem gns_density_eq {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    {x : Space3} (hx : x ∈ Ω) :
    (gnsTotalField u η ζ κ D ψ).2.1 x =
      -⟪(geHamiltonianDeriv u ψ).1 x, ∇ ψ.2.1 x⟫ -
        ψ.2.1 x * TauCeti.PDE.divVec (geHamiltonianDeriv u ψ).1 x := by
  rw [gnsTotalField_snd_fst, geHamiltonianField_density_eq u hΩ hψ hρ hx]

/-- GNS concentration PDE (`\eqref{Dpct}`): `∂_t c̃ = -v · ∇c̃ - c̃ ∇ · v + ∇ · (D ∇μ)`. -/
theorem gns_conc_eq {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    {x : Space3} (hx : x ∈ Ω) :
    (gnsTotalField u η ζ κ D ψ).2.2.1 x =
      -⟪(geHamiltonianDeriv u ψ).1 x, ∇ ψ.2.2.1 x⟫ -
        ψ.2.2.1 x * TauCeti.PDE.divVec (geHamiltonianDeriv u ψ).1 x +
        TauCeti.PDE.divVec (fun y ↦ D y (∇ (geHamiltonianDeriv u ψ).2.2.1 y)) x := by
  rw [gnsTotalField_snd_snd_fst, gnsDissipativeField_snd_snd_fst,
    geHamiltonianField_conc_eq u hΩ hψ hρ hx]

/-- GNS entropy production PDE (`\eqref{Dpst}`):
`∂_t σ = -v · ∇σ - σ ∇ · v + ∇ · (κ/T ∇T) + (1/T²) ∇T · κ · ∇T + (1/T) ∇v:Λ:∇v`
`+ (1/T) ∇μ · D · ∇μ`. -/
theorem gns_entropy_eq {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    {x : Space3} (hx : x ∈ Ω) :
    let v := (geHamiltonianDeriv u ψ).1
    let μ := (geHamiltonianDeriv u ψ).2.2.1
    let T := (geHamiltonianDeriv u ψ).2.2.2
    (gnsTotalField u η ζ κ D ψ).2.2.2 x =
      -⟪v x, ∇ ψ.2.2.2 x⟫ - ψ.2.2.2 x * TauCeti.PDE.divVec v x +
        TauCeti.PDE.divVec (fun y ↦ (1 / T y) • κ y (∇ T y)) x +
        (1 / T x ^ 2) * ⟪∇ T x, κ x (∇ T x)⟫ +
        (1 / T x) * frobeniusInner (fderiv ℝ v x) (viscousStress (η x) (ζ x) (fderiv ℝ v x)) +
        (1 / T x) * ⟪∇ μ x, D x (∇ μ x)⟫ := by
  dsimp only
  rw [gnsTotalField_snd_snd_snd, gnsDissipativeField_snd_snd_snd,
    geHamiltonianField_entropy_eq u hΩ hψ hρ hx]
  ring

/-!
### 3. Physical Fluxes, Entropy Production, and Onsager Bridges
(`\eqref{eneryflux}`–`\eqref{entropy1}`)
-/

/-- Concentration diffusion flux `J_c = -D · ∇μ` (`main.tex:437`). -/
def gnsFluxC (D : Space3 → Space3 →L[ℝ] Space3) (μ : Space3 → ℝ) (x : Space3) : Space3 :=
  -D x (∇ μ x)

theorem gnsFluxC_def (D : Space3 → Space3 →L[ℝ] Space3) (μ : Space3 → ℝ) :
    gnsFluxC D μ = fun x ↦ -D x (∇ μ x) := by
  rfl

@[simp, grind =]
theorem gnsFluxC_apply (D : Space3 → Space3 →L[ℝ] Space3) (μ : Space3 → ℝ) (x : Space3) :
    gnsFluxC D μ x = -D x (∇ μ x) := by
  rfl

/-- Total momentum stress flux tensor `J_m = p I - Λ : ∇v` (`main.tex:439`). -/
def gnsFluxM (η ζ p : Space3 → ℝ) (v : Space3 → Space3) (x : Space3) : Space3 →L[ℝ] Space3 :=
  p x • ContinuousLinearMap.id ℝ Space3 - viscousStress (η x) (ζ x) (fderiv ℝ v x)

theorem gnsFluxM_def (η ζ p : Space3 → ℝ) (v : Space3 → Space3) (x : Space3) :
    gnsFluxM η ζ p v x =
      p x • ContinuousLinearMap.id ℝ Space3 - viscousStress (η x) (ζ x) (fderiv ℝ v x) := by
  rfl

@[simp, grind =]
theorem gnsFluxM_apply (η ζ p : Space3 → ℝ) (v : Space3 → Space3) (x w : Space3) :
    gnsFluxM η ζ p v x w = p x • w - viscousStress (η x) (ζ x) (fderiv ℝ v x) w := by
  rfl

/-- Dissipative energy flux `J_e = -v · (Λ : ∇v) - κ · ∇T - μ D · ∇μ` (`\eqref{eneryflux}`). -/
def gnsFluxE (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (x : Space3) : Space3 :=
  -(viscousStress (η x) (ζ x) (fderiv ℝ v x)) (v x) - κ x (∇ T x) - μ x • D x (∇ μ x)

theorem gnsFluxE_def (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) :
    gnsFluxE η ζ κ D T v μ =
      fun x ↦ -(viscousStress (η x) (ζ x) (fderiv ℝ v x)) (v x) - κ x (∇ T x) -
        μ x • D x (∇ μ x) := by
  rfl

@[simp, grind =]
theorem gnsFluxE_apply (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (x : Space3) :
    gnsFluxE η ζ κ D T v μ x =
      -(viscousStress (η x) (ζ x) (fderiv ℝ v x)) (v x) - κ x (∇ T x) - μ x • D x (∇ μ x) := by
  rfl

/-- Entropy conductive flux `J_s = -(1 / T) κ · ∇T` (`main.tex:444`). -/
def gnsFluxS (κ : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (x : Space3) : Space3 :=
  -(1 / T x) • κ x (∇ T x)

theorem gnsFluxS_def (κ : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) :
    gnsFluxS κ T = fun x ↦ -(1 / T x) • κ x (∇ T x) := by
  rfl

@[simp, grind =]
theorem gnsFluxS_apply (κ : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (x : Space3) :
    gnsFluxS κ T x = -(1 / T x) • κ x (∇ T x) := by
  rfl

/-- Local volumetric entropy production rate (`\eqref{entropy1}`):
`ṡ^{prod} = T⁻¹ (∇v : Λ : ∇v + T⁻¹ ∇T · κ · ∇T + ∇μ · D · ∇μ)`. -/
def gnsEntropyProd (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (x : Space3) : ℝ :=
  (1 / T x) *
    (frobeniusInner (fderiv ℝ v x) (viscousStress (η x) (ζ x) (fderiv ℝ v x)) +
      (1 / T x) * ⟪∇ T x, κ x (∇ T x)⟫ + ⟪∇ μ x, D x (∇ μ x)⟫)

theorem gnsEntropyProd_def (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) :
    gnsEntropyProd η ζ κ D T v μ =
      fun x ↦ (1 / T x) *
        (frobeniusInner (fderiv ℝ v x) (viscousStress (η x) (ζ x) (fderiv ℝ v x)) +
          (1 / T x) * ⟪∇ T x, κ x (∇ T x)⟫ + ⟪∇ μ x, D x (∇ μ x)⟫) := by
  rfl

@[simp, grind =]
theorem gnsEntropyProd_apply (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (x : Space3) :
    gnsEntropyProd η ζ κ D T v μ x =
      (1 / T x) *
        (frobeniusInner (fderiv ℝ v x) (viscousStress (η x) (ζ x) (fderiv ℝ v x)) +
          (1 / T x) * ⟪∇ T x, κ x (∇ T x)⟫ + ⟪∇ μ x, D x (∇ μ x)⟫) := by
  rfl

/-- Pointwise Second Law inequality (`\eqref{entropy1}`): `0 ≤ ṡ^{prod}` when `0 < T`,
`0 ≤ η, ζ`, and `κ, D` are positive semidefinite. -/
theorem gnsEntropyProd_nonneg {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3}
    {T : Space3 → ℝ} {v : Space3 → Space3} {μ : Space3 → ℝ} {x : Space3}
    (hT : 0 < T x) (hη : 0 ≤ η x) (hζ : 0 ≤ ζ x)
    (hκ : ∀ u, 0 ≤ ⟪u, κ x u⟫) (hD : ∀ u, 0 ≤ ⟪u, D x u⟫) :
    0 ≤ gnsEntropyProd η ζ κ D T v μ x := by
  rw [gnsEntropyProd_apply]
  exact mul_nonneg (one_div_nonneg.mpr hT.le)
    (add_nonneg (add_nonneg (frobeniusInner_viscousStress_nonneg hη hζ _)
      (mul_nonneg (one_div_nonneg.mpr hT.le) (hκ _))) (hD _))

/-- Pointwise dissipative energy conservation identity:
`v · (gnsDissipativeField).m + μ (gnsDissipativeField).c̃ + T (gnsDissipativeField).σ`
`= -∇ · J_e`. -/
theorem gns_dissipative_energy_identity (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) {x : Space3}
    (hT0 : T x ≠ 0)
    (hΛ : DifferentiableAt ℝ (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x)
    (hDμ : DifferentiableAt ℝ (fun y ↦ D y (∇ μ y)) x)
    (hκT : DifferentiableAt ℝ (fun y ↦ (1 / T y) • κ y (∇ T y)) x)
    (hv : DifferentiableAt ℝ v x) (hμ : DifferentiableAt ℝ μ x) (hT : DifferentiableAt ℝ T x) :
    ⟪v x, (gnsDissipativeField η ζ κ D T v μ).1 x⟫ +
        μ x * (gnsDissipativeField η ζ κ D T v μ).2.2.1 x +
        T x * (gnsDissipativeField η ζ κ D T v μ).2.2.2 x =
      -TauCeti.PDE.divVec (gnsFluxE η ζ κ D T v μ) x := by
  have hibp := gnsFourBracketDensity_ibp_pointwise η ζ κ D T v μ 0 (v, 0, μ, T) hT0
    hΛ hDμ hκT hv hμ hT
  have hlhs0 : gnsFourBracketDensity η ζ κ D T x (v, 0, μ, T) (v, 0, μ, T) (0, 0, 0, 1)
      (v, 0, μ, T) = 0 := by
    rw [gnsFourBracketDensity_def]
    simp
  have hflux_ev : (fun y ↦ (viscousStress (η y) (ζ y) (fderiv ℝ v y)).adjoint (v y) +
      μ y • D y (∇ μ y) + (T y / T y) • κ y (∇ T y)) =ᶠ[𝓝 x]
      fun y ↦ -gnsFluxE η ζ κ D T v μ y := by
    filter_upwards [hT.continuousAt.eventually_ne hT0] with y hy
    rw [adjoint_viscousStress, div_self hy, one_smul, gnsFluxE_apply]
    abel
  rw [hlhs0, divVec_congr_eventuallyEq3 hflux_ev, divVec_neg_fun, sub_neg_eq_add] at hibp
  dsimp only at hibp
  rw [gnsDissipativeField_snd_fst, zero_mul, add_zero] at hibp
  linarith [hibp, real_inner_comm (v x) ((gnsDissipativeField η ζ κ D T v μ).1 x)]

/-- Bridge matching `onsagerFluxC` (`\eqref{L3}`) to the concentration flux `gnsFluxC`. -/
theorem gnsFluxC_eq_onsagerFluxC (D : Space3 → Space3 →L[ℝ] Space3)
    {T μ : Space3 → ℝ} {x : Space3} (hT : DifferentiableAt ℝ T x)
    (hμ : DifferentiableAt ℝ μ x) (hT0 : T x ≠ 0) :
    gnsFluxC D μ x = onsagerFluxC D T μ x := by
  rw [gnsFluxC_apply, onsagerFluxC_eq D hT hμ hT0]

/-- Bridge matching `onsagerFluxM` (`\eqref{L1}`) to the viscous stress part of `gnsFluxM`. -/
theorem gnsFluxM_eq_add_onsagerFluxM (η ζ p : Space3 → ℝ)
    {T : Space3 → ℝ} {v : Space3 → Space3} {x : Space3}
    (hT : DifferentiableAt ℝ T x) (hv : DifferentiableAt ℝ v x) (hT0 : T x ≠ 0) :
    gnsFluxM η ζ p v x = p x • ContinuousLinearMap.id ℝ Space3 + onsagerFluxM η ζ T v x := by
  rw [gnsFluxM_def, onsagerFluxM_eq η ζ hT hv hT0, sub_eq_add_neg]

/-- Bridge matching `onsagerFluxE` (`\eqref{L2}`) to the dissipative energy flux `gnsFluxE`. -/
theorem gnsFluxE_eq_onsagerFluxE (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {T : Space3 → ℝ} {v : Space3 → Space3} {μ : Space3 → ℝ} {x : Space3}
    (hT : DifferentiableAt ℝ T x) (hv : DifferentiableAt ℝ v x) (hμ : DifferentiableAt ℝ μ x)
    (hT0 : T x ≠ 0) :
    gnsFluxE η ζ κ D T v μ x = onsagerFluxE η ζ κ D T v μ x := by
  rw [gnsFluxE_apply, onsagerFluxE_eq η ζ κ D hT hv hμ hT0, adjoint_viscousStress]

end

end Papers.arxiv_2402_11116
