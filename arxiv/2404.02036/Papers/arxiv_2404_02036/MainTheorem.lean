module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. J. S. Nascimento, "Analytic conjugation
   between planar differential systems and potential systems", arXiv:2404.02036,
   https://arxiv.org/abs/2404.02036v1, DOI: https://doi.org/10.21167/cqdv24e24015. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: F. J. S. Nascimento,
"Analytic conjugation between planar differential systems and potential systems",
arXiv:2404.02036 (v1), https://arxiv.org/abs/2404.02036v1 (DOI: 10.21167/cqdv24e24015).
Original paper copyright (c) 2024 F. J. S. Nascimento, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See Papers/arxiv_2404_02036/README.md.
-/

public import PaperLib.Dynamics.PlanarCenter.Basic
public import PaperLib.Dynamics.PlanarCenter.ReversibleCenter
public import Papers.arxiv_2404_02036.InversePotential

import PaperLib.Dynamics.PlanarCenter.PoincareNormalForm
import PaperLib.Dynamics.PlanarCenter.RotationalNormalForm
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Analytic.Inverse

/-!
# Analytic Conjugation Between Planar Differential Systems and Potential Systems

Complete formalization of F. J. S. Nascimento, *"Analytic conjugation between planar differential
systems and potential systems"* (`arXiv:2404.02036v1`), uniting the Poincaré–Lyapunov rotational
normal form (Lemma 2.1), the energy-parameterized period formula (Lemma 2.2), the Abel inverse
potential construction (Lemma 2.3), and iso-energy coincidence (Subsection 2.1) to establish the
main local analytic conjugacy theorem (Theorem 1.1) and its specialization to time-reversible
planar analytic systems (Corollary 2.1).

## Main declarations

- `lemma_2_1_rotational_normal_form`: Lemma 2.1, local real-analytic conjugacy of any
  non-degenerate planar analytic center at
  `(0, 0)` to `rotationalVectorField f` with `f 0 = √(det DX(0, 0)) > 0`.
- `Papers.arxiv_2404_02036.subsection_2_1_rotational_coincidence_of_equal_energy_period`:
  Subsection 2.1, uniqueness of the rotational normal form
  `rotationalVectorField f =ᶠ[𝓝 (0, 0)] rotationalVectorField g` from equality of energy-period
  functions `π (F⁻¹)'(E) = π (G⁻¹)'(E)`.
- `Papers.arxiv_2404_02036.theorem_1_1_analytic_conjugation_to_potential`,
  `theorem_1_1_analytic_conjugation_on_nhd`: Theorem 1.1, local real-analytic conjugacy of any
  non-degenerate planar
  analytic center `(X, (0, 0))` to a Newtonian potential system
  `potentialVectorField V (x, y) = (y, -V'(x))` with `V` real-analytic at `0`, even,
  `V 0 = deriv V 0 = 0`, and `0 < iteratedDeriv 2 V 0`.
- `Papers.arxiv_2404_02036.corollary_2_1_reversible_conjugation_to_potential`,
  `Papers.arxiv_2404_02036.corollary_2_1_general_involution_conjugation_to_potential`:
  Corollary 2.1, local real-analytic conjugacy of time-reversible planar analytic vector fields
  with `det DX(0, 0) > 0` to Newtonian potential systems.
- `Papers.arxiv_2404_02036.corollary_2_1_nonHamiltonianReversibleField`: instantiation of
  Theorem 1.1 and Corollary 2.1 on the concrete non-Hamiltonian reversible center
  `nonHamiltonianReversibleField (x, y) = (y * (1 + x), -x)`.

## Source correspondence

Corresponds to F. J. S. Nascimento, *Analytic conjugation between planar differential systems and
potential systems*, `arXiv:2404.02036v1`:

- `\label{lem1}`, `\label{eq6}`: `Papers.arxiv_2404_02036.lemma_2_1_rotational_normal_form`.
- `\label{eq21}`, `\label{eq23}`:
  `Papers.arxiv_2404_02036.subsection_2_1_rotational_coincidence_of_equal_energy_period`.
- `\label{teo1}`, `\label{eq5}`:
  `Papers.arxiv_2404_02036.theorem_1_1_analytic_conjugation_to_potential`,
  `Papers.arxiv_2404_02036.theorem_1_1_analytic_conjugation_on_nhd`.
- Corollary 2.1 (Section 2.1):
  `Papers.arxiv_2404_02036.corollary_2_1_reversible_conjugation_to_potential`,
  `Papers.arxiv_2404_02036.corollary_2_1_general_involution_conjugation_to_potential`,
  `Papers.arxiv_2404_02036.corollary_2_1_nonHamiltonianReversibleField`.

## Formalization Notes

None.
-/

@[expose] public section

open Dynamics Filter Function Metric Set
open scoped Topology

namespace Papers.arxiv_2404_02036

/-! ### 1. Poincaré Rotational Normal Form (Lemma 2.1) -/

section Lemma21

/-- **Lemma 2.1**: if `Ω ⊆ ℝ²` is open with `(0, 0) ∈ Ω` and
`X ∈ C^ω(Ω, ℝ²)` has a non-degenerate planar center at `(0, 0)`, then `X` is locally
real-analytically conjugate around `(0, 0)` to the rotational vector field
`rotationalVectorField f (ξ, η) = (f (ξ² + η²) * η, -f (ξ² + η²) * ξ)` for a univariate
real-analytic function `f` at `0` with `f 0 = √(planarJacobianDet X (0, 0)) > 0`. -/
theorem lemma_2_1_rotational_normal_form {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (h0 : (0, 0) ∈ Ω) (hX : AnalyticOnNhd ℝ X Ω)
    (hc : IsNonDegeneratePlanarCenter X Ω (0, 0)) :
    ∃ f : ℝ → ℝ,
      AnalyticAt ℝ f 0 ∧
      0 < f 0 ∧
      f 0 = Real.sqrt (planarJacobianDet X (0, 0)) ∧
      AreLocallyAnalyticallyConjugateAt X (rotationalVectorField f) (0, 0) (0, 0) :=
  exists_rotationalNormalForm_of_isNonDegeneratePlanarCenter hΩ h0 hX hc

end Lemma21

/-! ### 2. Iso-Energy Coincidence of Rotational Normal Forms (Subsection 2.1) -/

section Subsection21

/-- **Subsection 2.1**: if two rotational normal forms
`rotationalVectorField f` and `rotationalVectorField g` (`f, g` real-analytic at `0`, `f 0 > 0`,
`g 0 > 0`) have local analytic energy-primitive inverses `F_inv`, `G_inv` on `Ioo (-E₀) E₀`
(`E₀ > 0`) whose energy-parameterized period functions `π * deriv F_inv E` and `π * deriv G_inv E`
coincide for `E ∈ Ioo 0 E₀`, then `F_inv =ᶠ[𝓝 0] G_inv`,
`rotationalEnergyPrimitive f =ᶠ[𝓝 0] rotationalEnergyPrimitive g`, `f =ᶠ[𝓝 0] g`, and
`rotationalVectorField f =ᶠ[𝓝 (0, 0)] rotationalVectorField g`. -/
theorem subsection_2_1_rotational_coincidence_of_equal_energy_period
    {f g F_inv G_inv : ℝ → ℝ} {E₀ : ℝ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hE₀ : 0 < E₀)
    (hFinv_an : AnalyticOnNhd ℝ F_inv (Ioo (-E₀) E₀)) (hFinv_0 : F_inv 0 = 0)
    (hFinv_right : ∀ E ∈ Ioo (-E₀) E₀, rotationalEnergyPrimitive f (F_inv E) = E)
    (hGinv_an : AnalyticOnNhd ℝ G_inv (Ioo (-E₀) E₀)) (hGinv_0 : G_inv 0 = 0)
    (hGinv_right : ∀ E ∈ Ioo (-E₀) E₀, rotationalEnergyPrimitive g (G_inv E) = E)
    (hT_eq : ∀ E ∈ Ioo 0 E₀, Real.pi * deriv F_inv E = Real.pi * deriv G_inv E) :
    F_inv =ᶠ[𝓝 0] G_inv ∧
      rotationalEnergyPrimitive f =ᶠ[𝓝 0] rotationalEnergyPrimitive g ∧
      f =ᶠ[𝓝 0] g ∧
      rotationalVectorField f =ᶠ[𝓝 (0, 0)] rotationalVectorField g := by
  have h0_mem : (0 : ℝ) ∈ Ioo (-E₀) E₀ := ⟨by linarith, hE₀⟩
  have hT_nhds : (fun E ↦ Real.pi * deriv F_inv E) =ᶠ[𝓝[>] 0]
      fun E ↦ Real.pi * deriv G_inv E := by
    change ∀ᶠ E in 𝓝[>] 0, Real.pi * deriv F_inv E = Real.pi * deriv G_inv E
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball]
    refine ⟨E₀, hE₀, fun E hE hE_pos ↦ hT_eq E ⟨hE_pos, ?_⟩⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hE_pos] at hE
    exact hE
  exact rotationalVectorField_eventuallyEq_of_energyPeriod_eq hf hg
    (hFinv_an 0 h0_mem) hFinv_0 (eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) hFinv_right)
    (hGinv_an 0 h0_mem) hGinv_0 (eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) hGinv_right)
    hT_nhds

end Subsection21

/-! ### 3. Analytic Germ Factorization, Energy Reparameterization, and Radial Conjugacy -/

section AnalyticEnergyMatching

private lemma analyticAt_dslope_zero {h : ℝ → ℝ} (hh : AnalyticAt ℝ h 0) :
    AnalyticAt ℝ (dslope h 0) 0 := by
  obtain ⟨p, hp⟩ := hh
  exact hp.dslope_fslope.analyticAt

private lemma analyticAt_rpow_div_zero {A : ℝ → ℝ} (hA : AnalyticAt ℝ A 0) (hA0 : A 0 ≠ 0)
    (a : ℝ) :
    AnalyticAt ℝ (fun u ↦ (A u / A 0) ^ a) 0 := by
  have hpow := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).analyticOnNhd
  let q : ℝ → ℝ := fun u ↦ (A u - A 0) / A 0
  have hq_an : AnalyticAt ℝ q 0 := (hA.sub analyticAt_const).div_const
  have hq0 : q 0 = 0 := by simp [q]
  have hmem : q 0 ∈ Metric.eball (0 : ℝ) 1 := by simp [hq0]
  have hcomp : AnalyticAt ℝ (fun u ↦ (1 + q u) ^ a) 0 := (hpow (q 0) hmem).comp hq_an
  refine hcomp.congr (Eventually.of_forall fun u ↦ ?_)
  dsimp [q]; congr 1; field_simp [hA0]; ring

private lemma analyticAt_sqrt_pos_zero {h : ℝ → ℝ} (hh : AnalyticAt ℝ h 0) (hh0 : 0 < h 0) :
    AnalyticAt ℝ (fun u ↦ Real.sqrt (h u)) 0 := by
  have hcomp : AnalyticAt ℝ (fun u ↦ Real.sqrt (h 0) * (h u / h 0) ^ (1 / 2 : ℝ)) 0 :=
    analyticAt_const.mul (analyticAt_rpow_div_zero hh hh0.ne' (1 / 2))
  refine hcomp.congr ?_
  filter_upwards [hh.continuousAt.eventually (Ioi_mem_nhds hh0)] with u hu
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hh0.le, mul_div_cancel₀ _ hh0.ne']

private lemma analyticAt_local_inv_zero {ψ : ℝ → ℝ}
    (hψ : AnalyticAt ℝ ψ 0) (hψ0 : ψ 0 = 0) (hdψ0 : deriv ψ 0 ≠ 0) :
    ∃ ψ_inv : ℝ → ℝ,
      AnalyticAt ℝ ψ_inv 0 ∧ ψ_inv 0 = 0 ∧
      (∀ᶠ u in 𝓝 0, ψ (ψ_inv u) = u) ∧
      (∀ᶠ z in 𝓝 0, ψ_inv (ψ z) = z) := by
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv ψ 0) hdψ0)
  have hL : fderiv ℝ ψ 0 = (L : ℝ →L[ℝ] ℝ) := by
    rw [hψ.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]; ext; simp [L, smul_eq_mul]
  obtain ⟨Θ, hΘ, h0_src, _, _, hΘ_symm_an⟩ :=
    hψ.exists_openPartialHomeomorph hL Filter.univ_mem
  have h0_tgt : (0 : ℝ) ∈ Θ.target := by
    have hmap := Θ.map_source h0_src
    rwa [hΘ, hψ0] at hmap
  refine ⟨Θ.symm, hΘ_symm_an 0 h0_tgt, ?_, ?_, ?_⟩
  · have hleft := Θ.left_inv h0_src
    rwa [hΘ, hψ0] at hleft
  · filter_upwards [Θ.open_target.mem_nhds h0_tgt] with u hu
    have hright := Θ.right_inv hu
    rwa [hΘ] at hright
  · filter_upwards [Θ.open_source.mem_nhds h0_src] with z hz
    have hleft := Θ.left_inv hz
    rwa [hΘ] at hleft

private lemma analyticAt_eq_of_eventuallyEq_nhdsWithin_gt {f g : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (heq : f =ᶠ[𝓝[>] 0] g) :
    f =ᶠ[𝓝 0] g := by
  by_contra hne
  have hdiff_ne : ¬ ∀ᶠ x in 𝓝 0, (fun z ↦ f z - g z) x = 0 := fun hall ↦
    hne (hall.mono fun _ hx ↦ sub_eq_zero.mp hx)
  obtain ⟨n, h, hh_an, hh0, hfac⟩ :=
    ((hf.sub hg).exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hdiff_ne
  have hzero_gt : ∀ᶠ x in 𝓝[>] 0, h x = 0 := by
    filter_upwards [heq, hfac.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with
      x hfg hfx hx_pos
    have hx_ne : (x - 0) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hx_pos.ne')
    have hmul0 : (x - 0) ^ n * h x = 0 := by
      simpa [smul_eq_mul, hfg] using hfx.symm
    exact (mul_eq_zero.mp hmul0).resolve_left hx_ne
  have hlim : Tendsto h (𝓝[>] 0) (𝓝 (h 0)) :=
    hh_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto h (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero_gt.mono fun _ hx ↦ hx.symm)
  exact hh0 (tendsto_nhds_unique hlim hlim0)

private lemma unique_pow_mul_leading_zero {m₁ m₂ : ℕ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousAt g₁ 0) (hg₂ : ContinuousAt g₂ 0) (hg₁_0 : g₁ 0 ≠ 0) (hg₂_0 : g₂ 0 ≠ 0)
    (heq : ∀ᶠ s in 𝓝 0, s ^ m₁ * g₁ s = s ^ m₂ * g₂ s) :
    m₁ = m₂ ∧ g₁ 0 = g₂ 0 := by
  have hle_of_eq : ∀ {a b : ℕ} {u v : ℝ → ℝ}, ContinuousAt u 0 → ContinuousAt v 0 →
      u 0 ≠ 0 → (∀ᶠ s in 𝓝 0, s ^ a * u s = s ^ b * v s) → b ≤ a := by
    intro a b u v hu hv hu0 huv
    by_contra hgt; push Not at hgt
    have hu_eq : ∀ᶠ s in 𝓝[>] 0, u s = s ^ (b - a) * v s := by
      filter_upwards [huv.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs_pos
      have hsa_ne : s ^ a ≠ 0 := pow_ne_zero a hs_pos.ne'
      have hpow : s ^ b = s ^ a * s ^ (b - a) := by
        rw [← pow_add, Nat.add_sub_of_le hgt.le]
      rw [hpow, mul_assoc] at hs
      exact mul_left_cancel₀ hsa_ne hs
    have hlim_u : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) := hu.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_rhs : Tendsto (fun s ↦ s ^ (b - a) * v s) (𝓝[>] 0) (𝓝 (0 ^ (b - a) * v 0)) :=
      ((tendsto_id.pow (b - a)).mul hv.tendsto).mono_left nhdsWithin_le_nhds
    rw [zero_pow (Nat.sub_ne_zero_of_lt hgt), zero_mul] at hlim_rhs
    exact hu0 (tendsto_nhds_unique hlim_u (hlim_rhs.congr' (hu_eq.mono fun _ h ↦ h.symm)))
  have hm_eq : m₁ = m₂ :=
    le_antisymm (hle_of_eq hg₂ hg₁ hg₂_0 (heq.mono fun _ h ↦ h.symm))
      (hle_of_eq hg₁ hg₂ hg₁_0 heq)
  subst hm_eq
  have hg_eq : ∀ᶠ s in 𝓝[>] 0, g₁ s = g₂ s := by
    filter_upwards [heq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs_pos
    exact mul_left_cancel₀ (pow_ne_zero m₁ hs_pos.ne') hs
  have hlim₁ : Tendsto g₁ (𝓝[>] 0) (𝓝 (g₁ 0)) := hg₁.tendsto.mono_left nhdsWithin_le_nhds
  have hlim₂ : Tendsto g₂ (𝓝[>] 0) (𝓝 (g₂ 0)) := hg₂.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨rfl, tendsto_nhds_unique hlim₁ (hlim₂.congr' (hg_eq.mono fun _ h ↦ h.symm))⟩

private lemma exists_even_potential_factor {V : ℝ → ℝ}
    (hV_an : AnalyticAt ℝ V 0) (hV0 : V 0 = 0) (hdV0 : deriv V 0 = 0)
    (hddV0 : 0 < deriv (deriv V) 0) :
    ∃ W_V : ℝ → ℝ, AnalyticAt ℝ W_V 0 ∧ 0 < W_V 0 ∧ ∀ x : ℝ, V x = x ^ 2 * W_V x := by
  have hV_ne : ¬ ∀ᶠ x in 𝓝 0, V x = 0 := by
    intro hall
    have hall' : V =ᶠ[𝓝 0] 0 := hall
    have hd1 : deriv V =ᶠ[𝓝 0] 0 := hall'.deriv.trans (by simp)
    have hd2 : deriv (deriv V) 0 = 0 := by
      rw [hd1.deriv_eq]; simp
    linarith
  obtain ⟨k, W, hW_an, hW0_ne, hfac⟩ :=
    (hV_an.exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hV_ne
  simp only [sub_zero, smul_eq_mul] at hfac
  have hk_ne0 : k ≠ 0 := by
    intro hk0; subst hk0
    have hV0' : V 0 = W 0 := by simpa using hfac.self_of_nhds
    exact hW0_ne (hV0'.symm.trans hV0)
  have hk_ne1 : k ≠ 1 := by
    intro hk1; subst hk1
    have hdV : HasDerivAt V (W 0) 0 := by
      have hd1 : HasDerivAt (fun x ↦ x * W x) (1 * W 0 + 0 * deriv W 0) 0 :=
        (hasDerivAt_id' (0 : ℝ)).mul hW_an.differentiableAt.hasDerivAt
      have hfac1 : V =ᶠ[𝓝 0] fun x ↦ x * W x :=
        hfac.mono fun z hz ↦ by simpa using hz
      simpa using hd1.congr_of_eventuallyEq hfac1
    exact hW0_ne (hdV.deriv.symm.trans hdV0)
  have hk_ge2 : 2 ≤ k := by omega
  let W_V : ℝ → ℝ := fun x ↦ x ^ (k - 2) * W x
  have hWV_an : AnalyticAt ℝ W_V 0 := (analyticAt_id.pow (k - 2)).mul hW_an
  have hV_eq_nhds : V =ᶠ[𝓝 0] fun x ↦ x ^ 2 * W_V x := by
    filter_upwards [hfac] with x hx
    dsimp [W_V]
    rw [hx, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hk_ge2]
  have hd1_ev : deriv V =ᶠ[𝓝 0] fun x ↦ 2 * x * W_V x + x ^ 2 * deriv W_V x := by
    filter_upwards [hV_eq_nhds.deriv, hWV_an.eventually_analyticAt] with x hx hWx
    rw [hx]
    have hd : HasDerivAt (fun z ↦ z ^ 2 * W_V z) (2 * x * W_V x + x ^ 2 * deriv W_V x) x := by
      have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x :=
        ((hasDerivAt_id' x).pow 2).congr_deriv (by simp)
      exact (h1.mul hWx.differentiableAt.hasDerivAt).congr_deriv (by ring)
    exact hd.deriv
  have hd2_0 : deriv (deriv V) 0 = 2 * W_V 0 := by
    rw [hd1_ev.deriv_eq]
    have hdA : HasDerivAt (fun x ↦ 2 * x * W_V x) (2 * W_V 0) 0 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 2
      exact (h1.mul hWV_an.differentiableAt.hasDerivAt).congr_deriv (by ring)
    have hdB : HasDerivAt (fun x ↦ x ^ 2 * deriv W_V x) 0 0 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) 0 0 :=
        ((hasDerivAt_id' (0 : ℝ)).pow 2).congr_deriv (by simp)
      exact (h1.mul hWV_an.deriv.differentiableAt.hasDerivAt).congr_deriv (by ring)
    have hsum_d := (hdA.add hdB).deriv
    simp only [add_zero] at hsum_d
    exact hsum_d
  have hWV0_pos : 0 < W_V 0 := by linarith
  refine ⟨dslope (dslope V 0) 0, analyticAt_dslope_zero (analyticAt_dslope_zero hV_an), ?_, ?_⟩
  · have hds_eq : dslope (dslope V 0) 0 =ᶠ[𝓝 0] W_V := by
      have h1 : dslope V 0 =ᶠ[𝓝 0] fun x ↦ x * W_V x := by
        filter_upwards [hV_eq_nhds] with x hx
        by_cases hx0 : x = 0
        · subst hx0; simp [hdV0]
        · rw [dslope_of_ne _ hx0, slope_def_field, sub_zero, hV0, sub_zero, hx]
          field_simp [hx0]
      have h2 : dslope (dslope V 0) 0 =ᶠ[𝓝 0] dslope (fun x ↦ x * W_V x) 0 := by
        have hval0 : dslope V 0 0 = 0 := by simp [hdV0]
        filter_upwards [h1] with x hx
        by_cases hx0 : x = 0
        · subst hx0; simp [h1.deriv_eq]
        · rw [dslope_of_ne _ hx0, dslope_of_ne _ hx0, slope_def_field, slope_def_field, hx, hval0]
          simp
      filter_upwards [h2] with x hx
      rw [hx]
      by_cases hx0 : x = 0
      · subst hx0
        have hd : HasDerivAt (fun z ↦ z * W_V z) (W_V 0) 0 :=
          ((hasDerivAt_id' (0 : ℝ)).mul hWV_an.differentiableAt.hasDerivAt).congr_deriv (by ring)
        simp [hd.deriv]
      · rw [dslope_of_ne _ hx0, slope_def_field, sub_zero, zero_mul, sub_zero]
        field_simp [hx0]
    rw [hds_eq.self_of_nhds]; exact hWV0_pos
  · intro x
    by_cases hx0 : x = 0
    · subst hx0; simp [hV0]
    · rw [dslope_of_ne _ hx0, slope_def_field, dslope_of_ne _ hx0, slope_def_field,
        dslope_same, hdV0, hV0]
      field_simp [hx0]; ring

private lemma exists_energy_pullback_order_two
    {g G_inv V : ℝ → ℝ} {E₁ E₂ : ℝ} {Ω_Y U_Y : Set (ℝ × ℝ)}
    {φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    {T_F T_G : ℝ → ℝ}
    (hg_an : AnalyticAt ℝ g 0) (hg0 : 0 < g 0)
    (hE₂ : 0 < E₂)
    (hGinv_an : AnalyticOnNhd ℝ G_inv (Ioo (-E₂) E₂)) (hGinv_0 : G_inv 0 = 0)
    (hGinv_right : ∀ E ∈ Ioo (-E₂) E₂, rotationalEnergyPrimitive g (G_inv E) = E)
    (hTF_an0 : AnalyticAt ℝ T_F 0) (hTG_an0 : AnalyticAt ℝ T_G 0)
    (hV_an : AnalyticAt ℝ V 0) (hV0 : V 0 = 0) (hdV0 : deriv V 0 = 0)
    (hddV0 : 0 < deriv (deriv V) 0)
    (hΩ_Y : IsOpen Ω_Y) (hU_Y : IsOpen U_Y) (hU_sub_Ω : U_Y ⊆ Ω_Y) (h0_U : (0, 0) ∈ U_Y)
    (hY_an : AnalyticOnNhd ℝ (potentialVectorField V) Ω_Y)
    (hY_per : ∀ q ∈ U_Y, q ≠ (0, 0) →
      potentialHamiltonian V q ∈ Ioo 0 E₁ ∧
        centerPeriodFun (potentialVectorField V) Ω_Y q = T_F (potentialHamiltonian V q))
    (h0_φsrc : (0, 0) ∈ φ.source) (hφ0 : φ (0, 0) = (0, 0))
    (hφ_diffeo : IsAnalyticDiffeomorph φ)
    (hφ_conj : ∀ r ∈ φ.source,
      fderiv ℝ φ r (potentialVectorField V r) = rotationalVectorField g (φ r))
    (hrot_g_per : ∀ Ω : Set (ℝ × ℝ), IsOpen Ω → (0, 0) ∈ Ω →
      ∀ᶠ q in 𝓝[≠] (0, 0),
        rotationalHamiltonian g q ∈ Ioo 0 E₂ ∧
          centerPeriodFun (rotationalVectorField g) Ω q = T_G (rotationalHamiltonian g q)) :
    ∃ e C : ℝ → ℝ,
      AnalyticAt ℝ e 0 ∧ AnalyticAt ℝ C 0 ∧ 0 < C 0 ∧
      (∀ s : ℝ, e s = s ^ 2 * C s) ∧
      (∀ᶠ s in 𝓝 0, T_G (s ^ 2) = T_F (e s)) := by
  have hGinv_an0 : AnalyticAt ℝ G_inv 0 := hGinv_an 0 ⟨by linarith, hE₂⟩
  have hGinv_d0 : 0 < deriv G_inv 0 := by
    have hG_d0 : HasDerivAt (rotationalEnergyPrimitive g) ((1 / 2 : ℝ) * g 0) (G_inv 0) := by
      simpa [hGinv_0] using hasDerivAt_rotationalEnergyPrimitive_zero hg_an
    have hcomp : HasDerivAt (fun E ↦ rotationalEnergyPrimitive g (G_inv E))
        (((1 / 2 : ℝ) * g 0) * deriv G_inv 0) 0 :=
      hG_d0.comp 0 hGinv_an0.differentiableAt.hasDerivAt
    have hid : HasDerivAt (fun E ↦ rotationalEnergyPrimitive g (G_inv E)) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, hE₂⟩) hGinv_right)
    have hmul1 := hcomp.unique hid
    nlinarith
  let h_G : ℝ → ℝ := dslope G_inv 0
  have hhG_an : AnalyticAt ℝ h_G 0 := analyticAt_dslope_zero hGinv_an0
  have hhG0 : 0 < h_G 0 := by simpa [h_G] using hGinv_d0
  have hGinv_fac : ∀ E : ℝ, G_inv E = E * h_G E := fun E ↦ by
    by_cases hE0 : E = 0
    · subst hE0; simp [hGinv_0]
    · dsimp [h_G]; rw [dslope_of_ne _ hE0, slope_def_field, sub_zero, hGinv_0, sub_zero]
      field_simp [hE0]
  let w : ℝ → ℝ × ℝ := fun s ↦ (s * Real.sqrt (h_G (s ^ 2)), 0)
  let sq : ℝ → ℝ := fun s ↦ s ^ 2
  have hsq : AnalyticAt ℝ sq 0 := analyticAt_id.pow 2
  have hg_sq : AnalyticAt ℝ (fun u ↦ Real.sqrt (h_G u)) (sq 0) := by
    simpa [sq] using analyticAt_sqrt_pos_zero hhG_an hhG0
  have hhG_sq : AnalyticAt ℝ (fun s : ℝ ↦ Real.sqrt (h_G (s ^ 2))) 0 := hg_sq.comp hsq
  have hw_an : AnalyticAt ℝ w 0 := (analyticAt_id.mul hhG_sq).prod analyticAt_const
  have hw0 : w 0 = (0, 0) := by simp [w]
  have h0_φtgt : ((0, 0) : ℝ × ℝ) ∈ φ.target := hφ0 ▸ φ.map_source h0_φsrc
  have hφ_symm_an : AnalyticOnNhd ℝ φ.symm φ.target := (isAnalyticDiffeomorph_iff.mp hφ_diffeo).2
  have hφ_symm0 : φ.symm (0, 0) = (0, 0) :=
    (congrArg φ.symm hφ0.symm).trans (φ.left_inv h0_φsrc)
  let q : ℝ → ℝ × ℝ := fun s ↦ φ.symm (w s)
  have hq_an : AnalyticAt ℝ q 0 := (hw0 ▸ hφ_symm_an (0, 0) h0_φtgt).comp hw_an
  have hq0 : q 0 = (0, 0) := by simp [q, hw0, hφ_symm0]
  let e : ℝ → ℝ := fun s ↦ potentialHamiltonian V (q s)
  have he_an : AnalyticAt ℝ e 0 := by
    have hH_an : AnalyticAt ℝ (potentialHamiltonian V) (q 0) := by
      rw [hq0, show potentialHamiltonian V = fun r : ℝ × ℝ ↦ r.2 ^ 2 / 2 + V r.1 from
        funext (potentialHamiltonian_apply V)]
      have hV_comp : AnalyticAt ℝ (fun r : ℝ × ℝ ↦ V r.1) (0, 0) :=
        (by simpa using hV_an : AnalyticAt ℝ V ((0, 0) : ℝ × ℝ).1).comp
          (analyticAt_fst (p := ((0, 0) : ℝ × ℝ)))
      exact ((analyticAt_snd.pow 2).div_const).add hV_comp
    exact hH_an.comp hq_an
  obtain ⟨W_V, hWV_an, hWV0, hV_fac⟩ := exists_even_potential_factor hV_an hV0 hdV0 hddV0
  let u₁ : ℝ → ℝ := dslope (fun s ↦ (q s).1) 0
  let u₂ : ℝ → ℝ := dslope (fun s ↦ (q s).2) 0
  have hu₁_an : AnalyticAt ℝ u₁ 0 := analyticAt_dslope_zero (analyticAt_fst.comp hq_an)
  have hu₂_an : AnalyticAt ℝ u₂ 0 := analyticAt_dslope_zero (analyticAt_snd.comp hq_an)
  have hq1_fac : ∀ s : ℝ, (q s).1 = s * u₁ s := fun s ↦ by
    by_cases hs0 : s = 0
    · subst hs0; simp [hq0]
    · dsimp [u₁]; rw [dslope_of_ne _ hs0, slope_def_field, hq0]
      simp only [sub_zero]; field_simp [hs0]
  have hq2_fac : ∀ s : ℝ, (q s).2 = s * u₂ s := fun s ↦ by
    by_cases hs0 : s = 0
    · subst hs0; simp [hq0]
    · dsimp [u₂]; rw [dslope_of_ne _ hs0, slope_def_field, hq0]
      simp only [sub_zero]; field_simp [hs0]
  let C : ℝ → ℝ := fun s ↦ (u₂ s) ^ 2 / 2 + (u₁ s) ^ 2 * W_V (s * u₁ s)
  have hC_an : AnalyticAt ℝ C 0 := by
    let prod_u : ℝ → ℝ := fun s ↦ s * u₁ s
    have hprod_an : AnalyticAt ℝ prod_u 0 := analyticAt_id.mul hu₁_an
    have hWV_comp : AnalyticAt ℝ (fun s ↦ W_V (s * u₁ s)) 0 :=
      (by simpa [prod_u] using hWV_an : AnalyticAt ℝ W_V (prod_u 0)).comp hprod_an
    exact ((hu₂_an.pow 2).div_const).add ((hu₁_an.pow 2).mul hWV_comp)
  have he_fac : ∀ s : ℝ, e s = s ^ 2 * C s := fun s ↦ by
    dsimp [e, C]
    rw [hV_fac, hq1_fac, hq2_fac]
    ring
  have hC0_pos : 0 < C 0 := by
    have hdw0 : HasDerivAt w (Real.sqrt (h_G 0), 0) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.sqrt (h_G (s ^ 2)))
          (1 * Real.sqrt (h_G (0 ^ 2)) + 0 * deriv (fun t ↦ Real.sqrt (h_G (t ^ 2))) 0) 0 :=
        (hasDerivAt_id' (0 : ℝ)).mul hhG_sq.differentiableAt.hasDerivAt
      have h1' : HasDerivAt (fun s : ℝ ↦ s * Real.sqrt (h_G (s ^ 2))) (Real.sqrt (h_G 0)) 0 := by
        simpa using h1
      exact h1'.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hdφ0 : HasFDerivAt φ.symm (fderiv ℝ φ.symm (0, 0)) (w 0) := by
      rw [hw0]; exact (hφ_symm_an (0, 0) h0_φtgt).differentiableAt.hasFDerivAt
    have hdq0 : HasDerivAt q (fderiv ℝ φ.symm (0, 0) (Real.sqrt (h_G 0), 0)) 0 :=
      hdφ0.comp_hasDerivAt 0 hdw0
    have hdw_ne : ((Real.sqrt (h_G 0), 0) : ℝ × ℝ) ≠ (0, 0) := fun h ↦
      (Real.sqrt_pos.mpr hhG0).ne' (congrArg Prod.fst h)
    have hdq_ne : deriv q 0 ≠ (0, 0) := by
      rw [hdq0.deriv]
      intro h0
      have hcomp := DFunLike.congr_fun
        (hφ_diffeo.fderiv_comp_fderiv_symm h0_φsrc) (Real.sqrt (h_G 0), 0)
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hφ0, h0] at hcomp
      change (fderiv ℝ ↑φ (0, 0)) 0 = (Real.sqrt (h_G 0), 0) at hcomp
      rw [map_zero (fderiv ℝ ↑φ (0, 0))] at hcomp
      exact hdw_ne hcomp.symm
    have hu1_0 : u₁ 0 = (deriv q 0).1 := by
      dsimp [u₁]; rw [dslope_same]
      exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
        hdq0.differentiableAt.hasDerivAt).deriv
    have hu2_0 : u₂ 0 = (deriv q 0).2 := by
      dsimp [u₂]; rw [dslope_same]
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
        hdq0.differentiableAt.hasDerivAt).deriv
    dsimp [C]; rw [zero_mul]
    have hsum_pos : 0 < (u₁ 0) ^ 2 + (u₂ 0) ^ 2 := by
      rw [hu1_0, hu2_0]
      by_contra hle; push Not at hle
      have h0 : (deriv q 0).1 ^ 2 + (deriv q 0).2 ^ 2 = 0 := le_antisymm hle (by positivity)
      exact hdq_ne (Prod.ext (by nlinarith [sq_nonneg (deriv q 0).1, sq_nonneg (deriv q 0).2])
        (by nlinarith [sq_nonneg (deriv q 0).1, sq_nonneg (deriv q 0).2]))
    by_cases hu1z : u₁ 0 = 0
    · rw [hu1z, zero_pow two_ne_zero, zero_add] at hsum_pos
      rw [hu1z, zero_pow two_ne_zero, zero_mul, add_zero]
      exact div_pos hsum_pos (by norm_num)
    · have hu1_sq : 0 < (u₁ 0) ^ 2 := sq_pos_of_ne_zero hu1z
      have h1 : 0 ≤ (u₂ 0) ^ 2 / 2 := by positivity
      have h2 : 0 < (u₁ 0) ^ 2 * W_V 0 := mul_pos hu1_sq hWV0
      linarith
  have hT_eq_gt : ∀ᶠ s in 𝓝[>] 0, T_G (s ^ 2) = T_F (e s) := by
    have hpre_open : IsOpen (φ.target ∩ φ.symm ⁻¹' U_Y) :=
      φ.symm.isOpen_inter_preimage hU_Y
    have h0_pre : ((0, 0) : ℝ × ℝ) ∈ φ.target ∩ φ.symm ⁻¹' U_Y :=
      ⟨h0_φtgt, by simpa [hφ_symm0] using h0_U⟩
    obtain ⟨r_U, hr_U, hball_U⟩ := Metric.isOpen_iff.mp hpre_open (0, 0) h0_pre
    let B_U : Set (ℝ × ℝ) := Metric.ball (0, 0) r_U
    have hBU_tgt : B_U ⊆ φ.target := fun p hp ↦ (hball_U hp).1
    have hBU_UY : ∀ p ∈ B_U, φ.symm p ∈ U_Y := fun p hp ↦ (hball_U hp).2
    obtain ⟨r_g, hr_g, hg_ball⟩ := Metric.eventually_nhds_iff_ball.mp
      (analyticAt_rotationalVectorField_zero hg_an).eventually_analyticAt
    let B_loc : Set (ℝ × ℝ) := Metric.ball (0, 0) (min r_U r_g)
    have hBloc_BU : B_loc ⊆ B_U := ball_subset_ball (min_le_left _ _)
    have hrot_per :=
      hrot_g_per B_loc Metric.isOpen_ball (Metric.mem_ball_self (lt_min hr_U hr_g))
    have hrot_c1 : ContDiffOn ℝ 1 (rotationalVectorField g) B_loc :=
      fun p hp ↦
        (hg_ball p (ball_subset_ball (min_le_right _ _) hp)).contDiffAt.contDiffWithinAt
    have hw_tend : Tendsto w (𝓝 0) (𝓝 (0, 0)) := by
      simpa [hw0] using hw_an.continuousAt.tendsto
    have hhG_pos_nhds := hhG_an.continuousAt.eventually (Ioi_mem_nhds hhG0)
    have hsq_tend0 : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow 2).continuousAt (x := (0 : ℝ)) |>.tendsto
    have hE2_nhds : ∀ᶠ s in 𝓝 0, s ^ 2 ∈ Ioo (-E₂) E₂ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (Real.sqrt_pos.mpr hE₂)] with s hs
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      have hsq : s ^ 2 < E₂ := by
        calc s ^ 2 = |s| ^ 2 := (sq_abs s).symm
          _ < (Real.sqrt E₂) ^ 2 :=
              sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos (Real.sqrt_pos.mpr hE₂)]; exact hs)
          _ = E₂ := Real.sq_sqrt hE₂.le
      exact ⟨by nlinarith [sq_nonneg s], hsq⟩
    have hw_ne_gt : ∀ᶠ s in 𝓝[>] 0, w s ≠ (0, 0) := by
      filter_upwards [(hsq_tend0.eventually hhG_pos_nhds).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hhGs hs_pos
      intro hwz
      have h1 := congrArg Prod.fst hwz; dsimp [w] at h1
      exact (mul_pos hs_pos (Real.sqrt_pos.mpr hhGs)).ne' h1
    have hw_nhdsWithin : Tendsto w (𝓝[>] 0) (𝓝[≠] (0, 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hw_tend.mono_left nhdsWithin_le_nhds, hw_ne_gt⟩
    have hr_half : 0 < min r_U r_g / 2 := half_pos (lt_min hr_U hr_g)
    filter_upwards [hw_nhdsWithin.eventually hrot_per,
      (hw_tend.eventually (Metric.ball_mem_nhds (0, 0) hr_half)).filter_mono nhdsWithin_le_nhds,
      (hsq_tend0.eventually hhG_pos_nhds).filter_mono nhdsWithin_le_nhds,
      hE2_nhds.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s hrot_ws hws_half hhGs hE2s hs_pos
    have hws_Bloc : w s ∈ B_loc := ball_subset_ball (by linarith) hws_half
    have hws_BU : w s ∈ B_U := hBloc_BU hws_Bloc
    have hws_sq : (w s).1 ^ 2 + (w s).2 ^ 2 = G_inv (s ^ 2) := by
      dsimp [w]
      rw [zero_pow two_ne_zero, add_zero, mul_pow, Real.sq_sqrt hhGs.le, hGinv_fac]
    have hH_ws : rotationalHamiltonian g (w s) = s ^ 2 := by
      rw [rotationalHamiltonian_apply, hws_sq, hGinv_right _ hE2s]
    have hws_ne : w s ≠ (0, 0) := fun hz ↦ by
      have h1 := congrArg Prod.fst hz; dsimp [w] at h1
      exact (mul_pos hs_pos (Real.sqrt_pos.mpr hhGs)).ne' h1
    have hqs_UY : q s ∈ U_Y := hBU_UY (w s) hws_BU
    have hqs_ne : q s ≠ (0, 0) := fun hqz ↦ hws_ne <| by
      have hinv := congrArg φ hqz
      rw [show φ (q s) = w s from φ.right_inv (hBU_tgt hws_BU), hφ0] at hinv
      exact hinv
    have hqs_per : centerPeriodFun (potentialVectorField V) Ω_Y (q s) = T_F (e s) :=
      (hY_per (q s) hqs_UY hqs_ne).2
    have hws_per : centerPeriodFun (rotationalVectorField g) B_loc (w s) = T_G (s ^ 2) := by
      rw [hrot_ws.2, hH_ws]
    have horb_mem : ∀ t : ℝ, rotationalOrbit g (w s) t ∈ B_loc := fun t ↦ by
      have hsq_t := rotationalOrbit_sq_norm g (w s) t
      have hws_abs : |(w s).1| < min r_U r_g / 2 := by
        have hb := mem_ball_zero_iff.mp hws_half
        rw [Prod.norm_def, Real.norm_eq_abs] at hb
        exact (le_max_left _ _).trans_lt hb
      have hsq_lt : (rotationalOrbit g (w s) t).1 ^ 2 + (rotationalOrbit g (w s) t).2 ^ 2 <
          (min r_U r_g / 2) ^ 2 := by
        rw [hsq_t]; dsimp [w]; rw [zero_pow two_ne_zero, add_zero]
        have habs_lt : |s * Real.sqrt (h_G (s ^ 2))| < min r_U r_g / 2 := hws_abs
        calc (s * Real.sqrt (h_G (s ^ 2))) ^ 2
            = |s * Real.sqrt (h_G (s ^ 2))| ^ 2 := (sq_abs _).symm
          _ < (min r_U r_g / 2) ^ 2 :=
              sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos hr_half]; exact habs_lt)
      have h1_lt : |(rotationalOrbit g (w s) t).1| < min r_U r_g := by
        have h1sq : (rotationalOrbit g (w s) t).1 ^ 2 < (min r_U r_g / 2) ^ 2 := by
          nlinarith [sq_nonneg (rotationalOrbit g (w s) t).2]
        have h1_half : |(rotationalOrbit g (w s) t).1| < min r_U r_g / 2 := by
          have := sq_lt_sq.mp h1sq
          rw [abs_of_pos hr_half] at this; exact this
        linarith
      have h2_lt : |(rotationalOrbit g (w s) t).2| < min r_U r_g := by
        have h2sq : (rotationalOrbit g (w s) t).2 ^ 2 < (min r_U r_g / 2) ^ 2 := by
          nlinarith [sq_nonneg (rotationalOrbit g (w s) t).1]
        have h2_half : |(rotationalOrbit g (w s) t).2| < min r_U r_g / 2 := by
          have := sq_lt_sq.mp h2sq
          rw [abs_of_pos hr_half] at this; exact this
        linarith
      exact mem_ball_zero_iff.mpr <| by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_lt h1_lt h2_lt
    have hγg_curve : IsPlanarIntegralCurveIn (rotationalVectorField g) B_loc (w s)
        (rotationalOrbit g (w s)) := isPlanarIntegralCurveIn_rotationalOrbit horb_mem
    let ψ_loc := φ.symm.restrOpen B_loc Metric.isOpen_ball
    have hψ_loc_an : IsAnalyticDiffeomorph ψ_loc :=
      hφ_diffeo.symm.restrOpen B_loc Metric.isOpen_ball
    have hψ_conj : ∀ r ∈ ψ_loc.source,
        fderiv ℝ ψ_loc r (rotationalVectorField g r) = potentialVectorField V (ψ_loc r) := by
      intro r hr
      have hd : HasFDerivAt ψ_loc (fderiv ℝ φ.symm r) r :=
        ((hφ_symm_an r hr.1).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
          (eventually_of_mem ((φ.open_target.inter Metric.isOpen_ball).mem_nhds hr) fun z _ ↦ rfl)
      rw [hd.fderiv]
      exact hφ_diffeo.fderiv_symm_conj hφ_conj hr.1
    have hBloc_ψsrc : B_loc ⊆ ψ_loc.source := by
      rw [OpenPartialHomeomorph.restrOpen_source]
      exact fun z hz ↦ ⟨hBU_tgt (hBloc_BU hz), hz⟩
    have hγY_curve_tgt : IsPlanarIntegralCurveIn (potentialVectorField V) ψ_loc.target
        (ψ_loc (w s)) (ψ_loc ∘ rotationalOrbit g (w s)) :=
      hψ_loc_an.isPlanarIntegralCurveIn_comp hψ_conj (hγg_curve.mono_domain hBloc_ψsrc)
    have hψ_tgt_Ω : ψ_loc.target ⊆ Ω_Y := by
      intro z hz
      have hsrc := ψ_loc.map_target hz
      rw [OpenPartialHomeomorph.restrOpen_source] at hsrc
      have hval : φ.symm (ψ_loc.symm z) = z := by
        have hr := ψ_loc.right_inv hz
        simpa [ψ_loc] using hr
      rw [← hval]
      exact hU_sub_Ω (hBU_UY _ (hBloc_BU hsrc.2))
    have hγY_curve : IsPlanarIntegralCurveIn (potentialVectorField V) Ω_Y
        (q s) (ψ_loc ∘ rotationalOrbit g (w s)) := by
      simpa [ψ_loc, q] using hγY_curve_tgt.mono_domain hψ_tgt_Ω
    have hY_c1 : ContDiffOn ℝ 1 (potentialVectorField V) Ω_Y :=
      fun z hz ↦ (hY_an z hz).contDiffAt.contDiffWithinAt
    have hper_eq1 : centerPeriodFun (potentialVectorField V) Ω_Y (q s) =
        orbitMinimalPeriod (ψ_loc ∘ rotationalOrbit g (w s)) :=
      centerPeriodFun_eq_orbitMinimalPeriod hΩ_Y hY_c1 hγY_curve
    have hper_eq2 : orbitMinimalPeriod (ψ_loc ∘ rotationalOrbit g (w s)) =
        orbitMinimalPeriod (rotationalOrbit g (w s)) :=
      ψ_loc.orbitMinimalPeriod_comp fun t ↦ hBloc_ψsrc (horb_mem t)
    have hper_eq3 : centerPeriodFun (rotationalVectorField g) B_loc (w s) =
        orbitMinimalPeriod (rotationalOrbit g (w s)) :=
      centerPeriodFun_eq_orbitMinimalPeriod Metric.isOpen_ball hrot_c1 hγg_curve
    rw [← hws_per, hper_eq3, ← hper_eq2, ← hper_eq1, hqs_per]
  let sq : ℝ → ℝ := fun s ↦ s ^ 2
  have hTG_sq_an : AnalyticAt ℝ (fun s ↦ T_G (s ^ 2)) 0 :=
    (by simpa [sq] using hTG_an0 : AnalyticAt ℝ T_G (sq 0)).comp (analyticAt_id.pow 2)
  have hTF_e_an : AnalyticAt ℝ (fun s ↦ T_F (e s)) 0 := by
    have hTF_e0 : AnalyticAt ℝ T_F (e 0) := by
      have he0 : e 0 = 0 := by rw [he_fac]; simp
      simpa [he0] using hTF_an0
    exact hTF_e0.comp he_an
  exact ⟨e, C, he_an, hC_an, hC0_pos, he_fac,
    analyticAt_eq_of_eventuallyEq_nhdsWithin_gt hTG_sq_an hTF_e_an hT_eq_gt⟩

private lemma exists_energy_reparam_period_eq
    {T_F T_G e C : ℝ → ℝ}
    (hTF_an0 : AnalyticAt ℝ T_F 0) (hTG_an0 : AnalyticAt ℝ T_G 0)
    (he_an : AnalyticAt ℝ e 0) (hC_an : AnalyticAt ℝ C 0) (hC0 : 0 < C 0)
    (he_fac : ∀ s : ℝ, e s = s ^ 2 * C s)
    (hT_eq : ∀ᶠ s in 𝓝 0, T_G (s ^ 2) = T_F (e s)) :
    ∃ α : ℝ → ℝ,
      AnalyticAt ℝ α 0 ∧ α 0 = 0 ∧ 0 < deriv α 0 ∧
      ∀ᶠ E in 𝓝 0, T_F (α E) = T_G E := by
  by_cases hiso : ∀ᶠ u in 𝓝 0, T_F u - T_F 0 = 0
  · have hTF_const : T_F =ᶠ[𝓝 0] fun _ ↦ T_F 0 :=
      hiso.mono fun _ hu ↦ sub_eq_zero.mp hu
    have he_tend : Tendsto e (𝓝 0) (𝓝 0) := by
      have he0 : e 0 = 0 := by rw [he_fac]; simp
      simpa [he0] using he_an.continuousAt.tendsto
    have hTG_sq : ∀ᶠ s in 𝓝 0, T_G (s ^ 2) = T_F 0 := by
      filter_upwards [hT_eq, he_tend.eventually hTF_const] with s hs hfe
      rw [hs, hfe]
    have hTG_gt : T_G =ᶠ[𝓝[>] 0] T_F := by
      change ∀ᶠ E in 𝓝[>] 0, T_G E = T_F E
      have hTF_ev : ∀ᶠ E in 𝓝 0, T_F E = T_F 0 := hTF_const
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball]
      rw [Metric.eventually_nhds_iff_ball] at hTG_sq hTF_ev
      obtain ⟨δ₁, hδ₁, h1⟩ := hTG_sq
      obtain ⟨δ₂, hδ₂, h2⟩ := hTF_ev
      refine ⟨min (δ₁ ^ 2) δ₂, lt_min (sq_pos_of_pos hδ₁) hδ₂, fun E hE hE_pos ↦ ?_⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hE_pos] at hE
      have hsqrt_ball : Real.sqrt E ∈ Metric.ball (0 : ℝ) δ₁ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
          abs_of_pos (Real.sqrt_pos.mpr hE_pos)]
        have hlt_sq : Real.sqrt E < Real.sqrt (δ₁ ^ 2) :=
          Real.sqrt_lt_sqrt hE_pos.le (lt_of_lt_of_le hE (min_le_left _ _))
        rwa [Real.sqrt_sq hδ₁.le] at hlt_sq
      have hE_ball₂ : E ∈ Metric.ball (0 : ℝ) δ₂ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hE_pos]
        exact lt_of_lt_of_le hE (min_le_right _ _)
      have hsq_eq := h1 (Real.sqrt E) hsqrt_ball
      rw [Real.sq_sqrt hE_pos.le] at hsq_eq
      rw [hsq_eq, h2 E hE_ball₂]
    refine ⟨id, analyticAt_id, rfl, by simp, ?_⟩
    exact (analyticAt_eq_of_eventuallyEq_nhdsWithin_gt hTG_an0 hTF_an0 hTG_gt).mono
      fun _ h ↦ h.symm
  · obtain ⟨m, A, hA_an, hA0_ne, hTF_fac⟩ :=
      ((hTF_an0.sub (analyticAt_const (v := T_F 0))).exists_eventuallyEq_pow_smul_ne_zero_iff).mpr
        hiso
    simp only [sub_zero, smul_eq_mul] at hTF_fac
    have hm_ne0 : m ≠ 0 := by
      intro hm0; subst hm0
      have h0 := hTF_fac.self_of_nhds
      have hsub0 : (T_F - fun _ : ℝ ↦ T_F 0) 0 = 0 := by simp
      rw [hsub0, pow_zero, one_mul] at h0
      exact hA0_ne h0.symm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne0)
    have he_tend : Tendsto e (𝓝 0) (𝓝 0) := by
      have he0 : e 0 = 0 := by rw [he_fac]; simp
      simpa [he0] using he_an.continuousAt.tendsto
    let G_lead : ℝ → ℝ := fun s ↦ (C s) ^ m * A (e s)
    have hA_e0 : AnalyticAt ℝ A (e 0) := by
      have he0 : e 0 = 0 := by rw [he_fac]; simp
      simpa [he0] using hA_an
    have hGlead_an : AnalyticAt ℝ G_lead 0 := (hC_an.pow m).mul (hA_e0.comp he_an)
    have hGlead_0 : G_lead 0 ≠ 0 := by
      have he0 : e 0 = 0 := by rw [he_fac]; simp
      dsimp [G_lead]; rw [he0]
      exact mul_ne_zero (pow_ne_zero m hC0.ne') hA0_ne
    have hTG_sq_fac : ∀ᶠ s in 𝓝 0, T_G (s ^ 2) - T_F 0 = s ^ (2 * m) * G_lead s := by
      filter_upwards [hT_eq, he_tend.eventually hTF_fac] with s hs hfe
      change T_F (e s) - T_F 0 = e s ^ m * A (e s) at hfe
      dsimp [G_lead]
      rw [hs, hfe, he_fac, mul_pow, ← pow_mul]
      ring
    have hTG_ne : ¬ ∀ᶠ E in 𝓝 0, T_G E - T_F 0 = 0 := by
      intro hall
      have hsq_tend0 : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_pow 2).continuousAt (x := (0 : ℝ)) |>.tendsto
      have hsq_zero : ∀ᶠ s in 𝓝 0, T_G (s ^ 2) - T_F 0 = 0 := hsq_tend0.eventually hall
      have hprod0 : ∀ᶠ s in 𝓝 0, s ^ (2 * m) * G_lead s = 0 := by
        filter_upwards [hsq_zero, hTG_sq_fac] with s h1 h2; linarith
      have hG_ev0 : ∀ᶠ s in 𝓝[≠] 0, G_lead s = 0 := by
        filter_upwards [hprod0.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with
          s hs hs0
        exact (mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ hs0)
      have hG0_zero : G_lead 0 = 0 :=
        tendsto_nhds_unique (hGlead_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr' (hG_ev0.mono fun _ h ↦ h.symm))
      exact hGlead_0 hG0_zero
    obtain ⟨k, B, hB_an, hB0_ne, hTG_fac⟩ :=
      ((hTG_an0.sub (analyticAt_const (v := T_F 0))).exists_eventuallyEq_pow_smul_ne_zero_iff).mpr
        hTG_ne
    simp only [sub_zero, smul_eq_mul] at hTG_fac
    have hsq_tend : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow 2).continuousAt (x := (0 : ℝ)) |>.tendsto
    have hcmp : ∀ᶠ s in 𝓝 0, s ^ (2 * k) * B (s ^ 2) = s ^ (2 * m) * G_lead s := by
      filter_upwards [hsq_tend.eventually hTG_fac, hTG_sq_fac] with s h1 h2
      change T_G (s ^ 2) - T_F 0 = (s ^ 2) ^ k * B (s ^ 2) at h1
      rw [pow_mul, ← h1, h2]
    let sq : ℝ → ℝ := fun s ↦ s ^ 2
    have hB_sq_an : AnalyticAt ℝ (fun s ↦ B (s ^ 2)) 0 :=
      (by simpa [sq] using hB_an : AnalyticAt ℝ B (sq 0)).comp (analyticAt_id.pow 2)
    obtain ⟨h2k_eq, hB0_eq⟩ := unique_pow_mul_leading_zero
      hB_sq_an.continuousAt hGlead_an.continuousAt
      (by simpa using hB0_ne : B (0 ^ 2) ≠ 0) hGlead_0 hcmp
    have hk_eq : k = m := by omega
    subst k
    have he0 : e 0 = 0 := by rw [he_fac]; simp
    have hB0_rel : B 0 = (C 0) ^ m * A 0 := by
      simpa [G_lead, he0] using hB0_eq
    let a : ℝ := (1 : ℝ) / (m : ℝ)
    let ψ : ℝ → ℝ := fun u ↦ u * (A u / A 0) ^ a
    let φ_rhs : ℝ → ℝ := fun E ↦ C 0 * E * (B E / B 0) ^ a
    have hψ_an : AnalyticAt ℝ ψ 0 :=
      analyticAt_id.mul (analyticAt_rpow_div_zero hA_an hA0_ne a)
    have hφ_an : AnalyticAt ℝ φ_rhs 0 :=
      (analyticAt_const.mul analyticAt_id).mul (analyticAt_rpow_div_zero hB_an hB0_ne a)
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hφ0 : φ_rhs 0 = 0 := by simp [φ_rhs]
    have hdψ0 : HasDerivAt ψ 1 0 := by
      have h1 : HasDerivAt ψ (1 * (A 0 / A 0) ^ a + 0 * deriv (fun u ↦ (A u / A 0) ^ a) 0) 0 :=
        (hasDerivAt_id' (0 : ℝ)).mul
          (analyticAt_rpow_div_zero hA_an hA0_ne a).differentiableAt.hasDerivAt
      simpa [div_self hA0_ne] using h1
    have hdφ0 : HasDerivAt φ_rhs (C 0) 0 := by
      have hlin : HasDerivAt (fun E : ℝ ↦ C 0 * E) (C 0) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (C 0)
      have h1 : HasDerivAt φ_rhs
          (C 0 * (B 0 / B 0) ^ a + (C 0 * 0) * deriv (fun E ↦ (B E / B 0) ^ a) 0) 0 :=
        hlin.mul (analyticAt_rpow_div_zero hB_an hB0_ne a).differentiableAt.hasDerivAt
      simpa [div_self hB0_ne] using h1
    obtain ⟨ψ_inv, hψinv_an, hψinv0, hψ_right, _⟩ :=
      analyticAt_local_inv_zero hψ_an hψ0 (hdψ0.deriv.symm ▸ one_ne_zero)
    let α : ℝ → ℝ := fun E ↦ ψ_inv (φ_rhs E)
    have hα_an : AnalyticAt ℝ α 0 := (hφ0 ▸ hψinv_an).comp hφ_an
    have hα0 : α 0 = 0 := by simp [α, hφ0, hψinv0]
    have hα_tend : Tendsto α (𝓝 0) (𝓝 0) := by
      simpa [hα0] using hα_an.continuousAt.tendsto
    have hφ_tend : Tendsto φ_rhs (𝓝 0) (𝓝 0) := by
      simpa [hφ0] using hφ_an.continuousAt.tendsto
    have hdα0 : deriv α 0 = C 0 := by
      have hcomp : HasDerivAt (fun E ↦ ψ (α E)) (1 * deriv α 0) 0 := by
        have hdψ_α0 : HasDerivAt ψ 1 (α 0) := by simpa [hα0] using hdψ0
        simpa [Function.comp_def] using hdψ_α0.comp 0 hα_an.differentiableAt.hasDerivAt
      have heq_id : HasDerivAt (fun E ↦ ψ (α E)) (C 0) 0 :=
        hdφ0.congr_of_eventuallyEq (hφ_tend.eventually hψ_right)
      linarith [hcomp.unique heq_id]
    refine ⟨α, hα_an, hα0, by linarith, ?_⟩
    have hA_ratio_pos : ∀ᶠ u in 𝓝 0, 0 < A u / A 0 := by
      have hcont : ContinuousAt (fun u ↦ A u / A 0) 0 := hA_an.continuousAt.div_const _
      exact hcont.eventually (Ioi_mem_nhds (by simp [div_self hA0_ne]))
    have hB_ratio_pos : ∀ᶠ E in 𝓝 0, 0 < B E / B 0 := by
      have hcont : ContinuousAt (fun E ↦ B E / B 0) 0 := hB_an.continuousAt.div_const _
      exact hcont.eventually (Ioi_mem_nhds (by simp [div_self hB0_ne]))
    filter_upwards [hφ_tend.eventually hψ_right, hα_tend.eventually hA_ratio_pos,
      hB_ratio_pos, hα_tend.eventually hTF_fac, hTG_fac] with
      E hψα hApos hBpos hTF_α hTG_E
    have hpow_eq : (ψ (α E)) ^ m = (φ_rhs E) ^ m := congrArg (· ^ m) hψα
    have hlhs_pow : (ψ (α E)) ^ m = (α E) ^ m * (A (α E) / A 0) := by
      dsimp [ψ]; rw [mul_pow, ← Real.rpow_natCast ((A (α E) / A 0) ^ a) m,
        ← Real.rpow_mul hApos.le]
      dsimp [a]; rw [one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    have hrhs_pow : (φ_rhs E) ^ m = (C 0) ^ m * E ^ m * (B E / B 0) := by
      dsimp [φ_rhs]; rw [mul_pow, mul_pow, ← Real.rpow_natCast ((B E / B 0) ^ a) m,
        ← Real.rpow_mul hBpos.le]
      dsimp [a]; rw [one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    rw [hlhs_pow, hrhs_pow] at hpow_eq
    have hmul_A0 : (α E) ^ m * A (α E) = E ^ m * B E := by
      have h1 := congrArg (· * A 0) hpow_eq
      have hl : (α E) ^ m * (A (α E) / A 0) * A 0 = (α E) ^ m * A (α E) := by
        field_simp [hA0_ne]
      have hr : (C 0) ^ m * E ^ m * (B E / B 0) * A 0 = E ^ m * B E := by
        rw [hB0_rel]; field_simp [hC0.ne', hA0_ne]
      rw [hl, hr] at h1; exact h1
    change T_F (α E) - T_F 0 = (α E) ^ m * A (α E) at hTF_α
    change T_G E - T_F 0 = E ^ m * B E at hTG_E
    linarith

private lemma exists_radial_conjugacy_of_energy_reparam
    {f g F_inv G_inv α : ℝ → ℝ}
    (hf_an : AnalyticAt ℝ f 0)
    (hg_an : AnalyticAt ℝ g 0)
    (hFinv_an : AnalyticAt ℝ F_inv 0) (hFinv_0 : F_inv 0 = 0)
    (hFinv_right : ∀ᶠ E in 𝓝 0, rotationalEnergyPrimitive f (F_inv E) = E)
    (hGinv_an : AnalyticAt ℝ G_inv 0)
    (hGinv_left : ∀ᶠ z in 𝓝 0, G_inv (rotationalEnergyPrimitive g z) = z)
    (hα_an : AnalyticAt ℝ α 0) (hα0 : α 0 = 0) (hdα0 : 0 < deriv α 0)
    (hT_eq : ∀ᶠ E in 𝓝 0, Real.pi * deriv F_inv (α E) = Real.pi * deriv G_inv E) :
    AreLocallyAnalyticallyConjugateAt (rotationalVectorField g) (rotationalVectorField f)
      (0, 0) (0, 0) := by
  let F := rotationalEnergyPrimitive f
  let G := rotationalEnergyPrimitive g
  let R : ℝ → ℝ := fun r ↦ F_inv (α (G r))
  have hG_an : AnalyticAt ℝ G 0 := analyticAt_rotationalEnergyPrimitive hg_an
  have hF_an : AnalyticAt ℝ F 0 := analyticAt_rotationalEnergyPrimitive hf_an
  have hG0 : G 0 = 0 := rotationalEnergyPrimitive_zero g
  have hR_an : AnalyticAt ℝ R 0 := by
    have h1 : AnalyticAt ℝ (fun E ↦ F_inv (α E)) 0 := (hα0 ▸ hFinv_an).comp hα_an
    exact (hG0 ▸ h1).comp hG_an
  have hR0 : R 0 = 0 := by dsimp [R]; rw [hG0, hα0, hFinv_0]
  have hG_tend : Tendsto G (𝓝 0) (𝓝 0) := by simpa [hG0] using hG_an.continuousAt.tendsto
  have hα_tend : Tendsto α (𝓝 0) (𝓝 0) := by simpa [hα0] using hα_an.continuousAt.tendsto
  have hdFinv_eq : ∀ᶠ E in 𝓝 0, deriv F_inv (α E) = deriv G_inv E :=
    hT_eq.mono fun _ h ↦ mul_left_cancel₀ Real.pi_ne_zero h
  have hdR_eq : ∀ᶠ r in 𝓝 0, deriv R r = deriv α (G r) := by
    have hGleft_ev : (fun z ↦ G_inv (G z)) =ᶠ[𝓝 0] id := hGinv_left
    filter_upwards [hG_tend.eventually hdFinv_eq, hG_tend.eventually hα_an.eventually_analyticAt,
      hG_tend.eventually (hα_tend.eventually hFinv_an.eventually_analyticAt),
      hG_tend.eventually hGinv_an.eventually_analyticAt,
      hG_an.eventually_analyticAt, hGleft_ev.deriv] with r hdF hα_Gr hF_αGr hGinv_Gr hGr hGleft_d
    have hGr' : AnalyticAt ℝ G r := hGr
    have h1 : HasDerivAt (fun e ↦ F_inv (α e)) (deriv F_inv (α (G r)) * deriv α (G r)) (G r) :=
      (hF_αGr.differentiableAt.hasDerivAt).comp (G r) hα_Gr.differentiableAt.hasDerivAt
    have h2 : HasDerivAt R
        ((deriv F_inv (α (G r)) * deriv α (G r)) * deriv G r) r :=
      h1.comp r hGr'.differentiableAt.hasDerivAt
    have h3 : HasDerivAt (fun z ↦ G_inv (G z)) (deriv G_inv (G r) * deriv G r) r :=
      hGinv_Gr.differentiableAt.hasDerivAt.comp r hGr'.differentiableAt.hasDerivAt
    rw [h2.deriv, hdF]
    have hid_d : deriv (fun z ↦ G_inv (G z)) r = 1 := by
      rw [hGleft_d]; simp
    rw [h3.deriv] at hid_d
    linear_combination deriv α (G r) * hid_d
  have hdR0 : deriv R 0 = deriv α 0 := by simpa [hG0] using hdR_eq.self_of_nhds
  have hf_eq_g : ∀ᶠ r in 𝓝 0, f (R r) = g r := by
    have hFR_ev : (fun r ↦ F (R r)) =ᶠ[𝓝 0] fun r ↦ α (G r) :=
      hG_tend.eventually (hα_tend.eventually hFinv_right)
    have hR_tend : Tendsto R (𝓝 0) (𝓝 0) := by
      simpa [hR0] using hR_an.continuousAt.tendsto
    filter_upwards [hFR_ev.deriv, hdR_eq,
      hR_tend.eventually (eventually_hasDerivAt_rotationalEnergyPrimitive hf_an),
      eventually_hasDerivAt_rotationalEnergyPrimitive hg_an,
      hR_an.eventually_analyticAt, hG_an.eventually_analyticAt,
      hG_tend.eventually hα_an.eventually_analyticAt,
      hdR_eq.and
        ((hR_an.deriv.continuousAt).eventually (Ioi_mem_nhds (by linarith : 0 < deriv R 0)))]
      with r hFR_d hdR_r hdF_Rr hdG_r hRr hGr hαGr ⟨_, hdR_pos⟩
    have hdF_Rr' : HasDerivAt F ((1 / 2 : ℝ) * f (R r)) (R r) := hdF_Rr
    have hdG_r' : HasDerivAt G ((1 / 2 : ℝ) * g r) r := hdG_r
    have hRr' : AnalyticAt ℝ R r := hRr
    have hlhs : HasDerivAt (fun z ↦ F (R z)) (((1 / 2 : ℝ) * f (R r)) * deriv R r) r :=
      hdF_Rr'.comp r hRr'.differentiableAt.hasDerivAt
    have hrhs : HasDerivAt (fun z ↦ α (G z)) (deriv α (G r) * ((1 / 2 : ℝ) * g r)) r :=
      hαGr.differentiableAt.hasDerivAt.comp r hdG_r'
    have heq := hlhs.deriv.symm.trans (hFR_d.trans hrhs.deriv)
    rw [hdR_r] at heq
    rw [hdR_r] at hdR_pos
    have hne : (1 / 2 : ℝ) * deriv α (G r) ≠ 0 := by positivity
    exact mul_left_cancel₀ hne (by linear_combination heq)
  let β : ℝ → ℝ := dslope R 0
  have hβ_an : AnalyticAt ℝ β 0 := analyticAt_dslope_zero hR_an
  have hβ0 : 0 < β 0 := by dsimp [β]; rw [dslope_same, hdR0]; exact hdα0
  have hR_fac : ∀ r : ℝ, R r = r * β r := fun r ↦ by
    by_cases hr0 : r = 0
    · subst hr0; simp [hR0]
    · dsimp [β]; rw [dslope_of_ne _ hr0, slope_def_field, sub_zero, hR0, sub_zero]
      field_simp [hr0]
  let ρ : ℝ → ℝ := fun r ↦ Real.sqrt (β r)
  have hρ_an : AnalyticAt ℝ ρ 0 := analyticAt_sqrt_pos_zero hβ_an hβ0
  have hρ0 : 0 < ρ 0 := Real.sqrt_pos.mpr hβ0
  let Φ_rad : ℝ × ℝ → ℝ × ℝ := fun q ↦ ρ (q.1 ^ 2 + q.2 ^ 2) • q
  let sq2 : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 2 + q.2 ^ 2
  have hsq_an : AnalyticAt ℝ sq2 (0, 0) :=
    (analyticAt_fst.pow 2).add (analyticAt_snd.pow 2)
  have hρ_at0 : AnalyticAt ℝ ρ (sq2 (0, 0)) := by simpa [sq2] using hρ_an
  have hρq_an0 : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ ρ (q.1 ^ 2 + q.2 ^ 2)) (0, 0) :=
    hρ_at0.comp hsq_an
  have hΦ_an0 : AnalyticAt ℝ Φ_rad (0, 0) :=
    (hρq_an0.mul analyticAt_fst).prod (hρq_an0.mul analyticAt_snd)
  have hΦ0 : Φ_rad (0, 0) = (0, 0) := by simp [Φ_rad]
  let L₁ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (ρ 0) hρ0.ne')
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := L₁.prodCongr L₁
  have hL : fderiv ℝ Φ_rad (0, 0) = L.toContinuousLinearMap := by
    have hρq_d :
        HasFDerivAt (fun q : ℝ × ℝ ↦ ρ (q.1 ^ 2 + q.2 ^ 2)) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
      have hsq_d :
          HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
        have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
          simpa using ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).pow 2
        have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
          simpa using ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).pow 2
        exact (h1.add h2).congr_fderiv (by apply ContinuousLinearMap.ext; intro v; simp)
      have hρ_hd0 :
          HasDerivAt ρ (deriv ρ (((0, 0) : ℝ × ℝ).1 ^ 2 + ((0, 0) : ℝ × ℝ).2 ^ 2))
            (((0, 0) : ℝ × ℝ).1 ^ 2 + ((0, 0) : ℝ × ℝ).2 ^ 2) := by
        simpa using hρ_an.differentiableAt.hasDerivAt
      have hcomp0 := hρ_hd0.comp_hasFDerivAt (0, 0) hsq_d
      rw [smul_zero] at hcomp0
      exact hcomp0
    have hd1 : HasFDerivAt (fun q : ℝ × ℝ ↦ ρ (q.1 ^ 2 + q.2 ^ 2) * q.1)
        (ρ 0 • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      (hρq_d.mul ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0)))).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro v; simp)
    have hd2 : HasFDerivAt (fun q : ℝ × ℝ ↦ ρ (q.1 ^ 2 + q.2 ^ 2) * q.2)
        (ρ 0 • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      (hρq_d.mul ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0)))).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro v; simp)
    have hprod : fderiv ℝ Φ_rad (0, 0) =
        (ρ 0 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ρ 0 • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      (hd1.prodMk hd2).fderiv
    rw [hprod]
    apply ContinuousLinearMap.ext; intro v; ext <;> simp [L, L₁, smul_eq_mul, mul_comm]
  have hΦ_tend : Tendsto Φ_rad (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa [hΦ0] using hΦ_an0.continuousAt.tendsto
  have hnhds_good : {q : ℝ × ℝ |
      AnalyticAt ℝ (fun r ↦ ρ (r.1 ^ 2 + r.2 ^ 2)) q ∧
      AnalyticAt ℝ β (q.1 ^ 2 + q.2 ^ 2) ∧
      0 < β (q.1 ^ 2 + q.2 ^ 2) ∧
      f (R (q.1 ^ 2 + q.2 ^ 2)) = g (q.1 ^ 2 + q.2 ^ 2) ∧
      AnalyticAt ℝ (rotationalVectorField g) q ∧
      AnalyticAt ℝ (rotationalVectorField f) (Φ_rad q)} ∈ 𝓝 ((0, 0) : ℝ × ℝ) := by
    have hsq_tend : Tendsto (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) (𝓝 (0, 0)) (𝓝 0) := by
      convert hsq_an.continuousAt.tendsto using 2; norm_num
    exact Filter.inter_mem hρq_an0.eventually_analyticAt
      (Filter.inter_mem (hsq_tend.eventually hβ_an.eventually_analyticAt)
        (Filter.inter_mem (hsq_tend.eventually (hβ_an.continuousAt.eventually (Ioi_mem_nhds hβ0)))
          (Filter.inter_mem (hsq_tend.eventually hf_eq_g)
            (Filter.inter_mem (analyticAt_rotationalVectorField_zero hg_an).eventually_analyticAt
              (hΦ_tend.eventually
                (analyticAt_rotationalVectorField_zero hf_an).eventually_analyticAt)))))
  obtain ⟨Φ, hΦ_coe, h0_Φsrc, hΦ_sub, hΦ_an, hΦ_symm_an⟩ :=
    hΦ_an0.exists_openPartialHomeomorph hL hnhds_good
  refine ⟨Φ, h0_Φsrc, by rw [hΦ_coe, hΦ0],
    isAnalyticDiffeomorph_iff.mpr ⟨hΦ_coe ▸ hΦ_an, hΦ_symm_an⟩,
    fun q hq ↦ (hΦ_sub hq).2.2.2.2.1,
    fun p hp ↦ ?_,
    fun q hq ↦ ?_⟩
  · have hq := Φ.map_target hp
    have hfp := (hΦ_sub hq).2.2.2.2.2
    rw [← hΦ_coe, Φ.right_inv hp] at hfp
    exact hfp
  obtain ⟨hρq_an, hβr_an, hβq_pos, hfg_q, _, _⟩ := hΦ_sub hq
  set r : ℝ := q.1 ^ 2 + q.2 ^ 2
  have hsq_d : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
      ((2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2)
        ((2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
      simpa using ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q)).pow 2
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2)
        ((2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
      simpa using ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q)).pow 2
    exact h1.add h2
  have hd_prod : HasFDerivAt Φ_rad
      (((fderiv ℝ (fun p : ℝ × ℝ ↦ ρ (p.1 ^ 2 + p.2 ^ 2)) q).smulRight q) +
        ρ r • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := by
    have hd1 : HasFDerivAt (fun p : ℝ × ℝ ↦ ρ (p.1 ^ 2 + p.2 ^ 2) * p.1)
        (q.1 • fderiv ℝ (fun p : ℝ × ℝ ↦ ρ (p.1 ^ 2 + p.2 ^ 2)) q +
          ρ r • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      (hρq_an.differentiableAt.hasFDerivAt.mul
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q))).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro v; simp [r, smul_eq_mul]; ring)
    have hd2 : HasFDerivAt (fun p : ℝ × ℝ ↦ ρ (p.1 ^ 2 + p.2 ^ 2) * p.2)
        (q.2 • fderiv ℝ (fun p : ℝ × ℝ ↦ ρ (p.1 ^ 2 + p.2 ^ 2)) q +
          ρ r • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      (hρq_an.differentiableAt.hasFDerivAt.mul
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q))).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro v; simp [r, smul_eq_mul]; ring)
    exact (hd1.prodMk hd2).congr_fderiv
      (by apply ContinuousLinearMap.ext; intro v; ext <;> simp [smul_eq_mul, mul_comm])
  have hdΦ_q : HasFDerivAt Φ
      (((fderiv ℝ (fun p : ℝ × ℝ ↦ ρ (p.1 ^ 2 + p.2 ^ 2)) q).smulRight q) +
        ρ r • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
    hd_prod.congr_of_eventuallyEq
      (eventually_of_mem (Φ.open_source.mem_nhds hq) fun p _ ↦ hΦ_coe ▸ rfl)
  have hΦ_sq : (Φ_rad q).1 ^ 2 + (Φ_rad q).2 ^ 2 = R r := by
    dsimp [Φ_rad, ρ, r]
    calc (Real.sqrt (β (q.1 ^ 2 + q.2 ^ 2)) * q.1) ^ 2 +
          (Real.sqrt (β (q.1 ^ 2 + q.2 ^ 2)) * q.2) ^ 2
        = (Real.sqrt (β (q.1 ^ 2 + q.2 ^ 2))) ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by ring
      _ = β (q.1 ^ 2 + q.2 ^ 2) * (q.1 ^ 2 + q.2 ^ 2) := by rw [Real.sq_sqrt hβq_pos.le]
      _ = R (q.1 ^ 2 + q.2 ^ 2) := by rw [hR_fac]; ring
  have horth :
      fderiv ℝ (fun p : ℝ × ℝ ↦ ρ (p.1 ^ 2 + p.2 ^ 2)) q
        (rotationalVectorField g q) = 0 := by
    have hρ_d :
        HasDerivAt (fun x : ℝ ↦ Real.sqrt (β x)) ((1 / (2 * Real.sqrt (β r))) * deriv β r) r :=
      (Real.hasDerivAt_sqrt hβq_pos.ne').comp r hβr_an.differentiableAt.hasDerivAt
    have hcomp_d : HasFDerivAt (fun p : ℝ × ℝ ↦ ρ (p.1 ^ 2 + p.2 ^ 2))
        (((1 / (2 * Real.sqrt (β r))) * deriv β r) •
          ((2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      HasDerivAt.comp_hasFDerivAt
        (h₂ := fun x : ℝ ↦ Real.sqrt (β x)) (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
        q hρ_d hsq_d
    rw [hcomp_d.fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul, rotationalVectorField_apply]
    change ((1 / (2 * Real.sqrt (β r))) * deriv β r) *
      (2 * q.1 * (g r * q.2) + 2 * q.2 * (-g r * q.1)) = 0
    ring
  rw [hdΦ_q.fderiv, hΦ_coe]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, horth,
    zero_smul, zero_add, smul_apply, ContinuousLinearMap.id_apply]
  rw [rotationalVectorField_apply, rotationalVectorField_apply, hΦ_sq, hfg_q]
  dsimp [Φ_rad, r]
  ext <;> ring

end AnalyticEnergyMatching

/-! ### 4. Main Theorem (Theorem 1.1) and Reversible Corollary (Corollary 2.1) -/

section MainTheoremAndCorollary

/-- **Theorem 1.1**: let `Ω ⊆ ℝ²` be an open
subset with `(0, 0) ∈ Ω` and suppose `X ∈ C^ω(Ω, ℝ²)` has a non-degenerate center at `(0, 0)`.
Then there exists an even univariate function `V : ℝ → ℝ` real-analytic at `0` with `V 0 = 0`,
`deriv V 0 = 0`, and `0 < deriv (deriv V) 0 = iteratedDeriv 2 V 0` such that `(X, (0, 0))` is
locally real-analytically conjugate to the Newtonian potential vector field
`potentialVectorField V (x, y) = (y, -deriv V x)`. -/
theorem theorem_1_1_analytic_conjugation_to_potential {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (h0 : (0, 0) ∈ Ω) (hX : AnalyticOnNhd ℝ X Ω)
    (hc : IsNonDegeneratePlanarCenter X Ω (0, 0)) :
    ∃ V : ℝ → ℝ,
      AnalyticAt ℝ V 0 ∧
      Function.Even V ∧
      V 0 = 0 ∧
      deriv V 0 = 0 ∧
      0 < deriv (deriv V) 0 ∧
      0 < iteratedDeriv 2 V 0 ∧
      AreLocallyAnalyticallyConjugateAt X (potentialVectorField V) (0, 0) (0, 0) := by
  obtain ⟨f, hf_an, hf0, _, hconj_Xf⟩ := lemma_2_1_rotational_normal_form hΩ h0 hX hc
  obtain ⟨E₁, hE₁, F_inv, V, _, Ω_Y, U_Y, hFinv_an, hFinv_0, hFinv_right, hT_an, _, _, _,
    hV_an, hV_even, hV0, hdV0, hddV0, hitV0, hΩ_Y, h0_ΩY, hU_Y, hU_sub, h0_UY,
    hY_an, hY_center, hY_per, _⟩ :=
    exists_potential_with_rotational_period hf_an hf0
  obtain ⟨g, hg_an, hg0, _, hconj_Yg⟩ := lemma_2_1_rotational_normal_form hΩ_Y h0_ΩY hY_an hY_center
  obtain ⟨E₂, hE₂, r₀, hr₀, G_inv, hGinv_an, hGinv_0, hGinv_right, hGinv_left, _, _, _, _, _, _,
    hrot_g_per⟩ :=
    exists_analytic_energyPeriod_rotational hg_an hg0
  let T_F : ℝ → ℝ := fun E ↦ Real.pi * deriv F_inv E
  let T_G : ℝ → ℝ := fun E ↦ Real.pi * deriv G_inv E
  have hTF_an0 : AnalyticAt ℝ T_F 0 := by dsimp [T_F]; exact hT_an 0 ⟨by linarith, hE₁⟩
  have hTG_an0 : AnalyticAt ℝ T_G 0 := by
    dsimp [T_G]; exact analyticAt_const.mul (hGinv_an 0 ⟨by linarith, hE₂⟩).deriv
  obtain ⟨φ, h0_φsrc, hφ0, hφ_diffeo, _, _, hφ_conj⟩ :=
    areLocallyAnalyticallyConjugateAt_iff.mp hconj_Yg
  obtain ⟨e, C, he_an, hC_an, hC0, he_fac, hT_pull⟩ :=
    exists_energy_pullback_order_two hg_an hg0 hE₂ hGinv_an hGinv_0 hGinv_right
      hTF_an0 hTG_an0 hV_an hV0 hdV0 hddV0 hΩ_Y hU_Y hU_sub h0_UY hY_an hY_per
      h0_φsrc hφ0 hφ_diffeo hφ_conj hrot_g_per
  obtain ⟨α, hα_an, hα0, hdα0, hT_reparam⟩ :=
    exists_energy_reparam_period_eq hTF_an0 hTG_an0 he_an hC_an hC0 he_fac hT_pull
  have hconj_gf : AreLocallyAnalyticallyConjugateAt (rotationalVectorField g)
      (rotationalVectorField f) (0, 0) (0, 0) :=
    exists_radial_conjugacy_of_energy_reparam hf_an hg_an
      (hFinv_an 0 ⟨by linarith, hE₁⟩) hFinv_0
      (eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, hE₁⟩) hFinv_right)
      (hGinv_an 0 ⟨by linarith, hE₂⟩)
      (eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by nlinarith [sq_pos_of_pos hr₀], sq_pos_of_pos hr₀⟩)
        hGinv_left)
      hα_an hα0 hdα0 hT_reparam
  exact ⟨V, hV_an, hV_even, hV0, hdV0, hddV0, hitV0,
    (hconj_Xf.trans hconj_gf.symm).trans hconj_Yg.symm⟩

/-- Explicit open-neighborhood conjugacy formulation of **Theorem 1.1**: there exist an even
real-analytic potential `V` at `0` with `V 0 = deriv V 0 = 0`,
`0 < iteratedDeriv 2 V 0`, and open neighborhoods `U_X ⊆ Ω` and `U_Y` of `(0, 0)` on which `X` and
`potentialVectorField V` are real-analytically conjugate (`AreAnalyticallyConjugateOn`). -/
theorem theorem_1_1_analytic_conjugation_on_nhd {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (h0 : (0, 0) ∈ Ω) (hX : AnalyticOnNhd ℝ X Ω)
    (hc : IsNonDegeneratePlanarCenter X Ω (0, 0)) :
    ∃ (V : ℝ → ℝ) (U_X U_Y : Set (ℝ × ℝ)),
      AnalyticAt ℝ V 0 ∧
      Function.Even V ∧
      V 0 = 0 ∧
      deriv V 0 = 0 ∧
      0 < deriv (deriv V) 0 ∧
      0 < iteratedDeriv 2 V 0 ∧
      IsOpen U_X ∧ U_X ⊆ Ω ∧ (0, 0) ∈ U_X ∧
      IsOpen U_Y ∧ (0, 0) ∈ U_Y ∧
      AreAnalyticallyConjugateOn X (potentialVectorField V) U_X U_Y := by
  obtain ⟨V, hV_an, hV_even, hV0, hdV0, hddV0, hitV0, hconj⟩ :=
    theorem_1_1_analytic_conjugation_to_potential hΩ h0 hX hc
  obtain ⟨Φ, h0_src, hΦ0, hΦ_diffeo, _, hY_an, hΦ_conj⟩ :=
    areLocallyAnalyticallyConjugateAt_iff.mp hconj
  let Φ_Ω := Φ.restrOpen Ω hΩ
  have h0_ΦΩ : ((0, 0) : ℝ × ℝ) ∈ Φ_Ω.source := ⟨h0_src, h0⟩
  have hΦΩ_diffeo : IsAnalyticDiffeomorph Φ_Ω := hΦ_diffeo.restrOpen Ω hΩ
  refine ⟨V, Φ_Ω.source, Φ_Ω.target, hV_an, hV_even, hV0, hdV0, hddV0, hitV0,
    Φ_Ω.open_source, fun _ h ↦ h.2, h0_ΦΩ,
    Φ_Ω.open_target, by simpa [Φ_Ω, hΦ0] using Φ_Ω.map_source h0_ΦΩ,
    Φ_Ω.open_source, Φ_Ω.open_target, hX.mono fun _ h ↦ h.2,
    hY_an.mono (fun _ hw ↦ by
      have hsrc := Φ_Ω.map_target hw
      rw [OpenPartialHomeomorph.restrOpen_source] at hsrc
      rw [← Φ_Ω.right_inv hw]; exact Φ.map_source hsrc.1),
    Φ_Ω, rfl, rfl, hΦΩ_diffeo, fun r hr ↦ ?_⟩
  have hd : HasFDerivAt Φ_Ω (fderiv ℝ Φ r) r :=
    ((hΦ_diffeo.1 r hr.1).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
      (eventually_of_mem ((Φ.open_source.inter hΩ).mem_nhds hr) fun _ _ ↦ rfl)
  rw [hd.fderiv]; exact hΦ_conj r hr.1

/-- **Corollary 2.1 (General linear involution)**: if `Ω ⊆ ℝ²` is open with `(0, 0) ∈ Ω`,
`X ∈ C^ω(Ω, ℝ²)` satisfies `X (0, 0) = (0, 0)` and `planarJacobianDet X (0, 0) > 0`, and `X` is
`R`-reversible on `Ω` for a linear involution `R` (`R² = I`, `R ≠ ±I`), then `(X, (0, 0))` is
locally real-analytically conjugate to a Newtonian potential system `potentialVectorField V`. -/
theorem corollary_2_1_general_involution_conjugation_to_potential
    {R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)} {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (h0 : (0, 0) ∈ Ω) (hX : AnalyticOnNhd ℝ X Ω)
    (hX0 : X (0, 0) = (0, 0)) (hdet : 0 < planarJacobianDet X (0, 0))
    (hR : IsLinearInvolution R) (hrev : IsReversibleOn R X Ω) :
    ∃ V : ℝ → ℝ,
      AnalyticAt ℝ V 0 ∧
      Function.Even V ∧
      V 0 = 0 ∧
      deriv V 0 = 0 ∧
      0 < deriv (deriv V) 0 ∧
      0 < iteratedDeriv 2 V 0 ∧
      AreLocallyAnalyticallyConjugateAt X (potentialVectorField V) (0, 0) (0, 0) :=
  theorem_1_1_analytic_conjugation_to_potential hΩ h0 hX
    (isNonDegeneratePlanarCenter_of_analyticOnNhd_isReversibleOn hΩ h0 hX hX0 hdet hR hrev)

/-- **Corollary 2.1 (Section 2.1)**: if `Ω ⊆ ℝ²` is open with `(0, 0) ∈ Ω`, `X ∈ C^ω(Ω, ℝ²)`
satisfies `X (0, 0) = (0, 0)` and `planarJacobianDet X (0, 0) > 0`, and `X` is reversible with
respect to `planarFlipY (u, v) = (u, -v)` on `Ω`, then `(X, (0, 0))` is locally
real-analytically conjugate to a Newtonian potential system `potentialVectorField V`. -/
theorem corollary_2_1_reversible_conjugation_to_potential
    {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (h0 : (0, 0) ∈ Ω) (hX : AnalyticOnNhd ℝ X Ω)
    (hX0 : X (0, 0) = (0, 0)) (hdet : 0 < planarJacobianDet X (0, 0))
    (hrev : IsReversibleOn planarFlipY X Ω) :
    ∃ V : ℝ → ℝ,
      AnalyticAt ℝ V 0 ∧
      Function.Even V ∧
      V 0 = 0 ∧
      deriv V 0 = 0 ∧
      0 < deriv (deriv V) 0 ∧
      0 < iteratedDeriv 2 V 0 ∧
      AreLocallyAnalyticallyConjugateAt X (potentialVectorField V) (0, 0) (0, 0) :=
  corollary_2_1_general_involution_conjugation_to_potential hΩ h0 hX hX0 hdet
    isLinearInvolution_planarFlipY hrev

/-- **Concrete instantiation witness**: the non-Hamiltonian `planarFlipY`-reversible polynomial
vector field `nonHamiltonianReversibleField (x, y) = (y * (1 + x), -x)` is locally
real-analytically conjugate around `(0, 0)` to an even Newtonian potential system
`potentialVectorField V`. -/
theorem corollary_2_1_nonHamiltonianReversibleField :
    ∃ V : ℝ → ℝ,
      AnalyticAt ℝ V 0 ∧
      Function.Even V ∧
      V 0 = 0 ∧
      deriv V 0 = 0 ∧
      0 < deriv (deriv V) 0 ∧
      0 < iteratedDeriv 2 V 0 ∧
      AreLocallyAnalyticallyConjugateAt nonHamiltonianReversibleField
        (potentialVectorField V) (0, 0) (0, 0) := by
  have hX_an : AnalyticOnNhd ℝ nonHamiltonianReversibleField Set.univ := fun _ _ ↦ by
    rw [show nonHamiltonianReversibleField = fun q : ℝ × ℝ ↦ (q.2 * (1 + q.1), -q.1) from
      funext nonHamiltonianReversibleField_def]
    exact (analyticAt_snd.mul (analyticAt_const.add analyticAt_fst)).prod analyticAt_fst.neg
  exact corollary_2_1_reversible_conjugation_to_potential (Ω := Set.univ) isOpen_univ (mem_univ _)
    hX_an (by simp)
    (by rw [planarJacobianDet_nonHamiltonianReversibleField_zero]; norm_num)
    isReversibleOn_nonHamiltonianReversibleField

end MainTheoremAndCorollary

end Papers.arxiv_2404_02036
