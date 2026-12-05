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

public import Papers.arxiv_2402_11116.LiePoissonBracket

import PaperLib.Geometry.GeometricStructures.AffineStructures
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Gibbs–Euler Hamiltonian and Ideal PDEs

This module formalizes the Gibbs–Euler Hamiltonian system and its ideal two-phase PDEs from
Section 2.2 (`\label{ssec:SIPbkt}`, lines 518–551) of `arXiv:2402.11116v1` under standard Lean
axioms:

1. **Gibbs–Euler Hamiltonian and variational derivative** (`\eqref{Hamc}`, `\eqref{var1}`):
   `geHamiltonian`, `geHamiltonianDeriv` returning `(v, g, μ, T)`, regularity lemmas, and
   `hasVariationalDerivOn_geHamiltonian`.
2. **Gibbs–Duhem cancellation and ideal GE PDEs** (`\eqref{fH}`, `\eqref{pvt}`–`\eqref{pst}`):
   `gibbsDuhem_grad_eq`, weak and smooth-boundary bracket evolution (`ge_evolution_weak_eq`,
   `ge_evolution_weak_iff`, `ge_evolution_eq_of_isCompactSmoothDomain`), momentum equation
   `geHamiltonianField_momentum_eq`, velocity equation `ge_velocity_eq`, and advection equations
   `geHamiltonianField_density_eq`, `geHamiltonianField_conc_eq`, `geHamiltonianField_entropy_eq`.

## Main declarations

- `Papers.arxiv_2402_11116.isOpen_posFst`,
  `Papers.arxiv_2402_11116.hasDerivAt_integral_sub_of_compact_support`
- `Papers.arxiv_2402_11116.geHamiltonian`, `Papers.arxiv_2402_11116.geHamiltonianDeriv`,
  `Papers.arxiv_2402_11116.hasVariationalDerivOn_geHamiltonian`
- `Papers.arxiv_2402_11116.gibbsDuhem_grad_eq`,
  `Papers.arxiv_2402_11116.ge_evolution_weak_eq`,
  `Papers.arxiv_2402_11116.ge_evolution_weak_iff`,
  `Papers.arxiv_2402_11116.ge_velocity_eq`

## Source correspondence

- `main.tex` (`arXiv:2402.11116v1`), `\label{ssec:SIPbkt}`:
  - `\label{fH}`,
    `\label{pst}` (lines 518–551).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_11116

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

/-! ### 1. Gibbs–Euler Hamiltonian and Variational Derivative -/

/-- Open half-space `{q : ℝ × ℝ × ℝ | 0 < q.1}` of positive mass densities. -/
theorem isOpen_posFst : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.1} :=
  isOpen_Ioi.preimage continuous_fst

private lemma hasFDerivAt_div_fn {f g : Space3 → ℝ} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y)
      ((g x)⁻¹ • fderiv ℝ f x - (f x / g x ^ 2) • fderiv ℝ g x) x := by
  have hinv := (hasDerivAt_inv hg0).comp_hasFDerivAt x hg.hasFDerivAt
  have hm := hf.hasFDerivAt.mul hinv
  have hfn : f * (fun y : ℝ ↦ y⁻¹) ∘ g = fun y ↦ f y / g y := by
    ext y; simp [div_eq_mul_inv]
  rw [hfn] at hm
  refine hm.congr_fderiv ?_
  ext w
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  ring

private lemma differentiableAt_div_fn {f g : Space3 → ℝ} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f y / g y) x :=
  (hasFDerivAt_div_fn hf hg hg0).differentiableAt

private lemma tempFromU_eq_fderiv {u : ℝ → ℝ → ℝ → ℝ} {ρ s c : ℝ} (hρ : ρ ≠ 0)
    (hu : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (ρ, s, c)) :
    tempFromU u ρ s c = fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (ρ, s, c) (0, 1, 0) := by
  simpa using (fderiv_internalEnergy_apply hρ hu (0, 1, 0)).symm

private lemma pressFromU_eq_fderiv {u : ℝ → ℝ → ℝ → ℝ} {ρ s c : ℝ} (hρ : ρ ≠ 0)
    (hu : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (ρ, s, c)) :
    pressFromU u ρ s c =
      ρ ^ 2 * fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (ρ, s, c) (1, 0, 0) := by
  have h := fderiv_internalEnergy_apply hρ hu (1, 0, 0)
  simp only [mul_one, mul_zero, add_zero] at h
  rw [h]
  field_simp [hρ]

private lemma chemPotFromU_eq_fderiv {u : ℝ → ℝ → ℝ → ℝ} {ρ s c : ℝ} (hρ : ρ ≠ 0)
    (hu : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (ρ, s, c)) :
    chemPotFromU u ρ s c =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (ρ, s, c) (0, 0, 1) := by
  simpa using (fderiv_internalEnergy_apply hρ hu (0, 0, 1)).symm

private lemma continuousOn_thermo_of_contDiffOn {u : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1}) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ tempFromU u q.1 q.2.1 q.2.2) {q | 0 < q.1} ∧
      ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ pressFromU u q.1 q.2.1 q.2.2) {q | 0 < q.1} ∧
      ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ chemPotFromU u q.1 q.2.1 q.2.2) {q | 0 < q.1} := by
  let S : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1}
  have hfd : ContinuousOn (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2)) S :=
    hu.continuousOn_fderiv_of_isOpen isOpen_posFst le_rfl
  have hdiff : ∀ q ∈ S, DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) q :=
    fun q hq ↦ (hu.contDiffAt (isOpen_posFst.mem_nhds hq)).differentiableAt one_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · refine (hfd.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ), (0 : ℝ))))).congr
      fun q hq ↦ ?_
    exact tempFromU_eq_fderiv (Set.mem_ofPred_eq.mp hq).ne' (hdiff q hq)
  · refine ((continuousOn_fst.pow 2).mul
      (hfd.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ), (0 : ℝ)))))).congr
      fun q hq ↦ ?_
    exact pressFromU_eq_fderiv (Set.mem_ofPred_eq.mp hq).ne' (hdiff q hq)
  · refine (hfd.clm_apply (continuousOn_const (c := ((0 : ℝ), (0 : ℝ), (1 : ℝ))))).congr
      fun q hq ↦ ?_
    exact chemPotFromU_eq_fderiv (Set.mem_ofPred_eq.mp hq).ne' (hdiff q hq)

private lemma contDiffOn_thermo_of_contDiffOn {u : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1}) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ tempFromU u q.1 q.2.1 q.2.2) {q | 0 < q.1} ∧
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ pressFromU u q.1 q.2.1 q.2.2) {q | 0 < q.1} ∧
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ chemPotFromU u q.1 q.2.1 q.2.2) {q | 0 < q.1} := by
  let S : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1}
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2)) S :=
    hu.fderiv_of_isOpen isOpen_posFst (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hdiff : ∀ q ∈ S, DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) q :=
    fun q hq ↦ (hu.contDiffAt (isOpen_posFst.mem_nhds hq)).differentiableAt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · refine (hfd.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ), (0 : ℝ))))).congr
      fun q hq ↦ ?_
    exact tempFromU_eq_fderiv (Set.mem_ofPred_eq.mp hq).ne' (hdiff q hq)
  · refine ((contDiffOn_fst.pow 2).mul
      (hfd.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ), (0 : ℝ)))))).congr
      fun q hq ↦ ?_
    exact pressFromU_eq_fderiv (Set.mem_ofPred_eq.mp hq).ne' (hdiff q hq)
  · refine (hfd.clm_apply (contDiffOn_const (c := ((0 : ℝ), (0 : ℝ), (1 : ℝ))))).congr
      fun q hq ↦ ?_
    exact chemPotFromU_eq_fderiv (Set.mem_ofPred_eq.mp hq).ne' (hdiff q hq)

/-- Differentiation under the integral sign on an open set `Ω` for compactly supported variations
supported inside a compact subset `K ⊆ Ω`. -/
theorem hasDerivAt_integral_sub_of_compact_support {Ω K : Set Space3} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hK_closed : IsClosed K) (hK_sub : K ⊆ Ω)
    {Φ Φ' : ℝ → Space3 → ℝ}
    (h_int0 : IntegrableOn (Φ 0) Ω volume)
    (h_supp : ∀ ε : ℝ, ∀ x ∈ Ω \ K, Φ ε x = Φ 0 x)
    (h_supp' : ∀ x ∈ Ω \ K, Φ' 0 x = 0)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (h_cont : ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ContinuousOn (Φ ε) Ω)
    (h_cont' : ContinuousOn (fun p : ℝ × Space3 ↦ Φ' p.1 p.2) (Metric.closedBall 0 (ε₀ / 2) ×ˢ K))
    (h_deriv : ∀ x ∈ K, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, HasDerivAt (fun t ↦ Φ t x) (Φ' ε x) ε) :
    HasDerivAt (fun ε ↦ ∫ x in Ω, Φ ε x) (∫ x in Ω, Φ' 0 x) 0 := by
  by_cases hKne : K.Nonempty
  · let F : ℝ → Space3 → ℝ := fun ε x ↦ Φ ε x - Φ 0 x
    have hF_int_K : ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, IntegrableOn (F ε) K volume := fun ε hε ↦
      (((h_cont ε hε).sub (h_cont 0 (Metric.mem_ball_self hε₀))).mono hK_sub).integrableOn_compact
        hK
    have hF_zero_diff : ∀ ε : ℝ, ∀ x ∈ Ω \ K, F ε x = 0 := fun ε x hx ↦
      sub_eq_zero.mpr (h_supp ε x hx)
    have hF_int_diff : ∀ ε : ℝ, IntegrableOn (F ε) (Ω \ K) volume := fun ε ↦
      integrableOn_zero.congr_fun (fun x hx ↦ (hF_zero_diff ε x hx).symm)
        (hΩ.measurableSet.diff hK_closed.measurableSet)
    have hΩ_split : K ∪ (Ω \ K) = Ω := Set.union_sdiff_cancel hK_sub
    have hF_int_Ω : ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, IntegrableOn (F ε) Ω volume := fun ε hε ↦ by
      rw [← hΩ_split]
      exact (hF_int_K ε hε).union (hF_int_diff ε)
    have hInt_eq : ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        ∫ x in Ω, Φ ε x = (∫ x in Ω, Φ 0 x) + ∫ x in K, F ε x := fun ε hε ↦ by
      have h1 : ∫ x in Ω, Φ ε x = ∫ x in Ω, (Φ 0 x + F ε x) :=
        setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by simp [F]
      have h2 : ∫ x in Ω, F ε x = ∫ x in K, F ε x := by
        calc ∫ x in Ω, F ε x = ∫ x in K ∪ (Ω \ K), F ε x := by rw [hΩ_split]
          _ = (∫ x in K, F ε x) + ∫ x in Ω \ K, F ε x :=
            setIntegral_union disjoint_sdiff_self_right
              (hΩ.measurableSet.diff hK_closed.measurableSet) (hF_int_K ε hε) (hF_int_diff ε)
          _ = ∫ x in K, F ε x := by
            rw [setIntegral_congr_fun (hΩ.measurableSet.diff hK_closed.measurableSet)
              (hF_zero_diff ε), integral_zero, add_zero]
      rw [h1, integral_add h_int0 (hF_int_Ω ε hε), h2]
    have hcb : IsCompact (Metric.closedBall (0 : ℝ) (ε₀ / 2) ×ˢ K) :=
      (isCompact_closedBall (0 : ℝ) (ε₀ / 2)).prod hK
    obtain ⟨C, hC⟩ := hcb.bddAbove_image h_cont'.norm
    have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (F ε) (volume.restrict K) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hε₀)] with ε hε
      exact (hF_int_K ε (Metric.ball_subset_ball (by linarith) hε)).aestronglyMeasurable
    have hF0_int : Integrable (F 0) (volume.restrict K) :=
      hF_int_K 0 (Metric.mem_ball_self hε₀)
    have hF'_meas : AEStronglyMeasurable (Φ' 0) (volume.restrict K) := by
      have hc : ContinuousOn (Φ' 0) K := by
        have hcomp : ContinuousOn (fun x ↦ (fun p : ℝ × Space3 ↦ Φ' p.1 p.2) (0, x)) K :=
          h_cont'.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦
            ⟨Metric.mem_closedBall_self (by positivity), hx⟩
        simpa using hcomp
      exact hc.aestronglyMeasurable hK_closed.measurableSet
    have h_bound : ∀ᵐ x ∂(volume.restrict K), ∀ ε ∈ Metric.ball (0 : ℝ) (ε₀ / 2),
        ‖Φ' ε x‖ ≤ C := by
      filter_upwards [ae_restrict_mem hK_closed.measurableSet] with x hx ε hε
      exact hC (Set.mem_image_of_mem (fun p : ℝ × Space3 ↦ ‖Φ' p.1 p.2‖)
        (x := (ε, x)) (Set.mem_prod.mpr ⟨Metric.ball_subset_closedBall hε, hx⟩))
    have h_diffK : ∀ᵐ x ∂(volume.restrict K), ∀ ε ∈ Metric.ball (0 : ℝ) (ε₀ / 2),
        HasDerivAt (fun t ↦ F t x) (Φ' ε x) ε := by
      filter_upwards [ae_restrict_mem hK_closed.measurableSet] with x hx ε hε
      exact (h_deriv x hx ε (Metric.ball_subset_ball (by linarith) hε)).sub_const (Φ 0 x)
    have hda := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε₀)) hF_meas hF0_int hF'_meas
      h_bound (integrableOn_const hK.measure_lt_top.ne) h_diffK).2
    have hInt'_eq : ∫ x in K, Φ' 0 x = ∫ x in Ω, Φ' 0 x := by
      have hi1 : IntegrableOn (Φ' 0) K volume :=
        (h_cont'.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦
          ⟨Metric.mem_closedBall_self (by positivity), hx⟩).integrableOn_compact hK
      have hi2 : IntegrableOn (Φ' 0) (Ω \ K) volume :=
        integrableOn_zero.congr_fun (fun x hx ↦ (h_supp' x hx).symm)
          (hΩ.measurableSet.diff hK_closed.measurableSet)
      calc ∫ x in K, Φ' 0 x = (∫ x in K, Φ' 0 x) + ∫ x in Ω \ K, Φ' 0 x := by
            rw [setIntegral_congr_fun (hΩ.measurableSet.diff hK_closed.measurableSet) h_supp',
              integral_zero, add_zero]
        _ = ∫ x in K ∪ (Ω \ K), Φ' 0 x :=
            (setIntegral_union disjoint_sdiff_self_right
              (hΩ.measurableSet.diff hK_closed.measurableSet) hi1 hi2).symm
        _ = ∫ x in Ω, Φ' 0 x := by rw [hΩ_split]
    have hev : (fun ε ↦ ∫ x in Ω, Φ ε x) =ᶠ[𝓝 (0 : ℝ)]
        fun ε ↦ (∫ x in Ω, Φ 0 x) + ∫ x in K, F ε x := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₀] with ε hε using hInt_eq ε hε
    rw [← hInt'_eq]
    exact (hda.const_add (∫ x in Ω, Φ 0 x)).congr_of_eventuallyEq hev
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    have hconst : (fun ε ↦ ∫ x in Ω, Φ ε x) = fun _ ↦ ∫ x in Ω, Φ 0 x := by
      ext ε
      exact setIntegral_congr_fun hΩ.measurableSet fun x hx ↦
        h_supp ε x ⟨hx, Set.notMem_empty x⟩
    have hzero : ∫ x in Ω, Φ' 0 x = 0 := by
      rw [setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ h_supp' x ⟨hx, Set.notMem_empty x⟩,
        integral_zero]
    rw [hconst, hzero]
    exact hasDerivAt_const 0 _

/-- Total energy (Hamiltonian) functional `H[ψ] = ∫_Ω e(m, ρ, c̃, σ)` for the Gibbs–Euler
system. -/
def geHamiltonian (u : ℝ → ℝ → ℝ → ℝ) (Ω : Set Space3) (ψ : PhaseSpace) : ℝ :=
  ∫ x in Ω, energyDensity u (ψ.1 x) (ψ.2.1 x) (ψ.2.2.1 x) (ψ.2.2.2 x)

theorem geHamiltonian_def (u : ℝ → ℝ → ℝ → ℝ) (Ω : Set Space3) (ψ : PhaseSpace) :
    geHamiltonian u Ω ψ =
      ∫ x in Ω, energyDensity u (ψ.1 x) (ψ.2.1 x) (ψ.2.2.1 x) (ψ.2.2.2 x) := by rfl

/-- Variational derivative `δH / δψ = (v, g, μ, T)` of `geHamiltonian` with respect to
`(m, ρ, c̃, σ)`. -/
def geHamiltonianDeriv (u : ℝ → ℝ → ℝ → ℝ) (ψ : PhaseSpace) : PhaseSpace :=
  (fun x ↦ (1 / ψ.2.1 x) • ψ.1 x,
   fun x ↦ modifiedGibbs u ((1 / ψ.2.1 x) • ψ.1 x) (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x)
     (ψ.2.2.1 x / ψ.2.1 x),
   fun x ↦ chemPotFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x),
   fun x ↦ tempFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x))

theorem geHamiltonianDeriv_def (u : ℝ → ℝ → ℝ → ℝ) (ψ : PhaseSpace) :
    geHamiltonianDeriv u ψ =
      (fun x ↦ (1 / ψ.2.1 x) • ψ.1 x,
       fun x ↦ modifiedGibbs u ((1 / ψ.2.1 x) • ψ.1 x) (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x)
         (ψ.2.2.1 x / ψ.2.1 x),
       fun x ↦ chemPotFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x),
       fun x ↦ tempFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x)) := by rfl

@[simp, grind =]
theorem geHamiltonianDeriv_fst (u : ℝ → ℝ → ℝ → ℝ) (ψ : PhaseSpace) (x : Space3) :
    (geHamiltonianDeriv u ψ).1 x = (1 / ψ.2.1 x) • ψ.1 x := by rfl

@[simp, grind =]
theorem geHamiltonianDeriv_snd_fst (u : ℝ → ℝ → ℝ → ℝ) (ψ : PhaseSpace) (x : Space3) :
    (geHamiltonianDeriv u ψ).2.1 x =
      modifiedGibbs u ((1 / ψ.2.1 x) • ψ.1 x) (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x)
        (ψ.2.2.1 x / ψ.2.1 x) := by rfl

@[simp, grind =]
theorem geHamiltonianDeriv_snd_snd_fst (u : ℝ → ℝ → ℝ → ℝ) (ψ : PhaseSpace) (x : Space3) :
    (geHamiltonianDeriv u ψ).2.2.1 x =
      chemPotFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) := by rfl

@[simp, grind =]
theorem geHamiltonianDeriv_snd_snd_snd (u : ℝ → ℝ → ℝ → ℝ) (ψ : PhaseSpace) (x : Space3) :
    (geHamiltonianDeriv u ψ).2.2.2 x =
      tempFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) := by rfl

/-- Continuity of `geHamiltonianDeriv u ψ` on `Ω` for continuous `ψ` with `0 < ρ` and `C¹`
internal energy `u`. -/
theorem continuousPhaseFieldOn_geHamiltonianDeriv {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3}
    {ψ : PhaseSpace} (hψ : ContinuousPhaseFieldOn Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1}) :
    ContinuousPhaseFieldOn Ω (geHamiltonianDeriv u ψ) := by
  rcases (continuousPhaseFieldOn_iff Ω ψ).mp hψ with ⟨hc1, hc2, hc3, hc4⟩
  rcases continuousOn_thermo_of_contDiffOn hu with ⟨hT, hp, hμ⟩
  have hρne : ∀ x ∈ Ω, ψ.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  have hv : ContinuousOn (fun x ↦ (1 / ψ.2.1 x) • ψ.1 x) Ω :=
    (continuousOn_const.div hc2 hρne).smul hc1
  let qMap : Space3 → ℝ × ℝ × ℝ := fun x ↦ (ψ.2.1 x, ψ.2.2.2 x / ψ.2.1 x, ψ.2.2.1 x / ψ.2.1 x)
  have hq : ContinuousOn qMap Ω :=
    hc2.prodMk ((hc4.div hc2 hρne).prodMk (hc3.div hc2 hρne))
  have hqS : Set.MapsTo qMap Ω {q : ℝ × ℝ × ℝ | 0 < q.1} := fun x hx ↦ hρ x hx
  have hTc : ContinuousOn (geHamiltonianDeriv u ψ).2.2.2 Ω := hT.comp hq hqS
  have hpc : ContinuousOn (fun x ↦ pressFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x)
      (ψ.2.2.1 x / ψ.2.1 x)) Ω := hp.comp hq hqS
  have hμc : ContinuousOn (geHamiltonianDeriv u ψ).2.2.1 Ω := hμ.comp hq hqS
  have huc : ContinuousOn (fun x ↦ u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x)) Ω :=
    hu.continuousOn.comp hq hqS
  have hg : ContinuousOn (geHamiltonianDeriv u ψ).2.1 Ω := by
    have heq : (geHamiltonianDeriv u ψ).2.1 = fun x ↦
        u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) -
          (geHamiltonianDeriv u ψ).2.2.2 x * (ψ.2.2.2 x / ψ.2.1 x) +
          pressFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) / ψ.2.1 x -
          (geHamiltonianDeriv u ψ).2.2.1 x * (ψ.2.2.1 x / ψ.2.1 x) -
          ‖(1 / ψ.2.1 x) • ψ.1 x‖ ^ 2 / 2 := by
      ext x; simp [modifiedGibbs_def]
    rw [heq]
    exact (((huc.sub (hTc.mul (hc4.div hc2 hρne))).add (hpc.div hc2 hρne)).sub
      (hμc.mul (hc3.div hc2 hρne))).sub ((hv.norm.pow 2).div_const 2)
  exact (continuousPhaseFieldOn_iff Ω _).mpr ⟨hv, hg, hμc, hTc⟩

/-- `C¹` smoothness of `geHamiltonianDeriv u ψ` on `Ω` for `C¹` `ψ` with `0 < ρ` and `C²`
internal energy `u`. -/
theorem smoothPhaseFieldOn_geHamiltonianDeriv {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3}
    {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1}) :
    SmoothPhaseFieldOn 1 Ω (geHamiltonianDeriv u ψ) := by
  rcases (smoothPhaseFieldOn_iff 1 Ω ψ).mp hψ with ⟨hd1, hd2, hd3, hd4⟩
  rcases contDiffOn_thermo_of_contDiffOn hu with ⟨hT, hp, hμ⟩
  have hρne : ∀ x ∈ Ω, ψ.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  have hv : ContDiffOn ℝ 1 (fun x ↦ (1 / ψ.2.1 x) • ψ.1 x) Ω :=
    (contDiffOn_const.div hd2 hρne).smul hd1
  let qMap : Space3 → ℝ × ℝ × ℝ := fun x ↦ (ψ.2.1 x, ψ.2.2.2 x / ψ.2.1 x, ψ.2.2.1 x / ψ.2.1 x)
  have hq : ContDiffOn ℝ 1 qMap Ω :=
    hd2.prodMk ((hd4.div hd2 hρne).prodMk (hd3.div hd2 hρne))
  have hqS : Set.MapsTo qMap Ω {q : ℝ × ℝ × ℝ | 0 < q.1} := fun x hx ↦ hρ x hx
  have hTc : ContDiffOn ℝ 1 (geHamiltonianDeriv u ψ).2.2.2 Ω := hT.comp hq hqS
  have hpc : ContDiffOn ℝ 1 (fun x ↦ pressFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x)
      (ψ.2.2.1 x / ψ.2.1 x)) Ω := hp.comp hq hqS
  have hμc : ContDiffOn ℝ 1 (geHamiltonianDeriv u ψ).2.2.1 Ω := hμ.comp hq hqS
  have huc : ContDiffOn ℝ 1 (fun x ↦ u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x)) Ω :=
    (hu.of_le (by norm_num)).comp hq hqS
  have hg : ContDiffOn ℝ 1 (geHamiltonianDeriv u ψ).2.1 Ω := by
    have heq : (geHamiltonianDeriv u ψ).2.1 = fun x ↦
        u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) -
          (geHamiltonianDeriv u ψ).2.2.2 x * (ψ.2.2.2 x / ψ.2.1 x) +
          pressFromU u (ψ.2.1 x) (ψ.2.2.2 x / ψ.2.1 x) (ψ.2.2.1 x / ψ.2.1 x) / ψ.2.1 x -
          (geHamiltonianDeriv u ψ).2.2.1 x * (ψ.2.2.1 x / ψ.2.1 x) -
          ⟪(1 / ψ.2.1 x) • ψ.1 x, (1 / ψ.2.1 x) • ψ.1 x⟫ / 2 := by
      ext x
      simp [modifiedGibbs_def]
    rw [heq]
    exact (((huc.sub (hTc.mul (hd4.div hd2 hρne))).add (hpc.div hd2 hρne)).sub
      (hμc.mul (hd3.div hd2 hρne))).sub ((hv.inner ℝ hv).div_const 2)
  exact (smoothPhaseFieldOn_iff 1 Ω _).mpr ⟨hv, hg, hμc, hTc⟩

private lemma testVariation_compact_hull {Ω : Set Space3} {δψ : PhaseSpace}
    (hδ : IsTestVariation Ω δψ) :
    let K : Set Space3 :=
      tsupport δψ.1 ∪ tsupport δψ.2.1 ∪ tsupport δψ.2.2.1 ∪ tsupport δψ.2.2.2
    IsCompact K ∧ IsClosed K ∧ K ⊆ Ω ∧
      ∀ x ∉ K, δψ.1 x = 0 ∧ δψ.2.1 x = 0 ∧ δψ.2.2.1 x = 0 ∧ δψ.2.2.2 x = 0 := by
  rcases (isTestVariation_iff Ω δψ).mp hδ with
    ⟨_, _, _, _, hk1, hk2, hk3, hk4, hs1, hs2, hs3, hs4⟩
  refine ⟨((hk1.isCompact.union hk2.isCompact).union hk3.isCompact).union hk4.isCompact,
    (((isClosed_tsupport _).union (isClosed_tsupport _)).union (isClosed_tsupport _)).union
      (isClosed_tsupport _),
    Set.union_subset (Set.union_subset (Set.union_subset hs1 hs2) hs3) hs4, fun x hx ↦
    ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inl (Or.inl (Or.inl h))),
     image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inl (Or.inl (Or.inr h))),
     image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inl (Or.inr h)),
     image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inr h)⟩⟩

/-- Variational derivative `δH / δψ = (v, g, μ, T)` (`\eqref{var1}`) of the Gibbs–Euler
Hamiltonian `geHamiltonian` on an open domain `Ω`. -/
theorem hasVariationalDerivOn_geHamiltonian {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψ : PhaseSpace} (hψ : ContinuousPhaseFieldOn Ω ψ)
    (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hint : IntegrableOn (fun x ↦ energyDensity u (ψ.1 x) (ψ.2.1 x) (ψ.2.2.1 x) (ψ.2.2.2 x))
      Ω volume) :
    HasVariationalDerivOn Ω (geHamiltonian u Ω) ψ (geHamiltonianDeriv u ψ) := by
  rw [hasVariationalDerivOn_iff]
  refine ⟨continuousPhaseFieldOn_geHamiltonianDeriv hψ hρ hu, fun δψ hδ ↦ ?_⟩
  rcases (continuousPhaseFieldOn_iff Ω ψ).mp hψ with ⟨hc1, hc2, hc3, hc4⟩
  rcases (isTestVariation_iff Ω δψ).mp hδ with ⟨hd1, hd2, hd3, hd4, _⟩
  let K : Set Space3 := tsupport δψ.1 ∪ tsupport δψ.2.1 ∪ tsupport δψ.2.2.1 ∪ tsupport δψ.2.2.2
  rcases testVariation_compact_hull hδ with ⟨hK, hK_closed, hK_sub, hδ_zero⟩
  obtain ⟨ε₀, hε₀, hpos⟩ : ∃ ε₀ > 0, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ∀ x ∈ Ω,
      0 < (ψ + ε • δψ).2.1 x := by
    by_cases hKne : K.Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne (hc2.mono hK_sub)
      obtain ⟨M, hM⟩ := hK.bddAbove_image hd2.continuous.norm.continuousOn
      let ε₀ : ℝ := ψ.2.1 x₀ / (2 * (max M 0 + 1))
      have hρ₀ : 0 < ψ.2.1 x₀ := hρ x₀ (hK_sub hx₀)
      have hden : 0 < 2 * (max M 0 + 1) := by positivity
      refine ⟨ε₀, div_pos hρ₀ hden, fun ε hε x hx ↦ ?_⟩
      by_cases hxK : x ∈ K
      · have hε_lt : |ε| < ε₀ := by simpa [Real.dist_eq] using hε
        have hδM : |δψ.2.1 x| ≤ max M 0 :=
          (hM (Set.mem_image_of_mem _ hxK)).trans (le_max_left _ _)
        have hmul : |ε * δψ.2.1 x| ≤ ψ.2.1 x₀ / 2 := by
          rw [abs_mul]
          calc |ε| * |δψ.2.1 x| ≤ ε₀ * (max M 0 + 1) :=
                mul_le_mul hε_lt.le (hδM.trans (by linarith)) (abs_nonneg _) (div_pos hρ₀ hden).le
            _ = ψ.2.1 x₀ / 2 := by dsimp [ε₀]; field_simp [hden.ne']
        have hge : -(ψ.2.1 x₀ / 2) ≤ ε * δψ.2.1 x := (abs_le.mp hmul).1
        have hx0 : ψ.2.1 x₀ ≤ ψ.2.1 x := hmin hxK
        change 0 < ψ.2.1 x + ε * δψ.2.1 x
        linarith
      · have hz := (hδ_zero x hxK).2.1
        simpa [hz] using hρ x hx
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      refine ⟨1, one_pos, fun ε _ x hx ↦ ?_⟩
      have hz := (hδ_zero x (by change x ∉ K; rw [hKne]; exact Set.notMem_empty x)).2.1
      simpa [hz] using hρ x hx
  let Φ : ℝ → Space3 → ℝ := fun ε x ↦
    energyDensity u ((ψ + ε • δψ).1 x) ((ψ + ε • δψ).2.1 x) ((ψ + ε • δψ).2.2.1 x)
      ((ψ + ε • δψ).2.2.2 x)
  let Φ' : ℝ → Space3 → ℝ := fun ε x ↦
    ⟪(geHamiltonianDeriv u (ψ + ε • δψ)).1 x, δψ.1 x⟫ +
      (geHamiltonianDeriv u (ψ + ε • δψ)).2.1 x * δψ.2.1 x +
      (geHamiltonianDeriv u (ψ + ε • δψ)).2.2.1 x * δψ.2.2.1 x +
      (geHamiltonianDeriv u (ψ + ε • δψ)).2.2.2 x * δψ.2.2.2 x
  have h_cont : ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ContinuousOn (Φ ε) Ω := fun ε hε ↦ by
    have hc1' : ContinuousOn (fun x ↦ ‖(ψ + ε • δψ).1 x‖ ^ 2 / (2 * (ψ + ε • δψ).2.1 x)) Ω :=
      ((hc1.add (hd1.continuous.continuousOn.const_smul ε)).norm.pow 2).div
        (continuousOn_const.mul (hc2.add (hd2.continuous.continuousOn.const_smul ε)))
        fun x hx ↦ mul_ne_zero two_ne_zero (hpos ε hε x hx).ne'
    let qm : Space3 → ℝ × ℝ × ℝ := fun x ↦
      ((ψ + ε • δψ).2.1 x, (ψ + ε • δψ).2.2.2 x / (ψ + ε • δψ).2.1 x,
       (ψ + ε • δψ).2.2.1 x / (ψ + ε • δψ).2.1 x)
    have hqm : ContinuousOn qm Ω :=
      (hc2.add (hd2.continuous.continuousOn.const_smul ε)).prodMk
        (((hc4.add (hd4.continuous.continuousOn.const_smul ε)).div
          (hc2.add (hd2.continuous.continuousOn.const_smul ε))
          fun x hx ↦ (hpos ε hε x hx).ne').prodMk
          ((hc3.add (hd3.continuous.continuousOn.const_smul ε)).div
            (hc2.add (hd2.continuous.continuousOn.const_smul ε))
            fun x hx ↦ (hpos ε hε x hx).ne'))
    have huc : ContinuousOn (fun x ↦ u (qm x).1 (qm x).2.1 (qm x).2.2) Ω :=
      hu.continuousOn.comp hqm fun x hx ↦ hpos ε hε x hx
    exact (hc1'.add ((hc2.add (hd2.continuous.continuousOn.const_smul ε)).mul huc)).congr
      fun x _ ↦ by simp [Φ, energyDensity_def, qm]
  rcases continuousOn_thermo_of_contDiffOn hu with ⟨hT, hp, hμ⟩
  have h_cont' : ContinuousOn (fun p : ℝ × Space3 ↦ Φ' p.1 p.2)
      (Metric.closedBall 0 (ε₀ / 2) ×ˢ K) := by
    let S : Set (ℝ × Space3) := Metric.closedBall 0 (ε₀ / 2) ×ˢ K
    have hsnd : Set.MapsTo Prod.snd S Ω := fun _ hpS ↦ hK_sub hpS.2
    have hposS : ∀ p ∈ S, 0 < (ψ + p.1 • δψ).2.1 p.2 := fun p hpS ↦
      hpos p.1 (Metric.closedBall_subset_ball (by linarith) hpS.1) p.2 (hK_sub hpS.2)
    have hp1 : ContinuousOn (fun p : ℝ × Space3 ↦ (ψ + p.1 • δψ).1 p.2) S :=
      (hc1.comp continuousOn_snd hsnd).add
        (continuousOn_fst.smul (hd1.continuous.comp continuous_snd).continuousOn)
    have hp2 : ContinuousOn (fun p : ℝ × Space3 ↦ (ψ + p.1 • δψ).2.1 p.2) S :=
      (hc2.comp continuousOn_snd hsnd).add
        (continuousOn_fst.smul (hd2.continuous.comp continuous_snd).continuousOn)
    have hp3 : ContinuousOn (fun p : ℝ × Space3 ↦ (ψ + p.1 • δψ).2.2.1 p.2) S :=
      (hc3.comp continuousOn_snd hsnd).add
        (continuousOn_fst.smul (hd3.continuous.comp continuous_snd).continuousOn)
    have hp4 : ContinuousOn (fun p : ℝ × Space3 ↦ (ψ + p.1 • δψ).2.2.2 p.2) S :=
      (hc4.comp continuousOn_snd hsnd).add
        (continuousOn_fst.smul (hd4.continuous.comp continuous_snd).continuousOn)
    have hp2ne : ∀ p ∈ S, (ψ + p.1 • δψ).2.1 p.2 ≠ 0 := fun p hpS ↦ (hposS p hpS).ne'
    have hvS : ContinuousOn (fun p : ℝ × Space3 ↦ (geHamiltonianDeriv u (ψ + p.1 • δψ)).1 p.2) S :=
      (continuousOn_const.div hp2 hp2ne).smul hp1
    let qS : ℝ × Space3 → ℝ × ℝ × ℝ := fun p ↦
      ((ψ + p.1 • δψ).2.1 p.2, (ψ + p.1 • δψ).2.2.2 p.2 / (ψ + p.1 • δψ).2.1 p.2,
       (ψ + p.1 • δψ).2.2.1 p.2 / (ψ + p.1 • δψ).2.1 p.2)
    have hqS : ContinuousOn qS S :=
      hp2.prodMk ((hp4.div hp2 hp2ne).prodMk (hp3.div hp2 hp2ne))
    have hqMap : Set.MapsTo qS S {q : ℝ × ℝ × ℝ | 0 < q.1} := fun p hpS ↦ hposS p hpS
    have hTS : ContinuousOn (fun p : ℝ × Space3 ↦
        (geHamiltonianDeriv u (ψ + p.1 • δψ)).2.2.2 p.2) S := hT.comp hqS hqMap
    have hpS' : ContinuousOn (fun p : ℝ × Space3 ↦
        pressFromU u (qS p).1 (qS p).2.1 (qS p).2.2) S := hp.comp hqS hqMap
    have hμS : ContinuousOn (fun p : ℝ × Space3 ↦
        (geHamiltonianDeriv u (ψ + p.1 • δψ)).2.2.1 p.2) S := hμ.comp hqS hqMap
    have huS : ContinuousOn (fun p : ℝ × Space3 ↦ u (qS p).1 (qS p).2.1 (qS p).2.2) S :=
      hu.continuousOn.comp hqS hqMap
    have hgS : ContinuousOn (fun p : ℝ × Space3 ↦
        (geHamiltonianDeriv u (ψ + p.1 • δψ)).2.1 p.2) S := by
      have heq : (fun p : ℝ × Space3 ↦ (geHamiltonianDeriv u (ψ + p.1 • δψ)).2.1 p.2) =
          fun p ↦ u (qS p).1 (qS p).2.1 (qS p).2.2 -
            (geHamiltonianDeriv u (ψ + p.1 • δψ)).2.2.2 p.2 * (qS p).2.1 +
            pressFromU u (qS p).1 (qS p).2.1 (qS p).2.2 / (ψ + p.1 • δψ).2.1 p.2 -
            (geHamiltonianDeriv u (ψ + p.1 • δψ)).2.2.1 p.2 * (qS p).2.2 -
            ‖(geHamiltonianDeriv u (ψ + p.1 • δψ)).1 p.2‖ ^ 2 / 2 := by
        ext p; simp [modifiedGibbs_def, qS]
      rw [heq]
      exact (((huS.sub (hTS.mul (hp4.div hp2 hp2ne))).add (hpS'.div hp2 hp2ne)).sub
        (hμS.mul (hp3.div hp2 hp2ne))).sub ((hvS.norm.pow 2).div_const 2)
    exact (((hvS.inner (hd1.continuous.comp continuous_snd).continuousOn).add
      (hgS.mul (hd2.continuous.comp continuous_snd).continuousOn)).add
      (hμS.mul (hd3.continuous.comp continuous_snd).continuousOn)).add
      (hTS.mul (hd4.continuous.comp continuous_snd).continuousOn)
  have h_deriv : ∀ x ∈ K, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
      HasDerivAt (fun t ↦ Φ t x) (Φ' ε x) ε := fun x hx ε hε ↦ by
    have hρx : 0 < (ψ + ε • δψ).2.1 x := hpos ε hε x (hK_sub hx)
    have hq_mem : ((ψ + ε • δψ).2.1 x, (ψ + ε • δψ).2.2.2 x / (ψ + ε • δψ).2.1 x,
        (ψ + ε • δψ).2.2.1 x / (ψ + ε • δψ).2.1 x) ∈ {q : ℝ × ℝ × ℝ | 0 < q.1} := hρx
    have hux : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) _ :=
      (hu.contDiffAt (isOpen_posFst.mem_nhds hq_mem)).differentiableAt one_ne_zero
    have he := hasFDerivAt_energyDensity hρx hux (m := (ψ + ε • δψ).1 x)
      (cTilde := (ψ + ε • δψ).2.2.1 x) (σ := (ψ + ε • δψ).2.2.2 x)
    have hlin : HasDerivAt (fun t : ℝ ↦ ((ψ + t • δψ).1 x, (ψ + t • δψ).2.1 x,
        (ψ + t • δψ).2.2.1 x, (ψ + t • δψ).2.2.2 x))
        (δψ.1 x, δψ.2.1 x, δψ.2.2.1 x, δψ.2.2.2 x) ε := by
      have d1 : HasDerivAt (fun t : ℝ ↦ ψ.1 x + t • δψ.1 x) (δψ.1 x) ε := by
        simpa using ((hasDerivAt_id ε).smul_const (δψ.1 x)).const_add (ψ.1 x)
      have d : ∀ a b : ℝ, HasDerivAt (fun t : ℝ ↦ a + t • b) b ε := fun a b ↦ by
        simpa using ((hasDerivAt_id ε).smul_const b).const_add a
      exact d1.prodMk ((d _ _).prodMk ((d _ _).prodMk (d _ _)))
    refine (he.comp_hasDerivAt ε hlin).congr_deriv ?_
    simp [Φ', geHamiltonianDeriv_fst, geHamiltonianDeriv_snd_fst,
      geHamiltonianDeriv_snd_snd_fst, geHamiltonianDeriv_snd_snd_snd, real_inner_comm (δψ.1 x),
      inner_add_right, real_inner_smul_right]
  have hda := hasDerivAt_integral_sub_of_compact_support hΩ hK hK_closed hK_sub
    (by simpa [Φ] using hint)
    (fun ε x hx ↦ by
      have hz := hδ_zero x hx.2
      simp [Φ, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2])
    (fun x hx ↦ by
      have hz := hδ_zero x hx.2
      simp [Φ', hz.1, hz.2.1, hz.2.2.1, hz.2.2.2])
    hε₀ h_cont h_cont' h_deriv
  simpa [geHamiltonian_def, Φ, Φ', l2Pairing_def] using hda

/-! ### 2. Gibbs–Duhem Cancellation and Ideal Gibbs–Euler PDEs -/

private lemma inner_fderiv_vec_eq_sum_grad {v : Space3 → Space3} {x : Space3}
    (hv : DifferentiableAt ℝ v x) (m w : Space3) :
    ⟪m, fderiv ℝ v x w⟫ = ⟪∑ j : Fin 3, m j • ∇ (fun y ↦ v y j) x, w⟫ := by
  conv_lhs => rw [← sum_stdBasis3_smul m]
  rw [sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (fun y ↦ v y j) = fun y ↦ innerSL ℝ (stdBasis3 j) (v y) := by ext y; simp
  have hfd : HasFDerivAt (fun y ↦ v y j) ((innerSL ℝ (stdBasis3 j)).comp (fderiv ℝ v x)) x := by
    rw [hj]; exact (innerSL ℝ (stdBasis3 j)).hasFDerivAt.comp x hv.hasFDerivAt
  rw [real_inner_smul_left, real_inner_smul_left, inner_gradient_left, hfd.fderiv]
  simp

private lemma gradient_half_norm_sq_eq {v : Space3 → Space3} {x : Space3}
    (hv : DifferentiableAt ℝ v x) :
    ∇ (fun y ↦ ‖v y‖ ^ 2 / 2) x = ∑ j : Fin 3, v x j • ∇ (fun y ↦ v y j) x := by
  apply ext_inner_right ℝ
  intro w
  have heq : (fun y ↦ ‖v y‖ ^ 2 / 2) = fun y ↦ (1 / 2 : ℝ) * ⟪v y, v y⟫ := by
    ext y; rw [real_inner_self_eq_norm_sq, one_div_mul_eq_div]
  have hfd : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ⟪v y, v y⟫)
      ((1 / 2 : ℝ) • fderiv ℝ (fun y ↦ ⟪v y, v y⟫) x) x :=
    ((hv.inner ℝ hv).hasFDerivAt).const_mul (1 / 2 : ℝ)
  have hi := inner_fderiv_vec_eq_sum_grad hv (v x) w
  have hi2 : ⟪fderiv ℝ v x w, v x⟫ = ⟪∑ j : Fin 3, v x j • ∇ (fun y ↦ v y j) x, w⟫ := by
    rw [real_inner_comm]; exact hi
  rw [inner_gradient_left, heq, hfd.fderiv, smul_apply, smul_eq_mul, fderiv_inner_apply ℝ hv hv,
    hi, hi2]
  ring

/-- Differential Gibbs–Duhem cancellation identity:
`∇g + s ∇T + c ∇μ + ∇(‖v‖²/2) = (1/ρ) ∇p` on `Ω` for `C²` internal energy `u` and `C¹` state
`ψ` with `0 < ρ`. -/
theorem gibbsDuhem_grad_eq {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    {x : Space3} (hx : x ∈ Ω) :
    ∇ (geHamiltonianDeriv u ψ).2.1 x +
        (ψ.2.2.2 x / ψ.2.1 x) • ∇ (geHamiltonianDeriv u ψ).2.2.2 x +
        (ψ.2.2.1 x / ψ.2.1 x) • ∇ (geHamiltonianDeriv u ψ).2.2.1 x +
        ∇ (fun y ↦ ‖(geHamiltonianDeriv u ψ).1 y‖ ^ 2 / 2) x =
      (1 / ψ.2.1 x) • ∇ (fun y ↦ pressFromU u (ψ.2.1 y) (ψ.2.2.2 y / ψ.2.1 y)
        (ψ.2.2.1 y / ψ.2.1 y)) x := by
  have hξH := smoothPhaseFieldOn_geHamiltonianDeriv hψ hρ hu
  rcases (smoothPhaseFieldOn_iff 1 Ω ψ).mp hψ with ⟨_, hψ2, hψ3, hψ4⟩
  rcases smoothPhaseFieldOn_one_differentiableAt hΩ hψ hx with ⟨hm, hdρ, hdc, hdσ⟩
  rcases smoothPhaseFieldOn_one_differentiableAt hΩ hξH hx with ⟨hdv, hdg, hdμ, hdT⟩
  rcases contDiffOn_thermo_of_contDiffOn hu with ⟨_, hp_cd, _⟩
  have hρne : ∀ y ∈ Ω, ψ.2.1 y ≠ 0 := fun y hy ↦ (hρ y hy).ne'
  let s : Space3 → ℝ := fun y ↦ ψ.2.2.2 y / ψ.2.1 y
  let c : Space3 → ℝ := fun y ↦ ψ.2.2.1 y / ψ.2.1 y
  let p : Space3 → ℝ := fun y ↦ pressFromU u (ψ.2.1 y) (s y) (c y)
  let qMap : Space3 → ℝ × ℝ × ℝ := fun y ↦ (ψ.2.1 y, s y, c y)
  have hds : DifferentiableAt ℝ s x := differentiableAt_div_fn hdσ hdρ (hρ x hx).ne'
  have hdc' : DifferentiableAt ℝ c x := differentiableAt_div_fn hdc hdρ (hρ x hx).ne'
  have hdqMap : DifferentiableAt ℝ qMap x := hdρ.prodMk (hds.prodMk hdc')
  have hdp : DifferentiableAt ℝ p x := by
    have hq : ContDiffOn ℝ 1 qMap Ω :=
      hψ2.prodMk ((hψ4.div hψ2 hρne).prodMk (hψ3.div hψ2 hρne))
    exact ((hp_cd.comp hq fun y hy ↦ hρ y hy).contDiffAt (hΩ.mem_nhds hx)).differentiableAt
      one_ne_zero
  have huq_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (qMap x) :=
    (hu.contDiffAt (isOpen_posFst.mem_nhds (hρ x hx))).differentiableAt (by norm_num)
  have hdv2 : DifferentiableAt ℝ (fun y ↦ ‖(geHamiltonianDeriv u ψ).1 y‖ ^ 2 / 2) x := by
    have heq : (fun y ↦ ‖(geHamiltonianDeriv u ψ).1 y‖ ^ 2 / 2) =
        fun y ↦ (1 / 2 : ℝ) * ⟪(geHamiltonianDeriv u ψ).1 y, (geHamiltonianDeriv u ψ).1 y⟫ := by
      ext y; rw [real_inner_self_eq_norm_sq, one_div_mul_eq_div]
    rw [heq]
    exact (hdv.inner ℝ hdv).const_mul (1 / 2 : ℝ)
  have hLHS : (fun y ↦ (geHamiltonianDeriv u ψ).2.1 y + ‖(geHamiltonianDeriv u ψ).1 y‖ ^ 2 / 2) =
      fun y ↦ u (qMap y).1 (qMap y).2.1 (qMap y).2.2 -
        (geHamiltonianDeriv u ψ).2.2.2 y * s y + p y / ψ.2.1 y -
        (geHamiltonianDeriv u ψ).2.2.1 y * c y := by
    ext y; simp [modifiedGibbs_def, qMap, s, c, p]
  have hfd_u : HasFDerivAt (fun y ↦ u (qMap y).1 (qMap y).2.1 (qMap y).2.2)
      ((fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (qMap x)).comp (fderiv ℝ qMap x)) x :=
    huq_diff.hasFDerivAt.comp x hdqMap.hasFDerivAt
  have hfd_LHS : HasFDerivAt
      (fun y ↦ (geHamiltonianDeriv u ψ).2.1 y + ‖(geHamiltonianDeriv u ψ).1 y‖ ^ 2 / 2)
      (fderiv ℝ (geHamiltonianDeriv u ψ).2.1 x +
        fderiv ℝ (fun y ↦ ‖(geHamiltonianDeriv u ψ).1 y‖ ^ 2 / 2) x) x :=
    hdg.hasFDerivAt.add hdv2.hasFDerivAt
  have hT' := hdT.hasFDerivAt.mul hds.hasFDerivAt
  have hp' := hasFDerivAt_div_fn hdp hdρ (hρ x hx).ne'
  have hμ' := hdμ.hasFDerivAt.mul hdc'.hasFDerivAt
  have hfd_RHS := ((hfd_u.sub hT').add hp').sub hμ'
  have heq_fderiv := hfd_LHS.unique
    (hfd_RHS.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ congrFun hLHS y))
  apply ext_inner_right ℝ
  intro w
  have happ := congr_arg (fun L : Space3 →L[ℝ] ℝ ↦ L w) heq_fderiv
  have hq_fst : (fderiv ℝ qMap x w).1 = fderiv ℝ ψ.2.1 x w := by
    have h := (hdρ.hasFDerivAt.prodMk (hds.hasFDerivAt.prodMk hdc'.hasFDerivAt)).fderiv
    exact congr_arg (fun L : Space3 →L[ℝ] ℝ × ℝ × ℝ ↦ (L w).1) h
  have hq_snd1 : (fderiv ℝ qMap x w).2.1 = fderiv ℝ s x w := by
    have h := (hdρ.hasFDerivAt.prodMk (hds.hasFDerivAt.prodMk hdc'.hasFDerivAt)).fderiv
    exact congr_arg (fun L : Space3 →L[ℝ] ℝ × ℝ × ℝ ↦ (L w).2.1) h
  have hq_snd2 : (fderiv ℝ qMap x w).2.2 = fderiv ℝ c x w := by
    have h := (hdρ.hasFDerivAt.prodMk (hds.hasFDerivAt.prodMk hdc'.hasFDerivAt)).fderiv
    exact congr_arg (fun L : Space3 →L[ℝ] ℝ × ℝ × ℝ ↦ (L w).2.2) h
  simp only [add_apply, sub_apply, comp_apply, smul_apply, smul_eq_mul] at happ
  rw [fderiv_internalEnergy_apply (hρ x hx).ne' huq_diff, hq_fst, hq_snd1, hq_snd2] at happ
  have happ' : fderiv ℝ (geHamiltonianDeriv u ψ).2.1 x w +
      fderiv ℝ (fun y ↦ ‖(geHamiltonianDeriv u ψ).1 y‖ ^ 2 / 2) x w =
      -s x * fderiv ℝ (geHamiltonianDeriv u ψ).2.2.2 x w -
        c x * fderiv ℝ (geHamiltonianDeriv u ψ).2.2.1 x w +
        (1 / ψ.2.1 x) * fderiv ℝ p x w := by
    have hp_val : p x = pressFromU u (ψ.2.1 x) (s x) (c x) := rfl
    have hT_val : (geHamiltonianDeriv u ψ).2.2.2 x = tempFromU u (ψ.2.1 x) (s x) (c x) := rfl
    have hμ_val : (geHamiltonianDeriv u ψ).2.2.1 x = chemPotFromU u (ψ.2.1 x) (s x) (c x) := rfl
    rw [← hp_val, ← hT_val, ← hμ_val] at happ
    rw [happ]
    field_simp [(hρ x hx).ne']
    ring
  simp only [inner_add_left, real_inner_smul_left, inner_gradient_left]
  change fderiv ℝ (geHamiltonianDeriv u ψ).2.1 x w +
      s x * fderiv ℝ (geHamiltonianDeriv u ψ).2.2.2 x w +
      c x * fderiv ℝ (geHamiltonianDeriv u ψ).2.2.1 x w +
      fderiv ℝ (fun y ↦ ‖(geHamiltonianDeriv u ψ).1 y‖ ^ 2 / 2) x w =
    (1 / ψ.2.1 x) * fderiv ℝ p x w
  linarith [happ']

private lemma hasVariationalDerivOn_l2Pairing_aux {Ω : Set Space3} (hΩ : IsOpen Ω)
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

/-- Weak evolution identity (`\eqref{fH}`): `{o, H}(ψ) = ⟨J(ψ) δH/δψ, ξo⟩` for any observable `o`
with compactly supported smooth test derivative `ξo` on open `Ω`. -/
theorem ge_evolution_weak_eq {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hint : IntegrableOn (fun x ↦ energyDensity u (ψ.1 x) (ψ.2.1 x) (ψ.2.2.1 x) (ψ.2.2.2 x))
      Ω volume)
    {o : PhaseSpace → ℝ} {ξo : PhaseSpace} (ho : HasVariationalDerivOn Ω o ψ ξo)
    (hto : IsTestVariation Ω ξo) :
    gePoissonBracket Ω o (geHamiltonian u Ω) ψ =
      l2Pairing Ω (geHamiltonianField ψ (geHamiltonianDeriv u ψ)) ξo := by
  rcases (smoothPhaseFieldOn_iff 1 Ω ψ).mp hψ with ⟨hs1, hs2, hs3, hs4⟩
  have hψc : ContinuousPhaseFieldOn Ω ψ := (continuousPhaseFieldOn_iff Ω ψ).mpr
    ⟨hs1.continuousOn, hs2.continuousOn, hs3.continuousOn, hs4.continuousOn⟩
  have hH := hasVariationalDerivOn_geHamiltonian hΩ hψc hρ (hu.of_le (by norm_num)) hint
  have hsH := smoothPhaseFieldOn_geHamiltonianDeriv hψ hρ hu
  rw [gePoissonBracket_eq_of_hasVariationalDerivOn hΩ ho hH,
    geBracketFromDerivs_eq_l2Pairing hΩ hψ hsH hto]

/-- Weak-to-strong equivalence (`\eqref{fH}`): a continuous time derivative `ψt` satisfies
`⟨ψt, ξo⟩ = {o, H}(ψ)` for all test observables `(o, ξo)` on open `Ω` if and only if
`ψt = J(ψ) (δH/δψ)` pointwise on `Ω`. -/
theorem ge_evolution_weak_iff {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψ ψt : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ) (hψt : ContinuousPhaseFieldOn Ω ψt)
    (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hint : IntegrableOn (fun x ↦ energyDensity u (ψ.1 x) (ψ.2.1 x) (ψ.2.2.1 x) (ψ.2.2.2 x))
      Ω volume) :
    (∀ (o : PhaseSpace → ℝ) (ξo : PhaseSpace),
        HasVariationalDerivOn Ω o ψ ξo → IsTestVariation Ω ξo →
          l2Pairing Ω ψt ξo = gePoissonBracket Ω o (geHamiltonian u Ω) ψ) ↔
      ∀ x ∈ Ω, ψt.1 x = (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).1 x ∧
        ψt.2.1 x = (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.1 x ∧
        ψt.2.2.1 x = (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.2.1 x ∧
        ψt.2.2.2 x = (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.2.2 x := by
  rcases (smoothPhaseFieldOn_iff 1 Ω ψ).mp hψ with ⟨hs1, hs2, hs3, hs4⟩
  rcases (continuousPhaseFieldOn_iff Ω ψt).mp hψt with ⟨ht1, ht2, ht3, ht4⟩
  have hψc : ContinuousPhaseFieldOn Ω ψ := (continuousPhaseFieldOn_iff Ω ψ).mpr
    ⟨hs1.continuousOn, hs2.continuousOn, hs3.continuousOn, hs4.continuousOn⟩
  have hXc : ContinuousPhaseFieldOn Ω (geHamiltonianField ψ (geHamiltonianDeriv u ψ)) :=
    continuousPhaseFieldOn_geHamiltonianField hΩ hψ
      (smoothPhaseFieldOn_geHamiltonianDeriv hψ hρ hu)
  rcases (continuousPhaseFieldOn_iff Ω _).mp hXc with ⟨hx1, hx2, hx3, hx4⟩
  constructor
  · intro hev
    have hdiff_c : ContinuousPhaseFieldOn Ω (ψt - geHamiltonianField ψ (geHamiltonianDeriv u ψ)) :=
      (continuousPhaseFieldOn_iff Ω _).mpr ⟨ht1.sub hx1, ht2.sub hx2, ht3.sub hx3, ht4.sub hx4⟩
    have hz := eq_zero_on_of_l2Pairing_eq_zero hΩ hdiff_c fun δψ hδ ↦ by
      rw [l2Pairing_sub_left hΩ hψt hXc hδ,
        hev _ _ (hasVariationalDerivOn_l2Pairing_aux hΩ hψc hδ) hδ,
        ge_evolution_weak_eq hΩ hψ hρ hu hint (hasVariationalDerivOn_l2Pairing_aux hΩ hψc hδ) hδ,
        sub_self]
    intro x hx
    rcases hz x hx with ⟨e1, e2, e3, e4⟩
    exact ⟨sub_eq_zero.mp e1, sub_eq_zero.mp e2, sub_eq_zero.mp e3, sub_eq_zero.mp e4⟩
  · intro hpt o ξo ho hto
    rw [ge_evolution_weak_eq hΩ hψ hρ hu hint ho hto]
    exact l2Pairing_congr_on hΩ (fun x hx ↦ (hpt x hx).1) (fun x hx ↦ (hpt x hx).2.1)
      (fun x hx ↦ (hpt x hx).2.2.1) (fun x hx ↦ (hpt x hx).2.2.2) ξo

/-- Smooth-boundary Gauss–Green version of `\eqref{fH}`: when the velocity
`v = (geHamiltonianDeriv u ψ).1` satisfies the no-penetration boundary condition
`⟪v x, n x⟫ = 0` on `frontier Ω`, `{o, H}` equals `l2Pairing Ω (geHamiltonianField ψ ξH) ξo`. -/
theorem ge_evolution_eq_of_isCompactSmoothDomain {u : ℝ → ℝ → ℝ → ℝ} {Ω W : Set Space3}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {ψ ξo : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 W ψ) (hξo : SmoothPhaseFieldOn 1 W ξo)
    (hρ : ∀ x ∈ W, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hbc : ∀ x ∈ frontier Ω,
      ⟪(geHamiltonianDeriv u ψ).1 x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0) :
    geBracketFromDerivs Ω ψ ξo (geHamiltonianDeriv u ψ) =
      l2Pairing Ω (geHamiltonianField ψ (geHamiltonianDeriv u ψ)) ξo :=
  geBracketFromDerivs_eq_l2Pairing_of_isCompactSmoothDomain hΩ hW hsub hψ hξo
    (smoothPhaseFieldOn_geHamiltonianDeriv hψ hρ hu) hbc

/-- Gibbs–Euler momentum equation from `geHamiltonianField` using Gibbs–Duhem cancellation:
`∂_t m = -(∇ · (ρ v) v + ρ (v · ∇) v + ∇ p)`. -/
theorem geHamiltonianField_momentum_eq {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    {x : Space3} (hx : x ∈ Ω) :
    (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).1 x =
      -(TauCeti.PDE.divVec (fun y ↦ ψ.2.1 y • (geHamiltonianDeriv u ψ).1 y) x •
          (geHamiltonianDeriv u ψ).1 x +
        ψ.2.1 x • fderiv ℝ (geHamiltonianDeriv u ψ).1 x ((geHamiltonianDeriv u ψ).1 x) +
        ∇ (fun y ↦ pressFromU u (ψ.2.1 y) (ψ.2.2.2 y / ψ.2.1 y) (ψ.2.2.1 y / ψ.2.1 y)) x) := by
  have hξH := smoothPhaseFieldOn_geHamiltonianDeriv hψ hρ hu
  rcases smoothPhaseFieldOn_one_differentiableAt hΩ hψ hx with ⟨hm, _, _, _⟩
  rcases smoothPhaseFieldOn_one_differentiableAt hΩ hξH hx with ⟨hdv, _, _, _⟩
  have hm_eq : ∀ y ∈ Ω, ψ.1 y = ψ.2.1 y • (geHamiltonianDeriv u ψ).1 y := fun y hy ↦ by
    rw [geHamiltonianDeriv_fst, smul_smul, mul_one_div_cancel (hρ y hy).ne', one_smul]
  have hsum_eq :
      ∑ j : Fin 3, ψ.1 x j • ∇ (fun y ↦ (geHamiltonianDeriv u ψ).1 y j) x =
        ψ.2.1 x • ∇ (fun y ↦ ‖(geHamiltonianDeriv u ψ).1 y‖ ^ 2 / 2) x := by
    rw [gradient_half_norm_sq_eq hdv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hm_eq x hx, PiLp.smul_apply, smul_eq_mul, smul_smul]
  have hout_ev : (fun y ↦ outerProd ((geHamiltonianDeriv u ψ).1 y) (ψ.1 y)) =ᶠ[𝓝 x]
      fun y ↦ outerProd (ψ.2.1 y • (geHamiltonianDeriv u ψ).1 y)
        ((geHamiltonianDeriv u ψ).1 y) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    ext h
    simp only [outerProd_apply, hm_eq y hy, real_inner_smul_left, smul_smul, mul_comm]
  have hrv : DifferentiableAt ℝ (fun y ↦ ψ.2.1 y • (geHamiltonianDeriv u ψ).1 y) x :=
    (smoothPhaseFieldOn_one_differentiableAt hΩ hψ hx).2.1.smul hdv
  have hdivT : divTensor (fun y ↦ outerProd ((geHamiltonianDeriv u ψ).1 y) (ψ.1 y)) x =
      TauCeti.PDE.divVec (fun y ↦ ψ.2.1 y • (geHamiltonianDeriv u ψ).1 y) x •
        (geHamiltonianDeriv u ψ).1 x +
      ψ.2.1 x • fderiv ℝ (geHamiltonianDeriv u ψ).1 x ((geHamiltonianDeriv u ψ).1 x) := by
    rw [divTensor_congr_eventuallyEq hout_ev, divTensor_outerProd hrv hdv,
      ContinuousLinearMap.map_smul]
  have hgd := congr_arg (fun z : Space3 ↦ ψ.2.1 x • z) (gibbsDuhem_grad_eq hΩ hψ hρ hu hx)
  simp only [smul_add, smul_smul, mul_div_cancel₀ _ (hρ x hx).ne', one_smul] at hgd
  rw [geHamiltonianField_fst, hsum_eq, hdivT]
  congr 1
  calc ψ.2.1 x • ∇ (fun y ↦ ‖(geHamiltonianDeriv u ψ).1 y‖ ^ 2 / 2) x +
      (TauCeti.PDE.divVec (fun y ↦ ψ.2.1 y • (geHamiltonianDeriv u ψ).1 y) x •
          (geHamiltonianDeriv u ψ).1 x +
        ψ.2.1 x • fderiv ℝ (geHamiltonianDeriv u ψ).1 x ((geHamiltonianDeriv u ψ).1 x)) +
      ψ.2.1 x • ∇ (geHamiltonianDeriv u ψ).2.1 x +
      ψ.2.2.2 x • ∇ (geHamiltonianDeriv u ψ).2.2.2 x +
      ψ.2.2.1 x • ∇ (geHamiltonianDeriv u ψ).2.2.1 x
      = TauCeti.PDE.divVec (fun y ↦ ψ.2.1 y • (geHamiltonianDeriv u ψ).1 y) x •
          (geHamiltonianDeriv u ψ).1 x +
        ψ.2.1 x • fderiv ℝ (geHamiltonianDeriv u ψ).1 x ((geHamiltonianDeriv u ψ).1 x) +
        (ψ.2.1 x • ∇ (geHamiltonianDeriv u ψ).2.1 x +
          ψ.2.2.2 x • ∇ (geHamiltonianDeriv u ψ).2.2.2 x +
          ψ.2.2.1 x • ∇ (geHamiltonianDeriv u ψ).2.2.1 x +
          ψ.2.1 x • ∇ (fun y ↦ ‖(geHamiltonianDeriv u ψ).1 y‖ ^ 2 / 2) x) := by abel
    _ = TauCeti.PDE.divVec (fun y ↦ ψ.2.1 y • (geHamiltonianDeriv u ψ).1 y) x •
          (geHamiltonianDeriv u ψ).1 x +
        ψ.2.1 x • fderiv ℝ (geHamiltonianDeriv u ψ).1 x ((geHamiltonianDeriv u ψ).1 x) +
        ∇ (fun y ↦ pressFromU u (ψ.2.1 y) (ψ.2.2.2 y / ψ.2.1 y) (ψ.2.2.1 y / ψ.2.1 y)) x := by
      rw [hgd]

/-- Ideal Gibbs–Euler velocity evolution equation (`\eqref{pvt}`):
`∂_t v = ρ⁻¹ (∂_t m - (∂_t ρ) v) = -v · ∇v - (1/ρ) ∇p`. -/
theorem ge_velocity_eq {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) {ψ : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 1 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    {x : Space3} (hx : x ∈ Ω) :
    (1 / ψ.2.1 x) • ((geHamiltonianField ψ (geHamiltonianDeriv u ψ)).1 x -
        (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.1 x • (geHamiltonianDeriv u ψ).1 x) =
      -(fderiv ℝ (geHamiltonianDeriv u ψ).1 x ((geHamiltonianDeriv u ψ).1 x) +
        (1 / ψ.2.1 x) • ∇ (fun y ↦ pressFromU u (ψ.2.1 y) (ψ.2.2.2 y / ψ.2.1 y)
          (ψ.2.2.1 y / ψ.2.1 y)) x) := by
  rw [geHamiltonianField_momentum_eq hΩ hψ hρ hu hx, geHamiltonianField_snd_fst]
  have hcancel :
      -(TauCeti.PDE.divVec (fun y ↦ ψ.2.1 y • (geHamiltonianDeriv u ψ).1 y) x •
            (geHamiltonianDeriv u ψ).1 x +
          ψ.2.1 x • fderiv ℝ (geHamiltonianDeriv u ψ).1 x ((geHamiltonianDeriv u ψ).1 x) +
          ∇ (fun y ↦ pressFromU u (ψ.2.1 y) (ψ.2.2.2 y / ψ.2.1 y) (ψ.2.2.1 y / ψ.2.1 y)) x) -
        (-TauCeti.PDE.divVec (fun y ↦ ψ.2.1 y • (geHamiltonianDeriv u ψ).1 y) x) •
          (geHamiltonianDeriv u ψ).1 x =
      -(ψ.2.1 x • fderiv ℝ (geHamiltonianDeriv u ψ).1 x ((geHamiltonianDeriv u ψ).1 x) +
        ∇ (fun y ↦ pressFromU u (ψ.2.1 y) (ψ.2.2.2 y / ψ.2.1 y) (ψ.2.2.1 y / ψ.2.1 y)) x) := by
    rw [neg_smul, sub_neg_eq_add]
    abel
  rw [hcancel, smul_neg, smul_add, smul_smul, one_div_mul_cancel (hρ x hx).ne', one_smul]

private lemma differentiableAt_geHamiltonianDeriv_fst (u : ℝ → ℝ → ℝ → ℝ) {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    {x : Space3} (hx : x ∈ Ω) : DifferentiableAt ℝ (geHamiltonianDeriv u ψ).1 x := by
  rcases smoothPhaseFieldOn_one_differentiableAt hΩ hψ hx with ⟨hm, hdρ, _, _⟩
  exact (differentiableAt_div_fn (differentiableAt_const (1 : ℝ)) hdρ (hρ x hx).ne').smul hm

/-- Ideal Gibbs–Euler mass-density equation (`\eqref{prt}`): `∂_t ρ = -v · ∇ρ - ρ ∇ · v`. -/
theorem geHamiltonianField_density_eq (u : ℝ → ℝ → ℝ → ℝ) {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    {x : Space3} (hx : x ∈ Ω) :
    (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.1 x =
      -⟪(geHamiltonianDeriv u ψ).1 x, ∇ ψ.2.1 x⟫ -
        ψ.2.1 x * TauCeti.PDE.divVec (geHamiltonianDeriv u ψ).1 x := by
  have hdρ := (smoothPhaseFieldOn_one_differentiableAt hΩ hψ hx).2.1
  rw [geHamiltonianField_snd_fst,
    TauCeti.PDE.divVec_smul_fun hdρ (differentiableAt_geHamiltonianDeriv_fst u hΩ hψ hρ hx),
    real_inner_comm]
  ring

/-- Ideal Gibbs–Euler concentration equation (`\eqref{pct}`): `∂_t c̃ = -v · ∇c̃ - c̃ ∇ · v`. -/
theorem geHamiltonianField_conc_eq (u : ℝ → ℝ → ℝ → ℝ) {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    {x : Space3} (hx : x ∈ Ω) :
    (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.2.1 x =
      -⟪(geHamiltonianDeriv u ψ).1 x, ∇ ψ.2.2.1 x⟫ -
        ψ.2.2.1 x * TauCeti.PDE.divVec (geHamiltonianDeriv u ψ).1 x := by
  have hdc := (smoothPhaseFieldOn_one_differentiableAt hΩ hψ hx).2.2.1
  rw [geHamiltonianField_snd_snd_fst,
    TauCeti.PDE.divVec_smul_fun hdc (differentiableAt_geHamiltonianDeriv_fst u hΩ hψ hρ hx),
    real_inner_comm]
  ring

/-- Ideal Gibbs–Euler entropy equation (`\eqref{pst}`): `∂_t σ = -v · ∇σ - σ ∇ · v`. -/
theorem geHamiltonianField_entropy_eq (u : ℝ → ℝ → ℝ → ℝ) {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ) (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x)
    {x : Space3} (hx : x ∈ Ω) :
    (geHamiltonianField ψ (geHamiltonianDeriv u ψ)).2.2.2 x =
      -⟪(geHamiltonianDeriv u ψ).1 x, ∇ ψ.2.2.2 x⟫ -
        ψ.2.2.2 x * TauCeti.PDE.divVec (geHamiltonianDeriv u ψ).1 x := by
  have hdσ := (smoothPhaseFieldOn_one_differentiableAt hΩ hψ hx).2.2.2
  rw [geHamiltonianField_snd_snd_snd,
    TauCeti.PDE.divVec_smul_fun hdσ (differentiableAt_geHamiltonianDeriv_fst u hΩ hψ hρ hx),
    real_inner_comm]
  ring

/-! ### 3. Casimir Invariants, Euler-Homogeneous Functionals, and Entropy -/

/-- Characterization of Casimir invariants of the Gibbs–Euler bracket on an open domain `Ω`:
`{F, C}(ψ) = 0` for all test functionals `(F, ξF)` iff `J(ψ) (δC/δψ) = 0` everywhere on `Ω`. -/
theorem isCasimir_geBracket_iff {Ω : Set Space3} (hΩ : IsOpen Ω) {ψ : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 1 Ω ψ) {C : PhaseSpace → ℝ} {ξC : PhaseSpace}
    (hC : HasVariationalDerivOn Ω C ψ ξC) (hξC : SmoothPhaseFieldOn 1 Ω ξC) :
    (∀ (F : PhaseSpace → ℝ) (ξF : PhaseSpace),
        HasVariationalDerivOn Ω F ψ ξF → IsTestVariation Ω ξF → gePoissonBracket Ω F C ψ = 0) ↔
      ∀ x ∈ Ω, (geHamiltonianField ψ ξC).1 x = 0 ∧ (geHamiltonianField ψ ξC).2.1 x = 0 ∧
        (geHamiltonianField ψ ξC).2.2.1 x = 0 ∧ (geHamiltonianField ψ ξC).2.2.2 x = 0 := by
  rcases (smoothPhaseFieldOn_iff 1 Ω ψ).mp hψ with ⟨hs1, hs2, hs3, hs4⟩
  have hψc : ContinuousPhaseFieldOn Ω ψ := (continuousPhaseFieldOn_iff Ω ψ).mpr
    ⟨hs1.continuousOn, hs2.continuousOn, hs3.continuousOn, hs4.continuousOn⟩
  have hXc : ContinuousPhaseFieldOn Ω (geHamiltonianField ψ ξC) :=
    continuousPhaseFieldOn_geHamiltonianField hΩ hψ hξC
  constructor
  · intro hcas
    refine eq_zero_on_of_l2Pairing_eq_zero hΩ hXc fun δψ hδ ↦ ?_
    have hF := hasVariationalDerivOn_l2Pairing_aux hΩ hψc hδ
    rw [← geBracketFromDerivs_eq_l2Pairing hΩ hψ hξC hδ,
      ← gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hF hC]
    exact hcas (fun φ ↦ l2Pairing Ω φ δψ) δψ hF hδ
  · intro hz F ξF hF htF
    rw [gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hF hC,
      geBracketFromDerivs_eq_l2Pairing hΩ hψ hξC htF,
      l2Pairing_congr_on hΩ (ξ₂ := (0 : PhaseSpace)) (fun x hx ↦ (hz x hx).1)
        (fun x hx ↦ (hz x hx).2.1) (fun x hx ↦ (hz x hx).2.2.1)
        (fun x hx ↦ (hz x hx).2.2.2) ξF,
      l2Pairing_zero_left]

/-- Momentum-independent Casimir criterion (`\eqref{cascon}`): when `ξC.1 = 0` on `Ω`, `C` is a
Casimir invariant at `ψ` iff `ρ ∇ C_ρ + σ ∇ C_σ + c̃ ∇ C_{c̃} = 0` on `Ω`. -/
theorem isCasimir_geBracket_iff_of_fst_eq_zero {Ω : Set Space3} (hΩ : IsOpen Ω) {ψ : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 1 Ω ψ) {C : PhaseSpace → ℝ} {ξC : PhaseSpace}
    (hC : HasVariationalDerivOn Ω C ψ ξC) (hξC : SmoothPhaseFieldOn 1 Ω ξC)
    (hm : ∀ x ∈ Ω, ξC.1 x = 0) :
    (∀ (F : PhaseSpace → ℝ) (ξF : PhaseSpace),
        HasVariationalDerivOn Ω F ψ ξF → IsTestVariation Ω ξF → gePoissonBracket Ω F C ψ = 0) ↔
      ∀ x ∈ Ω, ψ.2.1 x • ∇ ξC.2.1 x + ψ.2.2.2 x • ∇ ξC.2.2.2 x + ψ.2.2.1 x • ∇ ξC.2.2.1 x = 0 := by
  rw [isCasimir_geBracket_iff hΩ hψ hC hξC]
  have hdiv_zero : ∀ {f : Space3 → ℝ} {x : Space3}, x ∈ Ω →
      TauCeti.PDE.divVec (fun y ↦ f y • ξC.1 y) x = 0 := fun {f x} hx ↦ by
    have hev : (fun y ↦ f y • ξC.1 y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      simp [hm y hy]
    rw [divVec_congr_eventuallyEq3 hev,
      TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp
  have hf_eq : ∀ x ∈ Ω, (geHamiltonianField ψ ξC).1 x =
      -(ψ.2.1 x • ∇ ξC.2.1 x + ψ.2.2.2 x • ∇ ξC.2.2.2 x + ψ.2.2.1 x • ∇ ξC.2.2.1 x) := fun x hx ↦ by
    have hgrad0 : ∀ j : Fin 3, ∇ (fun y ↦ ξC.1 y j) x = 0 := fun j ↦ by
      have hev : (fun y ↦ ξC.1 y j) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hΩ.mem_nhds hx] with y hy
        simp [hm y hy]
      rw [gradient_congr_eventuallyEq hev]
      apply ext_inner_right ℝ
      intro w
      rw [inner_gradient_left]; simp
    have hdivT0 : divTensor (fun y ↦ outerProd (ξC.1 y) (ψ.1 y)) x = 0 := by
      have hev : (fun y ↦ outerProd (ξC.1 y) (ψ.1 y)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hΩ.mem_nhds hx] with y hy
        ext h
        simp [outerProd_apply, hm y hy]
      rw [divTensor_congr_eventuallyEq hev, divTensor_def]
      simp
    rw [geHamiltonianField_fst, hdivT0]
    simp only [hgrad0, smul_zero, Finset.sum_const_zero, zero_add]
  constructor
  · intro hz x hx
    have h1 := (hz x hx).1
    rw [hf_eq x hx, neg_eq_zero] at h1
    exact h1
  · intro hcon x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf_eq x hx, hcon x hx, neg_zero]
    · rw [geHamiltonianField_snd_fst, hdiv_zero hx, neg_zero]
    · rw [geHamiltonianField_snd_snd_fst, hdiv_zero hx, neg_zero]
    · rw [geHamiltonianField_snd_snd_snd, hdiv_zero hx, neg_zero]

/-- Momentum-independent integral functional `ℭ[ψ] = ∫_Ω 𝒞(ρ, σ, c̃)`. -/
def eulerCasimir (𝒞 : ℝ → ℝ → ℝ → ℝ) (Ω : Set Space3) (ψ : PhaseSpace) : ℝ :=
  ∫ x in Ω, 𝒞 (ψ.2.1 x) (ψ.2.2.2 x) (ψ.2.2.1 x)

theorem eulerCasimir_def (𝒞 : ℝ → ℝ → ℝ → ℝ) (Ω : Set Space3) (ψ : PhaseSpace) :
    eulerCasimir 𝒞 Ω ψ = ∫ x in Ω, 𝒞 (ψ.2.1 x) (ψ.2.2.2 x) (ψ.2.2.1 x) := by
  rfl

/-- Variational derivative `(0, ∂_ρ 𝒞, ∂_{c̃} 𝒞, ∂_σ 𝒞)` of `eulerCasimir 𝒞 Ω`. -/
def eulerCasimirDeriv (𝒞 : ℝ → ℝ → ℝ → ℝ) (ψ : PhaseSpace) : PhaseSpace :=
  (0,
   fun x ↦ deriv (fun r ↦ 𝒞 r (ψ.2.2.2 x) (ψ.2.2.1 x)) (ψ.2.1 x),
   fun x ↦ deriv (fun c' ↦ 𝒞 (ψ.2.1 x) (ψ.2.2.2 x) c') (ψ.2.2.1 x),
   fun x ↦ deriv (fun s' ↦ 𝒞 (ψ.2.1 x) s' (ψ.2.2.1 x)) (ψ.2.2.2 x))

theorem eulerCasimirDeriv_def (𝒞 : ℝ → ℝ → ℝ → ℝ) (ψ : PhaseSpace) :
    eulerCasimirDeriv 𝒞 ψ =
      (0,
       fun x ↦ deriv (fun r ↦ 𝒞 r (ψ.2.2.2 x) (ψ.2.2.1 x)) (ψ.2.1 x),
       fun x ↦ deriv (fun c' ↦ 𝒞 (ψ.2.1 x) (ψ.2.2.2 x) c') (ψ.2.2.1 x),
       fun x ↦ deriv (fun s' ↦ 𝒞 (ψ.2.1 x) s' (ψ.2.2.1 x)) (ψ.2.2.2 x)) := by
  rfl

@[simp, grind =]
theorem eulerCasimirDeriv_fst (𝒞 : ℝ → ℝ → ℝ → ℝ) (ψ : PhaseSpace) (x : Space3) :
    (eulerCasimirDeriv 𝒞 ψ).1 x = 0 := by rfl

@[simp, grind =]
theorem eulerCasimirDeriv_snd_fst (𝒞 : ℝ → ℝ → ℝ → ℝ) (ψ : PhaseSpace) (x : Space3) :
    (eulerCasimirDeriv 𝒞 ψ).2.1 x =
      deriv (fun r ↦ 𝒞 r (ψ.2.2.2 x) (ψ.2.2.1 x)) (ψ.2.1 x) := by rfl

@[simp, grind =]
theorem eulerCasimirDeriv_snd_snd_fst (𝒞 : ℝ → ℝ → ℝ → ℝ) (ψ : PhaseSpace) (x : Space3) :
    (eulerCasimirDeriv 𝒞 ψ).2.2.1 x =
      deriv (fun c' ↦ 𝒞 (ψ.2.1 x) (ψ.2.2.2 x) c') (ψ.2.2.1 x) := by rfl

@[simp, grind =]
theorem eulerCasimirDeriv_snd_snd_snd (𝒞 : ℝ → ℝ → ℝ → ℝ) (ψ : PhaseSpace) (x : Space3) :
    (eulerCasimirDeriv 𝒞 ψ).2.2.2 x =
      deriv (fun s' ↦ 𝒞 (ψ.2.1 x) s' (ψ.2.2.1 x)) (ψ.2.2.2 x) := by rfl

private lemma eulerCasimir_partials_eq_fderiv {𝒞 : ℝ → ℝ → ℝ → ℝ} {q : ℝ × ℝ × ℝ}
    (hC : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ 𝒞 p.1 p.2.1 p.2.2) q) :
    let C : ℝ × ℝ × ℝ → ℝ := fun p ↦ 𝒞 p.1 p.2.1 p.2.2
    deriv (fun r ↦ 𝒞 r q.2.1 q.2.2) q.1 = fderiv ℝ C q (1, 0, 0) ∧
      deriv (fun s' ↦ 𝒞 q.1 s' q.2.2) q.2.1 = fderiv ℝ C q (0, 1, 0) ∧
      deriv (fun c' ↦ 𝒞 q.1 q.2.1 c') q.2.2 = fderiv ℝ C q (0, 0, 1) := by
  intro C
  have hC' : HasFDerivAt C (fderiv ℝ C q) q := hC.hasFDerivAt
  have d1 : HasDerivAt (fun r ↦ 𝒞 r q.2.1 q.2.2) (fderiv ℝ C q (1, 0, 0)) q.1 := by
    simpa only [C, Function.comp_def] using hC'.comp_hasDerivAt q.1
      ((hasDerivAt_id' q.1).prodMk
        ((hasDerivAt_const q.1 q.2.1).prodMk (hasDerivAt_const q.1 q.2.2)))
  have d2 : HasDerivAt (fun s' ↦ 𝒞 q.1 s' q.2.2) (fderiv ℝ C q (0, 1, 0)) q.2.1 := by
    simpa only [C, Function.comp_def] using hC'.comp_hasDerivAt q.2.1
      ((hasDerivAt_const q.2.1 q.1).prodMk
        ((hasDerivAt_id' q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2)))
  have d3 : HasDerivAt (fun c' ↦ 𝒞 q.1 q.2.1 c') (fderiv ℝ C q (0, 0, 1)) q.2.2 := by
    simpa only [C, Function.comp_def] using hC'.comp_hasDerivAt q.2.2
      ((hasDerivAt_const q.2.2 q.1).prodMk
        ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id' q.2.2)))
  exact ⟨d1.deriv, d2.deriv, d3.deriv⟩

private lemma fderiv_eulerCasimir_apply {𝒞 : ℝ → ℝ → ℝ → ℝ} {q : ℝ × ℝ × ℝ}
    (hC : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ 𝒞 p.1 p.2.1 p.2.2) q) (dq : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ 𝒞 p.1 p.2.1 p.2.2) q dq =
      dq.1 * deriv (fun r ↦ 𝒞 r q.2.1 q.2.2) q.1 +
        dq.2.1 * deriv (fun s' ↦ 𝒞 q.1 s' q.2.2) q.2.1 +
        dq.2.2 * deriv (fun c' ↦ 𝒞 q.1 q.2.1 c') q.2.2 := by
  rcases eulerCasimir_partials_eq_fderiv hC with ⟨e1, e2, e3⟩
  have hdec : dq = dq.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      dq.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + dq.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e1, e2, e3]
  conv_lhs => rw [hdec]
  simp only [map_add, map_smul, smul_eq_mul]

/-- Smoothness of `eulerCasimirDeriv 𝒞 ψ` on `Ω` for `C²` density `𝒞` and `C¹` field `ψ`. -/
theorem smoothPhaseFieldOn_eulerCasimirDeriv {𝒞 : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3}
    {ψ : PhaseSpace} (h𝒞 : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ 𝒞 q.1 q.2.1 q.2.2))
    (hψ : SmoothPhaseFieldOn 1 Ω ψ) :
    SmoothPhaseFieldOn 1 Ω (eulerCasimirDeriv 𝒞 ψ) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ 𝒞 q.1 q.2.1 q.2.2)) :=
    h𝒞.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)
  have hdiff : ∀ q : ℝ × ℝ × ℝ, DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ 𝒞 p.1 p.2.1 p.2.2) q :=
    fun q ↦ (h𝒞.differentiable (by norm_num)) q
  rcases (smoothPhaseFieldOn_iff 1 Ω ψ).mp hψ with ⟨_, hs2, hs3, hs4⟩
  let qMap : Space3 → ℝ × ℝ × ℝ := fun x ↦ (ψ.2.1 x, ψ.2.2.2 x, ψ.2.2.1 x)
  have hq : ContDiffOn ℝ 1 qMap Ω := hs2.prodMk (hs4.prodMk hs3)
  have h1 : ContDiffOn ℝ 1 (fun x ↦ (eulerCasimirDeriv 𝒞 ψ).2.1 x) Ω := by
    refine ((hfd.clm_apply (contDiff_const (c := ((1 : ℝ), (0 : ℝ), (0 : ℝ))))).contDiffOn.comp hq
      (Set.mapsTo_univ _ _)).congr fun x _ ↦ ?_
    exact (eulerCasimir_partials_eq_fderiv (hdiff (qMap x))).1
  have h2 : ContDiffOn ℝ 1 (fun x ↦ (eulerCasimirDeriv 𝒞 ψ).2.2.1 x) Ω := by
    refine ((hfd.clm_apply (contDiff_const (c := ((0 : ℝ), (0 : ℝ), (1 : ℝ))))).contDiffOn.comp hq
      (Set.mapsTo_univ _ _)).congr fun x _ ↦ ?_
    exact (eulerCasimir_partials_eq_fderiv (hdiff (qMap x))).2.2
  have h3 : ContDiffOn ℝ 1 (fun x ↦ (eulerCasimirDeriv 𝒞 ψ).2.2.2 x) Ω := by
    refine ((hfd.clm_apply (contDiff_const (c := ((0 : ℝ), (1 : ℝ), (0 : ℝ))))).contDiffOn.comp hq
      (Set.mapsTo_univ _ _)).congr fun x _ ↦ ?_
    exact (eulerCasimir_partials_eq_fderiv (hdiff (qMap x))).2.1
  exact (smoothPhaseFieldOn_iff 1 Ω _).mpr ⟨contDiffOn_const, h1, h2, h3⟩

/-- Variational derivative of `eulerCasimir 𝒞 Ω` at a continuous state `ψ`. -/
theorem hasVariationalDerivOn_eulerCasimir {𝒞 : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω)
    (h𝒞 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ 𝒞 q.1 q.2.1 q.2.2)) {ψ : PhaseSpace}
    (hψ : ContinuousPhaseFieldOn Ω ψ)
    (hint : IntegrableOn (fun x ↦ 𝒞 (ψ.2.1 x) (ψ.2.2.2 x) (ψ.2.2.1 x)) Ω volume) :
    HasVariationalDerivOn Ω (eulerCasimir 𝒞 Ω) ψ (eulerCasimirDeriv 𝒞 ψ) := by
  have hfd_cont : Continuous (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ 𝒞 q.1 q.2.1 q.2.2)) :=
    h𝒞.continuous_fderiv one_ne_zero
  have hdiff : ∀ q : ℝ × ℝ × ℝ, DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ 𝒞 p.1 p.2.1 p.2.2) q :=
    fun q ↦ (h𝒞.differentiable one_ne_zero) q
  rcases (continuousPhaseFieldOn_iff Ω ψ).mp hψ with ⟨_, hc2, hc3, hc4⟩
  have hcont_deriv : ContinuousPhaseFieldOn Ω (eulerCasimirDeriv 𝒞 ψ) := by
    let qMap : Space3 → ℝ × ℝ × ℝ := fun x ↦ (ψ.2.1 x, ψ.2.2.2 x, ψ.2.2.1 x)
    have hq : ContinuousOn qMap Ω := hc2.prodMk (hc4.prodMk hc3)
    refine (continuousPhaseFieldOn_iff Ω _).mpr ⟨continuousOn_const, ?_, ?_, ?_⟩
    · exact ((hfd_cont.clm_apply
          (continuous_const (y := ((1 : ℝ), (0 : ℝ), (0 : ℝ))))).continuousOn.comp
        hq (Set.mapsTo_univ _ _)).congr fun x _ ↦
        (eulerCasimir_partials_eq_fderiv (hdiff (qMap x))).1
    · exact ((hfd_cont.clm_apply
          (continuous_const (y := ((0 : ℝ), (0 : ℝ), (1 : ℝ))))).continuousOn.comp
        hq (Set.mapsTo_univ _ _)).congr fun x _ ↦
        (eulerCasimir_partials_eq_fderiv (hdiff (qMap x))).2.2
    · exact ((hfd_cont.clm_apply
          (continuous_const (y := ((0 : ℝ), (1 : ℝ), (0 : ℝ))))).continuousOn.comp
        hq (Set.mapsTo_univ _ _)).congr fun x _ ↦
        (eulerCasimir_partials_eq_fderiv (hdiff (qMap x))).2.1
  rw [hasVariationalDerivOn_iff]
  refine ⟨hcont_deriv, fun δψ hδ ↦ ?_⟩
  rcases (isTestVariation_iff Ω δψ).mp hδ with ⟨_, hd2, hd3, hd4, _⟩
  let K : Set Space3 := tsupport δψ.1 ∪ tsupport δψ.2.1 ∪ tsupport δψ.2.2.1 ∪ tsupport δψ.2.2.2
  rcases testVariation_compact_hull hδ with ⟨hK, hK_closed, hK_sub, hδ_zero⟩
  let Φ : ℝ → Space3 → ℝ := fun ε x ↦
    𝒞 ((ψ + ε • δψ).2.1 x) ((ψ + ε • δψ).2.2.2 x) ((ψ + ε • δψ).2.2.1 x)
  let Φ' : ℝ → Space3 → ℝ := fun ε x ↦
    ⟪(eulerCasimirDeriv 𝒞 (ψ + ε • δψ)).1 x, δψ.1 x⟫ +
      (eulerCasimirDeriv 𝒞 (ψ + ε • δψ)).2.1 x * δψ.2.1 x +
      (eulerCasimirDeriv 𝒞 (ψ + ε • δψ)).2.2.1 x * δψ.2.2.1 x +
      (eulerCasimirDeriv 𝒞 (ψ + ε • δψ)).2.2.2 x * δψ.2.2.2 x
  have h_cont : ∀ ε ∈ Metric.ball (0 : ℝ) 1, ContinuousOn (Φ ε) Ω := fun ε _ ↦ by
    have hq : ContinuousOn (fun x ↦
        ((ψ + ε • δψ).2.1 x, (ψ + ε • δψ).2.2.2 x, (ψ + ε • δψ).2.2.1 x)) Ω :=
      (hc2.add (hd2.continuous.continuousOn.const_smul ε)).prodMk
        ((hc4.add (hd4.continuous.continuousOn.const_smul ε)).prodMk
          (hc3.add (hd3.continuous.continuousOn.const_smul ε)))
    exact h𝒞.continuous.comp_continuousOn hq
  have h_cont' : ContinuousOn (fun p : ℝ × Space3 ↦ Φ' p.1 p.2)
      (Metric.closedBall 0 (1 / 2) ×ˢ K) := by
    let S : Set (ℝ × Space3) := Metric.closedBall 0 (1 / 2) ×ˢ K
    have hp2 : ContinuousOn (fun p : ℝ × Space3 ↦ (ψ + p.1 • δψ).2.1 p.2) S :=
      (hc2.comp continuousOn_snd fun p (hp : p ∈ S) ↦ hK_sub hp.2).add
        (continuousOn_fst.smul (hd2.continuous.comp continuous_snd).continuousOn)
    have hp3 : ContinuousOn (fun p : ℝ × Space3 ↦ (ψ + p.1 • δψ).2.2.1 p.2) S :=
      (hc3.comp continuousOn_snd fun p (hp : p ∈ S) ↦ hK_sub hp.2).add
        (continuousOn_fst.smul (hd3.continuous.comp continuous_snd).continuousOn)
    have hp4 : ContinuousOn (fun p : ℝ × Space3 ↦ (ψ + p.1 • δψ).2.2.2 p.2) S :=
      (hc4.comp continuousOn_snd fun p (hp : p ∈ S) ↦ hK_sub hp.2).add
        (continuousOn_fst.smul (hd4.continuous.comp continuous_snd).continuousOn)
    let qS : ℝ × Space3 → ℝ × ℝ × ℝ := fun p ↦
      ((ψ + p.1 • δψ).2.1 p.2, (ψ + p.1 • δψ).2.2.2 p.2, (ψ + p.1 • δψ).2.2.1 p.2)
    have hqS : ContinuousOn qS S := hp2.prodMk (hp4.prodMk hp3)
    have h1 : ContinuousOn (fun p : ℝ × Space3 ↦
        (eulerCasimirDeriv 𝒞 (ψ + p.1 • δψ)).2.1 p.2) S :=
      ((hfd_cont.clm_apply (continuous_const (y := ((1 : ℝ), (0 : ℝ), (0 : ℝ))))).continuousOn.comp
        hqS (Set.mapsTo_univ _ _)).congr fun p _ ↦
        (eulerCasimir_partials_eq_fderiv (hdiff (qS p))).1
    have h2 : ContinuousOn (fun p : ℝ × Space3 ↦
        (eulerCasimirDeriv 𝒞 (ψ + p.1 • δψ)).2.2.1 p.2) S :=
      ((hfd_cont.clm_apply (continuous_const (y := ((0 : ℝ), (0 : ℝ), (1 : ℝ))))).continuousOn.comp
        hqS (Set.mapsTo_univ _ _)).congr fun p _ ↦
        (eulerCasimir_partials_eq_fderiv (hdiff (qS p))).2.2
    have h3 : ContinuousOn (fun p : ℝ × Space3 ↦
        (eulerCasimirDeriv 𝒞 (ψ + p.1 • δψ)).2.2.2 p.2) S :=
      ((hfd_cont.clm_apply (continuous_const (y := ((0 : ℝ), (1 : ℝ), (0 : ℝ))))).continuousOn.comp
        hqS (Set.mapsTo_univ _ _)).congr fun p _ ↦
        (eulerCasimir_partials_eq_fderiv (hdiff (qS p))).2.1
    have hz : ContinuousOn (fun p : ℝ × Space3 ↦
        ⟪(eulerCasimirDeriv 𝒞 (ψ + p.1 • δψ)).1 p.2, δψ.1 p.2⟫) S := by
      simp only [eulerCasimirDeriv_fst, inner_zero_left]
      exact continuousOn_const
    exact ((hz.add (h1.mul (hd2.continuous.comp continuous_snd).continuousOn)).add
      (h2.mul (hd3.continuous.comp continuous_snd).continuousOn)).add
      (h3.mul (hd4.continuous.comp continuous_snd).continuousOn)
  have h_deriv : ∀ x ∈ K, ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Φ t x) (Φ' ε x) ε := fun x _ ε _ ↦ by
    let q0 : ℝ × ℝ × ℝ :=
      ((ψ + ε • δψ).2.1 x, (ψ + ε • δψ).2.2.2 x, (ψ + ε • δψ).2.2.1 x)
    have hlin : HasDerivAt (fun t : ℝ ↦
        ((ψ + t • δψ).2.1 x, (ψ + t • δψ).2.2.2 x, (ψ + t • δψ).2.2.1 x))
        (δψ.2.1 x, δψ.2.2.2 x, δψ.2.2.1 x) ε := by
      have d : ∀ a b : ℝ, HasDerivAt (fun t : ℝ ↦ a + t • b) b ε := fun a b ↦ by
        simpa using ((hasDerivAt_id ε).smul_const b).const_add a
      exact (d _ _).prodMk ((d _ _).prodMk (d _ _))
    have hc := (hdiff q0).hasFDerivAt.comp_hasDerivAt ε hlin
    rw [fderiv_eulerCasimir_apply (hdiff q0)] at hc
    dsimp only [q0] at hc
    refine hc.congr_deriv ?_
    simp only [Φ', eulerCasimirDeriv_fst, eulerCasimirDeriv_snd_fst,
      eulerCasimirDeriv_snd_snd_fst, eulerCasimirDeriv_snd_snd_snd, inner_zero_left, zero_add]
    ring
  have hda := hasDerivAt_integral_sub_of_compact_support hΩ hK hK_closed hK_sub
    (by simpa [Φ] using hint)
    (fun ε x hx ↦ by
      have hz := hδ_zero x hx.2
      simp [Φ, hz.2.1, hz.2.2.1, hz.2.2.2])
    (fun x hx ↦ by
      have hz := hδ_zero x hx.2
      simp [Φ', hz.2.1, hz.2.2.1, hz.2.2.2])
    one_pos h_cont h_cont' h_deriv
  simpa [eulerCasimir_def, Φ, Φ', l2Pairing_def] using hda

private lemma eulerCasimirDeriv_casimir_cond_of_euler_eq {𝒞 : ℝ → ℝ → ℝ → ℝ}
    {S : Set (ℝ × ℝ × ℝ)} (hS : IsOpen S)
    (h𝒞 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ 𝒞 q.1 q.2.1 q.2.2) S)
    (heuler : ∀ q ∈ S,
      q.1 * deriv (fun r ↦ 𝒞 r q.2.1 q.2.2) q.1 +
        q.2.1 * deriv (fun s' ↦ 𝒞 q.1 s' q.2.2) q.2.1 +
        q.2.2 * deriv (fun c' ↦ 𝒞 q.1 q.2.1 c') q.2.2 = 𝒞 q.1 q.2.1 q.2.2)
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ)
    (hmem : ∀ x ∈ Ω, (ψ.2.1 x, ψ.2.2.2 x, ψ.2.2.1 x) ∈ S) :
    ∀ x ∈ Ω, ψ.2.1 x • ∇ (eulerCasimirDeriv 𝒞 ψ).2.1 x +
      ψ.2.2.2 x • ∇ (eulerCasimirDeriv 𝒞 ψ).2.2.2 x +
      ψ.2.2.1 x • ∇ (eulerCasimirDeriv 𝒞 ψ).2.2.1 x = 0 := by
  let C : ℝ × ℝ × ℝ → ℝ := fun q ↦ 𝒞 q.1 q.2.1 q.2.2
  let C1 : ℝ × ℝ × ℝ → ℝ := fun q ↦ deriv (fun r ↦ 𝒞 r q.2.1 q.2.2) q.1
  let C2 : ℝ × ℝ × ℝ → ℝ := fun q ↦ deriv (fun s' ↦ 𝒞 q.1 s' q.2.2) q.2.1
  let C3 : ℝ × ℝ × ℝ → ℝ := fun q ↦ deriv (fun c' ↦ 𝒞 q.1 q.2.1 c') q.2.2
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ C) S :=
    h𝒞.fderiv_of_isOpen hS (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hdiffC : ∀ q ∈ S, DifferentiableAt ℝ C q := fun q hq ↦
    (h𝒞.contDiffAt (hS.mem_nhds hq)).differentiableAt (by norm_num)
  have hC1_cd : ContDiffOn ℝ 1 C1 S :=
    (hfd.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ), (0 : ℝ))))).congr fun q hq ↦
      (eulerCasimir_partials_eq_fderiv (hdiffC q hq)).1
  have hC2_cd : ContDiffOn ℝ 1 C2 S :=
    (hfd.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ), (0 : ℝ))))).congr fun q hq ↦
      (eulerCasimir_partials_eq_fderiv (hdiffC q hq)).2.1
  have hC3_cd : ContDiffOn ℝ 1 C3 S :=
    (hfd.clm_apply (contDiffOn_const (c := ((0 : ℝ), (0 : ℝ), (1 : ℝ))))).congr fun q hq ↦
      (eulerCasimir_partials_eq_fderiv (hdiffC q hq)).2.2
  have hgrad_q : ∀ q ∈ S, ∀ dq : ℝ × ℝ × ℝ,
      q.1 * fderiv ℝ C1 q dq + q.2.1 * fderiv ℝ C2 q dq + q.2.2 * fderiv ℝ C3 q dq = 0 := by
    intro q hq dq
    have hd1 : DifferentiableAt ℝ C1 q :=
      (hC1_cd.contDiffAt (hS.mem_nhds hq)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ C2 q :=
      (hC2_cd.contDiffAt (hS.mem_nhds hq)).differentiableAt one_ne_zero
    have hd3 : DifferentiableAt ℝ C3 q :=
      (hC3_cd.contDiffAt (hS.mem_nhds hq)).differentiableAt one_ne_zero
    have hev : (fun p : ℝ × ℝ × ℝ ↦ p.1 * C1 p + p.2.1 * C2 p + p.2.2 * C3 p) =ᶠ[𝓝 q] C := by
      filter_upwards [hS.mem_nhds hq] with p hp
      exact heuler p hp
    have hfd1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.1) (fst ℝ ℝ (ℝ × ℝ)) q := hasFDerivAt_fst
    have hfd2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1)
        ((fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))) q := hasFDerivAt_fst.comp q hasFDerivAt_snd
    have hfd3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2)
        ((snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))) q := hasFDerivAt_snd.comp q hasFDerivAt_snd
    have hfd_L :=
      ((hfd1.fun_mul hd1.hasFDerivAt).fun_add (hfd2.fun_mul hd2.hasFDerivAt)).fun_add
        (hfd3.fun_mul hd3.hasFDerivAt)
    have hfd_R : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.1 * C1 p + p.2.1 * C2 p + p.2.2 * C3 p)
        (fderiv ℝ C q) q :=
      (hdiffC q hq).hasFDerivAt.congr_of_eventuallyEq hev
    have happ := congr_arg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ ↦ L dq) (hfd_L.unique hfd_R)
    rw [fderiv_eulerCasimir_apply (hdiffC q hq)] at happ
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', comp_apply, smul_eq_mul] at happ
    change (q.1 * fderiv ℝ C1 q dq + C1 q * dq.1) + (q.2.1 * fderiv ℝ C2 q dq + C2 q * dq.2.1) +
        (q.2.2 * fderiv ℝ C3 q dq + C3 q * dq.2.2) =
      dq.1 * C1 q + dq.2.1 * C2 q + dq.2.2 * C3 q at happ
    linarith
  intro x hx
  rcases smoothPhaseFieldOn_one_differentiableAt hΩ hψ hx with ⟨_, hdρ, hdc, hdσ⟩
  let qMap : Space3 → ℝ × ℝ × ℝ := fun y ↦ (ψ.2.1 y, ψ.2.2.2 y, ψ.2.2.1 y)
  have hqMap : DifferentiableAt ℝ qMap x := hdρ.prodMk (hdσ.prodMk hdc)
  have hdC1 : DifferentiableAt ℝ C1 (qMap x) :=
    (hC1_cd.contDiffAt (hS.mem_nhds (hmem x hx))).differentiableAt one_ne_zero
  have hdC2 : DifferentiableAt ℝ C2 (qMap x) :=
    (hC2_cd.contDiffAt (hS.mem_nhds (hmem x hx))).differentiableAt one_ne_zero
  have hdC3 : DifferentiableAt ℝ C3 (qMap x) :=
    (hC3_cd.contDiffAt (hS.mem_nhds (hmem x hx))).differentiableAt one_ne_zero
  apply ext_inner_right ℝ
  intro w
  simp only [inner_add_left, real_inner_smul_left, inner_gradient_left, inner_zero_left]
  change ψ.2.1 x * fderiv ℝ (fun y ↦ C1 (qMap y)) x w +
      ψ.2.2.2 x * fderiv ℝ (fun y ↦ C2 (qMap y)) x w +
      ψ.2.2.1 x * fderiv ℝ (fun y ↦ C3 (qMap y)) x w = 0
  have hc1 : fderiv ℝ (fun y ↦ C1 (qMap y)) x = (fderiv ℝ C1 (qMap x)).comp (fderiv ℝ qMap x) :=
    (hdC1.hasFDerivAt.comp x hqMap.hasFDerivAt).fderiv
  have hc2 : fderiv ℝ (fun y ↦ C2 (qMap y)) x = (fderiv ℝ C2 (qMap x)).comp (fderiv ℝ qMap x) :=
    (hdC2.hasFDerivAt.comp x hqMap.hasFDerivAt).fderiv
  have hc3 : fderiv ℝ (fun y ↦ C3 (qMap y)) x = (fderiv ℝ C3 (qMap x)).comp (fderiv ℝ qMap x) :=
    (hdC3.hasFDerivAt.comp x hqMap.hasFDerivAt).fderiv
  rw [hc1, hc2, hc3]
  simp only [comp_apply]
  exact hgrad_q (qMap x) (hmem x hx) (fderiv ℝ qMap x w)

/-- Euler-homogeneous Casimir theorem (`\eqref{cascon}`): using `Manifold.euler_homogeneous_iff`,
any `C²` positively 1-homogeneous density `𝒞(ρ, σ, c̃)` satisfies
`ρ ∇ C_ρ + σ ∇ C_σ + c̃ ∇ C_{c̃} = 0` everywhere on open `Ω`. -/
theorem eulerCasimirDeriv_casimir_cond {𝒞 : ℝ → ℝ → ℝ → ℝ}
    (h𝒞 : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ 𝒞 q.1 q.2.1 q.2.2))
    (hhom : ∀ (q : ℝ × ℝ × ℝ) (t : ℝ), 0 < t →
      𝒞 (t * q.1) (t * q.2.1) (t * q.2.2) = t * 𝒞 q.1 q.2.1 q.2.2)
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ) :
    ∀ x ∈ Ω, ψ.2.1 x • ∇ (eulerCasimirDeriv 𝒞 ψ).2.1 x +
      ψ.2.2.2 x • ∇ (eulerCasimirDeriv 𝒞 ψ).2.2.2 x +
      ψ.2.2.1 x • ∇ (eulerCasimirDeriv 𝒞 ψ).2.2.1 x = 0 := by
  let C : ℝ × ℝ × ℝ → ℝ := fun q ↦ 𝒞 q.1 q.2.1 q.2.2
  have hrad : ∀ q : ℝ × ℝ × ℝ, Manifold.radDeriv C q = 1 * C q :=
    (Manifold.euler_homogeneous_iff (1 : ℝ) C (h𝒞.of_le (by norm_num))).mp fun q t ht ↦ by
      simpa only [Real.rpow_one, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, C] using hhom q t ht
  have heuler : ∀ q ∈ (Set.univ : Set (ℝ × ℝ × ℝ)),
      q.1 * deriv (fun r ↦ 𝒞 r q.2.1 q.2.2) q.1 +
        q.2.1 * deriv (fun s' ↦ 𝒞 q.1 s' q.2.2) q.2.1 +
        q.2.2 * deriv (fun c' ↦ 𝒞 q.1 q.2.1 c') q.2.2 = 𝒞 q.1 q.2.1 q.2.2 := fun q _ ↦ by
    have hr := hrad q
    rw [Manifold.radDeriv_def, fderiv_eulerCasimir_apply ((h𝒞.differentiable (by norm_num)) q),
      one_mul] at hr
    exact hr
  exact eulerCasimirDeriv_casimir_cond_of_euler_eq isOpen_univ h𝒞.contDiffOn heuler hΩ hψ
    fun _ _ ↦ Set.mem_univ _

/-- Weak Casimir invariance `{F, ℭ}(ψ) = 0` for any `C²` positively 1-homogeneous `eulerCasimir`. -/
theorem gePoissonBracket_eulerCasimir_right {𝒞 : ℝ → ℝ → ℝ → ℝ}
    (h𝒞 : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ 𝒞 q.1 q.2.1 q.2.2))
    (hhom : ∀ (q : ℝ × ℝ × ℝ) (t : ℝ), 0 < t →
      𝒞 (t * q.1) (t * q.2.1) (t * q.2.2) = t * 𝒞 q.1 q.2.1 q.2.2)
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψ)
    (hint : IntegrableOn (fun x ↦ 𝒞 (ψ.2.1 x) (ψ.2.2.2 x) (ψ.2.2.1 x)) Ω volume)
    {F : PhaseSpace → ℝ} {ξF : PhaseSpace} (hF : HasVariationalDerivOn Ω F ψ ξF) :
    gePoissonBracket Ω F (eulerCasimir 𝒞 Ω) ψ = 0 := by
  rcases (smoothPhaseFieldOn_iff 1 Ω ψ).mp hψ with ⟨hs1, hs2, hs3, hs4⟩
  have hψc : ContinuousPhaseFieldOn Ω ψ := (continuousPhaseFieldOn_iff Ω ψ).mpr
    ⟨hs1.continuousOn, hs2.continuousOn, hs3.continuousOn, hs4.continuousOn⟩
  have hC := hasVariationalDerivOn_eulerCasimir hΩ (h𝒞.of_le (by norm_num)) hψc hint
  have hcond := eulerCasimirDeriv_casimir_cond h𝒞 hhom hΩ hψ
  rw [gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hF hC, geBracketFromDerivs_def]
  rw [setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_, integral_zero]
  have hfd0 : fderiv ℝ (eulerCasimirDeriv 𝒞 ψ).1 x = 0 := by
    have hev : (eulerCasimirDeriv 𝒞 ψ).1 = 0 := rfl
    rw [hev]; simp
  have hzero :
      geBracketDensity ψ ξF (eulerCasimirDeriv 𝒞 ψ) x =
        -⟪ξF.1 x, ψ.2.1 x • ∇ (eulerCasimirDeriv 𝒞 ψ).2.1 x +
          ψ.2.2.2 x • ∇ (eulerCasimirDeriv 𝒞 ψ).2.2.2 x +
          ψ.2.2.1 x • ∇ (eulerCasimirDeriv 𝒞 ψ).2.2.1 x⟫ := by
    rw [geBracketDensity_apply, hfd0]
    simp only [eulerCasimirDeriv_fst, zero_apply, map_zero, sub_zero,
      inner_zero_left, inner_zero_right, inner_add_right, real_inner_smul_right]
    ring
  rw [hzero, hcond x hx, inner_zero_right, neg_zero]

/-- Smooth-boundary Gauss–Green Casimir invariance `{F, ℭ} = 0` on `IsCompactSmoothDomain Ω` for
any `C²` positively 1-homogeneous `eulerCasimir`. -/
theorem geBracketFromDerivs_eulerCasimir_right_of_isCompactSmoothDomain {𝒞 : ℝ → ℝ → ℝ → ℝ}
    (h𝒞 : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ 𝒞 q.1 q.2.1 q.2.2))
    (hhom : ∀ (q : ℝ × ℝ × ℝ) (t : ℝ), 0 < t →
      𝒞 (t * q.1) (t * q.2.1) (t * q.2.2) = t * 𝒞 q.1 q.2.1 q.2.2)
    {Ω W : Set Space3} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {ψ ξF : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 W ψ) (hξF : SmoothPhaseFieldOn 1 W ξF) :
    geBracketFromDerivs Ω ψ ξF (eulerCasimirDeriv 𝒞 ψ) = 0 := by
  have hξC := smoothPhaseFieldOn_eulerCasimirDeriv h𝒞 hψ
  have hcond := eulerCasimirDeriv_casimir_cond h𝒞 hhom hW hψ
  have hbc : ∀ x ∈ frontier Ω,
      ⟪(eulerCasimirDeriv 𝒞 ψ).1 x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ = 0 :=
    fun x _ ↦ by simp
  rw [geBracketFromDerivs_eq_l2Pairing_of_isCompactSmoothDomain hΩ hW hsub hψ hξF hξC hbc]
  rw [l2Pairing_def, setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_,
    integral_zero]
  have hxW : x ∈ W := hsub hx
  have hdiv0 : ∀ f : Space3 → ℝ,
      TauCeti.PDE.divVec (fun y ↦ f y • (eulerCasimirDeriv 𝒞 ψ).1 y) x = 0 := fun f ↦ by
    have hev : (fun y ↦ f y • (eulerCasimirDeriv 𝒞 ψ).1 y) = 0 := by ext y; simp
    rw [hev, TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp
  have hgrad0 : ∀ j : Fin 3, ∇ (fun y ↦ (eulerCasimirDeriv 𝒞 ψ).1 y j) x = 0 := fun j ↦ by
    have hev : (fun y ↦ (eulerCasimirDeriv 𝒞 ψ).1 y j) = 0 := by ext y; simp
    rw [hev]
    apply ext_inner_right ℝ; intro w; rw [inner_gradient_left]; simp
  have hdivT0 : divTensor (fun y ↦ outerProd ((eulerCasimirDeriv 𝒞 ψ).1 y) (ψ.1 y)) x = 0 := by
    have hev : (fun y ↦ outerProd ((eulerCasimirDeriv 𝒞 ψ).1 y) (ψ.1 y)) = 0 := by
      ext y h; simp [outerProd_apply]
    rw [hev, divTensor_def]; simp
  have hf0 : (geHamiltonianField ψ (eulerCasimirDeriv 𝒞 ψ)).1 x = 0 := by
    rw [geHamiltonianField_fst, hdivT0]
    simp only [hgrad0, smul_zero, Finset.sum_const_zero, zero_add]
    rw [show ψ.2.1 x • ∇ (eulerCasimirDeriv 𝒞 ψ).2.1 x +
        ψ.2.2.2 x • ∇ (eulerCasimirDeriv 𝒞 ψ).2.2.2 x +
        ψ.2.2.1 x • ∇ (eulerCasimirDeriv 𝒞 ψ).2.2.1 x = 0 from hcond x hxW, neg_zero]
  rw [hf0, geHamiltonianField_snd_fst, geHamiltonianField_snd_snd_fst,
    geHamiltonianField_snd_snd_snd, hdiv0, hdiv0, hdiv0]
  simp

/-- Specific-density Casimir family (`main.tex:583`): `𝒞(ρ, σ, c̃) = ρ f(σ / ρ, c̃ / ρ)` is
positively homogeneous of degree 1 on `{ρ > 0}` and satisfies `\eqref{cascon}` on `Ω` whenever
`0 < ψ.2.1 x`. -/
theorem specificDensityCasimir_euler_homogeneous {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    let 𝒞 : ℝ → ℝ → ℝ → ℝ := fun ρ σ cTilde ↦ ρ * f (σ / ρ) (cTilde / ρ)
    (∀ (q : ℝ × ℝ × ℝ) (t : ℝ), 0 < q.1 → 0 < t →
      𝒞 (t * q.1) (t * q.2.1) (t * q.2.2) = t * 𝒞 q.1 q.2.1 q.2.2) ∧
      ∀ {Ω : Set Space3}, IsOpen Ω → ∀ {ψ : PhaseSpace}, SmoothPhaseFieldOn 1 Ω ψ →
        (∀ x ∈ Ω, 0 < ψ.2.1 x) →
        ∀ x ∈ Ω, ψ.2.1 x • ∇ (eulerCasimirDeriv 𝒞 ψ).2.1 x +
          ψ.2.2.2 x • ∇ (eulerCasimirDeriv 𝒞 ψ).2.2.2 x +
          ψ.2.2.1 x • ∇ (eulerCasimirDeriv 𝒞 ψ).2.2.1 x = 0 := by
  intro 𝒞
  have hhom : ∀ (q : ℝ × ℝ × ℝ) (t : ℝ), 0 < q.1 → 0 < t →
      𝒞 (t * q.1) (t * q.2.1) (t * q.2.2) = t * 𝒞 q.1 q.2.1 q.2.2 := fun q t _ ht ↦ by
    dsimp [𝒞]
    rw [mul_div_mul_left _ _ ht.ne', mul_div_mul_left _ _ ht.ne', mul_assoc]
  refine ⟨hhom, fun {Ω} hΩ {ψ} hψ hρ ↦ ?_⟩
  let S : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1}
  have h𝒞_cd : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ 𝒞 q.1 q.2.1 q.2.2) S := by
    have hq_ne : ∀ q ∈ S, q.1 ≠ 0 := fun q hq ↦ (Set.mem_ofPred_eq.mp hq).ne'
    have hpair : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (q.2.1 / q.1, q.2.2 / q.1)) S :=
      ((contDiffOn_fst.comp contDiffOn_snd fun _ _ ↦ Set.mem_univ _).div contDiffOn_fst
          hq_ne).prodMk
        ((contDiffOn_snd.comp contDiffOn_snd fun _ _ ↦ Set.mem_univ _).div contDiffOn_fst hq_ne)
    exact contDiffOn_fst.mul (hf.contDiffOn.comp hpair fun _ _ ↦ Set.mem_univ _)
  have heuler : ∀ q ∈ S,
      q.1 * deriv (fun r ↦ 𝒞 r q.2.1 q.2.2) q.1 +
        q.2.1 * deriv (fun s' ↦ 𝒞 q.1 s' q.2.2) q.2.1 +
        q.2.2 * deriv (fun c' ↦ 𝒞 q.1 q.2.1 c') q.2.2 = 𝒞 q.1 q.2.1 q.2.2 := fun q hq ↦ by
    have hdiffC : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ 𝒞 p.1 p.2.1 p.2.2) q :=
      (h𝒞_cd.contDiffAt (isOpen_posFst.mem_nhds hq)).differentiableAt (by norm_num)
    have hd1 : HasDerivAt (fun t : ℝ ↦ 𝒞 (t * q.1) (t * q.2.1) (t * q.2.2))
        (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ 𝒞 p.1 p.2.1 p.2.2) q q) 1 := by
      have hq1 : (1 * q.1, 1 * q.2.1, 1 * q.2.2) = q := by simp
      have hp : HasDerivAt (fun t : ℝ ↦ (t * q.1, t * q.2.1, t * q.2.2)) q 1 := by
        simpa using ((hasDerivAt_id' (1 : ℝ)).mul_const q.1).prodMk
          (((hasDerivAt_id' (1 : ℝ)).mul_const q.2.1).prodMk
            ((hasDerivAt_id' (1 : ℝ)).mul_const q.2.2))
      have hdiffC' : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ 𝒞 p.1 p.2.1 p.2.2)
          (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ 𝒞 p.1 p.2.1 p.2.2) q) (1 * q.1, 1 * q.2.1, 1 * q.2.2) := by
        rw [hq1]; exact hdiffC.hasFDerivAt
      simpa only [Function.comp_def] using hdiffC'.comp_hasDerivAt 1 hp
    have hd2 : HasDerivAt (fun t : ℝ ↦ 𝒞 (t * q.1) (t * q.2.1) (t * q.2.2))
        (𝒞 q.1 q.2.1 q.2.2) 1 := by
      have hev : (fun t : ℝ ↦ 𝒞 (t * q.1) (t * q.2.1) (t * q.2.2)) =ᶠ[𝓝 (1 : ℝ)]
          fun t ↦ t * 𝒞 q.1 q.2.1 q.2.2 := by
        filter_upwards [Ioi_mem_nhds one_pos] with t ht using hhom q t hq ht
      have hmul : HasDerivAt (fun t : ℝ ↦ t * 𝒞 q.1 q.2.1 q.2.2) (𝒞 q.1 q.2.1 q.2.2) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const (𝒞 q.1 q.2.1 q.2.2)
      exact hmul.congr_of_eventuallyEq hev
    rw [← hd1.unique hd2, fderiv_eulerCasimir_apply hdiffC q]
  exact eulerCasimirDeriv_casimir_cond_of_euler_eq isOpen_posFst h𝒞_cd heuler hΩ hψ hρ

/-- Total thermodynamic entropy functional (`\eqref{entsi}`): `S[ψ] = ∫_Ω σ`. -/
def geEntropy (Ω : Set Space3) (ψ : PhaseSpace) : ℝ :=
  ∫ x in Ω, ψ.2.2.2 x

theorem geEntropy_def (Ω : Set Space3) (ψ : PhaseSpace) :
    geEntropy Ω ψ = ∫ x in Ω, ψ.2.2.2 x := by rfl

/-- Variational derivative `δS / δψ = (0, 0, 0, 1)` of `geEntropy`. -/
theorem hasVariationalDerivOn_geEntropy {Ω : Set Space3} {ψ : PhaseSpace}
    (hint : IntegrableOn ψ.2.2.2 Ω volume) :
    HasVariationalDerivOn Ω (geEntropy Ω) ψ (0, 0, 0, 1) := by
  rw [hasVariationalDerivOn_iff]
  refine ⟨(continuousPhaseFieldOn_iff Ω _).mpr
    ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const⟩,
    fun δψ hδ ↦ ?_⟩
  rcases (isTestVariation_iff Ω δψ).mp hδ with ⟨_, _, _, hd4, _, _, _, hk4, _, _, _, hs4⟩
  have hδ4_int : IntegrableOn δψ.2.2.2 Ω volume :=
    (hd4.continuous.integrable_of_hasCompactSupport hk4).integrableOn
  have heq : (fun ε : ℝ ↦ geEntropy Ω (ψ + ε • δψ)) =
      fun ε ↦ geEntropy Ω ψ + ε * l2Pairing Ω (0, 0, 0, 1) δψ := by
    ext ε
    have hl : l2Pairing Ω (0, 0, 0, 1) δψ = ∫ x in Ω, δψ.2.2.2 x := by
      simp [l2Pairing_def]
    rw [geEntropy_def, geEntropy_def, hl]
    change ∫ x in Ω, (ψ.2.2.2 x + ε * δψ.2.2.2 x) =
      (∫ x in Ω, ψ.2.2.2 x) + ε * ∫ x in Ω, δψ.2.2.2 x
    rw [integral_add hint (hδ4_int.const_mul ε), integral_const_mul]
  rw [heq]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (l2Pairing Ω (0, 0, 0, 1) δψ)).const_add
    (geEntropy Ω ψ)

private lemma geBracketDensity_entropyDeriv_eq_zero (ψ ξF : PhaseSpace) (x : Space3) :
    geBracketDensity ψ ξF (0, 0, 0, 1) x = 0 := by
  have h1 : ∇ (fun _ : Space3 ↦ (1 : ℝ)) x = 0 := by
    apply ext_inner_right ℝ; intro w; rw [inner_gradient_left]; simp
  have h0 : ∇ (0 : Space3 → ℝ) x = 0 := by
    apply ext_inner_right ℝ; intro w; rw [inner_gradient_left]; simp
  rw [geBracketDensity_apply]
  change -(⟪ψ.1 x, fderiv ℝ (0 : Space3 → Space3) x (ξF.1 x) - fderiv ℝ ξF.1 x 0⟫ +
    ψ.2.1 x * (⟪ξF.1 x, ∇ (0 : Space3 → ℝ) x⟫ - ⟪0, ∇ ξF.2.1 x⟫) +
    ψ.2.2.2 x * (⟪ξF.1 x, ∇ (fun _ : Space3 ↦ (1 : ℝ)) x⟫ - ⟪0, ∇ ξF.2.2.2 x⟫) +
    ψ.2.2.1 x * (⟪ξF.1 x, ∇ (0 : Space3 → ℝ) x⟫ - ⟪0, ∇ ξF.2.2.1 x⟫)) = 0
  rw [h1, h0]
  simp

/-- Unconditional Casimir invariance `{F, S}(ψ) = 0` of total entropy `geEntropy` on open `Ω`. -/
theorem gePoissonBracket_geEntropy_right {Ω : Set Space3} (hΩ : IsOpen Ω) {ψ : PhaseSpace}
    (hint : IntegrableOn ψ.2.2.2 Ω volume) {F : PhaseSpace → ℝ} {ξF : PhaseSpace}
    (hF : HasVariationalDerivOn Ω F ψ ξF) :
    gePoissonBracket Ω F (geEntropy Ω) ψ = 0 := by
  rw [gePoissonBracket_eq_of_hasVariationalDerivOn hΩ hF
      (hasVariationalDerivOn_geEntropy hint),
    geBracketFromDerivs_def]
  simp [geBracketDensity_entropyDeriv_eq_zero]

/-- Gauss–Green / pointwise Casimir invariance `{F, S} = 0` on `IsCompactSmoothDomain Ω`. -/
theorem geBracketFromDerivs_geEntropy_right_of_isCompactSmoothDomain (Ω : Set Space3)
    (ψ ξF : PhaseSpace) : geBracketFromDerivs Ω ψ ξF (0, 0, 0, 1) = 0 := by
  rw [geBracketFromDerivs_def]
  simp [geBracketDensity_entropyDeriv_eq_zero]

end

end Papers.arxiv_2402_11116
