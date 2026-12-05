module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v1),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2411_04990.SequentialGradientFlow

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Euclidean.Circle
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Convergence Theorems for Sequential Gradient-Like Flows on the Torus

Main convergence theorems (`Lemma \ref{lemma:convergence}`) of Karagodin, Polyanskiy, and Rigollet
(`arXiv:2411.04990v1`, Section 5.2, lines 765–777; proved in Section
`\ref{sec:proof_lemma_convergence}`, lines 1618–1679), establishing almost-everywhere exponential
convergence to a strongly stable critical point in $\mathbb{R}^n$,
$(\mathrm{AddCircle}(2\pi))^n$, and $(\mathbb{S}^1)^n$.

## Main declarations

- `Papers.«arxiv-2411.04990».lemma_convergence_ae_real`: Lebesgue almost-everywhere exponential
  convergence on $\mathbb{R}^n$ for all forward (hence global) solutions.
- `Papers.«arxiv-2411.04990».lemma_convergence_ae_addCircle`: almost-everywhere exponential
  convergence on $(\mathrm{AddCircle}(2\pi))^n$ for any initial law absolutely continuous with
  respect to the product Haar measure `addCircleTorusMeasure n`.
- `Papers.«arxiv-2411.04990».lemma_convergence_ae_sphere`: almost-everywhere exponential
  convergence on $(\mathbb{S}^1)^n$ for any initial law absolutely continuous with respect to the
  product uniform spherical measure `sphereCircleTorusMeasure n`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2411.04990v1`),
Section 5.2 (`Lemma \ref{lemma:convergence}`, lines 765–777) and Section
`\ref{sec:proof_lemma_convergence}` (lines 1618–1679).

## Formalization notes

- In `Lemma \ref{lemma:convergence}` (line 771), the energies $E_k$ are assumed $C^1$, whereas the
  proof requires $C^1$ regularity of the vector field `seqGradPrefixField` ($E_k \in C^2$).
  See `Papers/arxiv-2411.04990/SequentialGradientCounterexample.lean` for an explicit $C^1$
  counterexample.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_04990

open Filter MeasureTheory Metric Polynomial Real Set Topology
open scoped BigOperators ContDiff ENNReal Matrix NNReal

/-! ### Main Theorems (`Lemma \ref{lemma:convergence}`) -/

section MainConvergenceTheorems

/-- **Convergence of sequential gradient-like flows (`Lemma \ref{lemma:convergence}`, real/periodic
formulation)**: for any `n`-particle $2\pi$-periodic causal sequential system with $E_k \in C^2$,
$Z_k \in C^1$ uniformly bounded in $(c_{\mathrm{low}}, C_{\mathrm{high}})$, isolated 1D critical
points, and hyperbolic dichotomy at all prefix equilibria, for almost every initial angle
$\phi_0 \in \mathbb{R}^n$ with respect to Lebesgue measure (and hence every measure $\mu_0 \ll
\mathrm{volume}$), every forward/global solution $\phi(t)$ converges exponentially fast to a
strongly stable critical point $\phi^* \in \mathbb{R}^n$. -/
theorem lemma_convergence_ae_real {n : ℕ} {E Z : Fin n → (Fin n → ℝ) → ℝ}
    {c_low C_high : ℝ}
    (hE_per : ∀ (k i : Fin n) (φ : Fin n → ℝ),
      E k (Function.update φ i (φ i + 2 * Real.pi)) = E k φ)
    (hZ_per : ∀ (k i : Fin n) (φ : Fin n → ℝ),
      Z k (Function.update φ i (φ i + 2 * Real.pi)) = Z k φ)
    (hE_causal : ∀ (k : Fin n) (φ ψ : Fin n → ℝ), (∀ j : Fin n, j ≤ k → φ j = ψ j) →
      E k φ = E k ψ)
    (hZ_causal : ∀ (k : Fin n) (φ ψ : Fin n → ℝ), (∀ j : Fin n, j ≤ k → φ j = ψ j) →
      Z k φ = Z k ψ)
    (hE_reg : ∀ k : Fin n, ContDiff ℝ 2 (E k))
    (hZ_reg : ∀ k : Fin n, ContDiff ℝ 1 (Z k))
    (hc_pos : 0 < c_low)
    (hZ_bounds : ∀ (k : Fin n) (φ : Fin n → ℝ), c_low < Z k φ ∧ Z k φ < C_high)
    (h_isol : ∀ (k : Fin n) (φ : Fin n → ℝ) (ψ : ℝ),
      deriv (fun s : ℝ ↦ E k (Function.update φ k s)) ψ = 0 →
      ∃ δ > 0, ∀ ψ' : ℝ, |ψ' - ψ| < δ →
        deriv (fun s : ℝ ↦ E k (Function.update φ k s)) ψ' = 0 → ψ' = ψ)
    (h_dich : ∀ (m : ℕ) (hm : m ≤ n) (p : Fin m → ℝ),
      seqGradPrefixField E Z m hm p = 0 →
      IsStronglyStableCritPt (seqGradPrefixField E Z m hm) p ∨
        IsStronglyUnstableCritPt (seqGradPrefixField E Z m hm) p) :
    ∀ᵐ φ₀ : Fin n → ℝ ∂(volume : Measure (Fin n → ℝ)),
      ∃ φ_star : Fin n → ℝ, IsStronglyStableCritPt (seqGradField E Z) φ_star ∧
        ∃ C > 0, ∃ α > 0, ∀ φ : ℝ → Fin n → ℝ, φ 0 = φ₀ →
          IsSeqGradForwardSolution E Z φ →
          ∀ t : ℝ, 0 ≤ t → ‖φ t - φ_star‖ ≤ C * Real.exp (-α * t) := by
  have hF_cd : ContDiff ℝ 1 (seqGradPrefixField E Z n le_rfl) :=
    contDiff_one_seqGradPrefixField hE_reg hZ_reg hc_pos hZ_bounds n le_rfl
  have hF_per : ∀ (i : Fin n) (u : Fin n → ℝ),
      seqGradPrefixField E Z n le_rfl (Function.update u i (u i + 2 * Real.pi)) =
        seqGradPrefixField E Z n le_rfl u :=
    periodic_seqGradPrefixField hE_per hZ_per hE_causal hZ_causal n le_rfl
  obtain ⟨K, hLip⟩ := lipschitzWith_of_contDiff_one_periodic hF_cd hF_per
  have hLip' : LipschitzWith K (seqGradField E Z) := by
    rwa [← seqGradPrefixField_self E Z]
  have h_ae := inductive_prefix_convergence hE_per hZ_per hE_causal hZ_causal hE_reg hZ_reg
    hc_pos hZ_bounds h_isol h_dich n le_rfl
  filter_upwards [h_ae] with φ₀ hφ₀
  rcases hφ₀ with ⟨p, hp_stab, C, hC, α, hα, hexp⟩
  rw [seqGradPrefixField_self] at hp_stab
  refine ⟨p, hp_stab, C, hC, α, hα, fun φ hφ0 hsol t ht ↦ ?_⟩
  rw [flow_eq_of_isSeqGradForwardSolution hLip' hsol ht, hφ0]
  have hexp_t := hexp t ht K hLip
  simpa only [seqGradPrefixField_self] using hexp_t

/-- **Convergence of sequential gradient-like flows on the additive torus (`(AddCircle (2π))^n`)**:
under any probability measure `μ₀ ≪ addCircleTorusMeasure n`, for `μ₀`-almost every
`x₀ : Fin n → AddCircle (2π)`, every lift `φ₀` of `x₀` in `[0, 2π)^n` admits exponential
convergence of the ODE trajectory `φ(t)` to a strongly stable critical point `φ^*` (and hence
`(fun t k ↦ (φ t k : AddCircle (2π)))` converges in `(AddCircle (2π))^n` to
`(fun k ↦ (φ^* k : AddCircle (2π)))`). -/
theorem lemma_convergence_ae_addCircle {n : ℕ} {E Z : Fin n → (Fin n → ℝ) → ℝ}
    {c_low C_high : ℝ}
    (hE_per : ∀ (k i : Fin n) (φ : Fin n → ℝ),
      E k (Function.update φ i (φ i + 2 * Real.pi)) = E k φ)
    (hZ_per : ∀ (k i : Fin n) (φ : Fin n → ℝ),
      Z k (Function.update φ i (φ i + 2 * Real.pi)) = Z k φ)
    (hE_causal : ∀ (k : Fin n) (φ ψ : Fin n → ℝ), (∀ j : Fin n, j ≤ k → φ j = ψ j) →
      E k φ = E k ψ)
    (hZ_causal : ∀ (k : Fin n) (φ ψ : Fin n → ℝ), (∀ j : Fin n, j ≤ k → φ j = ψ j) →
      Z k φ = Z k ψ)
    (hE_reg : ∀ k : Fin n, ContDiff ℝ 2 (E k))
    (hZ_reg : ∀ k : Fin n, ContDiff ℝ 1 (Z k))
    (hc_pos : 0 < c_low)
    (hZ_bounds : ∀ (k : Fin n) (φ : Fin n → ℝ), c_low < Z k φ ∧ Z k φ < C_high)
    (h_isol : ∀ (k : Fin n) (φ : Fin n → ℝ) (ψ : ℝ),
      deriv (fun s : ℝ ↦ E k (Function.update φ k s)) ψ = 0 →
      ∃ δ > 0, ∀ ψ' : ℝ, |ψ' - ψ| < δ →
        deriv (fun s : ℝ ↦ E k (Function.update φ k s)) ψ' = 0 → ψ' = ψ)
    (h_dich : ∀ (m : ℕ) (hm : m ≤ n) (p : Fin m → ℝ),
      seqGradPrefixField E Z m hm p = 0 →
      IsStronglyStableCritPt (seqGradPrefixField E Z m hm) p ∨
        IsStronglyUnstableCritPt (seqGradPrefixField E Z m hm) p)
    (μ₀ : Measure (Fin n → AddCircle (2 * Real.pi)))
    (hμ₀ : μ₀ ≪ addCircleTorusMeasure n) :
    ∀ᵐ x₀ : Fin n → AddCircle (2 * Real.pi) ∂μ₀,
      ∀ φ₀ : Fin n → ℝ, (∀ k : Fin n, (φ₀ k : AddCircle (2 * Real.pi)) = x₀ k) →
        ∃ φ_star : Fin n → ℝ, IsStronglyStableCritPt (seqGradField E Z) φ_star ∧
          ∃ C > 0, ∃ α > 0, ∀ φ : ℝ → Fin n → ℝ, φ 0 = φ₀ →
            IsSeqGradForwardSolution E Z φ →
            (∀ t : ℝ, 0 ≤ t → ‖φ t - φ_star‖ ≤ C * Real.exp (-α * t)) ∧
            Filter.Tendsto (fun t : ℝ ↦ fun k : Fin n ↦ (φ t k : AddCircle (2 * Real.pi)))
              Filter.atTop (𝓝 (fun k : Fin n ↦ (φ_star k : AddCircle (2 * Real.pi)))) := by
  have _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have h_real := lemma_convergence_ae_real hE_per hZ_per hE_causal hZ_causal hE_reg hZ_reg
    hc_pos hZ_bounds h_isol h_dich
  let P_good : (Fin n → ℝ) → Prop := fun φ₀ ↦
    ∃ φ_star : Fin n → ℝ, IsStronglyStableCritPt (seqGradField E Z) φ_star ∧
      ∃ C > 0, ∃ α > 0, ∀ φ : ℝ → Fin n → ℝ, φ 0 = φ₀ →
        IsSeqGradForwardSolution E Z φ → ∀ t : ℝ, 0 ≤ t → ‖φ t - φ_star‖ ≤ C * Real.exp (-α * t)
  have h_shift_good : ∀ (q : Fin n → ℤ) (φ₀ : Fin n → ℝ),
      P_good φ₀ → P_good (fun k ↦ φ₀ k + (q k : ℝ) * (2 * Real.pi)) := by
    intro q φ₀ ⟨φ_star, hstab, C, hC, α, hα, hsol_exp⟩
    let shift : Fin n → ℝ := fun k ↦ (q k : ℝ) * (2 * Real.pi)
    let p' : Fin n → ℝ := φ_star + shift
    have hF_shift : ∀ v : Fin n → ℝ, seqGradField E Z (v + shift) = seqGradField E Z v := by
      intro v
      suffices h_sum : ∀ (s : Finset (Fin n)) (w : Fin n → ℝ),
          seqGradField E Z (fun k ↦ w k + if k ∈ s then shift k else 0) = seqGradField E Z w by
        have h_eq : (v + shift) =
            fun k ↦ v k + if k ∈ (Finset.univ : Finset (Fin n)) then shift k else 0 := by
          ext k; simp
        rw [h_eq]
        exact h_sum Finset.univ v
      intro s
      induction s using Finset.induction with
      | empty => intro w; simp
      | @insert i s hi ih =>
        intro w
        let w' : Fin n → ℝ := fun k ↦ w k + if k ∈ s then shift k else 0
        have heq_upd : (fun k ↦ w k + if k ∈ insert i s then shift k else 0) =
            Function.update w' i (w' i + (q i : ℝ) * (2 * Real.pi)) := by
          ext k
          by_cases hk : k = i
          · subst hk; simp [w', hi, shift]
          · simp [w', hk]
        rw [heq_upd]
        have hper_i : seqGradField E Z (Function.update w' i (w' i + (q i : ℝ) * (2 * Real.pi))) =
            seqGradField E Z w' := by
          have h1 : ∀ (i' : Fin n) (u : Fin n → ℝ),
              seqGradField E Z (Function.update u i' (u i' + 2 * Real.pi)) =
                seqGradField E Z u := by
            intro i' u
            simpa only [seqGradPrefixField_self] using
              periodic_seqGradPrefixField hE_per hZ_per hE_causal hZ_causal n le_rfl i' u
          exact periodic_update_zsmul h1 i (q i) w'
        rw [hper_i]
        exact ih w
    have hstab' : IsStronglyStableCritPt (seqGradField E Z) p' := by
      rw [isStronglyStableCritPt_iff] at hstab ⊢
      refine ⟨by rw [show p' = φ_star + shift from rfl, hF_shift, hstab.1], fun z hz ↦ ?_⟩
      have hfd_shift : fderiv ℝ (seqGradField E Z) p' = fderiv ℝ (seqGradField E Z) φ_star := by
        have hcd : ContDiff ℝ 1 (seqGradField E Z) := by
          simpa only [seqGradPrefixField_self] using
            contDiff_one_seqGradPrefixField hE_reg hZ_reg hc_pos hZ_bounds n le_rfl
        have h1 : HasFDerivAt (fun v : Fin n → ℝ ↦ v + shift)
            (ContinuousLinearMap.id ℝ (Fin n → ℝ)) φ_star :=
          (hasFDerivAt_id φ_star).add_const shift
        have h2 := ((hcd.differentiable one_ne_zero p').hasFDerivAt).comp φ_star h1
        have hfun : (fun v : Fin n → ℝ ↦ seqGradField E Z (v + shift)) = seqGradField E Z :=
          funext hF_shift
        simpa [Function.comp_def, hfun, p'] using h2.fderiv.symm
      rw [hfd_shift] at hz
      exact hstab.2 z hz
    refine ⟨p', hstab', C, hC, α, hα, fun φ hφ0 hsol t ht ↦ ?_⟩
    let ψ : ℝ → Fin n → ℝ := fun s ↦ φ s - shift
    have hψ0 : ψ 0 = φ₀ := by
      ext k
      simp [ψ, hφ0, shift]
    have hψ_sol : IsSeqGradForwardSolution E Z ψ :=
      (isSeqGradForwardSolution_iff E Z ψ).mpr fun s hs k ↦ by
        have hd := (isSeqGradForwardSolution_iff E Z φ).mp hsol s hs k
        refine (hd.sub_const (shift k)).congr_deriv ?_
        have heq_f : φ s = ψ s + shift := by ext j; simp [ψ]
        rw [heq_f, hF_shift]
    have hexp_ψ := hsol_exp ψ hψ0 hψ_sol t ht
    have hdiff_eq : φ t - p' = ψ t - φ_star := by
      ext k
      simp [ψ, p']
      ring
    rw [hdiff_eq]
    exact hexp_ψ
  let ψ₁ : AddCircle (2 * Real.pi) → ℝ := fun a ↦ (AddCircle.equivIoc (2 * Real.pi) 0 a).1
  let ψ : (Fin n → AddCircle (2 * Real.pi)) → (Fin n → ℝ) := fun x k ↦ ψ₁ (x k)
  have hψ₁_meas : Measurable ψ₁ :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (T := 2 * Real.pi) 0).measurable
  have hψ_meas : Measurable ψ := measurable_pi_iff.mpr fun k ↦ hψ₁_meas.comp (measurable_pi_apply k)
  let c : ℝ≥0∞ := (ENNReal.ofReal (2 * Real.pi))⁻¹
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))
  have h_map_vol : (volume : Measure (AddCircle (2 * Real.pi))).map ψ₁ = ν := by
    have hcomp : ψ₁ = Subtype.val ∘ AddCircle.equivIoc (2 * Real.pi) 0 := rfl
    have h_meas_ioc : Measurable (AddCircle.equivIoc (2 * Real.pi) 0) :=
      (AddCircle.measurableEquivIoc (T := 2 * Real.pi) 0).measurable
    rw [hcomp, ← Measure.map_map measurable_subtype_coe h_meas_ioc,
      (AddCircle.measurePreserving_equivIoc (T := 2 * Real.pi) (a := 0)).map_eq,
      map_comap_subtype_coe measurableSet_Ioc, zero_add]
  have h_map_haar :
      (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))).map ψ₁ = c • ν := by
    rw [AddCircle.haarAddCircle_eq_smul_volume, Measure.map_smul _ hψ₁_meas.aemeasurable, h_map_vol]
  have hc_ne_top : c ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have _ : IsFiniteMeasure (c • ν) := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc_ne_top.lt_top (measure_lt_top ν Set.univ)
  have h_pi_smul : (Measure.pi fun _ : Fin n ↦ c • ν) =
      (c ^ n) • Measure.pi fun _ : Fin n ↦ ν := by
    refine Measure.pi_eq fun s _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.pi_pi]
    simp only [smul_apply, smul_eq_mul]
    calc
      c ^ n * ∏ i : Fin n, ν (s i) = (∏ _i : Fin n, c) * ∏ i : Fin n, ν (s i) := by
        simp [Finset.prod_const]
      _ = ∏ i : Fin n, (c * ν (s i)) := by rw [← Finset.prod_mul_distrib]
  have h_map_pi : (addCircleTorusMeasure n).map ψ =
      (c ^ n) • ((volume : Measure (Fin n → ℝ)).restrict
        (Set.univ.pi fun _ : Fin n ↦ Ioc 0 (2 * Real.pi))) := by
    rw [addCircleTorusMeasure_def, Measure.pi_map_pi (fun _ ↦ hψ₁_meas.aemeasurable)]
    simp_rw [h_map_haar]
    rw [h_pi_smul, ← Measure.restrict_pi_pi, ← volume_pi]
  have h_ac_vol : (addCircleTorusMeasure n).map ψ ≪ (volume : Measure (Fin n → ℝ)) := by
    rw [h_map_pi]
    refine Measure.absolutelyContinuous_of_le_smul (c := c ^ n) ?_
    refine Measure.le_iff.mpr fun s _ ↦ ?_
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self s) zero_le
  have h_qmp : QuasiMeasurePreserving ψ (addCircleTorusMeasure n) (volume : Measure (Fin n → ℝ)) :=
    ⟨hψ_meas.aemeasurable, h_ac_vol⟩
  have h_ae_mu : ∀ᵐ x₀ : Fin n → AddCircle (2 * Real.pi) ∂μ₀, P_good (ψ x₀) :=
    hμ₀.ae_le (h_qmp.ae h_real)
  filter_upwards [h_ae_mu] with x₀ hx₀ φ₀ hφ₀
  have h_ex : ∀ k : Fin n, ∃ qk : ℤ, φ₀ k = ψ x₀ k + (qk : ℝ) * (2 * Real.pi) := by
    intro k
    have heq_c : ((φ₀ k : ℝ) : AddCircle (2 * Real.pi)) =
        ((ψ x₀ k : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [hφ₀ k, AddCircle.coe_equivIoc]
    have hmem : φ₀ k - ψ x₀ k ∈ AddSubgroup.zmultiples (2 * Real.pi) :=
      QuotientAddGroup.eq_iff_sub_mem.mp heq_c
    obtain ⟨qk, hqk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    refine ⟨qk, ?_⟩
    rw [zsmul_eq_mul] at hqk
    linarith
  choose q hq using h_ex
  have hφ₀_eq : φ₀ = fun k ↦ ψ x₀ k + (q k : ℝ) * (2 * Real.pi) := funext hq
  obtain ⟨φ_star, hstab, C, hC, α, hα, hexp⟩ := hφ₀_eq ▸ h_shift_good q (ψ x₀) hx₀
  refine ⟨φ_star, hstab, C, hC, α, hα, fun φ h0 hsol ↦ ⟨hexp φ h0 hsol, ?_⟩⟩
  have h_tend_phi : Filter.Tendsto φ Filter.atTop (𝓝 φ_star) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hexp φ h0 hsol t ht⟩) ?_
    have h0' : Filter.Tendsto (fun t : ℝ ↦ C * Real.exp (-α * t)) Filter.atTop (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)))
    simpa only [mul_zero] using h0'
  rw [tendsto_pi_nhds]
  intro k
  exact (AddCircle.continuous_mk' (2 * Real.pi)).continuousAt.tendsto.comp
    ((tendsto_pi_nhds.mp h_tend_phi) k)

/-- **Convergence of sequential gradient-like flows on the spherical torus `(\mathbb{S}^1)^n`**:
under any initial measure `μ₀ ≪ sphereCircleTorusMeasure n`, for `μ₀`-almost every
`x₀ : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, every angular lift `φ₀` of `x₀`
admits exponential convergence of the ODE trajectory `φ(t)` to a strongly stable critical point
`φ^*`, and the projected trajectory `(cos (φ_k(t)), sin (φ_k(t)))` converges in
`(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)^n` to `(cos (φ^*_k), sin (φ^*_k))`. -/
theorem lemma_convergence_ae_sphere {n : ℕ} {E Z : Fin n → (Fin n → ℝ) → ℝ}
    {c_low C_high : ℝ}
    (hE_per : ∀ (k i : Fin n) (φ : Fin n → ℝ),
      E k (Function.update φ i (φ i + 2 * Real.pi)) = E k φ)
    (hZ_per : ∀ (k i : Fin n) (φ : Fin n → ℝ),
      Z k (Function.update φ i (φ i + 2 * Real.pi)) = Z k φ)
    (hE_causal : ∀ (k : Fin n) (φ ψ : Fin n → ℝ), (∀ j : Fin n, j ≤ k → φ j = ψ j) →
      E k φ = E k ψ)
    (hZ_causal : ∀ (k : Fin n) (φ ψ : Fin n → ℝ), (∀ j : Fin n, j ≤ k → φ j = ψ j) →
      Z k φ = Z k ψ)
    (hE_reg : ∀ k : Fin n, ContDiff ℝ 2 (E k))
    (hZ_reg : ∀ k : Fin n, ContDiff ℝ 1 (Z k))
    (hc_pos : 0 < c_low)
    (hZ_bounds : ∀ (k : Fin n) (φ : Fin n → ℝ), c_low < Z k φ ∧ Z k φ < C_high)
    (h_isol : ∀ (k : Fin n) (φ : Fin n → ℝ) (ψ : ℝ),
      deriv (fun s : ℝ ↦ E k (Function.update φ k s)) ψ = 0 →
      ∃ δ > 0, ∀ ψ' : ℝ, |ψ' - ψ| < δ →
        deriv (fun s : ℝ ↦ E k (Function.update φ k s)) ψ' = 0 → ψ' = ψ)
    (h_dich : ∀ (m : ℕ) (hm : m ≤ n) (p : Fin m → ℝ),
      seqGradPrefixField E Z m hm p = 0 →
      IsStronglyStableCritPt (seqGradPrefixField E Z m hm) p ∨
        IsStronglyUnstableCritPt (seqGradPrefixField E Z m hm) p)
    (μ₀ : Measure (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hμ₀ : μ₀ ≪ sphereCircleTorusMeasure n) :
    ∀ᵐ x₀ : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∂μ₀,
      ∀ φ₀ : Fin n → ℝ,
        (∀ k : Fin n,
          (WithLp.toLp 2 ![Real.cos (φ₀ k), Real.sin (φ₀ k)] : EuclideanSpace ℝ (Fin 2)) =
            (x₀ k : EuclideanSpace ℝ (Fin 2))) →
        ∃ φ_star : Fin n → ℝ, IsStronglyStableCritPt (seqGradField E Z) φ_star ∧
          ∃ C > 0, ∃ α > 0, ∀ φ : ℝ → Fin n → ℝ, φ 0 = φ₀ →
            IsSeqGradForwardSolution E Z φ →
            (∀ t : ℝ, 0 ≤ t → ‖φ t - φ_star‖ ≤ C * Real.exp (-α * t)) ∧
            Filter.Tendsto
              (fun t : ℝ ↦ fun k : Fin n ↦
                (⟨WithLp.toLp 2 ![Real.cos (φ t k), Real.sin (φ t k)],
                  mem_sphere_zero_iff_norm.mpr (by
                    rw [EuclideanSpace.norm_eq]
                    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq])⟩ :
                  Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
              Filter.atTop
              (𝓝 (fun k : Fin n ↦
                (⟨WithLp.toLp 2 ![Real.cos (φ_star k), Real.sin (φ_star k)],
                  mem_sphere_zero_iff_norm.mpr (by
                    rw [EuclideanSpace.norm_eq]
                    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq])⟩ :
                  Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) := by
  have _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let h_homeo : AddCircle (2 * Real.pi) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    TauCeti.circleSphereHomeomorph
  let Φ_inv : (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      (Fin n → AddCircle (2 * Real.pi)) :=
    fun x k ↦ h_homeo.symm (x k)
  have h_mp_inv_coord : MeasurePreserving h_homeo.symm
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
      (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) := by
    refine ⟨h_homeo.symm.continuous.measurable, ?_⟩
    rw [← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
      Measure.map_map h_homeo.symm.continuous.measurable h_homeo.continuous.measurable]
    have hid : (h_homeo.symm ∘ h_homeo) = id := funext h_homeo.symm_apply_apply
    rw [hid, Measure.map_id]
  have h_mp_inv : MeasurePreserving Φ_inv (sphereCircleTorusMeasure n)
      (addCircleTorusMeasure n) := by
    rw [sphereCircleTorusMeasure_def, addCircleTorusMeasure_def]
    exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦ h_mp_inv_coord
  have h_qmp : QuasiMeasurePreserving Φ_inv μ₀ (addCircleTorusMeasure n) :=
    h_mp_inv.quasiMeasurePreserving.mono_left hμ₀
  have h_torus := lemma_convergence_ae_addCircle hE_per hZ_per hE_causal hZ_causal hE_reg hZ_reg
    hc_pos hZ_bounds h_isol h_dich (addCircleTorusMeasure n) Measure.AbsolutelyContinuous.rfl
  filter_upwards [h_qmp.ae h_torus] with x₀ hx₀ φ₀ hφ₀
  have h_lift : ∀ k : Fin n, (φ₀ k : AddCircle (2 * Real.pi)) = Φ_inv x₀ k := by
    intro k
    apply h_homeo.injective
    apply Subtype.ext
    rw [h_homeo.apply_symm_apply]
    exact (TauCeti.circleSphereHomeomorph_coe (φ₀ k)).trans (hφ₀ k)
  obtain ⟨φ_star, hstab, C, hC, α, hα, hexp⟩ := hx₀ φ₀ h_lift
  refine ⟨φ_star, hstab, C, hC, α, hα, fun φ h0 hsol ↦ ?_⟩
  obtain ⟨h_bound, h_tend_circle⟩ := hexp φ h0 hsol
  refine ⟨h_bound, ?_⟩
  have h_coe_sphere : ∀ θ : ℝ,
      (⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ],
        mem_sphere_zero_iff_norm.mpr (by
          rw [EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq])⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        h_homeo (θ : AddCircle (2 * Real.pi)) := fun θ ↦
    Subtype.ext (TauCeti.circleSphereHomeomorph_coe θ).symm
  simp_rw [h_coe_sphere]
  have h_cont_pi : Continuous (fun y : Fin n → AddCircle (2 * Real.pi) ↦ fun k : Fin n ↦
      h_homeo (y k)) :=
    continuous_pi fun k ↦ h_homeo.continuous.comp (continuous_apply k)
  exact (h_cont_pi.tendsto _).comp h_tend_circle

end MainConvergenceTheorems

end Papers.arxiv_2411_04990
