module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jue Wang, Yujie Wang, Lei Zhang, Enxi
   Zheng, "Near-field reconstruction of periodic structures with superimposed illumination",
   arXiv:2404.07763 (v1), https://arxiv.org/abs/2404.07763. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07763.IncidentField
public import PaperLib.Analysis.PDE.PeriodicGrating.GratingUniqueness
public import PaperLib.Analysis.PDE.PeriodicGrating.GratingAnalyticGluing
public import PaperLib.Analysis.PDE.PeriodicGrating.GratingBoundaryRegularity

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Direct Scattering Problem, Rayleigh Splitting, and Total-Field Regularity

Section 2 (`\eqref{SF}`–`\eqref{BVP}` and Proposition 2.1) of *Near-field reconstruction of
periodic structures with superimposed illumination* (`arXiv:2404.07763v1`):

1. **Truncated-cell BVP and Proposition 2.1**: `IsTotalFieldBVPSolution`, unconditional unique
   solvability `existsUnique_totalFieldBVP`, and canonical variational solution
   `directTotalFieldH1`.
2. **Rayleigh splitting (`\eqref{RE1}`)**: finite propagating vs. exponentially decaying
   evanescent decomposition `rayleighExpansion_eq_propagating_add_evanescent` and
   `rayleighExpansion_eq_propFinset_add_evan` under non-resonance `rayleighBeta ≠ 0`, together with
   `ne_zero_of_lt_abs_quasiFreq`.
3. **Analytic scattered field and total field (`\eqref{SF}`–`\eqref{RE}`)**: `scatteredTopTrace`,
   `gratingCellFullForm_sub_incident_eq_zero`, global real-analytic scattered field
   `scatteredField` on `Ω_f` glued across `y = h` to its Rayleigh expansion, and total field
   `totalField` with continuity up to `{y = f(x)}`, `C²` regularity and Helmholtz equation on
   `gratingSlab f H`, global `α`-quasi-periodicity, and `H¹` agreement on `Ω_h`.
4. **Top-trace and measurement continuity bridges**: boundary Fourier recovery
   `coeff_scatteredTopTrace_eq_smoothTopCoeff`, Cauchy-data uniqueness on `Γ_h`
   (`scatteredTopTrace_eq_of_totalField_eq_on_gammaH`, `scatteredField_eq_of_scatteredTopTrace_eq`,
   `totalField_eq_on_maxStrip_of_eq_on_gammaH`), non-vanishing on `gratingSlab f H`
   (`not_totalField_eq_zero_on_slab`), and non-vacuity witness `exists_directScattering_witness`.

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_07763

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open Elasticity (planarRealVecMk planarPartial)
open scoped ContDiff Laplacian Topology

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private lemma planarRealVecMk_eq_linComb_ds (x y : ℝ) :
    planarRealVecMk x y = x • Elasticity.planarBasis 0 + y • Elasticity.planarBasis 1 := by
  ext i; fin_cases i <;> simp [Elasticity.planarBasis_apply]

private lemma continuous_planarRealVecMk_prod_ds :
    Continuous (fun p : ℝ × ℝ ↦ planarRealVecMk p.1 p.2) := by
  simp_rw [planarRealVecMk_eq_linComb_ds]; fun_prop

private lemma continuous_horiz_slice_ds (y : ℝ) :
    Continuous (fun x : ℝ ↦ planarRealVecMk x y) := by
  simp_rw [planarRealVecMk_eq_linComb_ds]; fun_prop

private lemma continuous_vert_slice_ds (x : ℝ) :
    Continuous (fun y : ℝ ↦ planarRealVecMk x y) := by
  simp_rw [planarRealVecMk_eq_linComb_ds]; fun_prop

private lemma planarScalarLaplacian_congr_nhds_ds {u v : E₂ → ℂ} {p : E₂} (h : u =ᶠ[𝓝 p] v) :
    Elasticity.planarScalarLaplacian u p = Elasticity.planarScalarLaplacian v p := by
  rw [Elasticity.planarScalarLaplacian_def, Elasticity.planarScalarLaplacian_def,
    Elasticity.planarPartial_congr_nhds 0 (h.eventually_nhds.mono fun _ hq ↦
      Elasticity.planarPartial_congr_nhds 0 hq), Elasticity.planarPartial_congr_nhds 1
      (h.eventually_nhds.mono fun _ hq ↦ Elasticity.planarPartial_congr_nhds 1 hq)]

private lemma rayleighBeta_zero_eq_ds {Λ κ θ : ℝ} (hκ : 0 ≤ κ) (hθ : |θ| ≤ Real.pi / 2) :
    PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ 0 = ((κ * Real.cos θ : ℝ) : ℂ) := by
  have hle : |PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) 0| ≤ κ := by
    rw [PeriodicGrating.quasiFreq_zero, abs_mul, abs_of_nonneg hκ]
    exact mul_le_of_le_one_right hκ (Real.abs_sin_le_one θ)
  rw [PeriodicGrating.rayleighBeta_of_le hle, PeriodicGrating.quasiFreq_zero,
    show κ ^ 2 - (κ * Real.sin θ) ^ 2 = (κ * Real.cos θ) ^ 2 by
      linear_combination -κ ^ 2 * Real.sin_sq_add_cos_sq θ,
    Real.sqrt_sq (mul_nonneg hκ (Real.cos_nonneg_of_mem_Icc (abs_le.mp hθ)))]

private lemma integral_exp_quasiFreq_sub_ds {Λ : ℝ} (hΛ : 0 < Λ) (α : ℝ) (m n : ℤ) :
    (Λ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..Λ,
      Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α m : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (x : ℂ)) =
      if n = m then 1 else 0 := by
  have hΛc : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ.ne'
  by_cases hnm : n = m
  · subst hnm
    rw [show (fun x : ℝ ↦
          Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (x : ℂ)) *
            Complex.exp (-Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (x : ℂ))) =
        fun _ ↦ (1 : ℂ) from funext fun x ↦ by
          rw [← Complex.exp_add, show _ + _ = (0 : ℂ) by ring, Complex.exp_zero],
      intervalIntegral.integral_const, Complex.real_smul, sub_zero, mul_one,
      inv_mul_cancel₀ hΛc, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · let freq : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ((m - n : ℤ) : ℂ) / (Λ : ℂ)
    have hfreq : freq ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hnm)))) hΛc
    rw [show (fun x : ℝ ↦
          Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α m : ℂ) * (x : ℂ)) *
            Complex.exp (-Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (x : ℂ))) =
        fun x : ℝ ↦ Complex.exp (freq * (x : ℂ)) from funext fun x ↦ by
          rw [← Complex.exp_add]; congr 1
          simp only [freq, PeriodicGrating.quasiFreq_apply, Complex.ofReal_add,
            Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_intCast,
            Int.cast_sub]
          field_simp [hΛc]; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ freq⁻¹ *
        Complex.exp (freq * (s : ℂ))) (fun x _ ↦ ((((hasDerivAt_id x).ofReal_comp.const_mul
          freq).cexp).const_mul freq⁻¹).congr_deriv (by simp [mul_left_comm, hfreq]))
        (Continuous.intervalIntegrable (by fun_prop) 0 Λ),
      show freq * (Λ : ℂ) = ((m - n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        dsimp only [freq]; field_simp [hΛc],
      Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hnm]

/-! ### 1. Variational BVP (`\eqref{BVP}`) and Proposition 2.1 -/

/-- Variational formulation of the truncated-cell direct scattering boundary value problem
`\eqref{BVP}` for the total field `u ∈ H^1_{qp}(Ω_h)` under superposed illumination `u^I`. -/
def IsTotalFieldBVPSolution {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ} (hf : IsGratingProfile Λ f)
    (_hfh : ∀ x, f x < h) (hhH : h < H) (κ θ : ℝ) (n₀ : ℤ)
    (u : PeriodicGrating.QuasiPeriodicGratingH1 hf.continuous Λ h (κ * Real.sin θ)) : Prop :=
  ∀ v : PeriodicGrating.QuasiPeriodicGratingH1 hf.continuous Λ h (κ * Real.sin θ),
    PeriodicGrating.gratingSesqForm hf.continuous hΛ h (κ * Real.sin θ) κ u v =
      PeriodicGrating.gratingBoundaryRhs hf.continuous hΛ h (κ * Real.sin θ)
        (incidentBoundaryMismatch hΛ κ θ n₀ hhH) v

/-- Unapplied definitional equality for `IsTotalFieldBVPSolution`. -/
theorem isTotalFieldBVPSolution_def {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (_hfh : ∀ x, f x < h) (hhH : h < H) (κ θ : ℝ) (n₀ : ℤ)
    (u : PeriodicGrating.QuasiPeriodicGratingH1 hf.continuous Λ h (κ * Real.sin θ)) :
    IsTotalFieldBVPSolution hΛ hf _hfh hhH κ θ n₀ u =
      (∀ v : PeriodicGrating.QuasiPeriodicGratingH1 hf.continuous Λ h (κ * Real.sin θ),
        PeriodicGrating.gratingSesqForm hf.continuous hΛ h (κ * Real.sin θ) κ u v =
          PeriodicGrating.gratingBoundaryRhs hf.continuous hΛ h (κ * Real.sin θ)
            (incidentBoundaryMismatch hΛ κ θ n₀ hhH) v) := by rfl

/-- Characterization of `IsTotalFieldBVPSolution`. -/
@[simp, grind =]
theorem isTotalFieldBVPSolution_iff {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (_hfh : ∀ x, f x < h) (hhH : h < H) (κ θ : ℝ) (n₀ : ℤ)
    (u : PeriodicGrating.QuasiPeriodicGratingH1 hf.continuous Λ h (κ * Real.sin θ)) :
    IsTotalFieldBVPSolution hΛ hf _hfh hhH κ θ n₀ u ↔
      ∀ v : PeriodicGrating.QuasiPeriodicGratingH1 hf.continuous Λ h (κ * Real.sin θ),
        PeriodicGrating.gratingSesqForm hf.continuous hΛ h (κ * Real.sin θ) κ u v =
          PeriodicGrating.gratingBoundaryRhs hf.continuous hΛ h (κ * Real.sin θ)
            (incidentBoundaryMismatch hΛ κ θ n₀ hhH) v := Iff.rfl

/-- **Proposition 2.1 (Unconditional well-posedness of `\eqref{BVP}`)**: for every `Λ > 0`,
`C²_{per}(0, Λ)` grating profile `f < h < H`, positive wavenumber `κ > 0`, incidence angle `θ`,
and evanescent order `n₀`, the variational problem `\eqref{BVP}` admits a unique solution
`u ∈ H^1_{qp}(Ω_h)`. -/
theorem existsUnique_totalFieldBVP {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ) :
    ∃! u : PeriodicGrating.QuasiPeriodicGratingH1 hf.continuous Λ h (κ * Real.sin θ),
      IsTotalFieldBVPSolution hΛ hf hfh hhH κ θ n₀ u := by
  simpa only [isTotalFieldBVPSolution_iff] using
    PeriodicGrating.existsUnique_gratingBoundaryProblem hΛ hf.contDiff hf.periodic hfh hκ
      (κ * Real.sin θ) (incidentBoundaryMismatch hΛ κ θ n₀ hhH)

/-- Canonical unique variational solution `u ∈ H^1_{qp}(Ω_h)` of the direct scattering boundary
value problem `\eqref{BVP}`. -/
def directTotalFieldH1 {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ} (hf : IsGratingProfile Λ f)
    (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ) (θ : ℝ) (n₀ : ℤ) :
    PeriodicGrating.QuasiPeriodicGratingH1 hf.continuous Λ h (κ * Real.sin θ) :=
  (existsUnique_totalFieldBVP hΛ hf hfh hhH hκ θ n₀).choose

/-- `directTotalFieldH1` solves the variational problem `IsTotalFieldBVPSolution`. -/
theorem directTotalFieldH1_spec {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ} (hf : IsGratingProfile Λ f)
    (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ) (θ : ℝ) (n₀ : ℤ) :
    IsTotalFieldBVPSolution hΛ hf hfh hhH κ θ n₀
      (directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀) :=
  (existsUnique_totalFieldBVP hΛ hf hfh hhH hκ θ n₀).choose_spec.1

/-- Any variational solution of `IsTotalFieldBVPSolution` coincides with `directTotalFieldH1`. -/
theorem eq_directTotalFieldH1_of_isTotalFieldBVPSolution {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ)
    {u : PeriodicGrating.QuasiPeriodicGratingH1 hf.continuous Λ h (κ * Real.sin θ)}
    (hu : IsTotalFieldBVPSolution hΛ hf hfh hhH κ θ n₀ u) :
    u = directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀ :=
  (existsUnique_totalFieldBVP hΛ hf hfh hhH hκ θ n₀).choose_spec.2 u hu

/-! ### 2. Rayleigh Expansion Splitting (`\eqref{RE1}`) -/

/-- Non-resonance equivalence (`κ ≥ 0`): `β_n ≠ 0` if and only if `|α_n| ≠ κ`. -/
theorem rayleighBeta_ne_zero_iff {Λ α κ : ℝ} (hκ : 0 ≤ κ) (n : ℤ) :
    PeriodicGrating.rayleighBeta Λ α κ n ≠ 0 ↔ |PeriodicGrating.quasiFreq Λ α n| ≠ κ := by
  by_cases hle : |PeriodicGrating.quasiFreq Λ α n| ≤ κ
  · rw [PeriodicGrating.rayleighBeta_of_le hle, ne_eq, Complex.ofReal_eq_zero,
      Real.sqrt_eq_zero (sub_nonneg.mpr (sq_le_sq.mpr (by rwa [abs_of_nonneg hκ]))), sub_eq_zero,
      sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg hκ, eq_comm]
  · have hlt : κ < |PeriodicGrating.quasiFreq Λ α n| := not_le.mp hle
    rw [PeriodicGrating.rayleighBeta_of_lt hκ hlt]
    have hsq : 0 < PeriodicGrating.quasiFreq Λ α n ^ 2 - κ ^ 2 :=
      sub_pos.mpr (sq_lt_sq.mpr (by rwa [abs_of_nonneg hκ]))
    exact ⟨fun _ ↦ hlt.ne', fun _ ↦
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hsq).ne')⟩

/-- Any evanescent order `κ < |α_{n₀}|` for `α = κ sin θ` (`κ ≥ 0`, `|θ| ≤ π / 2`) satisfies
`n₀ ≠ 0`. -/
theorem ne_zero_of_lt_abs_quasiFreq {Λ κ θ : ℝ} {n₀ : ℤ} (hκ : 0 ≤ κ)
    (_hθ : |θ| ≤ Real.pi / 2)
    (hevan : κ < |PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀|) : n₀ ≠ 0 := by
  rintro rfl
  rw [PeriodicGrating.quasiFreq_zero, abs_mul, abs_of_nonneg hκ] at hevan
  exact hevan.not_ge (mul_le_of_le_one_right hκ (Real.abs_sin_le_one θ))

/-- Absolute summability of the Rayleigh series at every point `p` with `h < p 1`. -/
theorem summable_rayleighExpansion {Λ α κ h : ℝ} (hΛ : 0 < Λ)
    (γ : TauCeti.CircleSobolev (1 / 2) ℂ) {p : EuclideanSpace ℝ (Fin 2)} (hp : h < p 1) :
    Summable (fun n : ℤ ↦ γ.coeff n *
      Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
        Complex.I * PeriodicGrating.rayleighBeta Λ α κ n * ((p 1 - h : ℝ) : ℂ))) := by
  obtain ⟨c, B, hc, -, hB_exp, -⟩ :=
    PeriodicGrating.exists_evanescent_exp_bound (α := α) (κ := κ) hΛ
  let d : ℝ := p 1 - h
  have hd : 0 < d := sub_pos.mpr hp
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((TauCeti.CircleSobolev.summable_weight_mul_exp_neg (-(1 / 2 : ℝ))
      (mul_pos hc hd)).mul_left (‖γ‖ * Real.exp (B * d)))).of_norm
  have h1 : ‖Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (p 0 : ℂ))‖ =
      1 := by
    rw [show Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (p 0 : ℂ) =
      ((PeriodicGrating.quasiFreq Λ α n * p 0 : ℝ) : ℂ) * Complex.I by
        simp only [Complex.ofReal_mul]; ring, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, Complex.exp_add, norm_mul, h1, one_mul]
  have hexp : ‖Complex.exp (Complex.I * PeriodicGrating.rayleighBeta Λ α κ n * (d : ℂ))‖ ≤
      Real.exp (B * d) * Real.exp (-((c * d) * |(n : ℝ)|)) :=
    (hB_exp n d hd.le).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
  calc ‖γ.coeff n‖ * ‖Complex.exp (Complex.I * PeriodicGrating.rayleighBeta Λ α κ n * (d : ℂ))‖
      ≤ (TauCeti.CircleSobolev.weight (-(1 / 2 : ℝ)) n * ‖γ‖) *
          (Real.exp (B * d) * Real.exp (-((c * d) * |(n : ℝ)|))) :=
        mul_le_mul (TauCeti.CircleSobolev.norm_coeff_le γ n) hexp (norm_nonneg _)
          (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg γ))
    _ = ‖γ‖ * Real.exp (B * d) *
          (TauCeti.CircleSobolev.weight (-(1 / 2 : ℝ)) n * Real.exp (-((c * d) * |(n : ℝ)|))) := by
        ring

/-- For `Λ > 0`, the set of non-evanescent diffraction orders `{n : ℤ | |α_n| ≤ κ}` is finite. -/
theorem finite_propagatingModes {Λ : ℝ} (hΛ : 0 < Λ) (α κ : ℝ) :
    {n : ℤ | |PeriodicGrating.quasiFreq Λ α n| ≤ κ}.Finite := by
  let N : ℤ := ⌈(κ + |α|) * Λ / (2 * Real.pi)⌉
  refine (Set.finite_Icc (-N) N).subset fun n hn ↦ ?_
  have hn' : |PeriodicGrating.quasiFreq Λ α n| ≤ κ := hn
  have hfreq : 2 * Real.pi / Λ * |(n : ℝ)| ≤ κ + |α| := by
    have h1 : |2 * Real.pi / Λ * (n : ℝ)| = |PeriodicGrating.quasiFreq Λ α n - α| := by
      rw [PeriodicGrating.quasiFreq_apply, add_sub_cancel_left]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / Λ)] at h1
    rw [h1]
    exact (abs_sub _ _).trans (by linarith)
  have hdiv : |(n : ℝ)| ≤ (κ + |α|) * Λ / (2 * Real.pi) := by
    have hpos : 0 < 2 * Real.pi / Λ := by positivity
    calc |(n : ℝ)| = (2 * Real.pi / Λ * |(n : ℝ)|) / (2 * Real.pi / Λ) := by field_simp
      _ ≤ (κ + |α|) / (2 * Real.pi / Λ) := div_le_div_of_nonneg_right hfreq hpos.le
      _ = (κ + |α|) * Λ / (2 * Real.pi) := by field_simp
  have hN : |(n : ℝ)| ≤ (N : ℝ) := hdiv.trans (Int.le_ceil _)
  exact Set.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hN))

/-- Finite set of non-evanescent diffraction orders `{n : ℤ | |α_n| ≤ κ}` (`Λ > 0`). -/
def propagatingModesFinset {Λ : ℝ} (hΛ : 0 < Λ) (α κ : ℝ) : Finset ℤ :=
  (finite_propagatingModes hΛ α κ).toFinset

@[simp, grind =]
theorem mem_propagatingModesFinset_iff {Λ : ℝ} (hΛ : 0 < Λ) (α κ : ℝ) {n : ℤ} :
    n ∈ propagatingModesFinset hΛ α κ ↔ |PeriodicGrating.quasiFreq Λ α n| ≤ κ := by
  simp [propagatingModesFinset]

private lemma rayleighTerm_eq_prop {Λ α κ h : ℝ} {n : ℤ}
    (hle : |PeriodicGrating.quasiFreq Λ α n| ≤ κ) (γ : TauCeti.CircleSobolev (1 / 2) ℂ)
    (p : E₂) :
    γ.coeff n * Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
        Complex.I * PeriodicGrating.rayleighBeta Λ α κ n * ((p 1 - h : ℝ) : ℂ)) =
      γ.coeff n * Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
        Complex.I * ((Real.sqrt (κ ^ 2 - PeriodicGrating.quasiFreq Λ α n ^ 2) *
          (p 1 - h) : ℝ) : ℂ)) := by
  rw [PeriodicGrating.rayleighBeta_of_le hle]; congr 2; simp only [Complex.ofReal_mul]; ring

private lemma rayleighTerm_eq_evan {Λ α κ h : ℝ} (hκ : 0 ≤ κ) {n : ℤ}
    (hlt : κ < |PeriodicGrating.quasiFreq Λ α n|) (γ : TauCeti.CircleSobolev (1 / 2) ℂ)
    (p : E₂) :
    γ.coeff n * Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
        Complex.I * PeriodicGrating.rayleighBeta Λ α κ n * ((p 1 - h : ℝ) : ℂ)) =
      γ.coeff n * Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (p 0 : ℂ) -
        ((Real.sqrt (PeriodicGrating.quasiFreq Λ α n ^ 2 - κ ^ 2) * (p 1 - h) : ℝ) : ℂ)) := by
  rw [PeriodicGrating.rayleighBeta_of_lt hκ hlt]; congr 2
  simp only [Complex.ofReal_mul]
  rw [← mul_assoc Complex.I, Complex.I_mul_I]; ring

/-- **Rayleigh splitting (`\eqref{RE1}` — finite propagating sum + evanescent series)**:
for `h < p 1`, `κ ≥ 0`, `Λ > 0`, `rayleighExpansion` decomposes into the finite sum over
propagating/grazing orders `|α_n| ≤ κ` and the infinite series over evanescent orders
`κ < |α_n|`. Under non-resonance `∀ n, rayleighBeta Λ α κ n ≠ 0`, every
`n ∈ propagatingModesFinset hΛ α κ` satisfies `|α_n| < κ`. -/
theorem rayleighExpansion_eq_propFinset_add_evan {Λ α κ h : ℝ} (hΛ : 0 < Λ) (hκ : 0 ≤ κ)
    (γ : TauCeti.CircleSobolev (1 / 2) ℂ) {p : EuclideanSpace ℝ (Fin 2)} (hp : h < p 1) :
    PeriodicGrating.rayleighExpansion Λ α κ h γ p =
      (∑ n ∈ propagatingModesFinset hΛ α κ, γ.coeff n * Complex.exp
        (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
          Complex.I * ((Real.sqrt (κ ^ 2 - PeriodicGrating.quasiFreq Λ α n ^ 2) *
            (p 1 - h) : ℝ) : ℂ))) +
      (∑' n : ℤ, if κ < |PeriodicGrating.quasiFreq Λ α n| then
        γ.coeff n * Complex.exp
          (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (p 0 : ℂ) -
            ((Real.sqrt (PeriodicGrating.quasiFreq Λ α n ^ 2 - κ ^ 2) *
              (p 1 - h) : ℝ) : ℂ))
        else 0) := by
  have hs := summable_rayleighExpansion (α := α) (κ := κ) (h := h) hΛ γ hp
  let fP : ℤ → ℂ := fun n ↦ if n ∈ propagatingModesFinset hΛ α κ then
    γ.coeff n * Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
      Complex.I * ((Real.sqrt (κ ^ 2 - PeriodicGrating.quasiFreq Λ α n ^ 2) *
        (p 1 - h) : ℝ) : ℂ)) else 0
  let fE : ℤ → ℂ := fun n ↦ if κ < |PeriodicGrating.quasiFreq Λ α n| then
    γ.coeff n * Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (p 0 : ℂ) -
      ((Real.sqrt (PeriodicGrating.quasiFreq Λ α n ^ 2 - κ ^ 2) * (p 1 - h) : ℝ) : ℂ)) else 0
  have hfP_eq (n : ℤ) : fP n = if n ∈ propagatingModesFinset hΛ α κ then
      γ.coeff n * Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
        Complex.I * PeriodicGrating.rayleighBeta Λ α κ n * ((p 1 - h : ℝ) : ℂ)) else 0 := by
    by_cases hn : n ∈ propagatingModesFinset hΛ α κ
    · simp only [fP, hn, ite_true]
      exact (rayleighTerm_eq_prop ((mem_propagatingModesFinset_iff hΛ α κ).mp hn) γ p).symm
    · simp only [fP, hn, ite_false]
  have hfE_eq (n : ℤ) : fE n = if κ < |PeriodicGrating.quasiFreq Λ α n| then
      γ.coeff n * Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
        Complex.I * PeriodicGrating.rayleighBeta Λ α κ n * ((p 1 - h : ℝ) : ℂ)) else 0 := by
    by_cases hn : κ < |PeriodicGrating.quasiFreq Λ α n|
    · simp only [fE, hn, ite_true]
      exact (rayleighTerm_eq_evan hκ hn γ p).symm
    · simp only [fE, hn, ite_false]
  have hsP : Summable fP := Summable.of_norm_bounded hs.norm fun n ↦ by
    rw [hfP_eq n]; split_ifs <;> simp [norm_nonneg]
  have hsE : Summable fE := Summable.of_norm_bounded hs.norm fun n ↦ by
    rw [hfE_eq n]; split_ifs <;> simp [norm_nonneg]
  have hsumP : ∑' n : ℤ, fP n = ∑ n ∈ propagatingModesFinset hΛ α κ,
      γ.coeff n * Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
        Complex.I * ((Real.sqrt (κ ^ 2 - PeriodicGrating.quasiFreq Λ α n ^ 2) *
          (p 1 - h) : ℝ) : ℂ)) := by
    rw [tsum_eq_sum (f := fP) (s := propagatingModesFinset hΛ α κ) fun n hn ↦ by
      simp only [fP, hn, ite_false]]
    exact Finset.sum_congr rfl fun n hn ↦ by simp only [fP, hn, ite_true]
  rw [← hsumP, ← hsP.tsum_add hsE, PeriodicGrating.rayleighExpansion_apply]
  refine tsum_congr fun n ↦ ?_
  rw [hfP_eq n, hfE_eq n]
  by_cases hn : n ∈ propagatingModesFinset hΛ α κ
  · have hle := (mem_propagatingModesFinset_iff hΛ α κ).mp hn
    simp only [hn, ite_true, not_lt.mpr hle, ite_false, add_zero]
  · have hlt := not_le.mp (mt (mem_propagatingModesFinset_iff hΛ α κ).mpr hn)
    simp only [hn, ite_false, hlt, ite_true, zero_add]

/-- **Rayleigh splitting (`\eqref{RE1}`) under non-resonance**: when `κ ≥ 0` and
`∀ n, rayleighBeta Λ α κ n ≠ 0` (equivalently `|α_n| ≠ κ`), `rayleighExpansion` splits cleanly
into propagating modes (`|α_n| < κ`) and evanescent modes (`κ < |α_n|`) for `h < p 1`. -/
theorem rayleighExpansion_eq_propagating_add_evanescent {Λ α κ h : ℝ} (hΛ : 0 < Λ)
    (hκ : 0 ≤ κ) (hres : ∀ n : ℤ, PeriodicGrating.rayleighBeta Λ α κ n ≠ 0)
    (γ : TauCeti.CircleSobolev (1 / 2) ℂ) {p : EuclideanSpace ℝ (Fin 2)} (hp : h < p 1) :
    PeriodicGrating.rayleighExpansion Λ α κ h γ p =
      (∑' n : ℤ, if |PeriodicGrating.quasiFreq Λ α n| < κ then
        γ.coeff n * Complex.exp
          (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
            Complex.I * ((Real.sqrt (κ ^ 2 - PeriodicGrating.quasiFreq Λ α n ^ 2) *
              (p 1 - h) : ℝ) : ℂ))
        else 0) +
      (∑' n : ℤ, if κ < |PeriodicGrating.quasiFreq Λ α n| then
        γ.coeff n * Complex.exp
          (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (p 0 : ℂ) -
            ((Real.sqrt (PeriodicGrating.quasiFreq Λ α n ^ 2 - κ ^ 2) *
              (p 1 - h) : ℝ) : ℂ))
        else 0) := by
  rw [rayleighExpansion_eq_propFinset_add_evan hΛ hκ γ hp]
  have hne (n : ℤ) : |PeriodicGrating.quasiFreq Λ α n| ≠ κ :=
    (rayleighBeta_ne_zero_iff hκ n).mp (hres n)
  have hfin : (∑ n ∈ propagatingModesFinset hΛ α κ, γ.coeff n * Complex.exp
      (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
        Complex.I * ((Real.sqrt (κ ^ 2 - PeriodicGrating.quasiFreq Λ α n ^ 2) *
          (p 1 - h) : ℝ) : ℂ))) =
      ∑' n : ℤ, if |PeriodicGrating.quasiFreq Λ α n| < κ then
        γ.coeff n * Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
          Complex.I * ((Real.sqrt (κ ^ 2 - PeriodicGrating.quasiFreq Λ α n ^ 2) *
            (p 1 - h) : ℝ) : ℂ)) else 0 := by
    refine (Finset.sum_congr rfl fun n hn ↦ ?_).trans (tsum_eq_sum fun n hn ↦ ?_).symm
    · exact (ite_eq_left_iff.mpr fun hnlt ↦
        (hnlt (lt_of_le_of_ne ((mem_propagatingModesFinset_iff hΛ α κ).mp hn) (hne n))).elim).symm
    · exact ite_eq_right_iff.mpr fun hlt ↦
        (hn ((mem_propagatingModesFinset_iff hΛ α κ).mpr hlt.le)).elim
  rw [hfin]

/-! ### 3. Analytic Scattered Field and Total Field (`\eqref{SF}`–`\eqref{RE}`) -/

/-- Top-boundary `H^{1/2}` trace `u^s|_{Γ_h} = u|_{Γ_h} - u^I|_{Γ_h}` along `y = h < H`. -/
def scatteredTopTrace {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ} (hf : IsGratingProfile Λ f)
    (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ) (θ : ℝ) (n₀ : ℤ) :
    TauCeti.CircleSobolev (1 / 2) ℂ :=
  PeriodicGrating.gratingTopTrace hf.continuous hΛ h (κ * Real.sin θ)
      (directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀) -
    PeriodicGrating.smoothTopTrace hΛ (κ * Real.sin θ) h (isOpen_belowHeightSet H)
      (fun _ ↦ by simpa using hhH)
      ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ ⊤))
      fun x ↦ by
        simpa only [Elasticity.planarRealVecMk_zero_apply,
          Elasticity.planarRealVecMk_one_apply] using
          superposedIncidentWave_quasiPeriodic hΛ.ne' κ θ n₀ H
            (Elasticity.planarRealVecMk x h)

/-- Unapplied definitional equality for `scatteredTopTrace`. -/
theorem scatteredTopTrace_def {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ} (hf : IsGratingProfile Λ f)
    (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ) (θ : ℝ) (n₀ : ℤ) :
    scatteredTopTrace hΛ hf hfh hhH hκ θ n₀ =
      PeriodicGrating.gratingTopTrace hf.continuous hΛ h (κ * Real.sin θ)
          (directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀) -
        PeriodicGrating.smoothTopTrace hΛ (κ * Real.sin θ) h (isOpen_belowHeightSet H)
          (fun _ ↦ by simpa using hhH)
          ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le
            (by simp : (1 : WithTop ℕ∞) ≤ ⊤))
          fun x ↦ by
            simpa only [Elasticity.planarRealVecMk_zero_apply,
              Elasticity.planarRealVecMk_one_apply] using
              superposedIncidentWave_quasiPeriodic hΛ.ne' κ θ n₀ H
                (Elasticity.planarRealVecMk x h) := by rfl

/-- Subtracting the smooth incident field `u^I` in `Ω_h` yields a homogeneous solution of the
coupled interior-plus-DtN variational form `gratingCellFullForm = 0`. -/
theorem gratingCellFullForm_sub_incident_eq_zero {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ)
    (v : PeriodicGrating.QuasiPeriodicGratingH1 hf.continuous Λ h (κ * Real.sin θ)) :
    PeriodicGrating.gratingCellFullForm hf.continuous hΛ h (κ * Real.sin θ) κ
      ((directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀).1 -
        PeriodicGrating.ofContDiffQuasiPeriodicCell hf.continuous Λ h (κ * Real.sin θ)
          (isOpen_belowHeightSet H) (fun _ hp ↦ hp.trans_lt hhH)
          ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le
            (by simp : (1 : WithTop ℕ∞) ≤ ⊤)))
      (scatteredTopTrace hΛ hf hfh hhH hκ θ n₀) v = 0 := by
  let u := directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀
  let w₀ := PeriodicGrating.ofContDiffQuasiPeriodicCell hf.continuous Λ h (κ * Real.sin θ)
    (isOpen_belowHeightSet H) (fun _ hp ↦ hp.trans_lt hhH)
    ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ⊤))
  let γ₀ := PeriodicGrating.smoothTopTrace hΛ (κ * Real.sin θ) h (isOpen_belowHeightSet H)
    (fun _ ↦ by simpa using hhH)
    ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ⊤))
    fun x ↦ by
      simpa only [Elasticity.planarRealVecMk_zero_apply,
        Elasticity.planarRealVecMk_one_apply] using
        superposedIncidentWave_quasiPeriodic hΛ.ne' κ θ n₀ H
          (Elasticity.planarRealVecMk x h)
  have hlin :
      PeriodicGrating.gratingCellFullForm hf.continuous hΛ h (κ * Real.sin θ) κ
        (u.1 - w₀) (PeriodicGrating.gratingTopTrace hf.continuous hΛ h (κ * Real.sin θ) u - γ₀)
        v =
      PeriodicGrating.gratingCellFullForm hf.continuous hΛ h (κ * Real.sin θ) κ u.1
          (PeriodicGrating.gratingTopTrace hf.continuous hΛ h (κ * Real.sin θ) u) v -
        PeriodicGrating.gratingCellFullForm hf.continuous hΛ h (κ * Real.sin θ) κ w₀ γ₀ v := by
    rw [PeriodicGrating.gratingCellFullForm_apply,
      ← PeriodicGrating.gratingCellHelmholtzForm_apply, map_sub, sub_apply, map_sub, sub_apply,
      PeriodicGrating.gratingCellFullForm_apply,
      ← PeriodicGrating.gratingCellHelmholtzForm_apply,
      PeriodicGrating.gratingCellFullForm_apply,
      ← PeriodicGrating.gratingCellHelmholtzForm_apply]
    ring
  rw [scatteredTopTrace_def, hlin,
    ← PeriodicGrating.gratingSesqForm_eq_gratingCellFullForm,
    (isTotalFieldBVPSolution_iff hΛ hf hfh hhH κ θ n₀ u).mp
      (directTotalFieldH1_spec hΛ hf hfh hhH hκ θ n₀) v,
    gratingCellFullForm_superposedIncidentWave hf.continuous hΛ hfh hhH κ θ n₀ v, sub_self]

private lemma exists_scatteredField_glued {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ) :
    ∃ U : E₂ → ℂ,
      AnalyticOnNhd ℝ U (PeriodicGrating.gratingUpperStrip f) ∧
      (∀ p ∈ PeriodicGrating.gratingUpperStrip f,
        Elasticity.planarScalarLaplacian U p + ((κ ^ 2 : ℝ) : ℂ) * U p = 0) ∧
      (∀ p ∈ PeriodicGrating.gratingUpperStrip f,
        U (planarRealVecMk (p 0 + Λ) (p 1)) =
          Complex.exp (Complex.I * ((κ * Real.sin θ * Λ : ℝ) : ℂ)) * U p) ∧
      (∀ᵐ p ∂volume.restrict (PeriodicGrating.gratingCell f Λ h),
        U p = MagneticSchrodinger.ComplexW12.toLp
          ((directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀).1 -
            PeriodicGrating.ofContDiffQuasiPeriodicCell hf.continuous Λ h (κ * Real.sin θ)
              (isOpen_belowHeightSet H) (fun _ hp ↦ hp.trans_lt hhH)
              ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le
                (by simp : (1 : WithTop ℕ∞) ≤ ⊤))) p) ∧
      (∀ p : E₂, h < p 1 →
        U p = PeriodicGrating.rayleighExpansion Λ (κ * Real.sin θ) κ h
          (scatteredTopTrace hΛ hf hfh hhH hκ θ n₀) p) := by
  simpa only [← scatteredTopTrace_def] using
    PeriodicGrating.exists_analytic_glued_sub_of_gratingCellFullForm_eq_zero hΛ hf.continuous
      hf.periodic hfh (κ * Real.sin θ) κ (directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀)
      (isOpen_belowHeightSet H) (fun _ hp ↦ hp.trans_lt hhH)
      ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ ⊤))
      (fun p _ ↦ superposedIncidentWave_quasiPeriodic hΛ.ne' κ θ n₀ H p)
      (gratingCellFullForm_sub_incident_eq_zero hΛ hf hfh hhH hκ θ n₀)

/-- Canonical real-analytic `α`-quasi-periodic scattered field `u^s : ℝ² → ℂ` on the upper
grating domain `Ω_f` satisfying `\eqref{SF}` and the upward-radiating Rayleigh expansion
`\eqref{RE}` above `y = h`. -/
def scatteredField {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ} (hf : IsGratingProfile Λ f)
    (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ) (θ : ℝ) (n₀ : ℤ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (exists_scatteredField_glued hΛ hf hfh hhH hκ θ n₀).choose p

/-- Real-analyticity of `scatteredField` on `PeriodicGrating.gratingUpperStrip f`. -/
theorem scatteredField_analyticOnNhd {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ) :
    AnalyticOnNhd ℝ (scatteredField hΛ hf hfh hhH hκ θ n₀)
      (PeriodicGrating.gratingUpperStrip f) :=
  (exists_scatteredField_glued hΛ hf hfh hhH hκ θ n₀).choose_spec.1

/-- `ContDiffOn ℝ ⊤` smoothness of `scatteredField` on `PeriodicGrating.gratingUpperStrip f`. -/
theorem scatteredField_contDiffOn {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ) :
    ContDiffOn ℝ ⊤ (scatteredField hΛ hf hfh hhH hκ θ n₀)
      (PeriodicGrating.gratingUpperStrip f) :=
  (scatteredField_analyticOnNhd hΛ hf hfh hhH hκ θ n₀).contDiffOn
    (PeriodicGrating.isOpen_gratingUpperStrip hf.continuous).uniqueDiffOn

/-- Pointwise Helmholtz equation `Δ u^s + κ² u^s = 0` (`\eqref{SF}`) on `Ω_f`. -/
theorem scatteredField_helmholtz {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ PeriodicGrating.gratingUpperStrip f) :
    Elasticity.planarScalarLaplacian (scatteredField hΛ hf hfh hhH hκ θ n₀) p +
      ((κ ^ 2 : ℝ) : ℂ) * scatteredField hΛ hf hfh hhH hκ θ n₀ p = 0 :=
  (exists_scatteredField_glued hΛ hf hfh hhH hκ θ n₀).choose_spec.2.1 p hp

/-- Weak Helmholtz solvability of `scatteredField` on `PeriodicGrating.gratingUpperStripOpens`. -/
theorem isWeakHelmholtzOn_scatteredField {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ) :
    Elasticity.IsWeakHelmholtzOn (κ ^ 2)
      (PeriodicGrating.gratingUpperStripOpens hf.continuous)
      (scatteredField hΛ hf hfh hhH hκ θ n₀) := by
  have hc2 : ContDiffOn ℝ 2 (scatteredField hΛ hf hfh hhH hκ θ n₀)
      (PeriodicGrating.gratingUpperStripOpens hf.continuous) := by
    rw [PeriodicGrating.coe_gratingUpperStripOpens]
    exact (scatteredField_contDiffOn hΛ hf hfh hhH hκ θ n₀).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ⊤)
  refine Elasticity.IsWeakHelmholtzOn.of_contDiffOn hc2 fun p hp ↦ ?_
  have hp' : p ∈ PeriodicGrating.gratingUpperStrip f := by
    rwa [← PeriodicGrating.coe_gratingUpperStripOpens hf.continuous]
  rw [Elasticity.laplacian_eq_planarScalarLaplacian
    (hc2.contDiffAt ((PeriodicGrating.gratingUpperStripOpens hf.continuous).isOpen.mem_nhds hp)),
    Complex.real_smul]
  exact scatteredField_helmholtz hΛ hf hfh hhH hκ θ n₀ hp'

/-- `α`-quasi-periodicity of `scatteredField` on `PeriodicGrating.gratingUpperStrip f`. -/
theorem scatteredField_quasiPeriodic {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ PeriodicGrating.gratingUpperStrip f) :
    scatteredField hΛ hf hfh hhH hκ θ n₀ (planarRealVecMk (p 0 + Λ) (p 1)) =
      Complex.exp (Complex.I * ((κ * Real.sin θ * Λ : ℝ) : ℂ)) *
        scatteredField hΛ hf hfh hhH hκ θ n₀ p :=
  (exists_scatteredField_glued hΛ hf hfh hhH hκ θ n₀).choose_spec.2.2.1 p hp

/-- Exterior Rayleigh expansion identity (`\eqref{RE}`) for `scatteredField` above `y = h`. -/
theorem scatteredField_eq_rayleighExpansion {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ) {p : EuclideanSpace ℝ (Fin 2)} (hp : h < p 1) :
    scatteredField hΛ hf hfh hhH hκ θ n₀ p =
      PeriodicGrating.rayleighExpansion Λ (κ * Real.sin θ) κ h
        (scatteredTopTrace hΛ hf hfh hhH hκ θ n₀) p :=
  (exists_scatteredField_glued hΛ hf hfh hhH hκ θ n₀).choose_spec.2.2.2.2 p hp

/-- Pointwise a.e. identification of `scatteredField` in `gratingCell f Λ h` with `u - u^I`. -/
theorem scatteredField_eq_ae_gratingCell {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ) :
    ∀ᵐ p ∂volume.restrict (PeriodicGrating.gratingCell f Λ h),
      scatteredField hΛ hf hfh hhH hκ θ n₀ p =
        MagneticSchrodinger.ComplexW12.toLp
          ((directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀).1 -
            PeriodicGrating.ofContDiffQuasiPeriodicCell hf.continuous Λ h (κ * Real.sin θ)
              (isOpen_belowHeightSet H) (fun _ hp ↦ hp.trans_lt hhH)
              ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le
                (by simp : (1 : WithTop ℕ∞) ≤ ⊤))) p :=
  (exists_scatteredField_glued hΛ hf hfh hhH hκ θ n₀).choose_spec.2.2.2.1

/-- Total wave field `u = u^s + u^I` on `{y > f(x)}`, extended by `0` on `{y ≤ f(x)}`. -/
def totalField {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ} (hf : IsGratingProfile Λ f)
    (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ) (θ : ℝ) (n₀ : ℤ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  if f (p 0) < p 1 then
    scatteredField hΛ hf hfh hhH hκ θ n₀ p + superposedIncidentWave Λ κ θ n₀ H p
  else 0

/-- Unapplied definitional equality for `totalField`. -/
theorem totalField_def {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ} (hf : IsGratingProfile Λ f)
    (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ) (θ : ℝ) (n₀ : ℤ) :
    totalField hΛ hf hfh hhH hκ θ n₀ = fun p : EuclideanSpace ℝ (Fin 2) ↦
      if f (p 0) < p 1 then
        scatteredField hΛ hf hfh hhH hκ θ n₀ p + superposedIncidentWave Λ κ θ n₀ H p
      else 0 := by rfl

/-- Evaluation of `totalField` inside `PeriodicGrating.gratingUpperStrip f`. -/
theorem totalField_eq_add {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ} (hf : IsGratingProfile Λ f)
    (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ) (θ : ℝ) (n₀ : ℤ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ PeriodicGrating.gratingUpperStrip f) :
    totalField hΛ hf hfh hhH hκ θ n₀ p =
      scatteredField hΛ hf hfh hhH hκ θ n₀ p + superposedIncidentWave Λ κ θ n₀ H p :=
  ite_eq_left_iff.mpr fun hnot ↦ (hnot (PeriodicGrating.mem_gratingUpperStrip_iff.mp hp)).elim

/-- `totalField` vanishes on and below `{y = f(x)}`. -/
@[simp]
theorem totalField_eq_zero_of_le {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ} (hf : IsGratingProfile Λ f)
    (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ) (θ : ℝ) (n₀ : ℤ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 ≤ f (p 0)) :
    totalField hΛ hf hfh hhH hκ θ n₀ p = 0 :=
  ite_eq_right_iff.mpr fun hlt ↦ (hp.not_gt hlt).elim

/-- Homogeneous Dirichlet boundary condition `u(x, f(x)) = 0` (`\eqref{DBC}`). -/
@[simp]
theorem totalField_eq_zero_on_boundary {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ) (x : ℝ) :
    totalField hΛ hf hfh hhH hκ θ n₀ (planarRealVecMk x (f x)) = 0 :=
  totalField_eq_zero_of_le hΛ hf hfh hhH hκ θ n₀ (by simp)

/-- Continuity of `totalField` on the closed upper grating region `{p | f (p 0) ≤ p 1}`
up to and including the boundary `{y = f(x)}`. -/
theorem totalField_continuousOn {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ} (hf : IsGratingProfile Λ f)
    (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ) (θ : ℝ) (n₀ : ℤ) :
    ContinuousOn (totalField hΛ hf hfh hhH hκ θ n₀)
      {p : EuclideanSpace ℝ (Fin 2) | f (p 0) ≤ p 1} := by
  let U : E₂ → ℂ := fun p ↦
    scatteredField hΛ hf hfh hhH hκ θ n₀ p + superposedIncidentWave Λ κ θ n₀ H p
  have hsub_slab : PeriodicGrating.gratingSlab f h ⊆ PeriodicGrating.gratingUpperStrip f :=
    fun _ hp ↦ PeriodicGrating.mem_gratingUpperStrip_iff.mpr
      (PeriodicGrating.mem_gratingSlab_iff.mp hp).1
  have hsub_ltH : PeriodicGrating.gratingSlab f h ⊆ {p : E₂ | p 1 < H} :=
    fun _ hp ↦ (PeriodicGrating.mem_gratingSlab_iff.mp hp).2.trans hhH
  have hU_cd : ContDiffOn ℝ 2 U (PeriodicGrating.gratingSlab f h) :=
    ((scatteredField_contDiffOn hΛ hf hfh hhH hκ θ n₀).mono hsub_slab).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ⊤) |>.add
      (((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).mono hsub_ltH).of_le
        (by simp : (2 : WithTop ℕ∞) ≤ ⊤))
  have hU_cont : ContinuousOn U (PeriodicGrating.gratingUpperStrip f) :=
    (scatteredField_analyticOnNhd hΛ hf hfh hhH hκ θ n₀).continuousOn.add
      (continuous_superposedIncidentWave Λ κ θ n₀ H).continuousOn
  have hU_pde : ∀ p ∈ PeriodicGrating.gratingSlab f h,
      Elasticity.planarScalarLaplacian U p + ((κ ^ 2 : ℝ) : ℂ) * U p = 0 := fun p hp ↦ by
    have h1 : ContDiffAt ℝ 2 (scatteredField hΛ hf hfh hhH hκ θ n₀) p :=
      ((scatteredField_contDiffOn hΛ hf hfh hhH hκ θ n₀).of_le
        (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt
        ((PeriodicGrating.isOpen_gratingUpperStrip hf.continuous).mem_nhds (hsub_slab hp))
    have h2 : ContDiffAt ℝ 2 (superposedIncidentWave Λ κ θ n₀ H) p :=
      ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le
        (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt
        ((isOpen_belowHeightSet H).mem_nhds (hsub_ltH hp))
    have hd_add (j : Fin 2) : planarPartial j U =ᶠ[𝓝 p] fun q ↦
        planarPartial j (scatteredField hΛ hf hfh hhH hκ θ n₀) q +
          planarPartial j (superposedIncidentWave Λ κ θ n₀ H) q :=
      Filter.eventually_of_mem ((PeriodicGrating.isOpen_gratingSlab hf.continuous h).mem_nhds hp)
        fun q hq ↦ Elasticity.planarPartial_add j
          (((scatteredField_contDiffOn hΛ hf hfh hhH hκ θ n₀).differentiableOn
            (by simp)).differentiableAt ((PeriodicGrating.isOpen_gratingUpperStrip
              hf.continuous).mem_nhds (hsub_slab hq)))
          (((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).differentiableOn
            (by simp)).differentiableAt ((isOpen_belowHeightSet H).mem_nhds (hsub_ltH hq)))
    rw [Elasticity.planarScalarLaplacian_def, Elasticity.planarPartial_congr_nhds 0 (hd_add 0),
      Elasticity.planarPartial_congr_nhds 1 (hd_add 1),
      Elasticity.planarPartial_add 0 (h1.differentiableAt_planarPartial 0)
        (h2.differentiableAt_planarPartial 0),
      Elasticity.planarPartial_add 1 (h1.differentiableAt_planarPartial 1)
        (h2.differentiableAt_planarPartial 1)]
    have hs1 := scatteredField_helmholtz hΛ hf hfh hhH hκ θ n₀ (hsub_slab hp)
    have hs2 := superposedIncidentWave_helmholtz_ne_H (hsub_ltH hp).ne
      (Λ := Λ) (κ := κ) (θ := θ) (n₀ := n₀)
    rw [Elasticity.planarScalarLaplacian_def] at hs1 hs2
    rw [Complex.ofReal_pow] at hs1
    rw [Complex.ofReal_pow]
    dsimp only [U]
    linear_combination hs1 + hs2
  have hU_qp : ∀ p ∈ PeriodicGrating.gratingSlab f h,
      U (planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((κ * Real.sin θ * Λ : ℝ) : ℂ)) * U p := fun p hp ↦ by
    dsimp only [U]
    rw [scatteredField_quasiPeriodic hΛ hf hfh hhH hκ θ n₀ (hsub_slab hp),
      superposedIncidentWave_quasiPeriodic hΛ.ne' κ θ n₀ H p, mul_add]
  have hU_eq : ∀ᵐ p ∂volume.restrict (PeriodicGrating.gratingCell f Λ h),
      U p = MagneticSchrodinger.ComplexW12.toLp
        (directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀).1 p := by
    let w₀ := PeriodicGrating.ofContDiffQuasiPeriodicCell hf.continuous Λ h (κ * Real.sin θ)
      (isOpen_belowHeightSet H) (fun _ hp ↦ hp.trans_lt hhH)
      ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ ⊤))
    have hsub_lp : (MagneticSchrodinger.ComplexW12.toLp
        ((directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀).1 - w₀) : E₂ → ℂ)
        =ᵐ[volume.restrict (PeriodicGrating.gratingCell f Λ h)] fun p ↦
          MagneticSchrodinger.ComplexW12.toLp (directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀).1 p -
            MagneticSchrodinger.ComplexW12.toLp w₀ p := by
      rw [map_sub]
      exact PeriodicGrating.coe_gratingCellOpens hf.continuous Λ h ▸
        Lp.coeFn_sub (MagneticSchrodinger.ComplexW12.toLp
          (directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀).1) (MagneticSchrodinger.ComplexW12.toLp w₀)
    have hw₀_ae : (MagneticSchrodinger.ComplexW12.toLp w₀ : E₂ → ℂ)
        =ᵐ[volume.restrict (PeriodicGrating.gratingCell f Λ h)]
          superposedIncidentWave Λ κ θ n₀ H :=
      PeriodicGrating.coe_gratingCellOpens hf.continuous Λ h ▸
        PeriodicGrating.toLp_ofContDiffQuasiPeriodicCell_ae hf.continuous Λ h (κ * Real.sin θ)
          (isOpen_belowHeightSet H) (fun _ hp ↦ hp.trans_lt hhH)
          ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le
            (by simp : (1 : WithTop ℕ∞) ≤ ⊤))
    filter_upwards [scatteredField_eq_ae_gratingCell hΛ hf hfh hhH hκ θ n₀,
      hsub_lp, hw₀_ae] with p hs hsub hw0
    dsimp only [U]
    rw [hs, hsub, hw0]
    ring
  rw [totalField_def]
  exact PeriodicGrating.continuousOn_zeroExtension_of_quasiPeriodicGratingH1 hΛ hf.contDiff
    hf.periodic hfh (κ * Real.sin θ) κ (directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀)
    hU_cd hU_cont hU_pde hU_qp hU_eq

/-- `ContDiffOn ℝ 2` regularity of `totalField` on `PeriodicGrating.gratingSlab f H`. -/
theorem totalField_contDiffOn_slab {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ) :
    ContDiffOn ℝ 2 (totalField hΛ hf hfh hhH hκ θ n₀) (PeriodicGrating.gratingSlab f H) := by
  have hsub_up : PeriodicGrating.gratingSlab f H ⊆ PeriodicGrating.gratingUpperStrip f :=
    fun _ hp ↦ PeriodicGrating.mem_gratingUpperStrip_iff.mpr
      (PeriodicGrating.mem_gratingSlab_iff.mp hp).1
  have hsub_H : PeriodicGrating.gratingSlab f H ⊆ {p : E₂ | p 1 < H} :=
    fun _ hp ↦ (PeriodicGrating.mem_gratingSlab_iff.mp hp).2
  have hcd : ContDiffOn ℝ 2 (fun p ↦ scatteredField hΛ hf hfh hhH hκ θ n₀ p +
      superposedIncidentWave Λ κ θ n₀ H p) (PeriodicGrating.gratingSlab f H) :=
    (((scatteredField_contDiffOn hΛ hf hfh hhH hκ θ n₀).mono hsub_up).add
      ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).mono hsub_H)).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ⊤)
  exact hcd.congr fun _ hp ↦ totalField_eq_add hΛ hf hfh hhH hκ θ n₀ (hsub_up hp)

/-- Pointwise Helmholtz equation `Δ u + κ² u = 0` for `totalField` on
`PeriodicGrating.gratingSlab f H`. -/
theorem totalField_helmholtz_slab {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ PeriodicGrating.gratingSlab f H) :
    Elasticity.planarScalarLaplacian (totalField hΛ hf hfh hhH hκ θ n₀) p +
      ((κ ^ 2 : ℝ) : ℂ) * totalField hΛ hf hfh hhH hκ θ n₀ p = 0 := by
  have hsub_up : PeriodicGrating.gratingSlab f H ⊆ PeriodicGrating.gratingUpperStrip f :=
    fun _ hq ↦ PeriodicGrating.mem_gratingUpperStrip_iff.mpr
      (PeriodicGrating.mem_gratingSlab_iff.mp hq).1
  have hsub_ltH : PeriodicGrating.gratingSlab f H ⊆ {q : E₂ | q 1 < H} :=
    fun _ hq ↦ (PeriodicGrating.mem_gratingSlab_iff.mp hq).2
  have hev : totalField hΛ hf hfh hhH hκ θ n₀ =ᶠ[𝓝 p] fun q ↦
      scatteredField hΛ hf hfh hhH hκ θ n₀ q + superposedIncidentWave Λ κ θ n₀ H q :=
    Filter.eventually_of_mem ((PeriodicGrating.isOpen_gratingUpperStrip hf.continuous).mem_nhds
      (hsub_up hp)) fun _ hq ↦ totalField_eq_add hΛ hf hfh hhH hκ θ n₀ hq
  have h1 : ContDiffAt ℝ 2 (scatteredField hΛ hf hfh hhH hκ θ n₀) p :=
    ((scatteredField_contDiffOn hΛ hf hfh hhH hκ θ n₀).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt
      ((PeriodicGrating.isOpen_gratingUpperStrip hf.continuous).mem_nhds (hsub_up hp))
  have h2 : ContDiffAt ℝ 2 (superposedIncidentWave Λ κ θ n₀ H) p :=
    ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt
      ((isOpen_belowHeightSet H).mem_nhds (hsub_ltH hp))
  have hd_add (j : Fin 2) : planarPartial j
      (fun q ↦ scatteredField hΛ hf hfh hhH hκ θ n₀ q + superposedIncidentWave Λ κ θ n₀ H q)
      =ᶠ[𝓝 p] fun q ↦ planarPartial j (scatteredField hΛ hf hfh hhH hκ θ n₀) q +
        planarPartial j (superposedIncidentWave Λ κ θ n₀ H) q :=
    Filter.eventually_of_mem ((PeriodicGrating.isOpen_gratingSlab hf.continuous H).mem_nhds hp)
      fun q hq ↦ Elasticity.planarPartial_add j
        (((scatteredField_contDiffOn hΛ hf hfh hhH hκ θ n₀).differentiableOn
          (by simp)).differentiableAt ((PeriodicGrating.isOpen_gratingUpperStrip
            hf.continuous).mem_nhds (hsub_up hq)))
        (((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).differentiableOn
          (by simp)).differentiableAt ((isOpen_belowHeightSet H).mem_nhds (hsub_ltH hq)))
  rw [planarScalarLaplacian_congr_nhds_ds hev, hev.self_of_nhds,
    Elasticity.planarScalarLaplacian_def,
    Elasticity.planarPartial_congr_nhds 0 (hd_add 0),
    Elasticity.planarPartial_congr_nhds 1 (hd_add 1),
    Elasticity.planarPartial_add 0 (h1.differentiableAt_planarPartial 0)
      (h2.differentiableAt_planarPartial 0),
    Elasticity.planarPartial_add 1 (h1.differentiableAt_planarPartial 1)
      (h2.differentiableAt_planarPartial 1)]
  have hs1 := scatteredField_helmholtz hΛ hf hfh hhH hκ θ n₀ (hsub_up hp)
  have hs2 := superposedIncidentWave_helmholtz_ne_H
    (hsub_ltH hp).ne (Λ := Λ) (κ := κ) (θ := θ) (n₀ := n₀)
  rw [Elasticity.planarScalarLaplacian_def] at hs1 hs2
  rw [Complex.ofReal_pow] at hs1
  rw [Complex.ofReal_pow]
  linear_combination hs1 + hs2

/-- Weak Helmholtz solvability of `totalField` on
`PeriodicGrating.gratingSlabOpens hf.continuous H`. -/
theorem totalField_isWeakHelmholtzOn_slab {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ) :
    Elasticity.IsWeakHelmholtzOn (κ ^ 2) (PeriodicGrating.gratingSlabOpens hf.continuous H)
      (totalField hΛ hf hfh hhH hκ θ n₀) := by
  have hcd : ContDiffOn ℝ 2 (totalField hΛ hf hfh hhH hκ θ n₀)
      (PeriodicGrating.gratingSlabOpens hf.continuous H) := by
    rw [PeriodicGrating.coe_gratingSlabOpens]
    exact totalField_contDiffOn_slab hΛ hf hfh hhH hκ θ n₀
  refine Elasticity.IsWeakHelmholtzOn.of_contDiffOn hcd fun p hp ↦ ?_
  have hp' : p ∈ PeriodicGrating.gratingSlab f H := by
    rwa [← PeriodicGrating.coe_gratingSlabOpens hf.continuous H]
  rw [Elasticity.laplacian_eq_planarScalarLaplacian
    (hcd.contDiffAt ((PeriodicGrating.gratingSlabOpens hf.continuous H).isOpen.mem_nhds hp)),
    Complex.real_smul]
  exact totalField_helmholtz_slab hΛ hf hfh hhH hκ θ n₀ hp'

/-- Global `α`-quasi-periodicity (`α = κ sin θ`) of `totalField` everywhere on `ℝ²`. -/
theorem totalField_quasiPeriodic {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ) (p : EuclideanSpace ℝ (Fin 2)) :
    totalField hΛ hf hfh hhH hκ θ n₀ (planarRealVecMk (p 0 + Λ) (p 1)) =
      Complex.exp (Complex.I * ((κ * Real.sin θ * Λ : ℝ) : ℂ)) *
        totalField hΛ hf hfh hhH hκ θ n₀ p := by
  by_cases hp : f (p 0) < p 1
  · have hp_mem : p ∈ PeriodicGrating.gratingUpperStrip f :=
      PeriodicGrating.mem_gratingUpperStrip_iff.mpr hp
    have hp_shift : planarRealVecMk (p 0 + Λ) (p 1) ∈ PeriodicGrating.gratingUpperStrip f := by
      rw [PeriodicGrating.mem_gratingUpperStrip_iff]
      simpa [hf.periodic (p 0)] using hp
    rw [totalField_eq_add hΛ hf hfh hhH hκ θ n₀ hp_shift,
      totalField_eq_add hΛ hf hfh hhH hκ θ n₀ hp_mem,
      scatteredField_quasiPeriodic hΛ hf hfh hhH hκ θ n₀ hp_mem,
      superposedIncidentWave_quasiPeriodic hΛ.ne' κ θ n₀ H p, mul_add]
  · have hle : p 1 ≤ f (p 0) := not_lt.mp hp
    have hle_shift : (planarRealVecMk (p 0 + Λ) (p 1)) 1 ≤
        f ((planarRealVecMk (p 0 + Λ) (p 1)) 0) := by
      simpa [hf.periodic (p 0)] using hle
    rw [totalField_eq_zero_of_le hΛ hf hfh hhH hκ θ n₀ hle_shift,
      totalField_eq_zero_of_le hΛ hf hfh hhH hκ θ n₀ hle, mul_zero]

/-- Pointwise a.e. identification of `totalField` on `gratingCellOmegaH f Λ h` with the
canonical Sobolev solution `directTotalFieldH1`. -/
theorem totalField_eq_ae_gratingCell {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ) :
    totalField hΛ hf hfh hhH hκ θ n₀ =ᵐ[volume.restrict (gratingCellOmegaH f Λ h)]
      MagneticSchrodinger.ComplexW12.toLp (directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀).1 := by
  let w₀ := PeriodicGrating.ofContDiffQuasiPeriodicCell hf.continuous Λ h (κ * Real.sin θ)
    (isOpen_belowHeightSet H) (fun _ hp ↦ hp.trans_lt hhH)
    ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ⊤))
  have hsub_lp : (MagneticSchrodinger.ComplexW12.toLp
      ((directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀).1 - w₀) : E₂ → ℂ)
      =ᵐ[volume.restrict (gratingCellOmegaH f Λ h)] fun p ↦
        MagneticSchrodinger.ComplexW12.toLp (directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀).1 p -
          MagneticSchrodinger.ComplexW12.toLp w₀ p := by
    rw [map_sub, gratingCellOmegaH_def, ← PeriodicGrating.coe_gratingCellOpens hf.continuous Λ h]
    exact Lp.coeFn_sub (MagneticSchrodinger.ComplexW12.toLp
      (directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀).1) (MagneticSchrodinger.ComplexW12.toLp w₀)
  have hw₀_ae : (MagneticSchrodinger.ComplexW12.toLp w₀ : E₂ → ℂ)
      =ᵐ[volume.restrict (gratingCellOmegaH f Λ h)] superposedIncidentWave Λ κ θ n₀ H := by
    rw [gratingCellOmegaH_def, ← PeriodicGrating.coe_gratingCellOpens hf.continuous Λ h]
    exact PeriodicGrating.toLp_ofContDiffQuasiPeriodicCell_ae hf.continuous Λ h (κ * Real.sin θ)
      (isOpen_belowHeightSet H) (fun _ hp ↦ hp.trans_lt hhH)
      ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ ⊤))
  have hsc_ae : scatteredField hΛ hf hfh hhH hκ θ n₀
      =ᵐ[volume.restrict (gratingCellOmegaH f Λ h)]
        MagneticSchrodinger.ComplexW12.toLp ((directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀).1 - w₀) :=
    gratingCellOmegaH_def f Λ h ▸ scatteredField_eq_ae_gratingCell hΛ hf hfh hhH hκ θ n₀
  filter_upwards [hsc_ae, hsub_lp, hw₀_ae,
    ae_restrict_mem (isOpen_gratingCellOmegaH hf.continuous Λ h).measurableSet] with
    p hs hsub hw0 hp
  rw [totalField_eq_add hΛ hf hfh hhH hκ θ n₀
    (gratingCellOmegaH_subset_gratingUpperStrip f Λ h hp), hs, hsub, hw0]
  ring

/-! ### 4. Top-Trace Recovery and Measurement Continuity Bridges -/

/-- Exact Fourier coefficient recovery on `y = h`: `(scatteredTopTrace ...).coeff n` agrees with
the horizontal Fourier integral `smoothTopCoeff Λ (κ sin θ) h (scatteredField ...) n`. -/
theorem coeff_scatteredTopTrace_eq_smoothTopCoeff {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ n : ℤ) :
    (scatteredTopTrace hΛ hf hfh hhH hκ θ n₀).coeff n =
      PeriodicGrating.smoothTopCoeff Λ (κ * Real.sin θ) h
        (scatteredField hΛ hf hfh hhH hκ θ n₀) n := by
  let α : ℝ := κ * Real.sin θ
  let γ := scatteredTopTrace hΛ hf hfh hhH hκ θ n₀
  let U := scatteredField hΛ hf hfh hhH hκ θ n₀
  let E : ℝ → ℂ := fun x ↦
    Complex.exp (-Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (x : ℂ))
  let F : ℝ → ℝ → ℂ := fun y x ↦ U (planarRealVecMk x y) * E x
  have hRHS : ∀ y : ℝ, h < y →
      PeriodicGrating.smoothTopCoeff Λ α y U n =
        γ.coeff n * Complex.exp (Complex.I * PeriodicGrating.rayleighBeta Λ α κ n *
          ((y - h : ℝ) : ℂ)) := fun y hy ↦ by
    rw [PeriodicGrating.smoothTopCoeff_apply]
    have hint_eq : (∫ x in (0 : ℝ)..Λ, U (planarRealVecMk x y) * E x) =
        ∫ x in (0 : ℝ)..Λ, PeriodicGrating.rayleighExpansion Λ α κ h γ (planarRealVecMk x y) *
          E x :=
      intervalIntegral.integral_congr fun x _ ↦ by
        dsimp only [U, γ, α]
        rw [scatteredField_eq_rayleighExpansion hΛ hf hfh hhH hκ θ n₀ (by simpa using hy)]
    rw [hint_eq, PeriodicGrating.integral_rayleighExpansion_mul_exp_neg hΛ hy γ n, ← mul_assoc,
      ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hΛ.ne'), one_mul]
  have hlim_rhs : Filter.Tendsto (fun y : ℝ ↦ γ.coeff n *
      Complex.exp (Complex.I * PeriodicGrating.rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ)))
      (nhdsWithin h (Ioi h)) (nhds (γ.coeff n)) := by
    have hc : Continuous (fun y : ℝ ↦ γ.coeff n *
        Complex.exp (Complex.I * PeriodicGrating.rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))) := by
      fun_prop
    simpa using (hc.continuousAt (x := h)).tendsto.mono_left nhdsWithin_le_nhds
  let K : Set (ℝ × ℝ) := Icc 0 Λ ×ˢ Icc h (h + 1)
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hU_cont : ContinuousOn U (PeriodicGrating.gratingUpperStrip f) :=
    (scatteredField_analyticOnNhd hΛ hf hfh hhH hκ θ n₀).continuousOn
  have hF_cont : ContinuousOn (fun z : ℝ × ℝ ↦ F z.2 z.1) K := by
    have hmaps : MapsTo (fun z : ℝ × ℝ ↦ planarRealVecMk z.1 z.2) K
        (PeriodicGrating.gratingUpperStrip f) := fun z hz ↦ by
      rw [PeriodicGrating.mem_gratingUpperStrip_iff]
      simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
      exact (hfh z.1).trans_le hz.2.1
    exact (hU_cont.comp continuous_planarRealVecMk_prod_ds.continuousOn hmaps).mul
      (by fun_prop : Continuous fun z : ℝ × ℝ ↦ E z.1).continuousOn
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hF_cont
  have hlim_lhs : Filter.Tendsto (fun y : ℝ ↦ PeriodicGrating.smoothTopCoeff Λ α y U n)
      (nhdsWithin h (Ioi h)) (nhds (PeriodicGrating.smoothTopCoeff Λ α h U n)) := by
    have hI_lim : Filter.Tendsto (fun y : ℝ ↦ ∫ x in Ioc 0 Λ, F y x)
        (nhdsWithin h (Ioi h)) (nhds (∫ x in Ioc 0 Λ, F h x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
        (integrableOn_const measure_Ioc_lt_top.ne) ?_
      · refine Filter.eventually_of_mem (Ioo_mem_nhdsGT (by linarith : h < h + 1)) fun y hy ↦ ?_
        have hUy : Continuous (fun x : ℝ ↦ U (planarRealVecMk x y)) :=
          hU_cont.comp_continuous (continuous_horiz_slice_ds y) fun x ↦ by
            rw [PeriodicGrating.mem_gratingUpperStrip_iff]
            simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
            exact (hfh x).trans hy.1
        exact (hUy.mul (by fun_prop : Continuous E)).aestronglyMeasurable
      · refine Filter.eventually_of_mem (Ioo_mem_nhdsGT (by linarith : h < h + 1)) fun y hy ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hM (x, y) ⟨Ioc_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩
      · refine Eventually.of_forall fun x ↦ ?_
        have hUa : ContinuousAt (fun y : ℝ ↦ U (planarRealVecMk x y)) h :=
          (hU_cont.continuousAt ((PeriodicGrating.isOpen_gratingUpperStrip hf.continuous).mem_nhds
            (by simp [hfh x]))).comp (continuous_vert_slice_ds x).continuousAt
        exact (hUa.mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    simp_rw [PeriodicGrating.smoothTopCoeff_apply, intervalIntegral.integral_of_le hΛ.le]
    exact tendsto_const_nhds.mul hI_lim
  have hlim_rhs' : Filter.Tendsto (fun y : ℝ ↦ PeriodicGrating.smoothTopCoeff Λ α y U n)
      (nhdsWithin h (Ioi h)) (nhds (γ.coeff n)) :=
    hlim_rhs.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (hRHS y hy).symm)
  exact (tendsto_nhds_unique hlim_lhs hlim_rhs').symm

/-- Equality of `totalField` on `Γ_h` implies equality of the scattered top traces
`scatteredTopTrace`. -/
theorem scatteredTopTrace_eq_of_totalField_eq_on_gammaH {Λ h H : ℝ} (hΛ : 0 < Λ)
    {f g : ℝ → ℝ} (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g)
    (hfh : ∀ x, f x < h) (hgh : ∀ x, g x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ)
    (heq : ∀ p ∈ gratingTopGammaH Λ h,
      totalField hΛ hf hfh hhH hκ θ n₀ p = totalField hΛ hg hgh hhH hκ θ n₀ p) :
    scatteredTopTrace hΛ hf hfh hhH hκ θ n₀ = scatteredTopTrace hΛ hg hgh hhH hκ θ n₀ := by
  ext n
  rw [coeff_scatteredTopTrace_eq_smoothTopCoeff, coeff_scatteredTopTrace_eq_smoothTopCoeff,
    PeriodicGrating.smoothTopCoeff_apply, PeriodicGrating.smoothTopCoeff_apply]
  congr 1
  rw [intervalIntegral.integral_of_le hΛ.le, intervalIntegral.integral_of_le hΛ.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hmemΓ : planarRealVecMk x h ∈ gratingTopGammaH Λ h := by
    rw [mem_gratingTopGammaH_iff]; exact ⟨by simpa using hx.1, by simpa using hx.2, rfl⟩
  have hu := heq _ hmemΓ
  rw [totalField_eq_add hΛ hf hfh hhH hκ θ n₀
      (PeriodicGrating.mem_gratingUpperStrip_iff.mpr (by simp [hfh x])),
    totalField_eq_add hΛ hg hgh hhH hκ θ n₀
      (PeriodicGrating.mem_gratingUpperStrip_iff.mpr (by simp [hgh x]))] at hu
  rw [add_right_cancel hu]

/-- Unique continuation across `{y > h}` into `{y > max(f(x), g(x))}`: if two profiles share the
same `scatteredTopTrace` at `y = h`, their scattered fields coincide everywhere above
`max (f x) (g x)`. -/
theorem scatteredField_eq_of_scatteredTopTrace_eq {Λ h H : ℝ} (hΛ : 0 < Λ)
    {f g : ℝ → ℝ} (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g)
    (hfh : ∀ x, f x < h) (hgh : ∀ x, g x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ)
    (htr : scatteredTopTrace hΛ hf hfh hhH hκ θ n₀ =
      scatteredTopTrace hΛ hg hgh hhH hκ θ n₀)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : max (f (p 0)) (g (p 0)) < p 1) :
    scatteredField hΛ hf hfh hhH hκ θ n₀ p = scatteredField hΛ hg hgh hhH hκ θ n₀ p := by
  let m : ℝ → ℝ := fun x ↦ max (f x) (g x)
  have hm : Continuous m := hf.continuous.max hg.continuous
  let Ω := PeriodicGrating.gratingUpperStripOpens hm
  have hsub_f : (Ω : Set E₂) ⊆ PeriodicGrating.gratingUpperStrip f := fun _ hq ↦ by
    rw [PeriodicGrating.coe_gratingUpperStripOpens, PeriodicGrating.mem_gratingUpperStrip_iff]
      at hq
    exact PeriodicGrating.mem_gratingUpperStrip_iff.mpr ((le_max_left _ _).trans_lt hq)
  have hsub_g : (Ω : Set E₂) ⊆ PeriodicGrating.gratingUpperStrip g := fun _ hq ↦ by
    rw [PeriodicGrating.coe_gratingUpperStripOpens, PeriodicGrating.mem_gratingUpperStrip_iff]
      at hq
    exact PeriodicGrating.mem_gratingUpperStrip_iff.mpr ((le_max_right _ _).trans_lt hq)
  have hle_f : Ω ≤ PeriodicGrating.gratingUpperStripOpens hf.continuous := fun _ hq ↦ by
    rw [← SetLike.mem_coe, PeriodicGrating.coe_gratingUpperStripOpens]
    exact hsub_f hq
  have hle_g : Ω ≤ PeriodicGrating.gratingUpperStripOpens hg.continuous := fun _ hq ↦ by
    rw [← SetLike.mem_coe, PeriodicGrating.coe_gratingUpperStripOpens]
    exact hsub_g hq
  let uDiff : E₂ → ℂ := fun q ↦
    scatteredField hΛ hf hfh hhH hκ θ n₀ q - scatteredField hΛ hg hgh hhH hκ θ n₀ q
  have hweak : Elasticity.IsWeakHelmholtzOn (κ ^ 2) Ω uDiff :=
    ((isWeakHelmholtzOn_scatteredField hΛ hf hfh hhH hκ θ n₀).mono hle_f).sub
      ((isWeakHelmholtzOn_scatteredField hΛ hg hgh hhH hκ θ n₀).mono hle_g)
  let x₀ : E₂ := planarRealVecMk 0 (h + 1)
  have hx₀ : x₀ ∈ (Ω : Set E₂) := by
    rw [PeriodicGrating.coe_gratingUpperStripOpens, PeriodicGrating.mem_gratingUpperStrip_iff]
    simpa [x₀, m] using ⟨(hfh 0).trans (by linarith), (hgh 0).trans (by linarith)⟩
  have hball : uDiff =ᵐ[volume.restrict (ball x₀ (1 / 2))] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with q hq
    have hdist : |q 1 - (h + 1)| ≤ dist q x₀ := by
      simpa [x₀, Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (q - x₀) 1
    have hq1 : h < q 1 := by linarith [(abs_lt.mp (hdist.trans_lt (mem_ball.mp hq))).1]
    rw [Pi.zero_apply]; dsimp only [uDiff]
    rw [scatteredField_eq_rayleighExpansion hΛ hf hfh hhH hκ θ n₀ hq1,
      scatteredField_eq_rayleighExpansion hΛ hg hgh hhH hκ θ n₀ hq1, htr, sub_self]
  have hprec : IsPreconnected (Ω : Set E₂) := by
    rw [PeriodicGrating.coe_gratingUpperStripOpens]
    exact PeriodicGrating.isPreconnected_gratingUpperStrip hm
  have hae := hweak.ae_eq_zero_of_isPreconnected_of_ae_eq_zero_ball
    hprec hx₀ (by norm_num) hball
  have hcont : ContinuousOn uDiff (Ω : Set E₂) :=
    ((scatteredField_analyticOnNhd hΛ hf hfh hhH hκ θ n₀).continuousOn.mono hsub_f).sub
      ((scatteredField_analyticOnNhd hΛ hg hgh hhH hκ θ n₀).continuousOn.mono hsub_g)
  have heqOn := Measure.eqOn_open_of_ae_eq hae Ω.isOpen hcont continuousOn_const
  have hpΩ : p ∈ (Ω : Set E₂) := by
    rw [PeriodicGrating.coe_gratingUpperStripOpens, PeriodicGrating.mem_gratingUpperStrip_iff]
    exact hp
  exact sub_eq_zero.mp (heqOn hpΩ)

/-- **Cauchy-data unique continuation across `Γ_h`**: if `totalField` for two profiles `f, g`
agrees on `Γ_h = (0, Λ) × {h}`, then both `scatteredField` and `totalField` coincide at every
point `(x, y)` with `max (f x) (g x) < y`. -/
theorem totalField_eq_on_maxStrip_of_eq_on_gammaH {Λ h H : ℝ} (hΛ : 0 < Λ)
    {f g : ℝ → ℝ} (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g)
    (hfh : ∀ x, f x < h) (hgh : ∀ x, g x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    (θ : ℝ) (n₀ : ℤ)
    (heq : ∀ p ∈ gratingTopGammaH Λ h,
      totalField hΛ hf hfh hhH hκ θ n₀ p = totalField hΛ hg hgh hhH hκ θ n₀ p)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : max (f (p 0)) (g (p 0)) < p 1) :
    totalField hΛ hf hfh hhH hκ θ n₀ p = totalField hΛ hg hgh hhH hκ θ n₀ p := by
  have htr := scatteredTopTrace_eq_of_totalField_eq_on_gammaH hΛ hf hg hfh hgh hhH hκ θ n₀ heq
  have hsc := scatteredField_eq_of_scatteredTopTrace_eq hΛ hf hg hfh hgh hhH hκ θ n₀ htr hp
  rw [totalField_eq_add hΛ hf hfh hhH hκ θ n₀
      (PeriodicGrating.mem_gratingUpperStrip_iff.mpr ((le_max_left _ _).trans_lt hp)),
    totalField_eq_add hΛ hg hgh hhH hκ θ n₀
      (PeriodicGrating.mem_gratingUpperStrip_iff.mpr ((le_max_right _ _).trans_lt hp)), hsc]

/-- **Non-vanishing of `totalField` on `gratingSlab f H`** (`n₀ ≠ 0`, `|θ| < π / 2`):
`totalField` cannot vanish identically on `gratingSlab f H`. -/
theorem not_totalField_eq_zero_on_slab {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    {θ : ℝ} (hθ : |θ| < Real.pi / 2) {n₀ : ℤ} (hn₀ : n₀ ≠ 0) :
    ¬ (∀ p ∈ PeriodicGrating.gratingSlab f H,
      totalField hΛ hf hfh hhH hκ θ n₀ p = 0) := by
  intro hzero
  let α : ℝ := κ * Real.sin θ
  let β : ℝ := κ * Real.cos θ
  let γ := scatteredTopTrace hΛ hf hfh hhH hκ θ n₀
  let c₀ : ℂ := γ.coeff 0
  have hβ_eq : PeriodicGrating.rayleighBeta Λ α κ 0 = (β : ℂ) :=
    rayleighBeta_zero_eq_ds hκ.le hθ.le
  have hmode : ∀ y ∈ Ioo h H,
      c₀ * Complex.exp (Complex.I * (β : ℂ) * ((y - h : ℝ) : ℂ)) =
        -Complex.exp (-Complex.I * (β : ℂ) * (y : ℂ)) := fun y hy ↦ by
    have hs_eq : ∀ x : ℝ,
        PeriodicGrating.rayleighExpansion Λ α κ h γ (planarRealVecMk x y) =
          -superposedIncidentWave Λ κ θ n₀ H (planarRealVecMk x y) := fun x ↦ by
      have hp_slab : planarRealVecMk x y ∈ PeriodicGrating.gratingSlab f H := by
        rw [PeriodicGrating.mem_gratingSlab_iff]
        exact ⟨by simp [(hfh x).trans hy.1], by simpa using hy.2⟩
      have hp_up : planarRealVecMk x y ∈ PeriodicGrating.gratingUpperStrip f := by
        rw [PeriodicGrating.mem_gratingUpperStrip_iff]; simp [(hfh x).trans hy.1]
      have hz := hzero _ hp_slab
      rw [totalField_eq_add hΛ hf hfh hhH hκ θ n₀ hp_up,
        scatteredField_eq_rayleighExpansion hΛ hf hfh hhH hκ θ n₀ (by simp [hy.1])] at hz
      exact eq_neg_of_add_eq_zero_left hz
    have hLHS : (Λ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..Λ,
        PeriodicGrating.rayleighExpansion Λ α κ h γ (planarRealVecMk x y) *
          Complex.exp (-Complex.I * (PeriodicGrating.quasiFreq Λ α 0 : ℂ) * (x : ℂ)) =
        c₀ * Complex.exp (Complex.I * (β : ℂ) * ((y - h : ℝ) : ℂ)) := by
      rw [PeriodicGrating.integral_rayleighExpansion_mul_exp_neg hΛ hy.1 γ 0, ← mul_assoc,
        ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hΛ.ne'), one_mul, hβ_eq]
    have hRHS : (Λ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..Λ,
        (-superposedIncidentWave Λ κ θ n₀ H (planarRealVecMk x y)) *
          Complex.exp (-Complex.I * (PeriodicGrating.quasiFreq Λ α 0 : ℂ) * (x : ℂ)) =
        -Complex.exp (-Complex.I * (β : ℂ) * (y : ℂ)) := by
      let E₀ : ℝ → ℂ := fun x ↦
        Complex.exp (-Complex.I * (PeriodicGrating.quasiFreq Λ α 0 : ℂ) * (x : ℂ))
      let f₁ : ℝ → ℂ := fun x ↦
        Complex.exp (-Complex.I * (β : ℂ) * (y : ℂ)) *
          (Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α 0 : ℂ) * (x : ℂ)) * E₀ x)
      let f₂ : ℝ → ℂ := fun x ↦
        Complex.exp (Complex.I * PeriodicGrating.rayleighBeta Λ α κ n₀ * ((H - y : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α n₀ : ℂ) * (x : ℂ)) * E₀ x)
      have heq_int : (fun x : ℝ ↦
          (-superposedIncidentWave Λ κ θ n₀ H (planarRealVecMk x y)) * E₀ x) =
          fun x ↦ -(f₁ x + f₂ x) := funext fun x ↦ by
        have h1 : incidentPlaneWave κ θ (planarRealVecMk x y) * E₀ x = f₁ x := by
          simp only [incidentPlaneWave_apply, f₁, E₀, Elasticity.planarRealVecMk_zero_apply,
            Elasticity.planarRealVecMk_one_apply, PeriodicGrating.quasiFreq_zero, α, β,
            ← Complex.exp_add]
          congr 1; simp only [Complex.ofReal_mul]; ring
        have h2 : incidentEvanescentWave Λ κ θ n₀ H (planarRealVecMk x y) * E₀ x = f₂ x := by
          rw [incidentEvanescentWave_of_lt Λ κ θ n₀ (by simpa using hy.2)]
          simp only [f₂, E₀, Elasticity.planarRealVecMk_zero_apply,
            Elasticity.planarRealVecMk_one_apply, α, ← Complex.exp_add]
          congr 1; simp only [Complex.ofReal_sub]; ring
        rw [superposedIncidentWave_apply, ← h1, ← h2]; ring
      have hi1 : IntervalIntegrable f₁ volume 0 Λ :=
        (by fun_prop : Continuous f₁).intervalIntegrable 0 Λ
      have hi2 : IntervalIntegrable f₂ volume 0 Λ :=
        (by fun_prop : Continuous f₂).intervalIntegrable 0 Λ
      rw [heq_int, intervalIntegral.integral_neg, intervalIntegral.integral_add hi1 hi2,
        mul_neg, neg_inj, mul_add]
      dsimp only [f₁, f₂, E₀]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        mul_left_comm (Λ : ℂ)⁻¹, integral_exp_quasiFreq_sub_ds hΛ α 0 0,
        mul_left_comm (Λ : ℂ)⁻¹, integral_exp_quasiFreq_sub_ds hΛ α n₀ 0]
      simp [hn₀.symm]
    calc c₀ * Complex.exp (Complex.I * (β : ℂ) * ((y - h : ℝ) : ℂ))
        = (Λ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..Λ,
            PeriodicGrating.rayleighExpansion Λ α κ h γ (planarRealVecMk x y) *
              Complex.exp (-Complex.I * (PeriodicGrating.quasiFreq Λ α 0 : ℂ) * (x : ℂ)) :=
          hLHS.symm
      _ = (Λ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..Λ,
            (-superposedIncidentWave Λ κ θ n₀ H (planarRealVecMk x y)) *
              Complex.exp (-Complex.I * (PeriodicGrating.quasiFreq Λ α 0 : ℂ) * (x : ℂ)) := by
          congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by rw [hs_eq x]
      _ = -Complex.exp (-Complex.I * (β : ℂ) * (y : ℂ)) := hRHS
  have hconst : ∀ y ∈ Ioo h H,
      c₀ * Complex.exp (Complex.I * (β : ℂ) * ((2 * y - h : ℝ) : ℂ)) = -1 := fun y hy ↦ by
    have hmul := congrArg (· * Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))) (hmode y hy)
    rw [mul_assoc, ← Complex.exp_add, neg_mul, ← Complex.exp_add,
      show -Complex.I * (β : ℂ) * (y : ℂ) + Complex.I * (β : ℂ) * (y : ℂ) = 0 by ring,
      Complex.exp_zero] at hmul
    convert hmul using 2
    congr 1; simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  let y₀ : ℝ := (h + H) / 2
  have hy₀ : y₀ ∈ Ioo h H := ⟨by dsimp [y₀]; linarith, by dsimp [y₀]; linarith⟩
  have hderiv_lhs : HasDerivAt
      (fun y : ℝ ↦ c₀ * Complex.exp (Complex.I * (β : ℂ) * ((2 * y - h : ℝ) : ℂ)))
      (c₀ * Complex.exp (Complex.I * (β : ℂ) * ((2 * y₀ - h : ℝ) : ℂ)) *
        (2 * Complex.I * (β : ℂ))) y₀ := by
    have harg : HasDerivAt (fun y : ℝ ↦ Complex.I * (β : ℂ) * ((2 * y - h : ℝ) : ℂ))
        (2 * Complex.I * (β : ℂ)) y₀ := by
      have h1 : HasDerivAt (fun y : ℝ ↦ (2 * y - h : ℝ)) 2 y₀ := by
        simpa using (((hasDerivAt_id y₀).const_mul (2 : ℝ)).sub_const h)
      exact (h1.ofReal_comp.const_mul (Complex.I * (β : ℂ))).congr_deriv (by push_cast; ring)
    exact (harg.cexp.const_mul c₀).congr_deriv (by ring)
  have hderiv_zero : HasDerivAt
      (fun y : ℝ ↦ c₀ * Complex.exp (Complex.I * (β : ℂ) * ((2 * y - h : ℝ) : ℂ))) 0 y₀ :=
    (hasDerivAt_const y₀ (-1 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy₀) hconst)
  have hzero_eq := hderiv_lhs.unique hderiv_zero
  rw [hconst y₀ hy₀] at hzero_eq
  have hβ_nz : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_pos hκ (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ))).ne'
  exact absurd hzero_eq (mul_ne_zero (neg_ne_zero.mpr one_ne_zero)
    (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hβ_nz))

/-- **A.e. non-vanishing of `totalField` on `gratingSlab f H`** (`n₀ ≠ 0`, `|θ| < π / 2`). -/
theorem not_totalField_ae_eq_zero_on_slab {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    {θ : ℝ} (hθ : |θ| < Real.pi / 2) {n₀ : ℤ} (hn₀ : n₀ ≠ 0) :
    ¬ (totalField hΛ hf hfh hhH hκ θ n₀ =ᵐ[volume.restrict (PeriodicGrating.gratingSlab f H)]
      0) := fun hae ↦
  not_totalField_eq_zero_on_slab hΛ hf hfh hhH hκ hθ hn₀ <|
    Measure.eqOn_open_of_ae_eq hae (PeriodicGrating.isOpen_gratingSlab hf.continuous H)
      (totalField_contDiffOn_slab hΛ hf hfh hhH hκ θ n₀).continuousOn continuousOn_const

/-- Pointwise non-vanishing of `totalField` on `gratingSlab f H` under the evanescence hypothesis
`κ < |α_{n₀}|`. -/
theorem not_totalField_eq_zero_on_slab_of_evanescent {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    {θ : ℝ} (hθ : |θ| < Real.pi / 2) {n₀ : ℤ}
    (hevan : κ < |PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀|) :
    ¬ (∀ p ∈ PeriodicGrating.gratingSlab f H,
      totalField hΛ hf hfh hhH hκ θ n₀ p = 0) :=
  not_totalField_eq_zero_on_slab hΛ hf hfh hhH hκ hθ
    (ne_zero_of_lt_abs_quasiFreq hκ.le hθ.le hevan)

/-- A.e. non-vanishing of `totalField` on `gratingSlab f H` under the evanescence hypothesis
`κ < |α_{n₀}|`. -/
theorem not_totalField_ae_eq_zero_on_slab_of_evanescent {Λ h H : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hfh : ∀ x, f x < h) (hhH : h < H) {κ : ℝ} (hκ : 0 < κ)
    {θ : ℝ} (hθ : |θ| < Real.pi / 2) {n₀ : ℤ}
    (hevan : κ < |PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀|) :
    ¬ (totalField hΛ hf hfh hhH hκ θ n₀ =ᵐ[volume.restrict (PeriodicGrating.gratingSlab f H)]
      0) :=
  not_totalField_ae_eq_zero_on_slab hΛ hf hfh hhH hκ hθ
    (ne_zero_of_lt_abs_quasiFreq hκ.le hθ.le hevan)

/-- **Non-vacuity witness for the direct scattering BVP and total field**:
`Λ = 2π`, `f(x) = (1/5) cos x`, `h = 1`, `H = 2`, `κ = 1/2`, `θ = 0`, `n₀ = 1` jointly satisfy
all standing hypotheses, non-resonance `∀ n, β_n ≠ 0`, `IsTotalFieldBVPSolution`, and
non-vanishing of `totalField` on `gratingSlab f H`. -/
theorem exists_directScattering_witness :
    ∃ (Λ h H κ θ : ℝ) (n₀ : ℤ) (f : ℝ → ℝ) (hf : IsGratingProfile Λ f)
      (hΛ : 0 < Λ) (hfh : ∀ x : ℝ, f x < h) (hhH : h < H) (hκ : 0 < κ),
      |θ| < Real.pi / 2 ∧ 0 < n₀ ∧
        κ < |PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀| ∧
        (∀ n : ℤ, PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n ≠ 0) ∧
        IsTotalFieldBVPSolution hΛ hf hfh hhH κ θ n₀
          (directTotalFieldH1 hΛ hf hfh hhH hκ θ n₀) ∧
        ¬ (totalField hΛ hf hfh hhH hκ θ n₀ =ᵐ[volume.restrict
          (PeriodicGrating.gratingSlab f H)] 0) := by
  let Λ : ℝ := 2 * Real.pi
  let f : ℝ → ℝ := fun x ↦ (1 / 5 : ℝ) * Real.cos x
  have hΛ : 0 < Λ := by positivity
  have hf : IsGratingProfile Λ f := isGratingProfile_iff.mpr
    ⟨(contDiff_const (c := (1 / 5 : ℝ))).mul Real.contDiff_cos,
      fun x ↦ by dsimp only [f, Λ]; rw [Real.cos_periodic x]⟩
  have hfh : ∀ x : ℝ, f x < 1 := fun x ↦ by dsimp only [f]; linarith [Real.cos_le_one x]
  have hhH : (1 : ℝ) < 2 := by norm_num
  have hκ : (0 : ℝ) < 1 / 2 := by norm_num
  have hθ : |(0 : ℝ)| < Real.pi / 2 := by simp [Real.pi_pos]
  have hevan : (1 / 2 : ℝ) < |PeriodicGrating.quasiFreq Λ ((1 / 2) * Real.sin 0) 1| := by
    rw [PeriodicGrating.quasiFreq_apply]; simp [Λ]; norm_num
  have hres : ∀ n : ℤ, PeriodicGrating.rayleighBeta Λ ((1 / 2) * Real.sin 0) (1 / 2) n ≠ 0 := by
    intro n
    rw [rayleighBeta_ne_zero_iff hκ.le n, PeriodicGrating.quasiFreq_apply]
    simp only [Real.sin_zero, mul_zero, zero_add]
    rw [show 2 * Real.pi / Λ * (n : ℝ) = (n : ℝ) by dsimp only [Λ]; field_simp [Real.pi_ne_zero]]
    intro heq
    have h2 : (2 : ℤ) * |n| = 1 := by
      have h2r : (2 : ℝ) * |(n : ℝ)| = 1 := by linarith
      exact_mod_cast h2r
    omega
  exact ⟨Λ, 1, 2, 1 / 2, 0, 1, f, hf, hΛ, hfh, hhH, hκ, hθ, by norm_num, hevan, hres,
    directTotalFieldH1_spec hΛ hf hfh hhH hκ 0 1,
    not_totalField_ae_eq_zero_on_slab hΛ hf hfh hhH hκ hθ (by norm_num)⟩

end Papers.arxiv_2404_07763

end
