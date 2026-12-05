module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, "The
   Bohr radius for operator valued functions on simply connected domain", arXiv:2411.04000 (v1),
   https://arxiv.org/abs/2411.04000v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ConformalRadius
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2411_04000.Foundations

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence

/-!
# Hyperbolic Density, `ν`-Bloch Spaces, and Circle Parseval Identities on Simply Connected Domains

Formalization under standard Lean axioms of the hyperbolic density, Banach-valued `ν`-Bloch spaces,
Hilbert-space derivative circle Parseval identities, and hyperbolic circle moments from Section 4
of Ahammed and Ahamed (`arXiv:2411.04000v1`, `arXiv:2411.04000`). The Bloch–Bohr and
Bloch–Bohr–Rogosinski theorems (Theorems 4.1–4.3), counterexamples, and finite-dimensional /
Banach operator bounds are formalized in `Papers.arxiv_2411_04000.BlochBohr`.

1. **Hyperbolic density**: `hyperbolicDensity Ω z := (Complex.conformalRadius z Ω)⁻¹`, the exact
   unit-disk and shifted-disk formulas, conformal pullback formula
   `hyperbolicDensity Ω z = hyperbolicDensity (ball 0 1) (φ z) * ‖deriv φ z‖` (showing
   independence of the conformal mapping `φ : Ω → 𝔻`), and positivity and continuity on proper
   simply connected domains.
2. **`ν`-Bloch spaces**: `nuBlochSeminorm`, `nuBlochNorm`, `IsNuBlochOn`, the pointwise derivative
   bound `‖deriv f z‖ ≤ nuBlochSeminorm Ω ν f * hyperbolicDensity Ω z ^ ν`, and
   scalar-times-identity operator reduction `scalarOp_nuBloch_reduction`.
3. **Hilbert-space derivative circle Parseval identity and circle moments**: the Parseval identity
   on circles `|z| = r < 1` for Hilbert-space-valued holomorphic functions, continuity and
   shifted-disk bounds for `blochCircleMoment Ω ν r`, `shiftedDiskBlochEq`, and `planarDerivArea`.

## Main declarations

* `Papers.arxiv_2411_04000.hyperbolicDensity`,
  `Papers.arxiv_2411_04000.hyperbolicDensity_ball_zero_one`,
  `Papers.arxiv_2411_04000.hyperbolicDensity_eq_of_conformalBij`,
  `Papers.arxiv_2411_04000.hyperbolicDensity_pos`,
  `Papers.arxiv_2411_04000.continuousOn_hyperbolicDensity`,
  `Papers.arxiv_2411_04000.hyperbolicDensity_shiftedDisk`.
* `Papers.arxiv_2411_04000.nuBlochSeminorm`, `Papers.arxiv_2411_04000.nuBlochNorm`,
  `Papers.arxiv_2411_04000.IsNuBlochOn`, `Papers.arxiv_2411_04000.IsNuBlochOn.norm_deriv_le`,
  `Papers.arxiv_2411_04000.scalarOp_nuBloch_reduction`.
* `Papers.arxiv_2411_04000.tsum_norm_maclaurinCoeff_sq_eq_circleIntegral`,
  `Papers.arxiv_2411_04000.tsum_sq_mul_norm_maclaurinCoeff_eq_circleIntegral`,
  `Papers.arxiv_2411_04000.blochCircleMoment`,
  `Papers.arxiv_2411_04000.continuousOn_blochCircleMoment`,
  `Papers.arxiv_2411_04000.blochCircleMoment_shiftedDisk_le`,
  `Papers.arxiv_2411_04000.shiftedDiskBlochEq`,
  `Papers.arxiv_2411_04000.planarDerivArea`.

## Source correspondence

Corresponds to the introductory framework of Section 4 (`main.tex` lines 1171–1250) and the circle
Parseval / moment machinery (`main.tex` lines 1255–1280) of Ahammed and Ahamed
(`arXiv:2411.04000v1`), including equation `\label{EQ-BS-4.1}` and the `ν`-Bloch spaces `ℬ_Ω(ν)`
and `ℬ^*_Ω(ν)`.

## Formalization Notes

None in this foundational module (note that in `main.tex` lines 1199–1200 the prose reuses the
symbol `f` for both the conformal map `Ω → 𝔻` defining `λ_Ω` and the operator-valued `ν`-Bloch
function; `hyperbolicDensity Ω` is defined intrinsically via `Complex.conformalRadius` and proved
equal to `λ_𝔻(φ(z)) |φ'(z)|` for every conformal bijection `φ : Ω → 𝔻` in
`hyperbolicDensity_eq_of_conformalBij`).
-/

public section

namespace Papers.arxiv_2411_04000

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate InnerProductSpace Real

/-! ### Section 1: Hyperbolic Density via Conformal Radius -/

section HyperbolicDensity

/-- The hyperbolic density `λ_Ω(z) = (conformalRadius z Ω)⁻¹` of a planar domain `Ω ⊆ ℂ`. -/
noncomputable def hyperbolicDensity (Ω : Set ℂ) (z : ℂ) : ℝ :=
  (Complex.conformalRadius z Ω)⁻¹

theorem hyperbolicDensity_def (Ω : Set ℂ) (z : ℂ) :
    hyperbolicDensity Ω z = (Complex.conformalRadius z Ω)⁻¹ := by rfl

/-- Non-negativity of the hyperbolic density `hyperbolicDensity Ω z`. -/
theorem hyperbolicDensity_nonneg (Ω : Set ℂ) (z : ℂ) : 0 ≤ hyperbolicDensity Ω z := by
  rw [hyperbolicDensity_def]
  exact inv_nonneg.mpr (Complex.conformalRadius_nonneg z Ω)

/-- Unit-disk formula `λ_𝔻(z) = 1 / (1 - ‖z‖ ^ 2)` for `z ∈ B(0, 1)`. -/
@[simp, grind =]
theorem hyperbolicDensity_ball_zero_one {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hyperbolicDensity (ball (0 : ℂ) 1) z = 1 / (1 - ‖z‖ ^ 2) := by
  rw [hyperbolicDensity_def, Complex.conformalRadius_ball_zero_of_mem hz, one_div]

private lemma bijOn_unitDiscMoebius {a : ℂ} (ha : ‖a‖ < 1) :
    BijOn (fun w : ℂ ↦ (w - a) / (1 - starRingEnd ℂ a * w)) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have ha_neg : ‖-a‖ < 1 := by simpa using ha
  refine ⟨TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha,
    (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha).injOn, fun w hw ↦ ?_⟩
  refine ⟨(w - (-a)) / (1 - starRingEnd ℂ (-a) * w),
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_neg hw, ?_⟩
  simpa only [neg_neg] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_neg hw

/-- **Conformal pullback formula and conformal invariance of the hyperbolic density**: for any
conformal bijection `φ : Ω → B(0, 1)` on an open domain `Ω ⊆ ℂ` and any `z ∈ Ω`,
`hyperbolicDensity Ω z = hyperbolicDensity (ball 0 1) (φ z) * ‖deriv φ z‖`. -/
theorem hyperbolicDensity_eq_of_conformalBij {Ω : Set ℂ} {φ : ℂ → ℂ} (hΩo : IsOpen Ω)
    (hφ_diff : DifferentiableOn ℂ φ Ω) (hφ_bij : BijOn φ Ω (ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Ω) :
    hyperbolicDensity Ω z = hyperbolicDensity (ball (0 : ℂ) 1) (φ z) * ‖deriv φ z‖ := by
  set w : ℂ := φ z
  have hw : w ∈ ball (0 : ℂ) 1 := hφ_bij.mapsTo hz
  have hneg_lt : ‖-w‖ < 1 := by simpa using mem_ball_zero_iff.mp hw
  let ψ : ℂ → ℂ := Function.invFunOn φ Ω
  have hψ_bij : BijOn ψ (ball (0 : ℂ) 1) Ω :=
    ⟨fun _ hu ↦ Function.invFunOn_mem (hφ_bij.surjOn hu),
      fun u₁ hu₁ u₂ hu₂ heq ↦ by
        dsimp only [ψ] at heq
        rw [← Function.invFunOn_eq (hφ_bij.surjOn hu₁),
          ← Function.invFunOn_eq (hφ_bij.surjOn hu₂), heq],
      fun x hx ↦ ⟨φ x, hφ_bij.mapsTo hx, hφ_bij.injOn.leftInvOn_invFunOn hx⟩⟩
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) := by
    have hinv := DifferentiableOn.invFunOn hφ_diff hΩo hφ_bij.injOn
    rwa [hφ_bij.image_eq] at hinv
  let τ : ℂ → ℂ := fun ζ ↦ (ζ - (-w)) / (1 - starRingEnd ℂ (-w) * ζ)
  have hconf : Complex.HasConformalMap (ψ ∘ τ) Ω z := by
    rw [Complex.hasConformalMap_iff]
    refine ⟨?_, hψ_diff.comp
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_lt)
      (bijOn_unitDiscMoebius hneg_lt).mapsTo, hψ_bij.comp (bijOn_unitDiscMoebius hneg_lt)⟩
    simp only [Function.comp_apply, τ, zero_sub, neg_neg, mul_zero, sub_zero, div_one, w, ψ]
    exact hφ_bij.injOn.leftInvOn_invFunOn hz
  have hcr := (Complex.conformalRadius_image hconf hφ_diff hφ_bij).2
  rw [Complex.conformalRadius_ball_zero_of_mem hw] at hcr
  have h1_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
  have hcr_pos : 0 < Complex.conformalRadius z Ω := hconf.conformalRadius_pos
  rw [hyperbolicDensity_def, hyperbolicDensity_ball_zero_one hw, one_div_mul_eq_div]
  rw [eq_div_iff h1_pos.ne', inv_mul_eq_iff_eq_mul₀ hcr_pos.ne', hcr, mul_comm]

/-- Explicit conformal-mapping formula `λ_Ω(z) = ‖deriv φ z‖ / (1 - ‖φ z‖ ^ 2)`. -/
theorem hyperbolicDensity_eq_norm_deriv_div {Ω : Set ℂ} {φ : ℂ → ℂ} (hΩo : IsOpen Ω)
    (hφ_diff : DifferentiableOn ℂ φ Ω) (hφ_bij : BijOn φ Ω (ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Ω) :
    hyperbolicDensity Ω z = ‖deriv φ z‖ / (1 - ‖φ z‖ ^ 2) := by
  rw [hyperbolicDensity_eq_of_conformalBij hΩo hφ_diff hφ_bij hz,
    hyperbolicDensity_ball_zero_one (hφ_bij.mapsTo hz), one_div_mul_eq_div]

/-- Positivity of `hyperbolicDensity Ω z` on proper open simply connected domains `Ω ⊆ ℂ`. -/
theorem hyperbolicDensity_pos {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω)
    (hΩ : Ω ≠ Set.univ) {z : ℂ} (hz : z ∈ Ω) : 0 < hyperbolicDensity Ω z := by
  rw [hyperbolicDensity_def]
  exact inv_pos.mpr (Complex.conformalRadius_pos_of_isSimplyConnected hΩo hΩs hΩ hz)

/-- Continuity of `hyperbolicDensity Ω` on proper open simply connected domains `Ω ⊆ ℂ`. -/
theorem continuousOn_hyperbolicDensity {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω)
    (hΩ : Ω ≠ Set.univ) : ContinuousOn (hyperbolicDensity Ω) Ω := by
  obtain ⟨φ, hφ_bij, hφ_diff, -⟩ := TauCeti.riemannMapping hΩo hΩs hΩ
  have hcont : ContinuousOn (fun z ↦ ‖deriv φ z‖ / (1 - ‖φ z‖ ^ 2)) Ω :=
    ((hφ_diff.deriv hΩo).continuousOn.norm).div
      (continuousOn_const.sub (hφ_diff.continuousOn.norm.pow 2)) fun z hz ↦ by
        nlinarith [mem_ball_zero_iff.mp (hφ_bij.mapsTo hz), norm_nonneg (φ z)]
  exact hcont.congr fun z hz ↦ hyperbolicDensity_eq_norm_deriv_div hΩo hφ_diff hφ_bij hz

/-- Shifted-disk hyperbolic density formula
`λ_{Ω_γ}(z) = (1 - γ) / (1 - ‖(1 - γ) * z + γ‖ ^ 2)` for `γ < 1` and `z ∈ shiftedDisk γ`. -/
theorem hyperbolicDensity_shiftedDisk {γ : ℝ} (hγ1 : γ < 1) {z : ℂ} (hz : z ∈ shiftedDisk γ) :
    hyperbolicDensity (shiftedDisk γ) z =
      (1 - γ) / (1 - ‖((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)‖ ^ 2) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γ_c : ((1 - γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1γ.ne'
  let φ : ℂ → ℂ := fun w ↦ ((1 - γ : ℝ) : ℂ) * w + (γ : ℂ)
  have hφ_diff : DifferentiableOn ℂ φ (shiftedDisk γ) :=
    ((differentiable_id.const_mul _).add_const _).differentiableOn
  have hφ_bij : BijOn φ (shiftedDisk γ) (ball (0 : ℂ) 1) :=
    ⟨fun _ hw ↦ mem_ball_zero_iff.mpr ((mem_shiftedDisk_iff_norm_affine_lt_one hγ1).mp hw),
      fun _ _ _ _ heq ↦ mul_left_cancel₀ h1γ_c (add_right_cancel heq),
      fun u hu ↦ ⟨(u - (γ : ℂ)) / ((1 - γ : ℝ) : ℂ), by
        rw [mem_shiftedDisk_iff_norm_affine_lt_one hγ1, mul_div_cancel₀ _ h1γ_c, sub_add_cancel]
        exact mem_ball_zero_iff.mp hu, by simp only [φ, mul_div_cancel₀ _ h1γ_c, sub_add_cancel]⟩⟩
  have hderiv : deriv φ z = ((1 - γ : ℝ) : ℂ) :=
    (by simpa [φ] using ((hasDerivAt_id z).const_mul ((1 - γ : ℝ) : ℂ)).add_const (γ : ℂ) :
      HasDerivAt φ ((1 - γ : ℝ) : ℂ) z).deriv
  rw [hyperbolicDensity_eq_norm_deriv_div (isOpen_shiftedDisk γ) hφ_diff hφ_bij hz, hderiv,
    Complex.norm_of_nonneg h1γ.le]

/-- Pointwise shifted-disk hyperbolic density bound on `B(0, 1)`:
`λ_{Ω_γ}(z) ≤ (1 - γ) / (1 - ((1 - γ) * ‖z‖ + γ) ^ 2)` for `0 ≤ γ < 1` and `z ∈ B(0, 1)`. -/
theorem hyperbolicDensity_shiftedDisk_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    hyperbolicDensity (shiftedDisk γ) z ≤ (1 - γ) / (1 - ((1 - γ) * ‖z‖ + γ) ^ 2) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [hyperbolicDensity_shiftedDisk hγ1 (ball_zero_one_subset_shiftedDisk hγ0 hγ1 hz)]
  have htri : ‖((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)‖ ≤ (1 - γ) * ‖z‖ + γ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_mul, Complex.norm_of_nonneg h1γ.le, Complex.norm_of_nonneg hγ0])
  have hnn : 0 ≤ (1 - γ) * ‖z‖ + γ := by positivity
  have hlt1 : (1 - γ) * ‖z‖ + γ < 1 := by nlinarith [mem_ball_zero_iff.mp hz]
  have hden_pos : 0 < 1 - ((1 - γ) * ‖z‖ + γ) ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_left h1γ.le hden_pos
    (by nlinarith [norm_nonneg (((1 - γ : ℝ) : ℂ) * z + (γ : ℂ))])

end HyperbolicDensity

/-! ### Section 2: `ν`-Bloch Spaces on Planar Domains -/

section NuBlochSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The `ν`-Bloch seminorm `β_Ω(ν, f) = sup_{z ∈ Ω} ‖deriv f z‖ / λ_Ω(z) ^ ν`. -/
noncomputable def nuBlochSeminorm (Ω : Set ℂ) (ν : ℝ) (f : ℂ → E) : ℝ :=
  sSup ((fun z ↦ ‖deriv f z‖ / hyperbolicDensity Ω z ^ ν) '' Ω)

theorem nuBlochSeminorm_def (Ω : Set ℂ) (ν : ℝ) (f : ℂ → E) :
    nuBlochSeminorm Ω ν f = sSup ((fun z ↦ ‖deriv f z‖ / hyperbolicDensity Ω z ^ ν) '' Ω) := by rfl

/-- Non-negativity of `nuBlochSeminorm Ω ν f`. -/
theorem nuBlochSeminorm_nonneg (Ω : Set ℂ) (ν : ℝ) (f : ℂ → E) : 0 ≤ nuBlochSeminorm Ω ν f := by
  rw [nuBlochSeminorm_def]
  exact Real.sSup_nonneg fun _ ⟨z, _, hx⟩ ↦
    hx ▸ div_nonneg (norm_nonneg _) (Real.rpow_nonneg (hyperbolicDensity_nonneg Ω z) ν)

/-- The `ν`-Bloch norm `‖f‖_{Ω, ν} = ‖f 0‖ + nuBlochSeminorm Ω ν f`. -/
noncomputable def nuBlochNorm (Ω : Set ℂ) (ν : ℝ) (f : ℂ → E) : ℝ :=
  ‖f 0‖ + nuBlochSeminorm Ω ν f

theorem nuBlochNorm_def (Ω : Set ℂ) (ν : ℝ) (f : ℂ → E) :
    nuBlochNorm Ω ν f = ‖f 0‖ + nuBlochSeminorm Ω ν f := by rfl

/-- Non-negativity of `nuBlochNorm Ω ν f`. -/
theorem nuBlochNorm_nonneg (Ω : Set ℂ) (ν : ℝ) (f : ℂ → E) : 0 ≤ nuBlochNorm Ω ν f :=
  add_nonneg (norm_nonneg _) (nuBlochSeminorm_nonneg Ω ν f)

/-- Predicate for `f : ℂ → E` belonging to the `ν`-Bloch space on `Ω ⊆ ℂ`. -/
def IsNuBlochOn (Ω : Set ℂ) (ν : ℝ) (f : ℂ → E) : Prop :=
  DifferentiableOn ℂ f Ω ∧ BddAbove ((fun z ↦ ‖deriv f z‖ / hyperbolicDensity Ω z ^ ν) '' Ω)

theorem isNuBlochOn_def (Ω : Set ℂ) (ν : ℝ) (f : ℂ → E) :
    IsNuBlochOn Ω ν f ↔
      DifferentiableOn ℂ f Ω ∧ BddAbove ((fun z ↦ ‖deriv f z‖ / hyperbolicDensity Ω z ^ ν) '' Ω) :=
  by rfl

@[simp, grind =]
theorem isNuBlochOn_iff {Ω : Set ℂ} {ν : ℝ} {f : ℂ → E} :
    IsNuBlochOn Ω ν f ↔
      DifferentiableOn ℂ f Ω ∧ BddAbove ((fun z ↦ ‖deriv f z‖ / hyperbolicDensity Ω z ^ ν) '' Ω) :=
  by rfl

/-- Holomorphy on `Ω` extracted from `IsNuBlochOn Ω ν f`. -/
theorem IsNuBlochOn.differentiableOn {Ω : Set ℂ} {ν : ℝ} {f : ℂ → E} (hf : IsNuBlochOn Ω ν f) :
    DifferentiableOn ℂ f Ω := (isNuBlochOn_iff.mp hf).1

/-- Upper-boundedness of the weighted derivative ratios for `IsNuBlochOn Ω ν f`. -/
theorem IsNuBlochOn.bddAbove {Ω : Set ℂ} {ν : ℝ} {f : ℂ → E} (hf : IsNuBlochOn Ω ν f) :
    BddAbove ((fun z ↦ ‖deriv f z‖ / hyperbolicDensity Ω z ^ ν) '' Ω) := (isNuBlochOn_iff.mp hf).2

/-- Upper bound on `nuBlochSeminorm Ω ν f` from a uniform non-negative pointwise estimate. -/
theorem nuBlochSeminorm_le_of_forall_le {Ω : Set ℂ} {ν M : ℝ} {f : ℂ → E} (hM : 0 ≤ M)
    (hbd : ∀ z ∈ Ω, ‖deriv f z‖ / hyperbolicDensity Ω z ^ ν ≤ M) :
    nuBlochSeminorm Ω ν f ≤ M := by
  rw [nuBlochSeminorm_def]
  exact Real.sSup_le (fun _ ⟨z, hz, hx⟩ ↦ hx ▸ hbd z hz) hM

/-- Pointwise derivative estimate `‖deriv f z‖ ≤ nuBlochSeminorm Ω ν f * λ_Ω(z) ^ ν` when
`0 < hyperbolicDensity Ω z`. -/
theorem IsNuBlochOn.norm_deriv_le {Ω : Set ℂ} {ν : ℝ} {f : ℂ → E} (hf : IsNuBlochOn Ω ν f)
    {z : ℂ} (hz : z ∈ Ω) (hlam : 0 < hyperbolicDensity Ω z) :
    ‖deriv f z‖ ≤ nuBlochSeminorm Ω ν f * hyperbolicDensity Ω z ^ ν := by
  have hle : ‖deriv f z‖ / hyperbolicDensity Ω z ^ ν ≤ nuBlochSeminorm Ω ν f := by
    rw [nuBlochSeminorm_def]; exact le_csSup hf.bddAbove ⟨z, hz, rfl⟩
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hlam ν)).mp hle

/-- Pointwise derivative estimate `‖deriv f z‖ ≤ (1 - ‖f 0‖) * λ_Ω(z) ^ ν` for unit-ball
`ν`-Bloch functions (`nuBlochNorm Ω ν f ≤ 1`). -/
theorem IsNuBlochOn.norm_deriv_le_of_nuBlochNorm_le_one {Ω : Set ℂ} {ν : ℝ} {f : ℂ → E}
    (hf : IsNuBlochOn Ω ν f) (hnorm : nuBlochNorm Ω ν f ≤ 1) {z : ℂ} (hz : z ∈ Ω)
    (hlam : 0 < hyperbolicDensity Ω z) :
    ‖deriv f z‖ ≤ (1 - ‖f 0‖) * hyperbolicDensity Ω z ^ ν := by
  have hsemi : nuBlochSeminorm Ω ν f ≤ 1 - ‖f 0‖ := by rw [nuBlochNorm_def] at hnorm; linarith
  exact (hf.norm_deriv_le hz hlam).trans
    (mul_le_mul_of_nonneg_right hsemi (Real.rpow_nonneg hlam.le ν))

/-- Reduction of scalar-times-identity operator `ν`-Bloch maps `f z = g z • 1` to scalar
`ν`-Bloch functions `g`. -/
theorem scalarOp_nuBloch_reduction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] {Ω : Set ℂ} (hΩo : IsOpen Ω) (hball : ball (0 : ℂ) 1 ⊆ Ω) {ν : ℝ} {g : ℂ → ℂ}
    {f : ℂ → H →L[ℂ] H} (hfg : ∀ z ∈ Ω, f z = g z • (1 : H →L[ℂ] H)) (hf : IsNuBlochOn Ω ν f)
    (hnorm : nuBlochNorm Ω ν f ≤ 1) (r : ℝ) :
    IsNuBlochOn Ω ν g ∧ nuBlochNorm Ω ν g ≤ 1 ∧ opBohrMajorant f r = opBohrMajorant g r := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hne : (‖u‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))
  have heq_f : EqOn f (fun z ↦ g z • (1 : H →L[ℂ] H)) Ω := fun z hz ↦ hfg z hz
  have hg_diff : DifferentiableOn ℂ g Ω := by
    have hcomp : DifferentiableOn ℂ (fun w ↦ ⟪u, f w u⟫_ℂ) Ω :=
      (innerSL ℂ u).differentiable.comp_differentiableOn
        ((ContinuousLinearMap.apply ℂ H u).differentiable.comp_differentiableOn hf.differentiableOn)
    have hdiv : EqOn (fun w ↦ ⟪u, f w u⟫_ℂ / ((‖u‖ : ℂ) ^ 2)) g Ω := fun w hw ↦ by
      dsimp only
      rw [hfg w hw]
      have hiu : ⟪u, (g w • (1 : H →L[ℂ] H)) u⟫_ℂ = g w * (‖u‖ : ℂ) ^ 2 := by
        simp [smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K]
      rw [hiu]
      exact mul_div_cancel_right₀ (g w) hne
    exact (hcomp.div_const _).congr hdiv.symm
  have hderiv_norm : ∀ z ∈ Ω, ‖deriv f z‖ = ‖deriv g z‖ := fun z hz ↦ by
    have h1 : deriv f z = deriv (fun w ↦ g w • (1 : H →L[ℂ] H)) z :=
      (eventuallyEq_of_mem (hΩo.mem_nhds hz) heq_f).deriv_eq
    rw [h1, ((hg_diff.differentiableAt (hΩo.mem_nhds hz)).hasDerivAt.smul_const
      (1 : H →L[ℂ] H)).deriv, norm_smul,
      show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
      ContinuousLinearMap.norm_id, mul_one]
  have himg : (fun z ↦ ‖deriv g z‖ / hyperbolicDensity Ω z ^ ν) '' Ω =
      (fun z ↦ ‖deriv f z‖ / hyperbolicDensity Ω z ^ ν) '' Ω :=
    Set.image_congr fun z hz ↦ congrArg (· / hyperbolicDensity Ω z ^ ν) (hderiv_norm z hz).symm
  have hg : IsNuBlochOn Ω ν g := isNuBlochOn_iff.mpr ⟨hg_diff, himg.symm ▸ hf.bddAbove⟩
  have hnorm_g : nuBlochNorm Ω ν g ≤ 1 := by
    have h0 : ‖g 0‖ = ‖f 0‖ := by
      rw [hfg 0 (hball (mem_ball_self one_pos)), norm_smul,
        show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
        ContinuousLinearMap.norm_id, mul_one]
    rw [nuBlochNorm_def, nuBlochSeminorm_def, h0, himg, ← nuBlochSeminorm_def, ← nuBlochNorm_def]
    exact hnorm
  have hmaj : opBohrMajorant f r = opBohrMajorant g r := by
    rw [opBohrMajorant_congr (heq_f.mono hball) r, opBohrMajorant_def, opBohrMajorant_def]
    refine tsum_congr fun n ↦ ?_
    rw [maclaurinCoeff_smul_const (hg_diff.mono hball) (1 : H →L[ℂ] H) n, norm_smul,
      show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
      ContinuousLinearMap.norm_id, mul_one]
  exact ⟨hg, hnorm_g, hmaj⟩

end NuBlochSpace

/-! ### Section 3: Hilbert-Space Derivative Parseval Identity and Circle Moments -/

section HilbertParsevalAndMoment

private lemma integral_circleMap_pow_zero_bloch {r : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(2 * π), circleMap 0 r θ ^ n = 0 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F : ℝ → ℂ := fun θ ↦ (r : ℂ) ^ n * ((n : ℂ) * Complex.I)⁻¹ *
    Complex.exp ((n : ℂ) * θ * Complex.I)
  have hF : ∀ θ ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt F (circleMap 0 r θ ^ n) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (n : ℂ) * (t : ℂ) * Complex.I) ((n : ℂ) * Complex.I) θ := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (n : ℂ)).mul_const Complex.I
    refine (((Complex.hasDerivAt_exp _).comp θ h1).const_mul
      ((r : ℂ) ^ n * ((n : ℂ) * Complex.I)⁻¹)).congr_deriv ?_
    rw [circleMap, zero_add, mul_pow, ← Complex.exp_nat_mul]
    field_simp [hn0, Complex.I_ne_zero]
  have h2pi : Complex.exp ((n : ℂ) * (2 * π : ℝ) * Complex.I) = 1 := by
    rw [show (n : ℂ) * (2 * π : ℝ) * Complex.I = (n : ℂ) * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (((continuous_circleMap 0 r).pow n).intervalIntegrable 0 (2 * π))]
  dsimp [F]; rw [h2pi]; simp

private lemma integral_conj_circleMap_pow_mul_circleMap_pow {r : ℝ} (hr0 : 0 ≤ r) (m k : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * π),
        starRingEnd ℂ (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ k =
      if m = k then (2 * π : ℂ) * (r : ℂ) ^ (2 * m) else 0 := by
  have hzz : ∀ θ : ℝ, starRingEnd ℂ (circleMap 0 r θ) * circleMap 0 r θ = (r : ℂ) ^ 2 := fun θ ↦ by
    rw [Complex.conj_mul', norm_circleMap_zero, abs_of_nonneg hr0]
  by_cases hmk : m = k
  · subst hmk; simp only [↓reduceIte]
    have hconst : ∀ θ : ℝ,
        starRingEnd ℂ (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ m = (r : ℂ) ^ (2 * m) := fun θ ↦ by
      rw [map_pow, ← mul_pow, hzz θ, ← pow_mul, mul_comm 2 m]
    simp_rw [hconst]
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast; ring
  · simp only [hmk, ↓reduceIte]
    rcases lt_or_gt_of_ne hmk with hlt | hgt
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have heq : ∀ θ : ℝ,
          starRingEnd ℂ (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ (m + d + 1) =
            (r : ℂ) ^ (2 * m) * circleMap 0 r θ ^ (d + 1) := fun θ ↦ by
        rw [map_pow, show m + d + 1 = m + (d + 1) by omega, pow_add, ← mul_assoc, ← mul_pow,
          hzz θ, ← pow_mul, mul_comm 2 m]
      simp_rw [heq, intervalIntegral.integral_const_mul,
        integral_circleMap_pow_zero_bloch (Nat.succ_pos d), mul_zero]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      have heq : ∀ θ : ℝ,
          starRingEnd ℂ (circleMap 0 r θ ^ (k + d + 1)) * circleMap 0 r θ ^ k =
            (r : ℂ) ^ (2 * k) * starRingEnd ℂ (circleMap 0 r θ ^ (d + 1)) := fun θ ↦ by
        rw [show k + d + 1 = k + (d + 1) by omega, pow_add, map_mul, mul_right_comm, map_pow,
          ← mul_pow, hzz θ, ← pow_mul, mul_comm 2 k]
      simp_rw [heq, intervalIntegral.integral_const_mul]
      have hconj : ∫ θ in (0 : ℝ)..(2 * π), starRingEnd ℂ (circleMap 0 r θ ^ (d + 1)) =
          starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * π), circleMap 0 r θ ^ (d + 1)) := by
        simpa [Complex.conjCLE_apply] using
          (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
            (((continuous_circleMap 0 r).pow (d + 1)).intervalIntegrable 0 (2 * π)))
      rw [hconj, integral_circleMap_pow_zero_bloch (Nat.succ_pos d), map_zero, mul_zero]

private lemma continuous_and_intervalIntegral_sum_range (N : ℕ) {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ k < N, Continuous (f k)) :
    Continuous (fun θ : ℝ ↦ ∑ k ∈ Finset.range N, f k θ) ∧
      (∫ θ in a..b, ∑ k ∈ Finset.range N, f k θ) =
        ∑ k ∈ Finset.range N, ∫ θ in a..b, f k θ := by
  induction N with
  | zero => simp [continuous_const]
  | succ n ih =>
    obtain ⟨hcont_n, hint_n⟩ := ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
    have hfn : Continuous (f n) := hf n (Nat.lt_succ_self n)
    have hcont_succ : Continuous (fun θ : ℝ ↦ ∑ k ∈ Finset.range (n + 1), f k θ) := by
      rw [show (fun θ : ℝ ↦ ∑ k ∈ Finset.range (n + 1), f k θ) =
        (fun θ : ℝ ↦ ∑ k ∈ Finset.range n, f k θ) + f n from
          funext fun θ ↦ Finset.sum_range_succ _ _]
      exact hcont_n.add hfn
    refine ⟨hcont_succ, ?_⟩
    have hcongr : (∫ θ in a..b, ∑ k ∈ Finset.range (n + 1), f k θ) =
        ∫ θ in a..b, ((∑ k ∈ Finset.range n, f k θ) + f n θ) :=
      intervalIntegral.integral_congr fun θ _ ↦ Finset.sum_range_succ _ _
    rw [hcongr, intervalIntegral.integral_add (hcont_n.intervalIntegrable a b)
      (hfn.intervalIntegrable a b), Finset.sum_range_succ, hint_n]

/-- Relation between the `s`-th Maclaurin coefficient of `deriv f` and the `(s + 1)`-st Maclaurin
coefficient of `f`: `maclaurinCoeff (deriv f) s = (s + 1) • maclaurinCoeff f (s + 1)`. -/
theorem maclaurinCoeff_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (s : ℕ) :
    maclaurinCoeff (deriv f) s = ((s + 1 : ℕ) : ℂ) • maclaurinCoeff f (s + 1) := by
  rw [maclaurinCoeff_def, maclaurinCoeff_def, ← iteratedDeriv_succ', smul_smul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have hs : ((s + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
  field_simp [hs]

/-- **Hilbert-space Parseval identity on circles** for `h : ℂ → K` holomorphic on `B(0, 1)`:
`∑' s, ‖maclaurinCoeff h s‖ ^ 2 * r ^ (2 * s) = (1 / (2 * π)) * ∫_0^{2π} ‖h (r e^{iθ})‖ ^ 2 dθ`.
-/
theorem tsum_norm_maclaurinCoeff_sq_eq_circleIntegral {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {h : ℂ → K} (hh : DifferentiableOn ℂ h (ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' s : ℕ, ‖maclaurinCoeff h s‖ ^ 2 * r ^ (2 * s) =
      (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π), ‖h (circleMap 0 r θ)‖ ^ 2 := by
  rcases eq_or_lt_of_le hr0 with rfl | _
  · have h0_int : (∫ θ in (0 : ℝ)..(2 * π), ‖h (circleMap 0 0 θ)‖ ^ 2) = 2 * π * ‖h 0‖ ^ 2 := by
      have hc : ∀ θ : ℝ, ‖h (circleMap 0 0 θ)‖ ^ 2 = ‖h 0‖ ^ 2 := fun θ ↦ by simp [circleMap]
      simp_rw [hc]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [h0_int, show (fun s : ℕ ↦ ‖maclaurinCoeff h s‖ ^ 2 * (0 : ℝ) ^ (2 * s)) =
        fun s ↦ if s = 0 then ‖h 0‖ ^ 2 else 0 from funext fun s ↦ by cases s <;> simp,
      tsum_ite_eq]
    field_simp [Real.two_pi_pos.ne']
  · let c : ℕ → K := maclaurinCoeff h
    let P : ℕ → ℂ → K := fun N z ↦ ∑ s ∈ Finset.range N, z ^ s • c s
    have hPN_cont : ∀ N : ℕ, Continuous fun θ : ℝ ↦ P N (circleMap 0 r θ) := fun N ↦ by
      induction N with
      | zero => simp [P, continuous_const]
      | succ n ihn =>
        rw [show (fun θ : ℝ ↦ P (n + 1) (circleMap 0 r θ)) =
          (fun θ : ℝ ↦ P n (circleMap 0 r θ)) +
            (((fun θ : ℝ ↦ circleMap 0 r θ) ^ n) • fun _ : ℝ ↦ c n) from
          funext fun θ ↦ Finset.sum_range_succ _ _]
        exact ihn.add (((continuous_circleMap 0 r).pow n).smul continuous_const)
    have hsum_norm : Summable fun s : ℕ ↦ ‖c s‖ * r ^ s :=
      summable_norm_maclaurinCoeff_mul_pow hh hr0 hr1
    let B : ℝ := ∑' s : ℕ, ‖c s‖ * r ^ s
    have hPN_le : ∀ (N : ℕ) (θ : ℝ), ‖P N (circleMap 0 r θ)‖ ≤ B := fun N θ ↦
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ ↦ by
        rw [norm_smul, norm_pow, norm_circleMap_zero, abs_of_nonneg hr0, mul_comm]).trans
        (hsum_norm.sum_le_tsum (Finset.range N) fun s _ ↦
          mul_nonneg (norm_nonneg _) (pow_nonneg hr0 s)))
    have hPN_int : ∀ N : ℕ,
        ∫ θ in (0 : ℝ)..(2 * π), ‖P N (circleMap 0 r θ)‖ ^ 2 =
          2 * π * ∑ s ∈ Finset.range N, ‖c s‖ ^ 2 * r ^ (2 * s) := fun N ↦ by
      have hexp : ∀ θ : ℝ, ‖P N (circleMap 0 r θ)‖ ^ 2 =
          ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N,
            (starRingEnd ℂ (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ k * ⟪c m, c k⟫_ℂ).re := by
        intro θ
        have hin : ⟪P N (circleMap 0 r θ), P N (circleMap 0 r θ)⟫_ℂ =
            ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N,
              starRingEnd ℂ (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ k * ⟪c m, c k⟫_ℂ := by
          rw [show P N (circleMap 0 r θ) = ∑ s ∈ Finset.range N, circleMap 0 r θ ^ s • c s from rfl,
            sum_inner]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [inner_smul_left, inner_smul_right, mul_assoc]
        have hre : ‖P N (circleMap 0 r θ)‖ ^ 2 =
            (⟪P N (circleMap 0 r θ), P N (circleMap 0 r θ)⟫_ℂ).re := by
          rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
        rw [hre, hin]
        simp only [Complex.re_sum]
      simp_rw [hexp]
      have hterm_cont : ∀ m k : ℕ, Continuous fun θ : ℝ ↦
          (starRingEnd ℂ (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ k * ⟪c m, c k⟫_ℂ).re :=
        fun m k ↦ Complex.continuous_re.comp
          (((continuous_star.comp ((continuous_circleMap 0 r).pow m)).mul
            ((continuous_circleMap 0 r).pow k)).mul continuous_const)
      have hinner_sum : ∀ m : ℕ,
          Continuous (fun θ : ℝ ↦ ∑ k ∈ Finset.range N,
            (starRingEnd ℂ (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ k * ⟪c m, c k⟫_ℂ).re) ∧
          (∫ θ in (0 : ℝ)..(2 * π), ∑ k ∈ Finset.range N,
            (starRingEnd ℂ (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ k * ⟪c m, c k⟫_ℂ).re) =
          ∑ k ∈ Finset.range N, ∫ θ in (0 : ℝ)..(2 * π),
            (starRingEnd ℂ (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ k * ⟪c m, c k⟫_ℂ).re :=
        fun m ↦ continuous_and_intervalIntegral_sum_range N fun k _ ↦ hterm_cont m k
      rw [(continuous_and_intervalIntegral_sum_range N fun m _ ↦ (hinner_sum m).1).2,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [(hinner_sum m).2]
      have hterm : ∀ k ∈ Finset.range N,
          ∫ θ in (0 : ℝ)..(2 * π),
              (starRingEnd ℂ (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ k *
                ⟪c m, c k⟫_ℂ).re =
            if m = k then 2 * π * (‖c m‖ ^ 2 * r ^ (2 * m)) else 0 := fun k _ ↦ by
        have hcont : Continuous fun θ : ℝ ↦
            starRingEnd ℂ (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ k * ⟪c m, c k⟫_ℂ :=
          ((continuous_star.comp ((continuous_circleMap 0 r).pow m)).mul
            ((continuous_circleMap 0 r).pow k)).mul continuous_const
        have hre_comm : (∫ θ in (0 : ℝ)..(2 * π),
            (starRingEnd ℂ (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ k * ⟪c m, c k⟫_ℂ).re) =
            (∫ θ in (0 : ℝ)..(2 * π),
              starRingEnd ℂ (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ k * ⟪c m, c k⟫_ℂ).re :=
          by simpa [Complex.reCLM_apply] using
            Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 (2 * π))
        rw [hre_comm, intervalIntegral.integral_mul_const,
          integral_conj_circleMap_pow_mul_circleMap_pow hr0 m k]
        split_ifs with hmk
        · subst hmk
          have hcc : ⟪c m, c m⟫_ℂ = ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
            simp [inner_self_eq_norm_sq_to_K]
          rw [hcc, show (2 * π : ℂ) * (r : ℂ) ^ (2 * m) * ((‖c m‖ ^ 2 : ℝ) : ℂ) =
              ((2 * π * (‖c m‖ ^ 2 * r ^ (2 * m)) : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_re]
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq _ m,
        ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
    have htend_int : Tendsto (fun N : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * π), ‖P N (circleMap 0 r θ)‖ ^ 2)
        atTop (𝓝 (∫ θ in (0 : ℝ)..(2 * π), ‖h (circleMap 0 r θ)‖ ^ 2)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B ^ 2)
        (Eventually.of_forall fun N ↦ ((hPN_cont N).norm.pow 2).aestronglyMeasurable)
        (Eventually.of_forall fun N ↦ ?_) intervalIntegrable_const
        (Eventually.of_forall fun θ _ ↦ ?_)
      · exact Eventually.of_forall fun θ _ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hPN_le N θ) 2
      · have hz : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hr1
        exact ((hasSum_maclaurinCoeff hh hz).tendsto_sum_nat.norm).pow 2
    have htend_sum : Tendsto (fun N : ℕ ↦ 2 * π * ∑ s ∈ Finset.range N, ‖c s‖ ^ 2 * r ^ (2 * s))
        atTop (𝓝 (2 * π * ∑' s : ℕ, ‖c s‖ ^ 2 * r ^ (2 * s))) :=
      ((summable_norm_maclaurinCoeff_sq_mul_pow hh hr0 hr1).hasSum.tendsto_sum_nat).const_mul _
    simp_rw [hPN_int] at htend_int
    have heq := tendsto_nhds_unique htend_sum htend_int
    rw [one_div, ← heq, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- **Hilbert-space derivative circle Parseval identity**: for `f : ℂ → K` holomorphic on
`B(0, 1)` and `0 ≤ r < 1`,
`∑' s, (s + 1)^2 ‖A_{s+1}‖^2 r^{2(s+1)} = (r^2 / (2π)) ∫_0^{2π} ‖deriv f (r e^{iθ})‖^2 dθ`. -/
theorem tsum_sq_mul_norm_maclaurinCoeff_eq_circleIntegral {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {f : ℂ → K} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) ^ 2 * ‖maclaurinCoeff f (s + 1)‖ ^ 2 * r ^ (2 * (s + 1)) =
      (r ^ 2 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π), ‖deriv f (circleMap 0 r θ)‖ ^ 2 := by
  have hmul := congrArg (fun x : ℝ ↦ r ^ 2 * x)
    (tsum_norm_maclaurinCoeff_sq_eq_circleIntegral (hf.deriv isOpen_ball) hr0 hr1)
  rw [← tsum_mul_left] at hmul
  have hlhs : (fun s : ℕ ↦ r ^ 2 * (‖maclaurinCoeff (deriv f) s‖ ^ 2 * r ^ (2 * s))) =
      fun s ↦ ((s + 1 : ℕ) : ℝ) ^ 2 * ‖maclaurinCoeff f (s + 1)‖ ^ 2 * r ^ (2 * (s + 1)) := by
    ext s
    rw [maclaurinCoeff_deriv, norm_smul, Complex.norm_natCast, mul_pow,
      show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]; ring
  rw [hlhs] at hmul
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul

/-- Summability of `(s + 1)^2 * ‖maclaurinCoeff f (s + 1)‖^2 * r^(2*(s+1))` on `[0, 1)`. -/
theorem summable_sq_mul_norm_maclaurinCoeff_sq_mul_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun s : ℕ ↦
      ((s + 1 : ℕ) : ℝ) ^ 2 * ‖maclaurinCoeff f (s + 1)‖ ^ 2 * r ^ (2 * (s + 1)) := by
  refine ((summable_norm_maclaurinCoeff_sq_mul_pow (hf.deriv isOpen_ball) hr0 hr1).mul_left
    (r ^ 2)).congr fun s ↦ ?_
  rw [maclaurinCoeff_deriv, norm_smul, Complex.norm_natCast, mul_pow,
    show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]; ring

/-- The circle hyperbolic moment
`M(r) = (r^2 / (2π)) ∫_0^{2π} λ_Ω(r e^{iθ})^{2ν} dθ = (r / (2π)) ∫_{|z|=r} λ_Ω(z)^{2ν} |dz|`. -/
noncomputable def blochCircleMoment (Ω : Set ℂ) (ν r : ℝ) : ℝ :=
  (r ^ 2 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π), hyperbolicDensity Ω (circleMap 0 r θ) ^ (2 * ν)

theorem blochCircleMoment_def (Ω : Set ℂ) (ν r : ℝ) :
    blochCircleMoment Ω ν r =
      (r ^ 2 / (2 * π)) *
        ∫ θ in (0 : ℝ)..(2 * π), hyperbolicDensity Ω (circleMap 0 r θ) ^ (2 * ν) := by rfl

@[simp, grind =]
theorem blochCircleMoment_zero (Ω : Set ℂ) (ν : ℝ) : blochCircleMoment Ω ν 0 = 0 := by
  simp [blochCircleMoment_def]

/-- Non-negativity of `blochCircleMoment Ω ν r`. -/
theorem blochCircleMoment_nonneg (Ω : Set ℂ) (ν r : ℝ) : 0 ≤ blochCircleMoment Ω ν r := by
  rw [blochCircleMoment_def]
  exact mul_nonneg (div_nonneg (sq_nonneg r) Real.two_pi_pos.le)
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
      Real.rpow_nonneg (hyperbolicDensity_nonneg Ω _) _)

/-- Continuity of `r ↦ blochCircleMoment Ω ν r` on `[0, 1)` for proper open simply connected
domains `Ω ⊇ B(0, 1)`. -/
theorem continuousOn_blochCircleMoment {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω)
    (hΩ : Ω ≠ Set.univ) (hball : ball (0 : ℂ) 1 ⊆ Ω) (ν : ℝ) :
    ContinuousOn (blochCircleMoment Ω ν) (Ico 0 1) := by
  have hcomp_cont : Continuous (fun p : Ico (0 : ℝ) 1 × ℝ ↦
      hyperbolicDensity Ω (circleMap 0 p.1.1 p.2) ^ (2 * ν)) := by
    have hmap : Continuous (fun p : Ico (0 : ℝ) 1 × ℝ ↦ circleMap 0 p.1.1 p.2) := by
      unfold circleMap; fun_prop
    refine Continuous.rpow_const ?_ fun p ↦ Or.inl ?_
    · refine (continuousOn_hyperbolicDensity hΩo hΩs hΩ).comp_continuous hmap fun p ↦ hball ?_
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg p.1.2.1]; exact p.1.2.2
    · exact (hyperbolicDensity_pos hΩo hΩs hΩ (hball (by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg p.1.2.1]; exact p.1.2.2))).ne'
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.mul (by change Continuous fun r : Ico (0 : ℝ) 1 ↦ r.1 ^ 2 / (2 * π); fun_prop)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp_cont 0 (2 * π))

/-- Exact unit-disk circle moment `blochCircleMoment (ball 0 1) ν r = r ^ 2 / (1 - r ^ 2) ^ (2ν)`.
-/
theorem blochCircleMoment_ball_zero_one (ν : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    blochCircleMoment (ball (0 : ℂ) 1) ν r = r ^ 2 / (1 - r ^ 2) ^ (2 * ν) := by
  have hcongr : ∀ θ : ℝ, hyperbolicDensity (ball (0 : ℂ) 1) (circleMap 0 r θ) ^ (2 * ν) =
      (1 - r ^ 2)⁻¹ ^ (2 * ν) := fun θ ↦ by
    have hz : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hr1
    rw [hyperbolicDensity_ball_zero_one hz, norm_circleMap_zero, abs_of_nonneg hr0, one_div]
  rw [blochCircleMoment_def]
  simp_rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [Real.inv_rpow (by nlinarith : 0 ≤ 1 - r ^ 2)]
  field_simp [Real.two_pi_pos.ne']

/-- Shifted-disk circle moment upper bound on `[0, 1)`. -/
theorem blochCircleMoment_shiftedDisk_le {γ ν : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hν : 0 < ν)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    blochCircleMoment (shiftedDisk γ) ν r ≤
      r ^ 2 * ((1 - γ) ^ (2 * ν) / (1 - ((1 - γ) * r + γ) ^ 2) ^ (2 * ν)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hlin_nn : 0 ≤ (1 - γ) * r + γ := by nlinarith
  have hlin_lt : (1 - γ) * r + γ < 1 := by nlinarith
  have hden_pos : 0 < 1 - ((1 - γ) * r + γ) ^ 2 := by nlinarith
  have hcont_l : Continuous fun θ : ℝ ↦
      hyperbolicDensity (shiftedDisk γ) (circleMap 0 r θ) ^ (2 * ν) := by
    have hlam := (continuousOn_hyperbolicDensity (isOpen_shiftedDisk γ)
      (isSimplyConnected_shiftedDisk hγ1) (shiftedDisk_ne_univ γ)).comp_continuous
      (continuous_circleMap 0 r) fun θ ↦ ball_zero_one_subset_shiftedDisk hγ0 hγ1 (by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hr1)
    refine hlam.rpow_const fun θ ↦ Or.inl ?_
    exact (hyperbolicDensity_pos (isOpen_shiftedDisk γ) (isSimplyConnected_shiftedDisk hγ1)
      (shiftedDisk_ne_univ γ) (ball_zero_one_subset_shiftedDisk hγ0 hγ1 (by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hr1))).ne'
  have hint_le : ∫ θ in (0 : ℝ)..(2 * π),
      hyperbolicDensity (shiftedDisk γ) (circleMap 0 r θ) ^ (2 * ν) ≤
      2 * π * ((1 - γ) / (1 - ((1 - γ) * r + γ) ^ 2)) ^ (2 * ν) := by
    calc ∫ θ in (0 : ℝ)..(2 * π),
          hyperbolicDensity (shiftedDisk γ) (circleMap 0 r θ) ^ (2 * ν)
        ≤ ∫ _ in (0 : ℝ)..(2 * π), ((1 - γ) / (1 - ((1 - γ) * r + γ) ^ 2)) ^ (2 * ν) :=
          intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (hcont_l.intervalIntegrable 0 (2 * π)) intervalIntegrable_const fun θ _ ↦ by
              have hz : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
                rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hr1
              have hbd := hyperbolicDensity_shiftedDisk_le hγ0 hγ1 hz
              rw [norm_circleMap_zero, abs_of_nonneg hr0] at hbd
              exact Real.rpow_le_rpow (hyperbolicDensity_nonneg _ _) hbd (by linarith)
      _ = 2 * π * ((1 - γ) / (1 - ((1 - γ) * r + γ) ^ 2)) ^ (2 * ν) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [blochCircleMoment_def]
  calc (r ^ 2 / (2 * π)) *
        ∫ θ in (0 : ℝ)..(2 * π), hyperbolicDensity (shiftedDisk γ) (circleMap 0 r θ) ^ (2 * ν)
      ≤ (r ^ 2 / (2 * π)) * (2 * π * ((1 - γ) / (1 - ((1 - γ) * r + γ) ^ 2)) ^ (2 * ν)) :=
        mul_le_mul_of_nonneg_left hint_le (div_nonneg (sq_nonneg r) Real.two_pi_pos.le)
    _ = r ^ 2 * ((1 - γ) ^ (2 * ν) / (1 - ((1 - γ) * r + γ) ^ 2) ^ (2 * ν)) := by
        rw [Real.div_rpow h1γ.le hden_pos.le]
        field_simp [Real.two_pi_pos.ne']

/-- Shifted-disk Bloch equation `N_{Ω_γ, ν}(r) = (1-γ)^{2ν} r^2 π^2 - 6 (1-((1-γ)r+γ)^2)^{2ν}`. -/
noncomputable def shiftedDiskBlochEq (γ ν r : ℝ) : ℝ :=
  (1 - γ) ^ (2 * ν) * r ^ 2 * π ^ 2 - 6 * (1 - ((1 - γ) * r + γ) ^ 2) ^ (2 * ν)

theorem shiftedDiskBlochEq_def (γ ν r : ℝ) :
    shiftedDiskBlochEq γ ν r =
      (1 - γ) ^ (2 * ν) * r ^ 2 * π ^ 2 - 6 * (1 - ((1 - γ) * r + γ) ^ 2) ^ (2 * ν) := by rfl

/-- The planar Dirichlet area `S_r(f) = ∫_{z ∈ B(0, r)} ‖deriv f z‖ ^ 2 dA(z)` for Banach-valued
functions `f : ℂ → E`. -/
noncomputable def planarDerivArea {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (r : ℝ) : ℝ :=
  ∫ z in ball (0 : ℂ) r, ‖deriv f z‖ ^ 2

theorem planarDerivArea_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (r : ℝ) :
    planarDerivArea f r = ∫ z in ball (0 : ℂ) r, ‖deriv f z‖ ^ 2 := by rfl

/-- Non-negativity of `planarDerivArea f r`. -/
theorem planarDerivArea_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (r : ℝ) : 0 ≤ planarDerivArea f r := by
  rw [planarDerivArea_def]
  exact setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem planarDerivArea_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) : planarDerivArea f 0 = 0 := by
  rw [planarDerivArea_def, Metric.ball_zero, setIntegral_empty]

end HilbertParsevalAndMoment

end Papers.arxiv_2411_04000
