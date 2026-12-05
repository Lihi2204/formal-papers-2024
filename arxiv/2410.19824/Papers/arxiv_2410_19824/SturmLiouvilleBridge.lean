module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivia Chandrasekhar, Christopher K. R. T.
   Jones, Blake Barker, Rodman Linn, "The impact of a wind switch on the stability of traveling
   fronts in a reaction-diffusion model of fire propagation", arXiv:2410.19824 (v1),
   https://arxiv.org/abs/2410.19824. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Sturm
public import Papers.arxiv_2410_19824.AngularSystem
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sturm–Liouville Reduction, Dyson Propagator, and Front-Derivative Asymptotics

Sturm–Liouville bridge and asymptotic decay estimates supporting Proposition 2 (Section 6.2,
`main.tex:438-480`) of Chandrasekhar, Jones, Barker, and Linn (`arXiv:2410.19824v1`):

1. **Self-adjoint Sturm–Liouville formulation**: equivalence between `IsLinearizedEigenSol` and
   `ODE.IsSturmLiouvilleSolOn` with integrating weight `slWeight α β c` and potential
   `slPotential f α β c ω u`.
2. **Dyson-series fundamental propagator**: `slOp`, `slFlow`, `slSol`, `slQuasi`, and joint
   continuity with respect to the eigenvalue parameter `ω`.
3. **Two-sided exponential decay of `u'`** at `±∞` and properties of the zero-eigenvalue
   comparison solution `phiZero` initialized at `(u'(0), u''(0⁻))`.

## Main declarations

* `Papers.arxiv_2410_19824.slPotential`, `Papers.arxiv_2410_19824.continuous_slPotential`,
  `Papers.arxiv_2410_19824.isSturmLiouvilleSolOn_of_isLinearizedEigenSol`,
  `Papers.arxiv_2410_19824.isLinearizedEigenSol_of_isSturmLiouvilleSolOn`.
* `Papers.arxiv_2410_19824.slOp`, `Papers.arxiv_2410_19824.slFlow`,
  `Papers.arxiv_2410_19824.slSol`, `Papers.arxiv_2410_19824.slQuasi`,
  `Papers.arxiv_2410_19824.isSturmLiouvilleSolOn_slSol`,
  `Papers.arxiv_2410_19824.isLinearizedEigenSol_slSol`.
* `Papers.arxiv_2410_19824.exists_exp_decay_deriv_front_atTop`,
  `Papers.arxiv_2410_19824.exists_exp_decay_deriv_front_atBot`,
  `Papers.arxiv_2410_19824.tendsto_slWeight_mul_deriv_front_atBot`.
* `Papers.arxiv_2410_19824.phiZero`, `Papers.arxiv_2410_19824.phiZero_eq_deriv_of_nonpos`,
  `Papers.arxiv_2410_19824.phiZero_pos_and_tendsto_atTop_of_type1`,
  `Papers.arxiv_2410_19824.phiZero_quot_hasDerivAt_right`,
  `Papers.arxiv_2410_19824.wronskian_phiZero_hasDerivAt`.

## Source correspondence

* Section 6.2, Proposition 2 (`main.tex:438-480`): Sturm–Liouville reduction, comparison solution
  `φ₀`, and Wronskian identities.

## Formalization Notes

None in this bridge module.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2410_19824

/-! ### 1. Sturm–Liouville Equivalence and Dyson-Series Propagator -/

section SturmLiouvillePropagator

/-- Self-adjoint Sturm–Liouville potential `(f'(u(z)) - ω) * slWeight α β c z`. -/
def slPotential (f : ℝ → ℝ) (α β c ω : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  (deriv f (u z) - ω) * slWeight α β c z

theorem slPotential_def (f : ℝ → ℝ) (α β c ω : ℝ) (u : ℝ → ℝ) :
    slPotential f α β c ω u = fun z ↦ (deriv f (u z) - ω) * slWeight α β c z := rfl

@[simp, grind =]
theorem slPotential_apply (f : ℝ → ℝ) (α β c ω : ℝ) (u : ℝ → ℝ) (z : ℝ) :
    slPotential f α β c ω u z = (deriv f (u z) - ω) * slWeight α β c z := rfl

/-- Continuity of `slPotential f α β c ω u` for `C¹` reaction `f` and continuous `u`. -/
theorem continuous_slPotential {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u : ℝ → ℝ}
    (hu : Continuous u) (α β c ω : ℝ) : Continuous (slPotential f α β c ω u) :=
  (((hf.continuous_deriv le_rfl).comp hu).sub continuous_const).mul (continuous_slWeight α β c)

/-- Gluing left and right derivatives at `z = 0` for continuous functions with continuous
derivatives. -/
theorem hasDerivAt_zero_of_sides {φ φ' : ℝ → ℝ} (hφ : Continuous φ) (hφ' : Continuous φ')
    (hL : ∀ z < (0 : ℝ), HasDerivAt φ (φ' z) z)
    (hR : ∀ z > (0 : ℝ), HasDerivAt φ (φ' z) z) :
    HasDerivAt φ (φ' 0) 0 := by
  have h1 : HasDerivWithinAt φ (φ' 0) (Iic 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      ((hφ'.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))) ε hε
    refine nhdsWithin_mono 0 (s := Iic 0 \ {0}) (t := Iio 0)
      (fun _ hz ↦ lt_of_le_of_ne hz.1 hz.2) ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ)] with z hz
    obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope φ hz.2 hφ.continuousOn
      fun x hx ↦ (hL x hx.2).differentiableAt.differentiableWithinAt
    rw [slope_def_field, show (φ z - φ 0) / (z - 0) = (φ 0 - φ z) / (0 - z) by ring, ← hsl,
      (hL ξ hξ.2).deriv]
    refine hδ_lim hξ.2 ?_
    rw [Real.dist_eq, sub_zero, abs_of_neg hξ.2]; linarith [hz.1, hξ.1]
  have h2 : HasDerivWithinAt φ (φ' 0) (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      ((hφ'.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ε hε
    refine nhdsWithin_mono 0 (s := Ici 0 \ {0}) (t := Ioi 0)
      (fun _ hz ↦ lt_of_le_of_ne hz.1 (Ne.symm hz.2)) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with z hz
    obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope φ hz.1 hφ.continuousOn
      fun x hx ↦ (hR x hx.1).differentiableAt.differentiableWithinAt
    rw [slope_def_field, ← hsl, (hR ξ hξ.1).deriv]
    refine hδ_lim hξ.1 ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]; linarith [hz.2, hξ.2]
  simpa [Iic_union_Ici] using h1.union h2

/-- Any solution `p` of `IsLinearizedEigenSol` yields a self-adjoint Sturm–Liouville quasi-pair
`(p, slWeight α β c * deriv p)` on `univ`. -/
theorem isSturmLiouvilleSolOn_of_isLinearizedEigenSol {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {α β c ω : ℝ} {u p : ℝ → ℝ} (hu : Continuous u) (hp : IsLinearizedEigenSol f α β c ω u p) :
    ODE.IsSturmLiouvilleSolOn (slWeight α β c) (slPotential f α β c ω u)
      p (fun z ↦ slWeight α β c z * deriv p z) univ := by
  have hw := continuous_slWeight α β c
  have hq := continuous_slPotential hf hu α β c ω
  have hL : ∀ z < (0 : ℝ), HasDerivAt (fun t ↦ slWeight α β c t * deriv p t)
      (-(slPotential f α β c ω u z * p z)) z := fun z hz ↦
    ((hasDerivAt_slWeight_left α β c hz).mul (hp.2.2.1 z hz)).congr_deriv (by
      dsimp [slPotential]; ring)
  have hR : ∀ z > (0 : ℝ), HasDerivAt (fun t ↦ slWeight α β c t * deriv p t)
      (-(slPotential f α β c ω u z * p z)) z := fun z hz ↦
    ((hasDerivAt_slWeight_right α β c hz).mul (hp.2.2.2 z hz)).congr_deriv (by
      dsimp [slPotential]; ring)
  rw [ODE.isSturmLiouvilleSolOn_iff]; intro z _
  refine ⟨slWeight_pos α β c z, ?_, ?_⟩
  · have hmul : slWeight α β c z * deriv p z / slWeight α β c z = deriv p z :=
      mul_div_cancel_left₀ _ (slWeight_pos α β c z).ne'
    rw [hmul]; exact (hp.1 z).hasDerivAt.hasDerivWithinAt
  · rcases lt_trichotomy z 0 with hz | rfl | hz
    · exact (hL z hz).hasDerivWithinAt
    · exact (hasDerivAt_zero_of_sides (hw.mul hp.2.1) (hq.mul hp.1.continuous).neg
        hL hR).hasDerivWithinAt
    · exact (hR z hz).hasDerivWithinAt

/-- Conversely, every global Sturm–Liouville quasi-pair `(p, p₁)` for `(slWeight, slPotential)`
solves `IsLinearizedEigenSol` with `p₁ = slWeight * deriv p`. -/
theorem isLinearizedEigenSol_of_isSturmLiouvilleSolOn {f : ℝ → ℝ} {α β c ω : ℝ}
    {u p p₁ : ℝ → ℝ}
    (h : ODE.IsSturmLiouvilleSolOn (slWeight α β c) (slPotential f α β c ω u) p p₁ univ) :
    IsLinearizedEigenSol f α β c ω u p ∧ ∀ z : ℝ, p₁ z = slWeight α β c z * deriv p z := by
  have hp_d : ∀ z : ℝ, HasDerivAt p (p₁ z / slWeight α β c z) z := fun z ↦ by
    simpa [hasDerivWithinAt_univ] using h.hasDerivWithinAt_left (mem_univ z)
  have hdp_eq : deriv p = fun z ↦ p₁ z / slWeight α β c z := funext fun z ↦ (hp_d z).deriv
  have hp₁_eq : ∀ z : ℝ, p₁ z = slWeight α β c z * deriv p z := fun z ↦ by
    rw [hdp_eq]; exact (mul_div_cancel₀ _ (slWeight_pos α β c z).ne').symm
  have hp₁_cont : Continuous p₁ := by
    simpa [continuousOn_univ] using h.continuousOn_right
  have hp₁_d : ∀ z : ℝ, HasDerivAt p₁ (-(slPotential f α β c ω u z * p z)) z := fun z ↦ by
    simpa [hasDerivWithinAt_univ] using h.hasDerivWithinAt_right (mem_univ z)
  have hdp_cont : Continuous (deriv p) := by
    rw [hdp_eq]
    exact hp₁_cont.div (continuous_slWeight α β c) fun z ↦ (slWeight_pos α β c z).ne'
  refine ⟨⟨fun z ↦ (hp_d z).differentiableAt, hdp_cont, ?_, ?_⟩, hp₁_eq⟩
  · intro z hz; rw [hdp_eq]
    refine ((hp₁_d z).div (hasDerivAt_slWeight_left α β c hz)
      (slWeight_pos α β c z).ne').congr_deriv ?_
    have hw_ne := (slWeight_pos α β c z).ne'
    dsimp [slPotential]; rw [hp₁_eq z]; field_simp [hw_ne]; ring
  · intro z hz; rw [hdp_eq]
    refine ((hp₁_d z).div (hasDerivAt_slWeight_right α β c hz)
      (slWeight_pos α β c z).ne').congr_deriv ?_
    have hw_ne := (slWeight_pos α β c z).ne'
    dsimp [slPotential]; rw [hp₁_eq z]; field_simp [hw_ne]; ring

/-- First-order bounded linear operator `v ↦ ((slWeight)⁻¹ v.2, -slPotential * v.1)` on `ℝ × ℝ`
for the Sturm–Liouville quasi-derivative system. -/
def slOp (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω z : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((slWeight α β c z)⁻¹ •
      (ContinuousLinearMap.inl ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ ℝ)) +
    ((-slPotential f α β c ω u z) •
      (ContinuousLinearMap.inr ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ ℝ ℝ))

@[simp, grind =]
theorem slOp_apply (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω z : ℝ) (v : ℝ × ℝ) :
    slOp f α β c u ω z v = ((slWeight α β c z)⁻¹ * v.2, -slPotential f α β c ω u z * v.1) := by
  simp [slOp]

/-- Joint continuity of `(ω, z) ↦ slOp f α β c u ω z`. -/
theorem continuous_slOp_uncurry {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u : ℝ → ℝ}
    (hu : Continuous u) (α β c : ℝ) :
    Continuous (Function.uncurry (slOp f α β c u)) := by
  have h1 : Continuous fun p : ℝ × ℝ ↦ (slWeight α β c p.2)⁻¹ :=
    ((continuous_slWeight α β c).comp continuous_snd).inv₀
      fun p ↦ (slWeight_pos α β c p.2).ne'
  have h2 : Continuous fun p : ℝ × ℝ ↦ -slPotential f α β c p.1 u p.2 :=
    ((((hf.continuous_deriv le_rfl).comp (hu.comp continuous_snd)).sub
      continuous_fst).mul ((continuous_slWeight α β c).comp continuous_snd)).neg
  exact (h1.smul continuous_const).add (h2.smul continuous_const)

/-- Fundamental propagator `TauCeti.dysonSeriesLeft (slOp f α β c u ω) z` on `ℝ × ℝ`. -/
def slFlow (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω z : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  TauCeti.dysonSeriesLeft (slOp f α β c u ω) z

theorem slFlow_def (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω z : ℝ) :
    slFlow f α β c u ω z = TauCeti.dysonSeriesLeft (slOp f α β c u ω) z := rfl

theorem slFlow_apply (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω z : ℝ) :
    slFlow f α β c u ω z = TauCeti.dysonSeriesLeft (slOp f α β c u ω) z := rfl

/-- First component `y(z)` of `slFlow f α β c u ω z (y₀, v₀)`. -/
def slSol (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω y₀ v₀ z : ℝ) : ℝ :=
  (slFlow f α β c u ω z (y₀, v₀)).1

/-- Quasi-derivative component `p(z) y'(z)` of `slFlow f α β c u ω z (y₀, v₀)`. -/
def slQuasi (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω y₀ v₀ z : ℝ) : ℝ :=
  (slFlow f α β c u ω z (y₀, v₀)).2

theorem slQuasi_def (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω y₀ v₀ : ℝ) :
    slQuasi f α β c u ω y₀ v₀ = fun z ↦ (slFlow f α β c u ω z (y₀, v₀)).2 := rfl

theorem slQuasi_apply (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω y₀ v₀ z : ℝ) :
    slQuasi f α β c u ω y₀ v₀ z = (slFlow f α β c u ω z (y₀, v₀)).2 := rfl

@[simp]
theorem slSol_zero (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω y₀ v₀ : ℝ) :
    slSol f α β c u ω y₀ v₀ 0 = y₀ := by
  simp [slSol, slFlow]

@[simp]
theorem slQuasi_zero (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω y₀ v₀ : ℝ) :
    slQuasi f α β c u ω y₀ v₀ 0 = v₀ := by
  simp [slQuasi, slFlow]

/-- Joint continuity of `(ω, z) ↦ slFlow f α β c u ω z`. -/
theorem continuous_slFlow_uncurry {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u : ℝ → ℝ}
    (hu : Continuous u) (α β c : ℝ) :
    Continuous (Function.uncurry (slFlow f α β c u)) :=
  TauCeti.continuous_parametric_dysonSeriesLeft (continuous_slOp_uncurry hf hu α β c)

/-- `(slSol, slQuasi)` solves `ODE.IsSturmLiouvilleSolOn` globally on `univ`. -/
theorem isSturmLiouvilleSolOn_slSol {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u : ℝ → ℝ}
    (hu : Continuous u) (α β c ω y₀ v₀ : ℝ) :
    ODE.IsSturmLiouvilleSolOn (slWeight α β c) (slPotential f α β c ω u)
      (slSol f α β c u ω y₀ v₀) (slQuasi f α β c u ω y₀ v₀) univ := by
  have hM : Continuous (slOp f α β c u ω) :=
    (continuous_slOp_uncurry hf hu α β c).comp (Continuous.prodMk_right ω)
  rw [ODE.isSturmLiouvilleSolOn_iff]; intro z _
  have hd : HasDerivAt (fun t ↦ slFlow f α β c u ω t (y₀, v₀))
      (slOp f α β c u ω z (slFlow f α β c u ω z (y₀, v₀))) z := by
    simpa [slFlow] using
      (TauCeti.hasDerivAt_dysonSeriesLeft hM z).clm_apply (hasDerivAt_const z (y₀, v₀))
  refine ⟨slWeight_pos α β c z, ?_, ?_⟩
  · have hd1 : HasDerivAt (slSol f α β c u ω y₀ v₀)
        (slQuasi f α β c u ω y₀ v₀ z / slWeight α β c z) z := by
      have h' := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z hd
      rw [slOp_apply] at h'
      exact h'.congr_deriv (by dsimp [slSol, slQuasi]; rw [div_eq_inv_mul])
    exact hd1.hasDerivWithinAt
  · have hd2 : HasDerivAt (slQuasi f α β c u ω y₀ v₀)
        (-(slPotential f α β c ω u z * slSol f α β c u ω y₀ v₀ z)) z := by
      have h' := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z hd
      rw [slOp_apply] at h'
      exact h'.congr_deriv (by dsimp [slSol, slQuasi]; simp [neg_mul])
    exact hd2.hasDerivWithinAt

/-- `slSol` solves `IsLinearizedEigenSol` with `slQuasi = slWeight * deriv slSol`. -/
theorem isLinearizedEigenSol_slSol {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u : ℝ → ℝ}
    (hu : Continuous u) (α β c ω y₀ v₀ : ℝ) :
    IsLinearizedEigenSol f α β c ω u (slSol f α β c u ω y₀ v₀) ∧
      ∀ z : ℝ, slQuasi f α β c u ω y₀ v₀ z =
        slWeight α β c z * deriv (slSol f α β c u ω y₀ v₀) z :=
  isLinearizedEigenSol_of_isSturmLiouvilleSolOn (isSturmLiouvilleSolOn_slSol hf hu α β c ω y₀ v₀)

end SturmLiouvillePropagator

/-! ### 2. Exponential Tail Bounds for `u'` and Comparison Solution `φ₀` -/

section FrontDecayAndComparison

/-- Exponential upper bound from `φ' ≤ lam * φ` on `[T₀, ∞)`. -/
theorem le_mul_exp_of_deriv_le_on_Ici {φ φ' : ℝ → ℝ} {T₀ lam : ℝ}
    (hcont : ContinuousOn φ (Ici T₀)) (hd : ∀ z > T₀, HasDerivAt φ (φ' z) z)
    (hle : ∀ z > T₀, φ' z ≤ lam * φ z) {z : ℝ} (hz : T₀ ≤ z) :
    φ z ≤ φ T₀ * Real.exp (lam * (z - T₀)) := by
  let g : ℝ → ℝ := fun t ↦ φ t * Real.exp (-lam * t)
  have hg_anti : AntitoneOn g (Ici T₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici T₀) (hcont.mul (by fun_prop))
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact ((hd t ht).mul
          ((Real.hasDerivAt_exp (-lam * t)).comp t ((hasDerivAt_id t).const_mul (-lam)))
          ).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        have hgd : HasDerivAt g ((φ' t - lam * φ t) * Real.exp (-lam * t)) t :=
          ((hd t ht).mul
            ((Real.hasDerivAt_exp (-lam * t)).comp t ((hasDerivAt_id t).const_mul (-lam)))
            ).congr_deriv (by dsimp only [Function.comp_def]; ring)
        rw [hgd.deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle t ht)) (Real.exp_pos _).le)
  have h1 := hg_anti (le_rfl : T₀ ∈ Ici T₀) hz hz
  dsimp [g] at h1
  have hexp : Real.exp (lam * (z - T₀)) = Real.exp (-lam * T₀) * (Real.exp (-lam * z))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc, le_mul_inv_iff₀ (Real.exp_pos _)]
  exact h1

/-- Exponential lower bound from `lam * φ ≤ φ'` on `[T₀, ∞)`. -/
theorem mul_exp_le_of_le_deriv_on_Ici {φ φ' : ℝ → ℝ} {T₀ lam : ℝ}
    (hcont : ContinuousOn φ (Ici T₀)) (hd : ∀ z > T₀, HasDerivAt φ (φ' z) z)
    (hle : ∀ z > T₀, lam * φ z ≤ φ' z) {z : ℝ} (hz : T₀ ≤ z) :
    φ T₀ * Real.exp (lam * (z - T₀)) ≤ φ z := by
  have h := le_mul_exp_of_deriv_le_on_Ici (φ := fun t ↦ -φ t) (φ' := fun t ↦ -φ' t) (lam := lam)
    hcont.neg (fun t ht ↦ (hd t ht).neg) (fun t ht ↦ by linarith [hle t ht]) hz
  simp only [neg_mul] at h
  linarith

/-- Exponential upper bound on `(-∞, T₀]` from `μ * φ ≤ φ'`. -/
theorem le_mul_exp_of_le_deriv_on_Iic {φ φ' : ℝ → ℝ} {T₀ μ : ℝ}
    (hcont : ContinuousOn φ (Iic T₀)) (hd : ∀ z < T₀, HasDerivAt φ (φ' z) z)
    (hle : ∀ z < T₀, μ * φ z ≤ φ' z) {z : ℝ} (hz : z ≤ T₀) :
    φ z ≤ φ T₀ * Real.exp (μ * (z - T₀)) := by
  let g : ℝ → ℝ := fun t ↦ φ t * Real.exp (-μ * t)
  have hg_mono : MonotoneOn g (Iic T₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic T₀) (hcont.mul (by fun_prop))
      (fun t ht ↦ by
        rw [interior_Iic] at ht
        exact ((hd t ht).mul
          ((Real.hasDerivAt_exp (-μ * t)).comp t ((hasDerivAt_id t).const_mul (-μ)))
          ).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Iic] at ht
        have hgd : HasDerivAt g ((φ' t - μ * φ t) * Real.exp (-μ * t)) t :=
          ((hd t ht).mul
            ((Real.hasDerivAt_exp (-μ * t)).comp t ((hasDerivAt_id t).const_mul (-μ)))
            ).congr_deriv (by dsimp only [Function.comp_def]; ring)
        rw [hgd.deriv]
        exact mul_nonneg (sub_nonneg.mpr (hle t ht)) (Real.exp_pos _).le)
  have h1 := hg_mono hz (le_rfl : T₀ ∈ Iic T₀) hz
  dsimp [g] at h1
  have hexp : Real.exp (μ * (z - T₀)) = Real.exp (-μ * T₀) * (Real.exp (-μ * z))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc, le_mul_inv_iff₀ (Real.exp_pos _)]
  exact h1

private lemma deriv_front_eq_on_Iio {f : ℝ → ℝ} {u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hu : IsWindSwitchFront f u₂ α β c u) :
    EqOn (deriv (deriv u)) (fun z ↦ -(c - α) * deriv u z - f (u z)) (Iio 0) := fun z hz ↦
  (hu.2.2.1 z hz).2.deriv

private lemma deriv_front_eq_on_Ioi {f : ℝ → ℝ} {u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hu : IsWindSwitchFront f u₂ α β c u) :
    EqOn (deriv (deriv u)) (fun z ↦ -(c - β) * deriv u z - f (u z)) (Ioi 0) := fun z hz ↦
  (hu.2.2.2.1 z hz).2.deriv

private lemma deriv_front_hasDerivAt_left {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {u₂ α β c : ℝ} {u : ℝ → ℝ} (hu : IsWindSwitchFront f u₂ α β c u) {z : ℝ} (hz : z < 0) :
    HasDerivAt (deriv (deriv u))
      ((0 - deriv f (u z)) * deriv u z - (c - α) * deriv (deriv u) z) z := by
  have hd_rhs : HasDerivAt (fun t ↦ -(c - α) * deriv u t - f (u t))
      (-(c - α) * (-(c - α) * deriv u z - f (u z)) - deriv f (u z) * deriv u z) z :=
    ((hu.2.2.1 z hz).2.const_mul (-(c - α))).fun_sub
      (((hf.differentiable one_ne_zero (u z)).hasDerivAt).comp z (hu.2.2.1 z hz).1)
  refine (hd_rhs.congr_of_eventuallyEq
    (eventually_of_mem (Iio_mem_nhds hz) fun t ht ↦ deriv_front_eq_on_Iio hu ht)).congr_deriv ?_
  rw [deriv_front_eq_on_Iio hu hz]; ring

private lemma deriv_front_hasDerivAt_right {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {u₂ α β c : ℝ} {u : ℝ → ℝ} (hu : IsWindSwitchFront f u₂ α β c u) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (deriv (deriv u))
      ((0 - deriv f (u z)) * deriv u z - (c - β) * deriv (deriv u) z) z := by
  have hd_rhs : HasDerivAt (fun t ↦ -(c - β) * deriv u t - f (u t))
      (-(c - β) * (-(c - β) * deriv u z - f (u z)) - deriv f (u z) * deriv u z) z :=
    ((hu.2.2.2.1 z hz).2.const_mul (-(c - β))).fun_sub
      (((hf.differentiable one_ne_zero (u z)).hasDerivAt).comp z (hu.2.2.2.1 z hz).1)
  refine (hd_rhs.congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hz) fun t ht ↦ deriv_front_eq_on_Ioi hu ht)).congr_deriv ?_
  rw [deriv_front_eq_on_Ioi hu hz]; ring

private lemma tendsto_deriv_deriv_front_atBot {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hu : IsWindSwitchFront f u₂ α β c u) :
    Tendsto (deriv (deriv u)) atBot (𝓝 0) := by
  have hlim : Tendsto (fun z ↦ -(c - α) * deriv u z - f (u z)) atBot (𝓝 0) := by
    simpa [hf.2.2.2.2.1] using ((tendsto_const_nhds (x := -(c - α))).mul
      hu.2.2.2.2.2.2.2.2.1).sub
      ((hf.2.2.1.continuous.continuousAt (x := 0)).tendsto.comp hu.2.2.2.2.2.2.1)
  exact hlim.congr'
    ((eventually_lt_atBot (0 : ℝ)).mono fun z hz ↦ (deriv_front_eq_on_Iio hu hz).symm)

private lemma tendsto_deriv_deriv_front_atTop {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hu : IsWindSwitchFront f u₂ α β c u) :
    Tendsto (deriv (deriv u)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun z ↦ -(c - β) * deriv u z - f (u z)) atTop (𝓝 0) := by
    simpa [hf.2.2.2.2.2.2.1] using
      ((tendsto_const_nhds (x := -(c - β))).mul hu.2.2.2.2.2.2.2.2.2).sub
        ((hf.2.2.1.continuous.continuousAt (x := u₂)).tendsto.comp hu.2.2.2.2.2.2.2.1)
  exact hlim.congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ (deriv_front_eq_on_Ioi hu hz).symm)

/-- Two-sided exponential decay sandwich for `u'` as `z → +∞`. -/
theorem exists_exp_decay_deriv_front_atTop {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hu : IsWindSwitchFront f u₂ α β c u) :
    ∃ (T₁ C₁ C₂ lam Lam κ : ℝ), 1 ≤ T₁ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < κ ∧
      (c - β) + 2 * lam = -2 * κ ∧ 0 < 2 * κ + Lam ∧
      (∀ z ≥ T₁, deriv u z ≤ C₁ * Real.exp (lam * z)) ∧
      (∀ z ≥ T₁, C₂ * Real.exp (Lam * z) ≤ deriv u z) := by
  have hdf_u₂ : deriv f u₂ < 0 := hf.2.2.2.2.2.2.2.2.2.1
  let δ : ℝ := -deriv f u₂ / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let a : ℝ := (c - β) / 2
  let κ : ℝ := Real.sqrt (a ^ 2 + 3 * δ)
  let K : ℝ := Real.sqrt (a ^ 2 + 5 * δ)
  let lam : ℝ := -a - κ
  let Lam : ℝ := -a - K
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by positivity)
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hμ₁_pos : 0 < -a + κ := by
    have hsq : |a| < κ := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
    linarith [le_abs_self a]
  have hμ₂_pos : 0 < -a + K := by
    have hsq : |a| < K := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
    linarith [le_abs_self a]
  have hκ_sq : κ ^ 2 = a ^ 2 + 3 * δ := Real.sq_sqrt (by positivity)
  have hK_sq : K ^ 2 = a ^ 2 + 5 * δ := Real.sq_sqrt (by positivity)
  have h_gap : 0 < 2 * κ + Lam := by
    have hpos : 0 < 2 * κ - a := by
      have : |a| < κ := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
      linarith [le_abs_self a]
    suffices hsq : K ^ 2 < (2 * κ - a) ^ 2 by
      have : K < 2 * κ - a := by nlinarith [sq_nonneg (2 * κ - a - K)]
      linarith
    have hpoly : (2 * κ - a) ^ 2 - K ^ 2 = 4 * a ^ 2 + 7 * δ - 4 * a * κ := by
      linear_combination 4 * hκ_sq - hK_sq
    rcases le_or_gt a 0 with ha | ha
    · have : 0 ≤ -4 * a * κ := mul_nonneg (by linarith) hκ_pos.le
      linarith [sq_nonneg a]
    · have h1 : (4 * a * κ) ^ 2 < (4 * a ^ 2 + 7 * δ) ^ 2 := by
        have h2 : (4 * a ^ 2 + 7 * δ) ^ 2 - (4 * a * κ) ^ 2 = 8 * a ^ 2 * δ + 49 * δ ^ 2 := by
          linear_combination -(16 * a ^ 2) * hκ_sq
        nlinarith [sq_nonneg a, sq_nonneg δ]
      nlinarith [mul_pos ha hκ_pos, sq_nonneg (4 * a ^ 2 + 7 * δ - 4 * a * κ)]
  have hlim_df := ((hf.2.2.1.continuous_deriv le_rfl).continuousAt (x := u₂)).tendsto.comp
    hu.2.2.2.2.2.2.2.1
  have hlo_df : -5 * δ < deriv f u₂ := by dsimp [δ]; linarith
  have hhi_df : deriv f u₂ < -3 * δ := by dsimp [δ]; linarith
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℝ)).and (hlim_df.eventually (Ioo_mem_nhds hlo_df hhi_df)))
  have hT₁_ge : 1 ≤ T₁ := (hT₁ T₁ le_rfl).1
  have hT₁_pos : 0 < T₁ := by linarith
  have hw₁_nonpos : ∀ z ≥ T₁, deriv (deriv u) z - lam * deriv u z ≤ 0 := fun z hz ↦ by
    by_contra hpos; push Not at hpos
    let w₁ : ℝ → ℝ := fun t ↦ deriv (deriv u) t - lam * deriv u t
    have hw₁_lim : Tendsto w₁ atTop (𝓝 0) := by
      simpa [w₁] using (tendsto_deriv_deriv_front_atTop hf hu).sub
        (hu.2.2.2.2.2.2.2.2.2.const_mul lam)
    have hw₁_d : ∀ t ≥ z, HasDerivAt w₁
        ((-a + κ) * w₁ t + (-deriv f (u t) - 3 * δ) * deriv u t) t := fun t ht ↦ by
      have ht_pos : 0 < t := by linarith
      refine ((deriv_front_hasDerivAt_right hf.2.2.1 hu ht_pos).sub
        ((hu.2.2.2.1 t ht_pos).2.const_mul lam)).congr_deriv ?_
      have heq : -(c - β) * deriv u t - f (u t) = deriv (deriv u) t :=
        (deriv_front_eq_on_Ioi hu ht_pos).symm
      change (0 - deriv f (u t)) * deriv u t - (c - β) * deriv (deriv u) t -
        lam * (-(c - β) * deriv u t - f (u t)) =
        (-a + κ) * (deriv (deriv u) t - lam * deriv u t) + (-deriv f (u t) - 3 * δ) * deriv u t
      rw [heq]
      have ha_eq : c - β = 2 * a := by dsimp [a]; ring
      have hlam_eq : lam = -a - κ := rfl
      rw [ha_eq, hlam_eq]
      linear_combination -(deriv u t) * hκ_sq
    have hge : ∀ t ≥ z, w₁ z * Real.exp ((-a + κ) * (t - z)) ≤ w₁ t := fun t ht ↦
      mul_exp_le_of_le_deriv_on_Ici
        (fun s hs ↦ (hw₁_d s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hw₁_d s hs.le)
        (fun s hs ↦ by
          have hs_df := (hT₁ s (hz.trans hs.le)).2.2
          dsimp only [Function.comp_def] at hs_df
          have hnn : 0 ≤ (-deriv f (u s) - 3 * δ) * deriv u s :=
            mul_nonneg (by linarith) (hu.2.2.2.2.2.1 s).le
          linarith) ht
    have hev : ∀ᶠ t in atTop, w₁ z ≤ w₁ t :=
      (eventually_ge_atTop z).mono fun t ht ↦ by
        have h1 : w₁ z * 1 ≤ w₁ z * Real.exp ((-a + κ) * (t - z)) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hμ₁_pos.le (sub_nonneg.mpr ht)))
            hpos.le
        rw [mul_one] at h1
        exact h1.trans (hge t ht)
    linarith [ge_of_tendsto hw₁_lim hev]
  have hw₂_nonneg : ∀ z ≥ T₁, 0 ≤ deriv (deriv u) z - Lam * deriv u z := fun z hz ↦ by
    by_contra hneg; push Not at hneg
    let w₂ : ℝ → ℝ := fun t ↦ deriv (deriv u) t - Lam * deriv u t
    have hw₂_lim : Tendsto w₂ atTop (𝓝 0) := by
      simpa [w₂] using (tendsto_deriv_deriv_front_atTop hf hu).sub
        (hu.2.2.2.2.2.2.2.2.2.const_mul Lam)
    have hw₂_d : ∀ t ≥ z, HasDerivAt w₂
        ((-a + K) * w₂ t + (-deriv f (u t) - 5 * δ) * deriv u t) t := fun t ht ↦ by
      have ht_pos : 0 < t := by linarith
      refine ((deriv_front_hasDerivAt_right hf.2.2.1 hu ht_pos).sub
        ((hu.2.2.2.1 t ht_pos).2.const_mul Lam)).congr_deriv ?_
      have heq : -(c - β) * deriv u t - f (u t) = deriv (deriv u) t :=
        (deriv_front_eq_on_Ioi hu ht_pos).symm
      change (0 - deriv f (u t)) * deriv u t - (c - β) * deriv (deriv u) t -
        Lam * (-(c - β) * deriv u t - f (u t)) =
        (-a + K) * (deriv (deriv u) t - Lam * deriv u t) + (-deriv f (u t) - 5 * δ) * deriv u t
      rw [heq]
      have ha_eq : c - β = 2 * a := by dsimp [a]; ring
      have hLam_eq : Lam = -a - K := rfl
      rw [ha_eq, hLam_eq]
      linear_combination -(deriv u t) * hK_sq
    have hle : ∀ t ≥ z, w₂ t ≤ w₂ z * Real.exp ((-a + K) * (t - z)) := fun t ht ↦
      le_mul_exp_of_deriv_le_on_Ici
        (fun s hs ↦ (hw₂_d s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hw₂_d s hs.le)
        (fun s hs ↦ by
          have hs_df := (hT₁ s (hz.trans hs.le)).2.1
          dsimp only [Function.comp_def] at hs_df
          have hnp : (-deriv f (u s) - 5 * δ) * deriv u s ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (hu.2.2.2.2.2.1 s).le
          linarith) ht
    have hev : ∀ᶠ t in atTop, w₂ t ≤ w₂ z :=
      (eventually_ge_atTop z).mono fun t ht ↦ by
        have h1 : w₂ z * Real.exp ((-a + K) * (t - z)) ≤ w₂ z * 1 :=
          mul_le_mul_of_nonpos_left (Real.one_le_exp (mul_nonneg hμ₂_pos.le (sub_nonneg.mpr ht)))
            hneg.le
        rw [mul_one] at h1
        exact (hle t ht).trans h1
    linarith [le_of_tendsto hw₂_lim hev]
  have hup : ∀ z ≥ T₁, deriv u z ≤ deriv u T₁ * Real.exp (lam * (z - T₁)) := fun z hz ↦
    le_mul_exp_of_deriv_le_on_Ici hu.2.1.continuousOn
      (fun t ht ↦ (deriv_front_eq_on_Ioi hu (hT₁_pos.trans ht)) ▸
        (hu.2.2.2.1 t (hT₁_pos.trans ht)).2)
      (fun t ht ↦ sub_nonpos.mp (hw₁_nonpos t ht.le)) hz
  have hlo : ∀ z ≥ T₁, deriv u T₁ * Real.exp (Lam * (z - T₁)) ≤ deriv u z := fun z hz ↦
    mul_exp_le_of_le_deriv_on_Ici hu.2.1.continuousOn
      (fun t ht ↦ (deriv_front_eq_on_Ioi hu (hT₁_pos.trans ht)) ▸
        (hu.2.2.2.1 t (hT₁_pos.trans ht)).2)
      (fun t ht ↦ sub_nonneg.mp (hw₂_nonneg t ht.le)) hz
  refine ⟨T₁, deriv u T₁ * Real.exp (-lam * T₁), deriv u T₁ * Real.exp (-Lam * T₁),
    lam, Lam, κ, hT₁_ge, mul_pos (hu.2.2.2.2.2.1 T₁) (Real.exp_pos _),
    mul_pos (hu.2.2.2.2.2.1 T₁) (Real.exp_pos _), hκ_pos, by dsimp [lam, a]; ring, h_gap,
    fun z hz ↦ (hup z hz).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring),
    fun z hz ↦ (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring :
      deriv u T₁ * Real.exp (-Lam * T₁) * Real.exp (Lam * z) =
        deriv u T₁ * Real.exp (Lam * (z - T₁))).trans_le (hlo z hz)⟩

/-- Exponential decay of `u` and `u'` as `z → -∞`. -/
theorem exists_exp_decay_deriv_front_atBot {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hu : IsWindSwitchFront f u₂ α β c u) :
    ∃ (T₀ C₀ μ : ℝ), T₀ ≤ -1 ∧ 0 < C₀ ∧ 0 < μ ∧ 0 < (c - α) + μ ∧
      (∀ z ≤ T₀, deriv u z ≤ C₀ * Real.exp (μ * z)) ∧
      (∀ z ≤ T₀, u z ≤ (C₀ / μ) * Real.exp (μ * z)) := by
  have hdf0 : deriv f 0 < 0 := hf.2.2.2.2.2.2.2.1
  let γ : ℝ := -deriv f 0 / 2
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let a : ℝ := (c - α) / 2
  let κ : ℝ := Real.sqrt (a ^ 2 + γ)
  let μ : ℝ := -a + κ
  let lam : ℝ := -a - κ
  have hκ_sq : κ ^ 2 = a ^ 2 + γ := Real.sq_sqrt (by positivity)
  have hκ_gt_abs : |a| < κ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith [le_abs_self a]
  have hlam_neg : lam < 0 := by dsimp [lam]; linarith [neg_abs_le a]
  have hsum_pos : 0 < (c - α) + μ := by
    have : (c - α) + μ = a + κ := by dsimp [μ, a]; ring
    rw [this]; linarith [neg_abs_le a]
  have hlim_df := ((hf.2.2.1.continuous_deriv le_rfl).continuousAt (x := 0)).tendsto.comp
    hu.2.2.2.2.2.2.1
  have hhi_df : deriv f 0 < -γ := by dsimp [γ]; linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp
    ((eventually_le_atBot (-1 : ℝ)).and (hlim_df.eventually (Iio_mem_nhds hhi_df)))
  have hT₀_le : T₀ ≤ -1 := (hT₀ T₀ le_rfl).1
  have hT₀_neg : T₀ < 0 := by linarith
  have hv_nonneg : ∀ z ≤ T₀, 0 ≤ deriv (deriv u) z - μ * deriv u z := fun z hz ↦ by
    by_contra hneg; push Not at hneg
    let v : ℝ → ℝ := fun t ↦ deriv (deriv u) t - μ * deriv u t
    have hv_lim : Tendsto v atBot (𝓝 0) := by
      simpa [v] using (tendsto_deriv_deriv_front_atBot hf hu).sub
        (hu.2.2.2.2.2.2.2.2.1.const_mul μ)
    have hv_d : ∀ t ≤ z, HasDerivAt v
        (lam * v t + (-deriv f (u t) - γ) * deriv u t) t := fun t ht ↦ by
      have ht_neg : t < 0 := by linarith
      refine ((deriv_front_hasDerivAt_left hf.2.2.1 hu ht_neg).sub
        ((hu.2.2.1 t ht_neg).2.const_mul μ)).congr_deriv ?_
      have heq : -(c - α) * deriv u t - f (u t) = deriv (deriv u) t :=
        (deriv_front_eq_on_Iio hu ht_neg).symm
      change (0 - deriv f (u t)) * deriv u t - (c - α) * deriv (deriv u) t -
        μ * (-(c - α) * deriv u t - f (u t)) =
        lam * (deriv (deriv u) t - μ * deriv u t) + (-deriv f (u t) - γ) * deriv u t
      rw [heq]
      have ha_eq : c - α = 2 * a := by dsimp [a]; ring
      have hμ_eq : μ = -a + κ := rfl
      have hlam_eq : lam = -a - κ := rfl
      rw [ha_eq, hμ_eq, hlam_eq]
      linear_combination -(deriv u t) * hκ_sq
    have hle : ∀ t ≤ z, v t ≤ v z * Real.exp (lam * (t - z)) := fun t ht ↦
      le_mul_exp_of_le_deriv_on_Iic
        (fun s hs ↦ (hv_d s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hv_d s hs.le)
        (fun s hs ↦ by
          have hs_df := (hT₀ s (hs.le.trans hz)).2
          dsimp only [Function.comp_def] at hs_df
          have hnn : 0 ≤ (-deriv f (u s) - γ) * deriv u s :=
            mul_nonneg (by linarith) (hu.2.2.2.2.2.1 s).le
          linarith) ht
    have hev : ∀ᶠ t in atBot, v t ≤ v z :=
      (eventually_le_atBot z).mono fun t ht ↦ by
        have h1 : v z * Real.exp (lam * (t - z)) ≤ v z * 1 :=
          mul_le_mul_of_nonpos_left
            (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos hlam_neg.le (sub_nonpos.mpr ht)))
            hneg.le
        rw [mul_one] at h1
        exact (hle t ht).trans h1
    linarith [le_of_tendsto hv_lim hev]
  let C₀ : ℝ := deriv u T₀ * Real.exp (-μ * T₀)
  have hC₀_pos : 0 < C₀ := mul_pos (hu.2.2.2.2.2.1 T₀) (Real.exp_pos _)
  have hdu_bd : ∀ z ≤ T₀, deriv u z ≤ C₀ * Real.exp (μ * z) := fun z hz ↦ by
    have h := le_mul_exp_of_le_deriv_on_Iic hu.2.1.continuousOn
      (fun t ht ↦ (deriv_front_eq_on_Iio hu (ht.trans hT₀_neg)) ▸
        (hu.2.2.1 t (ht.trans hT₀_neg)).2)
      (fun t ht ↦ sub_nonneg.mp (hv_nonneg t ht.le)) hz
    refine h.trans_eq ?_; dsimp [C₀]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hu_bd : ∀ z ≤ T₀, u z ≤ (C₀ / μ) * Real.exp (μ * z) := fun z hz ↦ by
    refine le_of_tendsto' (by simpa using (tendsto_const_nhds (x := u z)).sub hu.2.2.2.2.2.2.1)
      fun t ↦ ?_
    rcases le_or_gt t z with ht | ht
    · have hint_u : ∫ s in t..z, deriv u s = u z - u t :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hu.1 s).hasDerivAt)
          (hu.2.1.intervalIntegrable t z)
      have hint_exp : ∫ s in t..z, C₀ * Real.exp (μ * s) =
          (C₀ / μ) * (Real.exp (μ * z) - Real.exp (μ * t)) := by
        have hd_exp : ∀ s ∈ uIcc t z, HasDerivAt (fun r ↦ (C₀ / μ) * Real.exp (μ * r))
            (C₀ * Real.exp (μ * s)) s := fun s _ ↦ by
          refine (((Real.hasDerivAt_exp (μ * s)).comp s
            ((hasDerivAt_id s).const_mul μ)).const_mul (C₀ / μ)).congr_deriv ?_
          field_simp [hμ_pos.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_exp
          (Continuous.intervalIntegrable (by fun_prop) t z)]; ring
      have hle := intervalIntegral.integral_mono_on ht
        (hu.2.1.intervalIntegrable (μ := volume) t z)
        (Continuous.intervalIntegrable (by fun_prop) t z)
        fun s hs ↦ hdu_bd s (hs.2.trans hz)
      rw [hint_u, hint_exp] at hle
      have hpos_t : 0 ≤ (C₀ / μ) * Real.exp (μ * t) := by positivity
      linarith
    · have hu_lt : u z ≤ u t := (strictMonoOn_of_deriv_pos convex_univ hu.1.continuous.continuousOn
        (fun s _ ↦ hu.2.2.2.2.2.1 s) (mem_univ z) (mem_univ t) ht).le
      have hpos_z : 0 ≤ (C₀ / μ) * Real.exp (μ * z) := by positivity
      linarith
  exact ⟨T₀, C₀, μ, hT₀_le, hC₀_pos, hμ_pos, hsum_pos, hdu_bd, hu_bd⟩

/-- Left-tail vanishing `slWeight * u' → 0` and `slWeight * u'' → 0` as `z → -∞`. -/
theorem tendsto_slWeight_mul_deriv_front_atBot {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hu : IsWindSwitchFront f u₂ α β c u) :
    Tendsto (fun z ↦ slWeight α β c z * deriv u z) atBot (𝓝 0) ∧
      Tendsto (fun z ↦ slWeight α β c z * deriv (deriv u) z) atBot (𝓝 0) := by
  obtain ⟨Kf, hKf⟩ := hf.2.2.2.1
  obtain ⟨T₀, C₀, μ, hT₀_le, _, hμ_pos, hsum_pos, hdu_bd, hu_bd⟩ :=
    exists_exp_decay_deriv_front_atBot hf hu
  have hT₀_neg : T₀ < 0 := by linarith
  have hexp_lim : Tendsto (fun z ↦ Real.exp (((c - α) + μ) * z)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hsum_pos)
  have h1 : Tendsto (fun z ↦ slWeight α β c z * deriv u z) atBot (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      (by simpa using hexp_lim.const_mul C₀)
      ((eventually_le_atBot T₀).mono fun z _ ↦
        mul_nonneg (slWeight_pos α β c z).le (hu.2.2.2.2.2.1 z).le)
      ((eventually_le_atBot T₀).mono fun z hz ↦ ?_)
    rw [slWeight_of_nonpos α β c (by linarith)]
    calc Real.exp ((c - α) * z) * deriv u z
        ≤ Real.exp ((c - α) * z) * (C₀ * Real.exp (μ * z)) :=
          mul_le_mul_of_nonneg_left (hdu_bd z hz) (Real.exp_pos _).le
      _ = C₀ * Real.exp (((c - α) + μ) * z) := by
          rw [mul_left_comm, ← Real.exp_add]; ring_nf
  let C₁ : ℝ := (|c - α| + (Kf : ℝ) / μ) * C₀
  have h2 : Tendsto (fun z ↦ slWeight α β c z * deriv (deriv u) z) atBot (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (hexp_lim.const_mul C₁).neg) (by simpa using hexp_lim.const_mul C₁)
      ((eventually_le_atBot T₀).mono fun z hz ↦ ?_)
      ((eventually_le_atBot T₀).mono fun z hz ↦ ?_)
    · have hz_neg : z < 0 := hz.trans_lt hT₀_neg
      rw [slWeight_of_nonpos α β c hz_neg.le, deriv_front_eq_on_Iio hu hz_neg]
      have hf_bd : |f (u z)| ≤ (Kf : ℝ) * u z := by
        simpa [hf.2.2.2.2.1, Real.dist_eq, abs_of_pos (hu.2.2.2.2.1 z).1] using
          hKf.dist_le_mul (u z) 0
      have hdd_abs : |-(c - α) * deriv u z - f (u z)| ≤
          (|c - α| + (Kf : ℝ) / μ) * (C₀ * Real.exp (μ * z)) := by
        calc |-(c - α) * deriv u z - f (u z)|
            ≤ |-(c - α) * deriv u z| + |f (u z)| := abs_sub _ _
          _ = |c - α| * deriv u z + |f (u z)| := by
              rw [abs_mul, abs_neg, abs_of_pos (hu.2.2.2.2.2.1 z)]
          _ ≤ |c - α| * (C₀ * Real.exp (μ * z)) + (Kf : ℝ) * ((C₀ / μ) * Real.exp (μ * z)) :=
              add_le_add (mul_le_mul_of_nonneg_left (hdu_bd z hz) (abs_nonneg _))
                (hf_bd.trans (mul_le_mul_of_nonneg_left (hu_bd z hz) Kf.coe_nonneg))
          _ = (|c - α| + (Kf : ℝ) / μ) * (C₀ * Real.exp (μ * z)) := by ring
      have hneg_le := neg_abs_le (-(c - α) * deriv u z - f (u z))
      have hprod := mul_le_mul_of_nonneg_left (by linarith : -(C₁ * Real.exp (μ * z)) ≤
        -(c - α) * deriv u z - f (u z)) (Real.exp_pos ((c - α) * z)).le
      refine (le_of_eq ?_).trans hprod
      dsimp [C₁]; rw [mul_neg, mul_left_comm (Real.exp ((c - α) * z)), ← Real.exp_add]; ring_nf
    · have hz_neg : z < 0 := hz.trans_lt hT₀_neg
      rw [slWeight_of_nonpos α β c hz_neg.le, deriv_front_eq_on_Iio hu hz_neg]
      have hf_bd : |f (u z)| ≤ (Kf : ℝ) * u z := by
        simpa [hf.2.2.2.2.1, Real.dist_eq, abs_of_pos (hu.2.2.2.2.1 z).1] using
          hKf.dist_le_mul (u z) 0
      have hdd_le : -(c - α) * deriv u z - f (u z) ≤ C₁ * Real.exp (μ * z) := by
        calc -(c - α) * deriv u z - f (u z)
            ≤ |-(c - α) * deriv u z - f (u z)| := le_abs_self _
          _ ≤ |-(c - α) * deriv u z| + |f (u z)| := abs_sub _ _
          _ = |c - α| * deriv u z + |f (u z)| := by
              rw [abs_mul, abs_neg, abs_of_pos (hu.2.2.2.2.2.1 z)]
          _ ≤ |c - α| * (C₀ * Real.exp (μ * z)) + (Kf : ℝ) * ((C₀ / μ) * Real.exp (μ * z)) :=
              add_le_add (mul_le_mul_of_nonneg_left (hdu_bd z hz) (abs_nonneg _))
                (hf_bd.trans (mul_le_mul_of_nonneg_left (hu_bd z hz) Kf.coe_nonneg))
          _ = C₁ * Real.exp (μ * z) := by dsimp [C₁]; ring
      exact (mul_le_mul_of_nonneg_left hdd_le (Real.exp_pos _).le).trans_eq (by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf)
  exact ⟨h1, h2⟩

private lemma hasDerivWithinAt_Iic_zero_of_sides {φ φ' : ℝ → ℝ}
    (hcont : ContinuousOn φ (Iic 0)) (hcont' : ContinuousOn φ' (Iic 0))
    (hL : ∀ z < (0 : ℝ), HasDerivAt φ (φ' z) z) :
    HasDerivWithinAt φ (φ' 0) (Iic 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hcont' 0 (le_rfl : (0 : ℝ) ∈ Iic 0)) ε hε
  refine nhdsWithin_mono 0 (s := Iic 0 \ {0}) (t := Iio 0)
    (fun _ hz ↦ lt_of_le_of_ne hz.1 hz.2) ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ)] with z hz
  obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope φ hz.2 (hcont.mono Icc_subset_Iic_self)
    fun x hx ↦ (hL x hx.2).differentiableAt.differentiableWithinAt
  rw [slope_def_field, show (φ z - φ 0) / (z - 0) = (φ 0 - φ z) / (0 - z) by ring, ← hsl,
    (hL ξ hξ.2).deriv]
  refine hδ_lim hξ.2.le ?_
  rw [Real.dist_eq, sub_zero, abs_of_neg hξ.2]; linarith [hz.1, hξ.1]

private lemma hasDerivWithinAt_Ici_zero_of_sides {φ φ' : ℝ → ℝ}
    (hcont : ContinuousOn φ (Ici 0)) (hcont' : ContinuousOn φ' (Ici 0))
    (hR : ∀ z > (0 : ℝ), HasDerivAt φ (φ' z) z) :
    HasDerivWithinAt φ (φ' 0) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hcont' 0 (le_rfl : (0 : ℝ) ∈ Ici 0)) ε hε
  refine nhdsWithin_mono 0 (s := Ici 0 \ {0}) (t := Ioi 0)
    (fun _ hz ↦ lt_of_le_of_ne hz.1 (Ne.symm hz.2)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with z hz
  obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope φ hz.1 (hcont.mono Icc_subset_Ici_self)
    fun x hx ↦ (hR x hx.1).differentiableAt.differentiableWithinAt
  rw [slope_def_field, ← hsl, (hR ξ hξ.1).deriv]
  refine hδ_lim hξ.1.le ?_
  rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]; linarith [hz.2, hξ.2]

private lemma isSturmLiouvilleSolOn_deriv_front_left {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {u₂ α β c : ℝ} {u : ℝ → ℝ} (hu : IsWindSwitchFront f u₂ α β c u) :
    ODE.IsSturmLiouvilleSolOn (slWeight α β c) (slPotential f α β c 0 u)
      (deriv u) (fun t ↦ slWeight α β c t *
        if t = 0 then -(c - α) * deriv u 0 - f (u 0) else deriv (deriv u) t) (Iic 0) := by
  let ψ₁ : ℝ → ℝ := fun t ↦ slWeight α β c t *
    if t = 0 then -(c - α) * deriv u 0 - f (u 0) else deriv (deriv u) t
  have hcont_ψ₁ : ContinuousOn ψ₁ (Iic 0) := by
    intro s hs; rcases eq_or_lt_of_le hs with rfl | hs_neg
    · rw [Metric.continuousWithinAt_iff]; intro ε hε
      have h0 : ψ₁ 0 = 1 * (-(c - α) * deriv u 0 - f (u 0)) := by
        dsimp [ψ₁]; rw [slWeight_of_nonpos α β c le_rfl]; simp
      have hlim : Tendsto (fun r ↦ slWeight α β c r * (-(c - α) * deriv u r - f (u r)))
          (𝓝[Iic 0] 0) (𝓝 (ψ₁ 0)) := by
        rw [h0]
        exact Tendsto.mul
          (((continuous_slWeight α β c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq
            (by rw [slWeight_of_nonpos α β c le_rfl]; simp))
          (((tendsto_const_nhds (x := -(c - α))).mul
            (hu.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).sub
            ((hf.continuous.comp hu.1.continuous).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds))
      obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
      refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hr with rfl | hr_neg
      · simpa using hε
      · have heq : ψ₁ r = slWeight α β c r * (-(c - α) * deriv u r - f (u r)) := by
          dsimp [ψ₁]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr_neg.ne,
            deriv_front_eq_on_Iio hu hr_neg]
        rw [heq]; exact hδ_lim hr hdist
    · have hev : ψ₁ =ᶠ[𝓝[Iic 0] s] fun r ↦ slWeight α β c r * deriv (deriv u) r :=
        eventually_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hs_neg)) fun r hr ↦ by
          dsimp [ψ₁]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr.ne]
      have hd_s : ContinuousAt (fun r ↦ slWeight α β c r * deriv (deriv u) r) s :=
        ((continuous_slWeight α β c).continuousAt).mul
          (deriv_front_hasDerivAt_left hf hu hs_neg).continuousAt
      exact hd_s.continuousWithinAt.congr_of_eventuallyEq hev (by
        dsimp [ψ₁]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs_neg.ne])
  have hL_d : ∀ s < (0 : ℝ), HasDerivAt ψ₁ (-(slPotential f α β c 0 u s * deriv u s)) s :=
    fun s hs ↦ by
      have hd_s : HasDerivAt (fun r ↦ slWeight α β c r * deriv (deriv u) r)
          (-(slPotential f α β c 0 u s * deriv u s)) s :=
        ((hasDerivAt_slWeight_left α β c hs).mul
          (deriv_front_hasDerivAt_left hf hu hs)).congr_deriv (by
            dsimp [slPotential]; ring)
      exact hd_s.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hs) fun r hr ↦ by
        dsimp [ψ₁]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr.ne])
  rw [ODE.isSturmLiouvilleSolOn_iff]; intro t ht
  refine ⟨slWeight_pos α β c t, ?_, ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | ht_neg
    · simpa [ψ₁, slWeight_of_nonpos α β c le_rfl] using
        hasDerivWithinAt_deriv_Iic_zero hf.continuous hu
    · have hmul : ψ₁ t / slWeight α β c t = deriv (deriv u) t := by
        dsimp [ψ₁]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_neg.ne,
          mul_div_cancel_left₀ _ (slWeight_pos α β c t).ne']
      rw [hmul, deriv_front_eq_on_Iio hu ht_neg]
      exact (hu.2.2.1 t ht_neg).2.hasDerivWithinAt
  · rcases eq_or_lt_of_le ht with rfl | ht_neg
    · exact hasDerivWithinAt_Iic_zero_of_sides hcont_ψ₁
        ((continuous_slPotential hf hu.1.continuous α β c 0).mul hu.2.1).neg.continuousOn hL_d
    · exact (hL_d t ht_neg).hasDerivWithinAt

private lemma isSturmLiouvilleSolOn_deriv_front_right {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {u₂ α β c : ℝ} {u : ℝ → ℝ} (hu : IsWindSwitchFront f u₂ α β c u) :
    ODE.IsSturmLiouvilleSolOn (slWeight α β c) (slPotential f α β c 0 u)
      (deriv u) (fun t ↦ slWeight α β c t *
        if t = 0 then -(c - β) * deriv u 0 - f (u 0) else deriv (deriv u) t) (Ici 0) := by
  let ψ₁ : ℝ → ℝ := fun t ↦ slWeight α β c t *
    if t = 0 then -(c - β) * deriv u 0 - f (u 0) else deriv (deriv u) t
  have hcont_ψ₁ : ContinuousOn ψ₁ (Ici 0) := by
    intro s hs; rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [Metric.continuousWithinAt_iff]; intro ε hε
      have h0 : ψ₁ 0 = 1 * (-(c - β) * deriv u 0 - f (u 0)) := by
        dsimp [ψ₁]; rw [slWeight_of_nonpos α β c le_rfl]; simp
      have hlim : Tendsto (fun r ↦ slWeight α β c r * (-(c - β) * deriv u r - f (u r)))
          (𝓝[Ici 0] 0) (𝓝 (ψ₁ 0)) := by
        rw [h0]
        exact Tendsto.mul
          (((continuous_slWeight α β c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq
            (by rw [slWeight_of_nonpos α β c le_rfl]; simp))
          (((tendsto_const_nhds (x := -(c - β))).mul
            (hu.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).sub
            ((hf.continuous.comp hu.1.continuous).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds))
      obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
      refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simpa using hε
      · have heq : ψ₁ r = slWeight α β c r * (-(c - β) * deriv u r - f (u r)) := by
          dsimp [ψ₁]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr_pos.ne',
            deriv_front_eq_on_Ioi hu hr_pos]
        rw [heq]; exact hδ_lim hr hdist
    · have hev : ψ₁ =ᶠ[𝓝[Ici 0] s] fun r ↦ slWeight α β c r * deriv (deriv u) r :=
        eventually_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hs_pos)) fun r hr ↦ by
          dsimp [ψ₁]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr.ne']
      have hd_s : ContinuousAt (fun r ↦ slWeight α β c r * deriv (deriv u) r) s :=
        ((continuous_slWeight α β c).continuousAt).mul
          (deriv_front_hasDerivAt_right hf hu hs_pos).continuousAt
      exact hd_s.continuousWithinAt.congr_of_eventuallyEq hev (by
        dsimp [ψ₁]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs_pos.ne'])
  have hR_d : ∀ s > (0 : ℝ), HasDerivAt ψ₁ (-(slPotential f α β c 0 u s * deriv u s)) s :=
    fun s hs ↦ by
      have hd_s : HasDerivAt (fun r ↦ slWeight α β c r * deriv (deriv u) r)
          (-(slPotential f α β c 0 u s * deriv u s)) s :=
        ((hasDerivAt_slWeight_right α β c hs).mul
          (deriv_front_hasDerivAt_right hf hu hs)).congr_deriv (by
            dsimp [slPotential]; ring)
      exact hd_s.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hs) fun r hr ↦ by
        dsimp [ψ₁]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr.ne'])
  rw [ODE.isSturmLiouvilleSolOn_iff]; intro t ht
  refine ⟨slWeight_pos α β c t, ?_, ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa [ψ₁, slWeight_of_nonpos α β c le_rfl] using
        hasDerivWithinAt_deriv_Ici_zero hf.continuous hu
    · have hmul : ψ₁ t / slWeight α β c t = deriv (deriv u) t := by
        dsimp [ψ₁]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_pos.ne',
          mul_div_cancel_left₀ _ (slWeight_pos α β c t).ne']
      rw [hmul, deriv_front_eq_on_Ioi hu ht_pos]
      exact (hu.2.2.2.1 t ht_pos).2.hasDerivWithinAt
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hasDerivWithinAt_Ici_zero_of_sides hcont_ψ₁
        ((continuous_slPotential hf hu.1.continuous α β c 0).mul hu.2.1).neg.continuousOn hR_d
    · exact (hR_d t ht_pos).hasDerivWithinAt

/-- Zero-eigenvalue comparison solution `φ₀` initialized at `(u'(0), u''(0⁻))`. -/
def phiZero (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  slSol f α β c u 0 (deriv u 0) (-(c - α) * deriv u 0 - f (u 0)) z

theorem phiZero_def (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) :
    phiZero f α β c u =
      slSol f α β c u 0 (deriv u 0) (-(c - α) * deriv u 0 - f (u 0)) := rfl

@[simp, grind =]
theorem phiZero_apply (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (z : ℝ) :
    phiZero f α β c u z =
      slSol f α β c u 0 (deriv u 0) (-(c - α) * deriv u 0 - f (u 0)) z := rfl

/-- On `(-∞, 0]`, `phiZero` coincides identically with `deriv u`. -/
theorem phiZero_eq_deriv_of_nonpos {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {u₂ α β c : ℝ} {u : ℝ → ℝ} (hu : IsWindSwitchFront f u₂ α β c u)
    {z : ℝ} (hz : z ≤ 0) :
    phiZero f α β c u z = deriv u z :=
  (ODE.eq_on_Icc_of_isSturmLiouvilleSolOn (continuous_slWeight α β c).continuousOn
    (continuous_slPotential hf hu.1.continuous α β c 0).continuousOn
    ((isSturmLiouvilleSolOn_slSol hf hu.1.continuous α β c 0 (deriv u 0)
      (-(c - α) * deriv u 0 - f (u 0))).mono (subset_univ _))
    ((isSturmLiouvilleSolOn_deriv_front_left hf hu).mono Icc_subset_Iic_self)
    ⟨hz, le_rfl⟩ (slSol_zero f α β c u 0 (deriv u 0) (-(c - α) * deriv u 0 - f (u 0)))
    (by simp)
    z ⟨le_rfl, hz⟩).1

/-- Constant quasi-Wronskian identity on `[0, ∞)` between `u'` and `phiZero`. -/
theorem phiZero_wronskian_right {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {u₂ α β c : ℝ} {u : ℝ → ℝ} (hu : IsWindSwitchFront f u₂ α β c u)
    {z : ℝ} (hz : 0 ≤ z) :
    slWeight α β c z * (deriv u z * deriv (phiZero f α β c u) z -
      (if z = 0 then -(c - β) * deriv u 0 - f (u 0) else deriv (deriv u) z) *
        phiZero f α β c u z) = (α - β) * (deriv u 0) ^ 2 := by
  have hW := (isSturmLiouvilleSolOn_deriv_front_right hf hu).scalarWronskian_eq
    ((isSturmLiouvilleSolOn_slSol hf hu.1.continuous α β c 0 (deriv u 0)
      (-(c - α) * deriv u 0 - f (u 0))).mono (subset_univ _))
    ordConnected_Ici (le_rfl : (0 : ℝ) ∈ Ici 0) hz
  have hq_eq : ∀ t : ℝ, slQuasi f α β c u 0 (deriv u 0) (-(c - α) * deriv u 0 - f (u 0)) t =
      slWeight α β c t * deriv (phiZero f α β c u) t :=
    (isLinearizedEigenSol_slSol hf hu.1.continuous α β c 0 (deriv u 0)
      (-(c - α) * deriv u 0 - f (u 0))).2
  rw [TauCeti.scalarWronskian_apply, TauCeti.scalarWronskian_apply, hq_eq z] at hW
  simp only [↓reduceIte] at hW
  have h0 : deriv u 0 *
      slQuasi f α β c u 0 (deriv u 0) (-(c - α) * deriv u 0 - f (u 0)) 0 -
      slWeight α β c 0 * (-(c - β) * deriv u 0 - f (u 0)) * phiZero f α β c u 0 =
      (α - β) * (deriv u 0) ^ 2 := by
    rw [slQuasi_zero, slWeight_of_nonpos α β c le_rfl]
    change deriv u 0 * (-(c - α) * deriv u 0 - f (u 0)) -
      Real.exp ((c - α) * 0) * (-(c - β) * deriv u 0 - f (u 0)) *
        slSol f α β c u 0 (deriv u 0) (-(c - α) * deriv u 0 - f (u 0)) 0 = _
    rw [slSol_zero]; simp; ring
  calc slWeight α β c z * (deriv u z * deriv (phiZero f α β c u) z -
        (if z = 0 then -(c - β) * deriv u 0 - f (u 0) else deriv (deriv u) z) *
          phiZero f α β c u z)
      = deriv u z * (slWeight α β c z * deriv (phiZero f α β c u) z) -
          slWeight α β c z *
            (if z = 0 then -(c - β) * deriv u 0 - f (u 0) else deriv (deriv u) z) *
            phiZero f α β c u z := by ring
    _ = _ := hW.trans h0

/-- Derivative of `phiZero / deriv u` on `(0, ∞)`. -/
theorem phiZero_quot_hasDerivAt_right {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {u₂ α β c : ℝ} {u : ℝ → ℝ} (hu : IsWindSwitchFront f u₂ α β c u) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t ↦ phiZero f α β c u t / deriv u t)
      (((α - β) * (deriv u 0) ^ 2) / (slWeight α β c z * (deriv u z) ^ 2)) z := by
  have hφ_sol := (isLinearizedEigenSol_slSol hf hu.1.continuous α β c 0 (deriv u 0)
    (-(c - α) * deriv u 0 - f (u 0))).1
  have hd_φ := (hφ_sol.1 z).hasDerivAt
  have hd_ψ : HasDerivAt (deriv u) (deriv (deriv u) z) z := by
    rw [deriv_front_eq_on_Ioi hu hz]; exact (hu.2.2.2.1 z hz).2
  refine (hd_φ.div hd_ψ (hu.2.2.2.2.2.1 z).ne').congr_deriv ?_
  have hW := phiZero_wronskian_right hf hu hz.le
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz.ne'] at hW
  have hw_ne := (slWeight_pos α β c z).ne'
  have hψ_ne := (hu.2.2.2.2.2.1 z).ne'
  calc (deriv (phiZero f α β c u) z * deriv u z - phiZero f α β c u z * deriv (deriv u) z) /
        deriv u z ^ 2
      = (slWeight α β c z * (deriv u z * deriv (phiZero f α β c u) z -
          deriv (deriv u) z * phiZero f α β c u z)) /
          (slWeight α β c z * deriv u z ^ 2) := by field_simp [hw_ne, hψ_ne]
    _ = ((α - β) * deriv u 0 ^ 2) / (slWeight α β c z * deriv u z ^ 2) := by rw [hW]

/-- For Type 1 fronts (`β < α`), `phiZero` is strictly positive on `ℝ` and tends to `+∞` at `+∞`. -/
theorem phiZero_pos_and_tendsto_atTop_of_type1 {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hαβ : β < α)
    (hu : IsWindSwitchFront f u₂ α β c u) :
    (∀ z : ℝ, 0 < phiZero f α β c u z) ∧ Tendsto (phiZero f α β c u) atTop atTop := by
  let φ := phiZero f α β c u
  let ψ := deriv u
  have hφ_sol := (isLinearizedEigenSol_slSol hf.2.2.1 hu.1.continuous α β c 0 (ψ 0)
    (-(c - α) * ψ 0 - f (u 0))).1
  have hW₀_pos : 0 < (α - β) * (ψ 0) ^ 2 :=
    mul_pos (sub_pos.mpr hαβ) (sq_pos_of_pos (hu.2.2.2.2.2.1 0))
  have hq_mono : MonotoneOn (fun t ↦ φ t / ψ t) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (hφ_sol.1.continuous.continuousOn.div hu.2.1.continuousOn
        fun z _ ↦ (hu.2.2.2.2.2.1 z).ne')
      (fun z hz ↦ by
        rw [interior_Ici] at hz
        exact (phiZero_quot_hasDerivAt_right hf.2.2.1 hu hz).differentiableAt
          |>.differentiableWithinAt)
      (fun z hz ↦ by
        rw [interior_Ici] at hz; rw [(phiZero_quot_hasDerivAt_right hf.2.2.1 hu hz).deriv]
        exact div_nonneg hW₀_pos.le
          (mul_nonneg (slWeight_pos α β c z).le (sq_nonneg _)))
  have hφ_pos : ∀ z : ℝ, 0 < φ z := fun z ↦ by
    rcases le_or_gt z 0 with hle | hgt
    · change 0 < phiZero f α β c u z
      rw [phiZero_eq_deriv_of_nonpos hf.2.2.1 hu hle]; exact hu.2.2.2.2.2.1 z
    · have h0 : φ 0 / ψ 0 = 1 := by
        change phiZero f α β c u 0 / deriv u 0 = 1
        rw [phiZero_eq_deriv_of_nonpos hf.2.2.1 hu le_rfl,
          div_self (hu.2.2.2.2.2.1 0).ne']
      have hge := hq_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hgt.le hgt.le
      dsimp only at hge
      rw [h0, one_le_div (hu.2.2.2.2.2.1 z)] at hge
      exact (hu.2.2.2.2.2.1 z).trans_le hge
  refine ⟨hφ_pos, ?_⟩
  obtain ⟨T₁, C₁, C₂, lam, Lam, κ, hT₁_ge, hC₁, hC₂, hκ, hlam_eq, hgap, hψ_up, hψ_lo⟩ :=
    exists_exp_decay_deriv_front_atTop hf hu
  have hT₁_pos : 0 < T₁ := by linarith
  let W₀ : ℝ := (α - β) * (ψ 0) ^ 2
  have hq_lower : ∀ z ≥ T₁,
      (W₀ / (2 * κ * C₁ ^ 2)) * (Real.exp (2 * κ * z) - Real.exp (2 * κ * T₁)) ≤
        φ z / ψ z := fun z hz ↦ by
    have hcont_rhs : ContinuousOn (fun t ↦ W₀ / (slWeight α β c t * (ψ t) ^ 2)) (Icc T₁ z) :=
      continuousOn_const.div
        ((continuous_slWeight α β c).continuousOn.mul (hu.2.1.continuousOn.pow 2))
        fun t _ ↦ mul_ne_zero (slWeight_pos α β c t).ne'
          (pow_ne_zero 2 (hu.2.2.2.2.2.1 t).ne')
    have hint_q : ∫ t in T₁..z, W₀ / (slWeight α β c t * (ψ t) ^ 2) =
        φ z / ψ z - φ T₁ / ψ T₁ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ phiZero_quot_hasDerivAt_right hf.2.2.1 hu
          (hT₁_pos.trans_le (uIcc_of_le hz ▸ ht).1))
        (hcont_rhs.intervalIntegrable_of_Icc (μ := volume) hz)
    have hint_exp : ∫ t in T₁..z, (W₀ / C₁ ^ 2) * Real.exp (2 * κ * t) =
        (W₀ / (2 * κ * C₁ ^ 2)) * (Real.exp (2 * κ * z) - Real.exp (2 * κ * T₁)) := by
      have hd_e : ∀ t ∈ uIcc T₁ z,
          HasDerivAt (fun r ↦ (W₀ / (2 * κ * C₁ ^ 2)) * Real.exp (2 * κ * r))
            ((W₀ / C₁ ^ 2) * Real.exp (2 * κ * t)) t := fun t _ ↦ by
        refine (((Real.hasDerivAt_exp (2 * κ * t)).comp t
          ((hasDerivAt_id t).const_mul (2 * κ))).const_mul (W₀ / (2 * κ * C₁ ^ 2))).congr_deriv ?_
        field_simp [hκ.ne', hC₁.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_e
        (Continuous.intervalIntegrable (by fun_prop) T₁ z)]; ring
    have hle_int := intervalIntegral.integral_mono_on
      (f := fun t ↦ (W₀ / C₁ ^ 2) * Real.exp (2 * κ * t))
      (g := fun t ↦ W₀ / (slWeight α β c t * (ψ t) ^ 2))
      hz (Continuous.intervalIntegrable (by fun_prop) T₁ z)
      (hcont_rhs.intervalIntegrable_of_Icc (μ := volume) hz)
      fun t ht ↦ by
        have ht_pos : 0 < t := hT₁_pos.trans_le ht.1
        rw [slWeight_of_pos α β c ht_pos]
        have hden : Real.exp ((c - β) * t) * (ψ t) ^ 2 ≤ C₁ ^ 2 * Real.exp (-2 * κ * t) := by
          calc Real.exp ((c - β) * t) * (ψ t) ^ 2
              ≤ Real.exp ((c - β) * t) * (C₁ * Real.exp (lam * t)) ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (hu.2.2.2.2.2.1 t).le (hψ_up t ht.1) 2)
                  (Real.exp_pos _).le
            _ = C₁ ^ 2 * Real.exp (((c - β) + 2 * lam) * t) := by
                rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
                push_cast; ring_nf
            _ = C₁ ^ 2 * Real.exp (-2 * κ * t) := by rw [hlam_eq]
        have hpos_den : 0 < Real.exp ((c - β) * t) * (ψ t) ^ 2 :=
          mul_pos (Real.exp_pos _) (sq_pos_of_pos (hu.2.2.2.2.2.1 t))
        calc (W₀ / C₁ ^ 2) * Real.exp (2 * κ * t)
            = W₀ / (C₁ ^ 2 * Real.exp (-2 * κ * t)) := by
              rw [div_mul_eq_mul_div,
                div_eq_div_iff (pow_ne_zero 2 hC₁.ne')
                  (mul_ne_zero (pow_ne_zero 2 hC₁.ne') (Real.exp_pos _).ne'),
                mul_assoc, mul_left_comm (Real.exp (2 * κ * t)), ← Real.exp_add]
              simp
          _ ≤ W₀ / (Real.exp ((c - β) * t) * (ψ t) ^ 2) :=
              div_le_div_of_nonneg_left hW₀_pos.le hpos_den hden
    rw [hint_exp, hint_q] at hle_int
    have hq_T₁ : 0 ≤ φ T₁ / ψ T₁ := div_nonneg (hφ_pos T₁).le (hu.2.2.2.2.2.1 T₁).le
    linarith
  let A : ℝ := W₀ / (2 * κ * C₁ ^ 2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hφ_lower : ∀ z ≥ T₁,
      C₂ * A * (Real.exp ((2 * κ + Lam) * z) -
        Real.exp (2 * κ * T₁) * Real.exp (Lam * z)) ≤ φ z := fun z hz ↦ by
    have h1 := (le_div_iff₀ (hu.2.2.2.2.2.1 z)).mp (hq_lower z hz)
    have h2 : A * (Real.exp (2 * κ * z) - Real.exp (2 * κ * T₁)) * (C₂ * Real.exp (Lam * z)) ≤
        A * (Real.exp (2 * κ * z) - Real.exp (2 * κ * T₁)) * ψ z := by
      refine mul_le_mul_of_nonneg_left (hψ_lo z hz) ?_
      exact mul_nonneg hA.le (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hz (by linarith))))
    calc C₂ * A * (Real.exp ((2 * κ + Lam) * z) -
          Real.exp (2 * κ * T₁) * Real.exp (Lam * z))
        = A * (Real.exp (2 * κ * z) - Real.exp (2 * κ * T₁)) * (C₂ * Real.exp (Lam * z)) := by
          rw [add_mul, Real.exp_add]; ring
      _ ≤ φ z := h2.trans h1
  have hLam_neg : Lam < 0 := by
    by_contra hnn; push Not at hnn
    have hev : ∀ᶠ z in atTop, C₂ ≤ deriv u z :=
      (eventually_ge_atTop T₁).mono fun z hz ↦ by
        have h1 : C₂ * 1 ≤ C₂ * Real.exp (Lam * z) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hnn (by linarith))) hC₂.le
        linarith [hψ_lo z hz]
    linarith [ge_of_tendsto hu.2.2.2.2.2.2.2.2.2 hev]
  have hlim_rhs : Tendsto (fun z ↦ C₂ * A * (Real.exp ((2 * κ + Lam) * z) -
      Real.exp (2 * κ * T₁) * Real.exp (Lam * z))) atTop atTop := by
    have h2κLam : Tendsto (fun z ↦ Real.exp ((2 * κ + Lam) * z)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hgap)
    have hLam_lim :
        Tendsto (fun z ↦ -(Real.exp (2 * κ * T₁) * Real.exp (Lam * z))) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg hLam_neg)).const_mul (Real.exp (2 * κ * T₁))).neg
    simpa [sub_eq_add_neg] using (h2κLam.atTop_add hLam_lim).const_mul_atTop (mul_pos hC₂ hA)
  exact tendsto_atTop_mono' atTop ((eventually_ge_atTop T₁).mono hφ_lower) hlim_rhs

/-- Scalar multiplication of `IsLinearizedEigenSol` by `k : ℝ`. -/
theorem IsLinearizedEigenSol.const_mul {f : ℝ → ℝ} {α β c ω : ℝ} {u p : ℝ → ℝ}
    (hp : IsLinearizedEigenSol f α β c ω u p) (k : ℝ) :
    IsLinearizedEigenSol f α β c ω u (fun z ↦ k * p z) := by
  have hd : deriv (fun z ↦ k * p z) = fun z ↦ k * deriv p z :=
    funext fun z ↦ deriv_const_mul _ (hp.1 z)
  refine ⟨fun z ↦ (hp.1 z).const_mul k, by rw [hd]; exact continuous_const.mul hp.2.1, ?_, ?_⟩
  · intro z hz; rw [hd]
    exact ((hp.2.2.1 z hz).const_mul k).congr_deriv (by ring)
  · intro z hz; rw [hd]
    exact ((hp.2.2.2 z hz).const_mul k).congr_deriv (by ring)

/-- Derivative of the weighted Wronskian `slWeight * (φ₀ * q' - φ₀' * q)` equals
`ω * slWeight * φ₀ * q`. -/
theorem wronskian_phiZero_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {u₂ α β c ω : ℝ} {u q : ℝ → ℝ} (hu : IsWindSwitchFront f u₂ α β c u)
    (hq : IsLinearizedEigenSol f α β c ω u q) :
    ∀ z : ℝ, HasDerivAt
      (fun t ↦ slWeight α β c t * (phiZero f α β c u t * deriv q t -
        deriv (phiZero f α β c u) t * q t))
      (ω * slWeight α β c z * phiZero f α β c u z * q z) z := by
  have hφ_sol : IsLinearizedEigenSol f α β c 0 u (phiZero f α β c u) :=
    (isLinearizedEigenSol_slSol hf hu.1.continuous α β c 0 (deriv u 0)
      (-(c - α) * deriv u 0 - f (u 0))).1
  have hφ_sl := isSturmLiouvilleSolOn_of_isLinearizedEigenSol hf hu.1.continuous hφ_sol
  have hq_sl := isSturmLiouvilleSolOn_of_isLinearizedEigenSol hf hu.1.continuous hq
  have h1 : ∀ z ≠ (0 : ℝ), HasDerivAt
      (fun t ↦ slWeight α β c t * (phiZero f α β c u t * deriv q t -
        deriv (phiZero f α β c u) t * q t))
      (ω * slWeight α β c z * phiZero f α β c u z * q z) z := fun z _ ↦ by
    have hd_q1 : HasDerivAt (fun t ↦ slWeight α β c t * deriv q t)
        (-(slPotential f α β c ω u z * q z)) z := by
      simpa [hasDerivWithinAt_univ] using hq_sl.hasDerivWithinAt_right (mem_univ z)
    have hd_φ1 : HasDerivAt (fun t ↦ slWeight α β c t * deriv (phiZero f α β c u) t)
        (-(slPotential f α β c 0 u z * phiZero f α β c u z)) z := by
      simpa [hasDerivWithinAt_univ] using hφ_sl.hasDerivWithinAt_right (mem_univ z)
    have hrew : (fun t ↦ slWeight α β c t * (phiZero f α β c u t * deriv q t -
        deriv (phiZero f α β c u) t * q t)) =
        fun t ↦ phiZero f α β c u t * (slWeight α β c t * deriv q t) -
          (slWeight α β c t * deriv (phiZero f α β c u) t) * q t := funext fun t ↦ by ring
    rw [hrew]
    refine (((hφ_sol.1 z).hasDerivAt.mul hd_q1).sub
      (hd_φ1.mul (hq.1 z).hasDerivAt)).congr_deriv ?_
    dsimp [slPotential]; ring
  intro z; by_cases hz : z = 0
  · subst hz; exact hasDerivAt_zero_of_sides
      ((continuous_slWeight α β c).mul
        ((hφ_sol.1.continuous.mul hq.2.1).sub (hφ_sol.2.1.mul hq.1.continuous)))
      (((continuous_const.mul (continuous_slWeight α β c)).mul
        hφ_sol.1.continuous).mul hq.1.continuous)
      (fun t ht ↦ h1 t ht.ne) (fun t ht ↦ h1 t ht.ne')
  · exact h1 z hz

end FrontDecayAndComparison

end Papers.arxiv_2410_19824
