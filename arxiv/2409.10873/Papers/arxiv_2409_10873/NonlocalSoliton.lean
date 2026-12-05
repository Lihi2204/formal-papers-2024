module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingxuan Zhang, "Spectral localization
   estimates for abstract linear Schr\"odinger equations", arXiv:2409.10873,
   https://arxiv.org/abs/2409.10873. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10873.NonlocalApplications
public import TauCeti.MeasureTheory.Function.Lp.Translation

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Solitary-Wave Speed Bound (`corSoliton`) and Intended-Domain Non-Vacuity Witness

This module formalizes Corollary 4.2 (`corSoliton`) of Section 4.1—an a priori propagation-speed
bound `‖β‖ ≤ κ` for traveling-wave solutions `ψ_t(x) = U(x - t β)` to the nonlocal nonlinear
Schrödinger equation `(NLS)`—first for arbitrary densely defined self-adjoint Hamiltonians `H₀`
satisfying `(C2)` and resolvent-domain invariance (`corSoliton`), and then specialized to `p = 0`
Schur-bounded `nonlocalPMap` operators (`corSoliton_nonlocal`) and radial convolution kernels
(`corSoliton_radial`), along with a concrete joint non-vacuity witness
(`nonlocal_japaneseBracket_intendedDomain_witness`) instantiating `thmMain`, `corMVE`,
`locEstL2_sharp`, `tailEst_sharp`, and `strichartzTailEst_sharp` on a genuine nonzero state and
Japanese-bracket nonlocal Hamiltonian on `L²(ℝ^d)` for Jingxuan Zhang, *"Spectral localization
estimates for abstract linear Schrödinger equations"*, `arXiv:2409.10873v1`, in Lean with standard
axioms. (Singular kernels with `b ∈ [d, d + 1)` failing `p = 0` Schur integrability are excluded
from `nonlocalPMap` and covered only via the abstract theorem `corSoliton`.)

## Main declarations

* **Nonlocal NLS traveling-wave potential & continuity:**
  `nlsFreezePotential`, `coeFn_nlsFreezePotential`, `im_nlsFreezePotential`,
  `norm_nlsFreezePotential`, `continuous_mulOp_translateLp`.
* **Solitary-wave propagation speed bound (Section 4.1, Corollary 4.2):**
  `corSoliton`, `corSoliton_nonlocal`, `corSoliton_radial`.
* **Joint intended-domain non-vacuity witness:**
  `nonlocal_japaneseBracket_intendedDomain_witness`.

## Source correspondence

* Section 4, Eq. `(NLS)` (`MVENonLoc7.tex`, lines 1574–1582).
* Section 4.1, Corollary 4.2 (`corSoliton`, Eq. `(1.30)`–`(130)`, lines 1676–1719) and
  Figure `fig:U` (lines 1689–1717).
* Section 4, Japanese-bracket convolution kernel `J(x) = (1 + |x|²)^{-a/2}` (`a > d + n + 1`,
  line 1541).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10873

open Complex Filter Function MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal NNReal ContDiff BigOperators Interval

/-! ### 1. Traveling-Wave Nonlinearity Potential and Strong Continuity on `L²` -/

section SolitonHelpers

private lemma norm_sq_lp_eq_integral_sol {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖(u : α → ℂ) x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
    _ = ∫ x, ⟪(u : α → ℂ) x, (u : α → ℂ) x⟫_ℂ ∂μ := L2.inner_def u u
    _ = ∫ x, ((‖(u : α → ℂ) x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        congr 1; ext x; simp [inner_self_eq_norm_sq_to_K]

private lemma ae_norm_sq_le_of_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : Lp ℂ 2 μ} (hu : MemLp (u : α → ℂ) ∞ μ) :
    ∀ᵐ x ∂μ, ‖(u : α → ℂ) x‖ ^ 2 ≤ ‖hu.toLp (u : α → ℂ)‖ ^ 2 := by
  have _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  filter_upwards [Lp.ae_norm_le_norm_top (hu.toLp (u : α → ℂ)), hu.coeFn_toLp] with x hx hcoe
  rw [hcoe] at hx
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

private lemma memLp_nlsNonlin {d : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hU_inf : MemLp (U : EuclideanSpace ℝ (Fin d) → ℂ) ∞ volume) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ((f (‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) :
      ℝ) : ℂ)) ∞ volume := by
  let g : ℝ → ℝ := fun r ↦ f (max r 0)
  have hg_cont : Continuous g :=
    continuousOn_univ.mp <|
      hf.comp (continuous_id.max continuous_const).continuousOn fun r _ ↦ le_max_right r 0
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ((f (‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) :
        ℝ) : ℂ)) volume := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ((f (‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) : ℝ) : ℂ)) =
        fun x ↦ ((g (‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) : ℝ) : ℂ) := by
      ext x; simp [g]
    rw [hfun]
    exact (Complex.continuous_ofReal.comp hg_cont).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable U).norm.pow 2)
  set M₀ : ℝ := ‖hU_inf.toLp (U : EuclideanSpace ℝ (Fin d) → ℂ)‖ ^ 2
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (hg_cont.abs.continuousOn (s := Set.Icc 0 M₀))
  refine memLp_top_of_bound hmeas C ?_
  filter_upwards [ae_norm_sq_le_of_memLp_top hU_inf] with x hx
  have hmem : ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∈ Set.Icc 0 M₀ :=
    ⟨sq_nonneg _, hx⟩
  have hle : |g (‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2)| ≤ C :=
    hC ⟨_, hmem, rfl⟩
  simpa [g, max_eq_left (sq_nonneg _), Complex.norm_real] using hle

/-- Essentially bounded symbol `x ↦ f(‖U(x)‖²)` in `L∞(ℝ^d)` for `U ∈ L² ∩ L^∞`. -/
def nlsNonlinSymbol {d : ℕ} (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ici 0))
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hU_inf : MemLp (U : EuclideanSpace ℝ (Fin d) → ℂ) ∞ volume) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_nlsNonlin hf U hU_inf).toLp _

theorem coeFn_nlsNonlinSymbol {d : ℕ} (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ici 0))
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hU_inf : MemLp (U : EuclideanSpace ℝ (Fin d) → ℂ) ∞ volume) :
    (nlsNonlinSymbol f hf U hU_inf : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x ↦ ((f (‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) : ℝ) : ℂ) :=
  (memLp_nlsNonlin hf U hU_inf).coeFn_toLp

/-- Frozen time-dependent `L∞(ℝ^d)` nonlinearity symbol `x ↦ f(‖U(x - τ β)‖²)` for a
traveling-wave profile `U ∈ L² ∩ L^∞`. -/
@[expose] def nlsFreezePotential {d : ℕ} (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ici 0))
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hU_inf : MemLp (U : EuclideanSpace ℝ (Fin d) → ℂ) ∞ volume)
    (β : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  have _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  Measure.translateLp volume ∞ (-(τ • β)) (nlsNonlinSymbol f hf U hU_inf)

theorem nlsFreezePotential_def {d : ℕ} (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ici 0))
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hU_inf : MemLp (U : EuclideanSpace ℝ (Fin d) → ℂ) ∞ volume)
    (β : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    have _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
    nlsFreezePotential f hf U hU_inf β τ =
      Measure.translateLp volume ∞ (-(τ • β)) (nlsNonlinSymbol f hf U hU_inf) := rfl

/-- Pointwise almost-everywhere identification `nlsFreezePotential ... τ = f(‖ψ_τ‖²)`. -/
theorem coeFn_nlsFreezePotential {d : ℕ} (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ici 0))
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hU_inf : MemLp (U : EuclideanSpace ℝ (Fin d) → ℂ) ∞ volume)
    (β : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    (nlsFreezePotential f hf U hU_inf β τ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x ↦ ((f (‖(Measure.translateLp volume 2 (-(τ • β)) U :
        EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) : ℝ) : ℂ) := by
  have _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  have htr : (nlsNonlinSymbol f hf U hU_inf : EuclideanSpace ℝ (Fin d) → ℂ) ∘ (· + -(τ • β)) =ᵐ[
      volume]
      fun x ↦ ((f (‖(U : EuclideanSpace ℝ (Fin d) → ℂ) (x + -(τ • β))‖ ^ 2) : ℝ) : ℂ) :=
    (measurePreserving_add_right volume (-(τ • β))).quasiMeasurePreserving.ae_eq_comp
      (coeFn_nlsNonlinSymbol f hf U hU_inf)
  filter_upwards [Measure.coeFn_translateLp (-(τ • β)) (nlsNonlinSymbol f hf U hU_inf), htr,
    Measure.coeFn_translateLp (-(τ • β)) U] with x hx1 hx2 hx3
  dsimp only [nlsFreezePotential]
  rw [hx1, hx2, hx3]
  rfl

/-- `nlsFreezePotential` is real-valued almost everywhere. -/
theorem im_nlsFreezePotential {d : ℕ} (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ici 0))
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hU_inf : MemLp (U : EuclideanSpace ℝ (Fin d) → ℂ) ∞ volume)
    (β : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      (nlsFreezePotential f hf U hU_inf β τ x).im = 0 := by
  filter_upwards [coeFn_nlsFreezePotential f hf U hU_inf β τ] with x hx
  rw [hx, Complex.ofReal_im]

/-- Uniform `L∞` norm preservation for translated frozen potentials `nlsFreezePotential`. -/
theorem norm_nlsFreezePotential {d : ℕ} (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ici 0))
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hU_inf : MemLp (U : EuclideanSpace ℝ (Fin d) → ℂ) ∞ volume)
    (β : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    ‖nlsFreezePotential f hf U hU_inf β τ‖ = ‖nlsNonlinSymbol f hf U hU_inf‖ := by
  rw [nlsFreezePotential_def]
  exact LinearIsometryEquiv.norm_map _ _

private lemma mulOp_translateLp_eq {d : ℕ}
    (a : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (h : EuclideanSpace ℝ (Fin d))
    (z : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    have _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
    Lp.mulOp (E := ℂ) (p := 2) (Measure.translateLp volume ∞ h a) z =
      Measure.translateLp volume 2 h
        (Lp.mulOp (E := ℂ) (p := 2) a (Measure.translateLp volume 2 (-h) z)) := by
  have _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  refine Lp.ext ?_
  have hcomp : (Lp.mulOp (E := ℂ) (p := 2) a (Measure.translateLp volume 2 (-h) z) :
        EuclideanSpace ℝ (Fin d) → ℂ) ∘ (· + h) =ᵐ[volume]
      fun x ↦ (a (x + h)) • ((Measure.translateLp volume 2 (-h) z :
        EuclideanSpace ℝ (Fin d) → ℂ) (x + h)) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_mulOp (E := ℂ) (p := 2) a (Measure.translateLp volume 2 (-h) z))
  have hzcomp : (Measure.translateLp volume 2 (-h) z :
        EuclideanSpace ℝ (Fin d) → ℂ) ∘ (· + h) =ᵐ[volume]
      fun x ↦ (z : EuclideanSpace ℝ (Fin d) → ℂ) ((x + h) + (-h)) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
      (Measure.coeFn_translateLp (-h) z)
  filter_upwards [Lp.coeFn_mulOp (E := ℂ) (p := 2) (Measure.translateLp volume ∞ h a) z,
    Measure.coeFn_translateLp h a,
    Measure.coeFn_translateLp h
      (Lp.mulOp (E := ℂ) (p := 2) a (Measure.translateLp volume 2 (-h) z)),
    hcomp, hzcomp] with x hmul ha htr hc hzc
  change _ = _ at hc hzc
  simp only [Function.comp_apply, add_neg_cancel_right] at hc hzc
  rw [hmul, ha, htr]
  change (a : EuclideanSpace ℝ (Fin d) → ℂ) (x + h) • (z : EuclideanSpace ℝ (Fin d) → ℂ) x =
    (Lp.mulOp (E := ℂ) (p := 2) a (Measure.translateLp volume 2 (-h) z) :
      EuclideanSpace ℝ (Fin d) → ℂ) (x + h)
  rw [hc, hzc]

/-- Strong continuity `τ ↦ Lp.mulOp (translateLp ∞ (-(τ • β)) a) z` on `L²(ℝ^d)`. -/
theorem continuous_mulOp_translateLp {d : ℕ}
    (a : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (β : EuclideanSpace ℝ (Fin d))
    (z : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    have _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
    Continuous fun τ : ℝ ↦
      Lp.mulOp (E := ℂ) (p := 2) (Measure.translateLp volume ∞ (-(τ • β)) a) z := by
  have _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  rw [continuous_iff_continuousAt]
  intro τ₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set z₀ := Measure.translateLp volume 2 (τ₀ • β) z
  set w₀ := Lp.mulOp (E := ℂ) (p := 2) a z₀
  have hz_cont : Continuous fun τ : ℝ ↦ Measure.translateLp volume 2 (τ • β) z :=
    (Measure.continuous_translateLp (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) z).comp
      (continuous_id.smul continuous_const)
  have hw_cont : Continuous fun τ : ℝ ↦ Measure.translateLp volume 2 (-(τ • β)) w₀ :=
    (Measure.continuous_translateLp (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) w₀).comp
      ((continuous_id.smul continuous_const).neg)
  have ht1 : Tendsto (fun τ : ℝ ↦ ‖a‖ * ‖Measure.translateLp volume 2 (τ • β) z - z₀‖)
      (𝓝 τ₀) (𝓝 0) := by
    have h : Tendsto (fun τ : ℝ ↦ ‖Measure.translateLp volume 2 (τ • β) z - z₀‖)
        (𝓝 τ₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hz_cont.tendsto τ₀)
    simpa using h.const_mul ‖a‖
  have ht2 : Tendsto (fun τ : ℝ ↦
      ‖Measure.translateLp volume 2 (-(τ • β)) w₀ -
        Measure.translateLp volume 2 (-(τ₀ • β)) w₀‖) (𝓝 τ₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hw_cont.tendsto τ₀)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_) (by simpa using ht1.add ht2)
  rw [mulOp_translateLp_eq, mulOp_translateLp_eq, neg_neg, neg_neg]
  calc ‖Measure.translateLp volume 2 (-(τ • β))
          (Lp.mulOp (E := ℂ) (p := 2) a (Measure.translateLp volume 2 (τ • β) z)) -
        Measure.translateLp volume 2 (-(τ₀ • β)) w₀‖
      = ‖Measure.translateLp volume 2 (-(τ • β))
            (Lp.mulOp (E := ℂ) (p := 2) a (Measure.translateLp volume 2 (τ • β) z) - w₀) +
          (Measure.translateLp volume 2 (-(τ • β)) w₀ -
            Measure.translateLp volume 2 (-(τ₀ • β)) w₀)‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖Measure.translateLp volume 2 (-(τ • β))
            (Lp.mulOp (E := ℂ) (p := 2) a (Measure.translateLp volume 2 (τ • β) z) - w₀)‖ +
          ‖Measure.translateLp volume 2 (-(τ • β)) w₀ -
            Measure.translateLp volume 2 (-(τ₀ • β)) w₀‖ := norm_add_le _ _
    _ = ‖Lp.mulOp (E := ℂ) (p := 2) a (Measure.translateLp volume 2 (τ • β) z - z₀)‖ +
          ‖Measure.translateLp volume 2 (-(τ • β)) w₀ -
            Measure.translateLp volume 2 (-(τ₀ • β)) w₀‖ := by
        rw [LinearIsometryEquiv.norm_map, ← map_sub]
    _ ≤ ‖Lp.mulOp (E := ℂ) (p := 2) a‖ * ‖Measure.translateLp volume 2 (τ • β) z - z₀‖ +
          ‖Measure.translateLp volume 2 (-(τ • β)) w₀ -
            Measure.translateLp volume 2 (-(τ₀ • β)) w₀‖ := by
        gcongr; exact (Lp.mulOp (E := ℂ) (p := 2) a).le_opNorm _
    _ ≤ ‖a‖ * ‖Measure.translateLp volume 2 (τ • β) z - z₀‖ +
          ‖Measure.translateLp volume 2 (-(τ • β)) w₀ -
            Measure.translateLp volume 2 (-(τ₀ • β)) w₀‖ := by
        gcongr; exact Lp.norm_mulOp_le a

end SolitonHelpers

/-! ### 2. Solitary-Wave Speed Bound (`corSoliton`, Section 4.1, Corollary 4.2) -/

section CorSoliton

/-- **Section 4.1, Corollary 4.2 (`corSoliton`, abstract self-adjoint `H₀`):** let `H₀` be a
densely defined self-adjoint Hamiltonian on `L²(ℝ^d)` preserving `H₀.domain` under nonreal
resolvents of `M_{d_X}` and satisfying `(C2)` up to order `n + 1` (`1 ≤ n`, `‖B 1‖ ≤ κ`), and
let `W` be an external real-valued `L∞` potential. If a traveling wave `ψ_t(x) = U(x - t β)`
with `U ∈ L² ∩ L^∞` stays in `H₀.domain` and solves `(NLS)` (`i ∂_t ψ = H₀ ψ + W ψ + f(|ψ|²) ψ`)
on `[0, ∞)`, and is more than half concentrated in `L²`-mass on a bounded subset `X ⊂ ℝ^d`
(`∫_{Xᶜ} ‖U‖² < ‖U‖² / 2`), then `‖β‖ ≤ κ`. -/
theorem corSoliton {d : ℕ}
    {H₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hH₀ : IsSelfAdjoint H₀)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_bdd : Bornology.IsBounded X)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain,
      (mulRealLp volume fun y ↦ Metric.infDist y X).resolvent z x ∈ H₀.domain)
    {W : ℝ → Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hW_im : ∀ τ, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), (W τ x).im = 0)
    (hW_cont : ∀ z : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      Continuous (fun τ : ℝ ↦ Lp.mulOp (E := ℂ) (p := 2) (W τ) z))
    (hW_bdd : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖W τ‖ ≤ M)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    {U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hU_inf : MemLp (U : EuclideanSpace ℝ (Fin d) → ℂ) ∞ volume)
    {β : EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator
      (mulRealLp volume fun y ↦ Metric.infDist y X) H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq
      (mulRealLp volume fun y ↦ Metric.infDist y X) B n)
    {κ : ℝ} (hκ : ‖B 1‖ ≤ κ)
    (hdom : ∀ t ∈ Set.Ici (0 : ℝ), Measure.translateLp volume 2 (-(t • β)) U ∈ H₀.domain)
    (h_sol : ∀ (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)),
      HasDerivWithinAt (fun τ : ℝ ↦ Measure.translateLp volume 2 (-(τ • β)) U)
        (-Complex.I •
          (H₀ ⟨Measure.translateLp volume 2 (-(t • β)) U, hdom t ht⟩ +
            Lp.mulOp (E := ℂ) (p := 2) (W t)
              (Measure.translateLp volume 2 (-(t • β)) U) +
            Lp.mulOp (E := ℂ) (p := 2) (nlsFreezePotential f hf U hU_inf β t)
              (Measure.translateLp volume 2 (-(t • β)) U)))
        (Set.Ici 0) t)
    (hU_loc : ∫ x in Xᶜ, ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume < ‖U‖ ^ 2 / 2) :
    ‖β‖ ≤ κ := by
  by_contra! hβ_gt
  have hU_sq_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) volume :=
    (Lp.memLp U).norm.integrable_sq
  have hU_sq_eq : ∫ x : EuclideanSpace ℝ (Fin d),
      ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume = ‖U‖ ^ 2 :=
    (norm_sq_lp_eq_integral_sol U).symm
  have hX_ne : X.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    rw [Set.compl_empty, setIntegral_univ, hU_sq_eq] at hU_loc
    linarith [sq_nonneg ‖U‖]
  let K_cl : Set (EuclideanSpace ℝ (Fin d)) := closure X
  have hK_cl_compl : ∫ x in K_clᶜ, ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume ≤
      ∫ x in Xᶜ, ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume :=
    setIntegral_mono_set hU_sq_int.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
      (Set.compl_subset_compl.mpr (subset_closure : X ⊆ K_cl)).eventuallySubset
  have hK_cl_add : ∫ x in K_cl, ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume +
      ∫ x in K_clᶜ, ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume = ‖U‖ ^ 2 := by
    rw [integral_add_compl isClosed_closure.measurableSet hU_sq_int, hU_sq_eq]
  have hU_in_K_cl : ‖U‖ ^ 2 / 2 <
      ∫ x in K_cl, ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume := by
    linarith
  obtain ⟨R, hK_sub⟩ := hX_bdd.closure.subset_closedBall 0
  set D : ℝ := max (2 * R) 0
  have hD_dist : ∀ y ∈ K_cl, ∀ z ∈ X, dist y z ≤ D := fun y hy z hz ↦ by
    have hy0 : dist y 0 ≤ R := hK_sub hy
    have hz0 : dist z 0 ≤ R := hK_sub (subset_closure hz)
    calc dist y z ≤ dist y 0 + dist 0 z := dist_triangle y 0 z
      _ = dist y 0 + dist z 0 := by rw [dist_comm 0 z]
      _ ≤ R + R := add_le_add hy0 hz0
      _ ≤ D := le_max_of_le_left (by linarith)
  set c₁ : ℝ := κ + (‖β‖ - κ) / 3
  set c₂ : ℝ := κ + 2 * (‖β‖ - κ) / 3
  have hc₁ : κ < c₁ := by dsimp only [c₁]; linarith
  have hc₁₂ : c₁ < c₂ := by dsimp only [c₁, c₂]; linarith
  have hc₂β : c₂ < ‖β‖ := by dsimp only [c₂]; linarith
  let W_nls : ℝ → Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun τ ↦ W τ + nlsFreezePotential f hf U hU_inf β τ
  have hW_nls_im : ∀ τ, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      (W_nls τ x).im = 0 := fun τ ↦ by
    filter_upwards [Lp.coeFn_add (W τ) (nlsFreezePotential f hf U hU_inf β τ),
      hW_im τ, im_nlsFreezePotential f hf U hU_inf β τ] with x hadd h1 h2
    change (W_nls τ : EuclideanSpace ℝ (Fin d) → ℂ) x = _ at hadd
    rw [hadd, Pi.add_apply, Complex.add_im, h1, h2, add_zero]
  have hW_nls_cont : ∀ z : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      Continuous (fun τ : ℝ ↦ Lp.mulOp (E := ℂ) (p := 2) (W_nls τ) z) := fun z ↦ by
    have heq : (fun τ : ℝ ↦ Lp.mulOp (E := ℂ) (p := 2) (W_nls τ) z) = fun τ ↦
        Lp.mulOp (E := ℂ) (p := 2) (W τ) z +
          Lp.mulOp (E := ℂ) (p := 2) (nlsFreezePotential f hf U hU_inf β τ) z := by
      ext τ; simp [W_nls, Lp.mulOp_add]
    rw [heq]
    exact (hW_cont z).add (continuous_mulOp_translateLp (nlsNonlinSymbol f hf U hU_inf) β z)
  have hW_nls_bdd : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖W_nls τ‖ ≤ M := fun a b ↦ by
    obtain ⟨M₀, hM₀⟩ := hW_bdd a b
    refine ⟨M₀ + ‖nlsNonlinSymbol f hf U hU_inf‖, fun τ hτ ↦ ?_⟩
    calc ‖W_nls τ‖ ≤ ‖W τ‖ + ‖nlsFreezePotential f hf U hU_inf β τ‖ := norm_add_le _ _
      _ ≤ M₀ + ‖nlsNonlinSymbol f hf U hU_inf‖ := by
        rw [norm_nlsFreezePotential f hf U hU_inf β τ]
        exact add_le_add (hM₀ τ hτ) le_rfl
  let V : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun τ ↦ Lp.mulOp (E := ℂ) (p := 2) (W_nls τ)
  let hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M := fun a b ↦
    let ⟨M, hM⟩ := hW_nls_bdd a b
    ⟨M, fun τ hτ ↦ (Lp.norm_mulOp_le (W_nls τ)).trans (hM τ hτ)⟩
  let hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ) :=
    fun τ ↦ isSelfAdjoint_mulOp_of_ae_im_eq_zero (hW_nls_im τ)
  let hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM
      (mulRealLp volume fun y ↦ Metric.infDist y X) (V τ) 0 :=
    fun τ ↦ hasBoundedCommutatorCLM_mulOp (W_nls τ) _
  obtain ⟨C, hC_pos, hmve⟩ := corMVE hH₀ X hinv hW_nls_cont hVb hV_sa hBV hn1 hHB hB hκ hc₁
  let ψ : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun τ ↦ Measure.translateLp volume 2 (-(τ • β)) U
  have hψ_eq (t : ℝ) (ht : 0 ≤ t) :
      ψ t = LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hW_nls_cont hVb t 0 U := by
    have h0 : ψ 0 = U := by simp [ψ, Measure.translateLp_zero]
    rw [← h0]
    refine LinearPMap.eq_interactionTimeDepPropagator_apply_of_weak_within H₀ hH₀ hW_nls_cont hVb
      (convex_Ici 0) (Set.mem_Ici.2 le_rfl) hdom (fun τ hτ ↦ ?_) ht
    refine (h_sol τ hτ).congr_deriv ?_
    simp only [W_nls, Lp.mulOp_add, add_apply, add_assoc]
  let rhs : ℝ → ℝ := fun t ↦
    (1 + C * (c₂ * |t| - c₁ * |t|)⁻¹) *
        ∫ x in Xᶜ, ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume +
      C * |t| * ((c₂ * |t| - c₁ * |t|)⁻¹) ^ (n + 1) * ‖U‖ ^ 2
  have hrhs_tend : Tendsto rhs atTop
      (𝓝 (∫ x in Xᶜ, ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume)) := by
    set α : ℝ := c₂ - c₁
    have hα : 0 < α := sub_pos.mpr hc₁₂
    have ht_inv : Tendsto (fun t : ℝ ↦ (α * t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hα)
    have ht_pow : Tendsto (fun t : ℝ ↦ C * t * ((α * t)⁻¹) ^ (n + 1) * ‖U‖ ^ 2)
        atTop (𝓝 0) := by
      have hrewrite : (fun t : ℝ ↦ C * t * ((α * t)⁻¹) ^ (n + 1) * ‖U‖ ^ 2) =ᶠ[atTop]
          fun t : ℝ ↦ C * (α⁻¹) ^ (n + 1) * ‖U‖ ^ 2 * (t⁻¹) ^ n := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [mul_inv, mul_pow, pow_succ (t⁻¹) n]
        have hmul : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
        calc C * t * ((α⁻¹) ^ (n + 1) * ((t⁻¹) ^ n * t⁻¹)) * ‖U‖ ^ 2
            = C * (α⁻¹) ^ (n + 1) * ‖U‖ ^ 2 * (t⁻¹) ^ n * (t * t⁻¹) := by ring
          _ = C * (α⁻¹) ^ (n + 1) * ‖U‖ ^ 2 * (t⁻¹) ^ n := by rw [hmul, mul_one]
      have hn0 : n ≠ 0 := by omega
      have hp0 : Tendsto (fun t : ℝ ↦ (t⁻¹) ^ n) atTop (𝓝 0) := by
        have h : Tendsto (fun t : ℝ ↦ (t⁻¹) ^ n) atTop (𝓝 ((0 : ℝ) ^ n)) :=
          tendsto_inv_atTop_zero.pow n
        rwa [zero_pow hn0] at h
      refine Tendsto.congr' hrewrite.symm ?_
      simpa using hp0.const_mul (C * (α⁻¹) ^ (n + 1) * ‖U‖ ^ 2)
    have h_ev : rhs =ᶠ[atTop] fun t : ℝ ↦
        (1 + C * (α * t)⁻¹) * ∫ x in Xᶜ, ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume +
          C * t * ((α * t)⁻¹) ^ (n + 1) * ‖U‖ ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [rhs, abs_of_pos ht, show c₂ * t - c₁ * t = α * t by simp only [α]; ring]
    refine Tendsto.congr' h_ev.symm ?_
    have hlim1 : Tendsto (fun t : ℝ ↦ (1 + C * (α * t)⁻¹) *
        ∫ x in Xᶜ, ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume) atTop
        (𝓝 ((1 + C * 0) * ∫ x in Xᶜ, ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume)) :=
      ((tendsto_const_nhds.add (ht_inv.const_mul C)).mul_const _)
    simpa using hlim1.add ht_pow
  set T₀ : ℝ := max (D / (‖β‖ - c₂)) 0 + 1
  have hT₀_pos : 0 < T₀ := by positivity
  obtain ⟨t, h_rhs_lt, ht_ge⟩ :=
    ((hrhs_tend.eventually (Iio_mem_nhds hU_loc)).and (eventually_ge_atTop T₀)).exists
  have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht_ge
  have hft : c₁ * |t| < c₂ * |t| := mul_lt_mul_of_pos_right hc₁₂ (abs_pos.mpr ht_pos.ne')
  have hmve_t := hmve (fun τ ↦ c₂ * |τ|) t ht_pos.ne' hft U
  have hsub_ext : K_cl ⊆ (· + t • β) ⁻¹' exteriorSet X (c₂ * |t|) := by
    intro y hy
    change c₂ * |t| < Metric.infDist (y + t • β) X
    have hβ_diff : 0 < ‖β‖ - c₂ := sub_pos.mpr hc₂β
    have ht_large : D / (‖β‖ - c₂) < t := by
      calc D / (‖β‖ - c₂) ≤ max (D / (‖β‖ - c₂)) 0 := le_max_left _ _
        _ < T₀ := by simp [T₀]
        _ ≤ t := ht_ge
    have hc₂_lt : c₂ * |t| < t * ‖β‖ - D := by
      rw [abs_of_pos ht_pos]
      have hmul : D < t * (‖β‖ - c₂) := (div_lt_iff₀ hβ_diff).mp ht_large
      linarith
    refine hc₂_lt.trans_le ((Metric.le_infDist hX_ne).mpr fun z hz ↦ ?_)
    have hdist_yz : dist y z ≤ D := hD_dist y hy z hz
    have htri : t * ‖β‖ ≤ dist (y + t • β) z + dist y z := by
      calc t * ‖β‖ = ‖t • β‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ = ‖(y + t • β - z) + (z - y)‖ := by congr 1; abel
        _ ≤ ‖y + t • β - z‖ + ‖z - y‖ := norm_add_le _ _
        _ = dist (y + t • β) z + dist y z := by rw [dist_comm y z, dist_eq_norm, dist_eq_norm]
    linarith
  have hS_meas : MeasurableSet (exteriorSet X (c₂ * |t|)) := measurableSet_exteriorSet X _
  have h_lhs_ge : ∫ y in K_cl, ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) y‖ ^ 2 ∂volume ≤
      ∫ x in exteriorSet X (c₂ * |t|), ‖(ψ t : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume := by
    have heq_tr : ∫ x in exteriorSet X (c₂ * |t|),
          ‖(ψ t : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume =
        ∫ y in (· + t • β) ⁻¹' exteriorSet X (c₂ * |t|),
          ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) y‖ ^ 2 ∂volume := by
      have hcongr : ∫ x in exteriorSet X (c₂ * |t|),
            ‖(ψ t : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume =
          ∫ x in exteriorSet X (c₂ * |t|),
            ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) (x + -(t • β))‖ ^ 2 ∂volume := by
        refine setIntegral_congr_ae hS_meas ?_
        filter_upwards [Measure.coeFn_translateLp (-(t • β)) U] with x hx _
        change (ψ t : EuclideanSpace ℝ (Fin d) → ℂ) x = _ at hx
        rw [hx, Function.comp_apply]
      have hind_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦
            (exteriorSet X (c₂ * |t|)).indicator
              (fun w ↦ ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) (w + -(t • β))‖ ^ 2)
              (x + t • β)) =
          ((· + t • β) ⁻¹' exteriorSet X (c₂ * |t|)).indicator
            fun y ↦ ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) y‖ ^ 2 := by
        ext y
        by_cases hy : y ∈ (· + t • β) ⁻¹' exteriorSet X (c₂ * |t|)
        · have hym : y + t • β ∈ exteriorSet X (c₂ * |t|) := hy
          simp [Set.indicator_of_mem hy, Set.indicator_of_mem hym]
        · have hym : y + t • β ∉ exteriorSet X (c₂ * |t|) := hy
          simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hym]
      rw [hcongr, ← integral_indicator hS_meas, ← integral_add_right_eq_self _ (t • β),
        hind_eq, integral_indicator (hS_meas.preimage (continuous_add_const (t • β)).measurable)]
    rw [heq_tr]
    exact setIntegral_mono_set hU_sq_int.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
      hsub_ext.eventuallySubset
  have hψt_int : ∫ x in exteriorSet X (c₂ * |t|),
        ‖(ψ t : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume ≤ rhs t := by
    rw [hψ_eq t ht_pos.le]
    exact hmve_t
  linarith

/-- Nonlocal `p = 0` Schur specialization of `corSoliton` for `H₀ = nonlocalPMap W₀ K` with
symmetric kernel `K` (deriving the `1 ≤ m ≤ n + 1` column moment bounds automatically from
`hK_sym` and `hA`). -/
theorem corSoliton_nonlocal {d : ℕ}
    {W₀ : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hW₀ : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), (W₀ x).im = 0)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hK₀ : AEStronglyMeasurable (uncurry K) (volume.prod volume))
    {A₀ B₀ : ℝ≥0}
    (hA₀ : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ∫⁻ y, ‖K x y‖ₑ ∂volume ≤ A₀)
    (hB₀ : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ∫⁻ x, ‖K x y‖ₑ ∂volume ≤ B₀)
    (hK_sym : ∀ᵐ p ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume),
      K p.2 p.1 = starRingEnd ℂ (K p.1 p.2))
    {W : ℝ → Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hW_im : ∀ τ, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), (W τ x).im = 0)
    (hW_cont : ∀ z : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      Continuous (fun τ : ℝ ↦ Lp.mulOp (E := ℂ) (p := 2) (W τ) z))
    (hW_bdd : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖W τ‖ ≤ M)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    {U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hU_inf : MemLp (U : EuclideanSpace ℝ (Fin d) → ℂ) ∞ volume)
    {β : EuclideanSpace ℝ (Fin d)}
    {n : ℕ} (hn1 : 1 ≤ n) {A : ℕ → ℝ≥0}
    (hA : ∀ m ∈ Finset.Icc 1 (n + 1),
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ m) ∂volume ≤ A m)
    {κ : ℝ} (hκ : (A 1 : ℝ) ≤ κ)
    (h_sol : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun τ : ℝ ↦ Measure.translateLp volume 2 (-(τ • β)) U)
        (-Complex.I •
          (nonlocalPMap W₀ K hK₀ hA₀ hB₀
              ⟨Measure.translateLp volume 2 (-(t • β)) U, trivial⟩ +
            Lp.mulOp (E := ℂ) (p := 2) (W t)
              (Measure.translateLp volume 2 (-(t • β)) U) +
            Lp.mulOp (E := ℂ) (p := 2) (nlsFreezePotential f hf U hU_inf β t)
              (Measure.translateLp volume 2 (-(t • β)) U)))
        (Set.Ici 0) t)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_bdd : Bornology.IsBounded X)
    (hU_loc : ∫ x in Xᶜ, ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume < ‖U‖ ^ 2 / 2) :
    ‖β‖ ≤ κ := by
  let A_seq : ℕ → ℝ≥0 := fun m ↦ if m = 0 then A₀ else A m
  let B_seq : ℕ → ℝ≥0 := fun m ↦ if m = 0 then B₀ else A m
  have hA₀' : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∫⁻ y, ‖K x y‖ₑ ∂volume ≤ A_seq 0 := by simpa [A_seq] using hA₀
  have hB₀' : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∫⁻ x, ‖K x y‖ₑ ∂volume ≤ B_seq 0 := by simpa [B_seq] using hB₀
  have hA' : ∀ m ∈ Finset.Icc 1 (n + 1),
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ m) ∂volume ≤ A_seq m := by
    intro m hm
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.1 hm).1; omega
    simpa [A_seq, hm0] using hA m hm
  have hB' : ∀ m ∈ Finset.Icc 1 (n + 1),
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ m) ∂volume ≤ B_seq m := by
    intro m hm
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.1 hm).1; omega
    filter_upwards [Measure.ae_ae_of_ae_prod hK_sym, hA m hm] with y hxy hAy
    simp only [B_seq, hm0, ↓reduceIte]
    refine (lintegral_congr_ae <| hxy.mono fun x hx ↦ ?_).trans_le hAy
    rw [hx, RCLike.eNorm_conj, dist_comm]
  have hd_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X) :=
    (Metric.continuous_infDist_pt X).measurable
  have hd_lip : ∀ x y : EuclideanSpace ℝ (Fin d),
      |Metric.infDist y X - Metric.infDist x X| ≤ 1 * dist x y := fun x y ↦ by
    rw [one_mul, ← Real.dist_eq, dist_comm x y]
    simpa using (Metric.lipschitz_infDist_pt X).dist_le_mul y x
  obtain ⟨B_op, hHB, hB_seq, hB_norm⟩ :=
    lemA1_lipschitz_schur (A := A_seq) (B := B_seq) hW₀ hK₀ hA₀' hB₀' hK_sym hd_meas
      zero_le_one hd_lip n hA' hB'
  have hκ' : ‖B_op 1‖ ≤ κ := by
    have h1 := (hB_norm 1 le_rfl (Nat.succ_pos n))
    simp only [one_pow, one_mul, A_seq, B_seq, one_ne_zero, ↓reduceIte,
      Real.sqrt_mul_self (NNReal.coe_nonneg _)] at h1
    exact h1.trans hκ
  exact corSoliton (isSelfAdjoint_nonlocalPMap hW₀ hK₀ hA₀' hB₀' hK_sym) hX_bdd
    (resolvent_inv_nonlocalPMap W₀ K hK₀ hA₀' hB₀' _) hW_im hW_cont hW_bdd hf hU_inf hn1 hHB
    hB_seq hκ' (fun _ _ ↦ trivial) (fun t ht ↦ h_sol t ht) hU_loc

/-- Radial convolution specialization of `corSoliton_nonlocal` for `K(x, y) = J(x - y)` on `ℝ^d`
with finite moments `∫ ‖z‖^m ‖J z‖ < ∞` (`0 ≤ m ≤ n + 1`) and `J(-z) = conj(J z)` a.e.:
`‖β‖ ≤ ∫ ‖z‖ ‖J z‖ dz`. -/
theorem corSoliton_radial {d n : ℕ} (hn1 : 1 ≤ n)
    {W₀ : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hW₀ : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), (W₀ x).im = 0)
    {J : EuclideanSpace ℝ (Fin d) → ℂ} (hJ_meas : AEStronglyMeasurable J volume)
    (hJ_sym : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), J (-z) = starRingEnd ℂ (J z))
    (hJ : ∀ m ∈ Finset.Icc 0 (n + 1),
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ m * ‖J z‖) volume)
    {W : ℝ → Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hW_im : ∀ τ, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), (W τ x).im = 0)
    (hW_cont : ∀ z : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      Continuous (fun τ : ℝ ↦ Lp.mulOp (E := ℂ) (p := 2) (W τ) z))
    (hW_bdd : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖W τ‖ ≤ M)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    {U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hU_inf : MemLp (U : EuclideanSpace ℝ (Fin d) → ℂ) ∞ volume)
    {β : EuclideanSpace ℝ (Fin d)}
    (h_sol : ∀ t ∈ Set.Ici (0 : ℝ),
      let hschur := radialConvolution_moment_schur hJ
      HasDerivWithinAt (fun τ : ℝ ↦ Measure.translateLp volume 2 (-(τ • β)) U)
        (-Complex.I •
          (nonlocalPMap W₀ (fun x y ↦ J (x - y)) (aestronglyMeasurable_sub_kernel hJ_meas)
              hschur.1 hschur.2.1 ⟨Measure.translateLp volume 2 (-(t • β)) U, trivial⟩ +
            Lp.mulOp (E := ℂ) (p := 2) (W t)
              (Measure.translateLp volume 2 (-(t • β)) U) +
            Lp.mulOp (E := ℂ) (p := 2) (nlsFreezePotential f hf U hU_inf β t)
              (Measure.translateLp volume 2 (-(t • β)) U)))
        (Set.Ici 0) t)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_bdd : Bornology.IsBounded X)
    (hU_loc : ∫ x in Xᶜ, ‖(U : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume < ‖U‖ ^ 2 / 2) :
    ‖β‖ ≤ ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ * ‖J z‖ ∂volume := by
  let hschur := radialConvolution_moment_schur hJ
  let K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := fun x y ↦ J (x - y)
  have hK_sym : ∀ᵐ p ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume),
      K p.2 p.1 = starRingEnd ℂ (K p.1 p.2) := by
    obtain ⟨N, hSN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hJ_sym)
    let E : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      (fun p ↦ p.1 - p.2) ⁻¹' N
    have hE_meas : MeasurableSet E := hN_meas.preimage (measurable_fst.sub measurable_snd)
    have hE_null : ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) E = 0 := by
      rw [Measure.prod_apply_symm hE_meas]
      calc ∫⁻ y, volume ((fun x : EuclideanSpace ℝ (Fin d) ↦ (x, y)) ⁻¹' E) ∂volume
          = ∫⁻ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ≥0∞) ∂volume := by
            refine lintegral_congr fun y ↦ ?_
            have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, y)) ⁻¹' E =
                (fun x ↦ x + (-y)) ⁻¹' N := by
              ext x; simp [E, sub_eq_add_neg]
            rw [hpre, measure_preimage_add_right volume (-y) N, hN_null]
        _ = 0 := lintegral_zero
    refine ae_iff.mpr (measure_mono_null (fun p hp ↦ ?_) hE_null)
    by_contra hpE
    have hpS : p.1 - p.2 ∉ {z : EuclideanSpace ℝ (Fin d) | J (-z) ≠ starRingEnd ℂ (J z)} :=
      fun hmem ↦ hpE (hSN hmem)
    simp only [Set.mem_ofPred_eq, not_not, neg_sub] at hpS
    exact hp hpS
  have hκ : ((Real.toNNReal (∫ z : EuclideanSpace ℝ (Fin d),
        ‖z‖ ^ 1 * ‖J z‖ ∂volume) : ℝ≥0) : ℝ) ≤
      ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ * ‖J z‖ ∂volume := by
    have hnn : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 1 * ‖J z‖ ∂volume :=
      integral_nonneg fun z ↦ by positivity
    rw [Real.coe_toNNReal _ hnn]
    simp only [pow_one, le_rfl]
  exact corSoliton_nonlocal hW₀ (aestronglyMeasurable_sub_kernel hJ_meas) hschur.1 hschur.2.1
    hK_sym hW_im hW_cont hW_bdd hf hU_inf hn1 hschur.2.2.1 hκ h_sol hX_bdd hU_loc

end CorSoliton

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness (`J(z) = (1 + ‖z‖²)^{-a/2}`) -/

section NonVacuity

/-- **Joint intended-domain non-vacuity witness:** on `L²(ℝ^d)` (`d ≥ 1`, `n ≥ 1`), for the
Japanese-bracket nonlocal convolution Hamiltonian `H₀ = -T_{K}` with
`K(x, y) = (1 + ‖x - y‖²)^{-a/2}` (`a > d + n + 1`), ball `X = closedBall 0 1`, and nonzero
localized state `ψ₀ = 1_X ≠ 0`, the hypotheses of `thmMain`, `locEstL2_sharp`, `tailEst_sharp`,
and `strichartzTailEst_sharp` hold jointly with explicit positive velocity `c = κ + 1` and
Strichartz exponent `p = 3 / n > 2 / n`. -/
theorem nonlocal_japaneseBracket_intendedDomain_witness {d n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha : (d : ℝ) + (n + 1 : ℝ) < a) :
    let J : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ (((1 + ‖z‖ ^ 2) ^ (-a / 2) : ℝ) : ℂ)
    let K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := fun x y ↦ J (x - y)
    let hJ : ∀ m ∈ Finset.Icc 0 (n + 1),
        Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ m * ‖J z‖) volume :=
      fun _ hm ↦ integrable_japaneseBracket_rpow_moment ha (Finset.mem_Icc.1 hm).2
    let hschur := radialConvolution_moment_schur hJ
    let H₀ := nonlocalPMap (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) K
      (aestronglyMeasurable_sub_kernel (by fun_prop)) hschur.1 hschur.2.1
    let hH₀ : IsSelfAdjoint H₀ := isSelfAdjoint_nonlocalPMap (by simp)
      (aestronglyMeasurable_sub_kernel (by fun_prop)) hschur.1 hschur.2.1
      (.of_forall fun p ↦ by simp [J, norm_sub_rev])
    let X : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
    let ψ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      indicatorConstLp (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) 2
        measurableSet_closedBall
        ((measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).ne) (1 : ℂ)
    let κ : ℝ := ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ * ‖J z‖ ∂volume
    let c : ℝ := κ + 1
    ψ₀ ≠ 0 ∧ 0 < ‖ψ₀‖ ∧
    (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      x ∉ X → (ψ₀ : EuclideanSpace ℝ (Fin d) → ℂ) x = 0) ∧
    (∃ C > 0, ∀ t : ℝ, t ≠ 0 →
      ∫ x in exteriorSet X (c * |t|),
          ‖(LinearPMap.freePropagator H₀ hH₀ t ψ₀ :
            EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume ≤
        C * (|t|⁻¹) ^ n * ‖ψ₀‖ ^ 2) ∧
    (∃ C > 0, Integrable (fun t : ℝ ↦
      (Real.sqrt (∫ x in exteriorSet X (c * |t|),
        ‖(LinearPMap.freePropagator H₀ hH₀ t ψ₀ :
          EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume)) ^ (3 / (n : ℝ))) volume ∧
      (∫ t : ℝ,
        (Real.sqrt (∫ x in exteriorSet X (c * |t|),
          ‖(LinearPMap.freePropagator H₀ hH₀ t ψ₀ :
            EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume)) ^ (3 / (n : ℝ)) ∂volume) ^
          (1 / (3 / (n : ℝ))) ≤
        C * ‖ψ₀‖) := by
  intro J K hJ hschur H₀ hH₀ X ψ₀ κ c
  have hmeas_ball : (volume : Measure (EuclideanSpace ℝ (Fin d))) X ≠ 0 := by
    simpa [X] using (Metric.measure_closedBall_pos (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
  have hψ_norm : 0 < ‖ψ₀‖ := by
    dsimp only [ψ₀]
    rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hmeas_ball (measure_closedBall_lt_top.ne)) _
  have hψ_ne : ψ₀ ≠ 0 := fun h0 ↦ by simp [h0] at hψ_norm
  have hψ_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      x ∉ X → (ψ₀ : EuclideanSpace ℝ (Fin d) → ℂ) x = 0 := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_closedBall)
      (hμs := measure_closedBall_lt_top.ne) (c := (1 : ℂ))] with x hx hnx
    rw [hx, Set.indicator_of_notMem hnx]
  have hd_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist x X) :=
    (Metric.continuous_infDist_pt X).measurable
  have hd_lip : ∀ x y : EuclideanSpace ℝ (Fin d),
      |Metric.infDist y X - Metric.infDist x X| ≤ 1 * dist x y := fun x y ↦ by
    rw [one_mul, ← Real.dist_eq, dist_comm x y]
    simpa using (Metric.lipschitz_infDist_pt X).dist_le_mul y x
  have hJ_sym : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      J (-z) = starRingEnd ℂ (J z) :=
    .of_forall fun z ↦ by simp [J]
  obtain ⟨_, B_op, hHB, hB, hnorm⟩ := lemA1_radialConvolution (W := 0) (by simp)
    (by fun_prop) hJ_sym hJ hd_meas zero_le_one hd_lip
  have hκ : ‖B_op 1‖ ≤ κ := by
    simpa [κ] using hnorm 1 le_rfl (Nat.succ_pos n)
  have hc : κ < c := by simp [c]
  let V0 : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := 0
  let hVs : ∀ z : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      Continuous (fun τ : ℝ ↦ V0 τ z) := fun _ ↦ continuous_const
  let hVb : ∀ a₀ b₀ : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a₀ b₀, ‖V0 τ‖ ≤ M :=
    fun _ _ ↦ ⟨0, fun _ _ ↦ by simp [V0]⟩
  have hBV0 : ∀ τ, LinearPMap.HasBoundedCommutatorCLM
      (mulRealLp volume fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X) (V0 τ) 0 :=
    fun _ u v ↦ by simp [V0]
  obtain ⟨C₁, hC₁, hloc⟩ := locEstL2_sharp hH₀ X (resolvent_inv_nonlocalPMap 0 K _ _ _ _)
    hVs hVb (fun _ ↦ _root_.IsSelfAdjoint.zero _) hBV0 hn hHB hB hκ hc
  have hp : 2 / (n : ℝ) < 3 / (n : ℝ) :=
    div_lt_div_of_pos_right (by norm_num) (Nat.cast_pos.mpr hn)
  obtain ⟨C₂, hC₂, hstr⟩ := strichartzTailEst_sharp hH₀ X (resolvent_inv_nonlocalPMap 0 K _ _ _ _)
    hVs hVb (fun _ ↦ _root_.IsSelfAdjoint.zero _) hBV0 hn hHB hB hκ hc hp
  have hprop_free (t : ℝ) :
      LinearPMap.interactionTimeDepPropagator H₀ hH₀ V0 hVs hVb t 0 ψ₀ =
        LinearPMap.freePropagator H₀ hH₀ t ψ₀ := by
    change LinearPMap.interactionTimeDepPropagator H₀ hH₀ (0 : ℝ → _) hVs hVb t 0 ψ₀ = _
    rw [LinearPMap.interactionTimeDepPropagator_zero, sub_zero]
  refine ⟨hψ_ne, hψ_norm, hψ_supp, ⟨C₁, hC₁, fun t ht ↦ ?_⟩, C₂, hC₂, ?_⟩
  · have ht_pos : 0 < |t| := abs_pos.mpr ht
    have hbd := hloc ψ₀ hψ_supp t ht
    rw [hprop_free t] at hbd
    have hpow_pos : 0 < |t| ^ n := pow_pos ht_pos n
    calc ∫ x in exteriorSet X (c * |t|),
          ‖(LinearPMap.freePropagator H₀ hH₀ t ψ₀ :
            EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume
        ≤ (C₁ * ‖ψ₀‖ ^ 2) * (|t| ^ n)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hpow_pos, mul_comm _ (|t| ^ n)]
          exact hbd
      _ = C₁ * (|t|⁻¹) ^ n * ‖ψ₀‖ ^ 2 := by rw [inv_pow]; ring
  · simpa only [hprop_free] using hstr ψ₀ hψ_supp

end NonVacuity

end Papers.arxiv_2409_10873

end
