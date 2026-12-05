module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyan Wang, Huiting Chang, "Some Hardy
   and Rellich type inequalities for affine connections", arXiv:2402.01101 (v1),
   https://arxiv.org/abs/2402.01101. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01101.RadialIdentities

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Affine $L^p$-Hardy Inequalities (`arXiv:2402.01101v1`, Section 3)

Formalizes Theorem 3.2 of Section 3 of Wang and Chang, *Some Hardy and Rellich
type inequalities for affine connections* (`arXiv:2402.01101v1`):
* `thm2_le`: subharmonic $L^p$ affine Hardy inequality (`thm2(i)`) for
  `1 < p`, `0 ≤ q ≤ p`, and `0 < q - C - 1`.
* `thm2_ge`: superharmonic $L^p$ affine Hardy inequality (`thm2(ii)`) for
  `1 < p`, `(q = 0 ∨ 1 ≤ q) ∧ q ≤ p`, and `0 < C + 1 - q`.

## Formalization Notes

- `thm2(ii)` is stated for all `0 ≤ q ≤ p`, which fails for `0 < q < 1`;
  `thm2_ge` requires `(q = 0 ∨ 1 ≤ q) ∧ q ≤ p` (see `README.md#formalization-notes`).
-/

public section

open Bundle FiberBundle Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2402_01101

section LpHardyHelpers

private lemma tsupport_abs_rpow_subset {M : Type*} [TopologicalSpace M]
    {φ : M → ℝ} {a : ℝ} (ha : a ≠ 0) :
    tsupport (fun x ↦ |φ x| ^ a) ⊆ tsupport φ :=
  closure_minimal
    (fun _ hx ↦ subset_tsupport φ fun h0 ↦ by simp [h0, Real.zero_rpow ha] at hx)
    (isClosed_tsupport φ)

private lemma abs_rpow_div_rpow_mul_exp_nonneg {M : Type*} [TopologicalSpace M]
    {Ω : Set M} {u ρ φ : M → ℝ} (hρpos : ∀ x ∈ Ω, 0 < ρ x) (hφsupp : tsupport φ ⊆ Ω)
    {a s c : ℝ} (ha : a ≠ 0) (x : M) :
    0 ≤ |φ x| ^ a / ρ x ^ s * Real.exp (c * u x) := by
  by_cases hx : x ∈ Ω
  · exact mul_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_pos_of_pos (hρpos x hx) s).le) (Real.exp_pos _).le
  · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
    simp [h0, Real.zero_rpow ha]

private lemma continuous_hasCompactSupport_abs_rpow_div_rpow_mul_exp
    {M : Type*} [TopologicalSpace M] {Ω : Set M} (hΩ : IsOpen Ω)
    {u ρ φ : M → ℝ} (hu : Continuous u) (hρ : ContinuousOn ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω)
    {a s c : ℝ} (ha : 0 < a) :
    Continuous (fun x ↦ |φ x| ^ a / ρ x ^ s * Real.exp (c * u x)) ∧
      HasCompactSupport (fun x ↦ |φ x| ^ a / ρ x ^ s * Real.exp (c * u x)) := by
  have hfa : Continuous (fun x ↦ |φ x| ^ a) := hφ.abs.rpow_const fun _ ↦ Or.inr ha.le
  have hfa_supp : tsupport (fun x ↦ |φ x| ^ a) ⊆ Ω :=
    (tsupport_abs_rpow_subset ha.ne').trans hφsupp
  have hpre : ContinuousOn (fun x ↦ ρ x ^ (-s) * Real.exp (c * u x)) Ω :=
    (hρ.rpow_const fun x hx ↦ Or.inl (hρpos x hx).ne').mul
      (Real.continuous_exp.comp (continuous_const.mul hu)).continuousOn
  have heq : (fun x ↦ |φ x| ^ a / ρ x ^ s * Real.exp (c * u x)) =
      fun x ↦ (ρ x ^ (-s) * Real.exp (c * u x)) * |φ x| ^ a := by
    funext x
    by_cases hx : x ∈ Ω
    · rw [Real.rpow_neg (hρpos x hx).le, div_eq_mul_inv]; ring
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
      simp [h0, Real.zero_rpow ha.ne']
  have hcont : Continuous (fun x ↦ |φ x| ^ a / ρ x ^ s * Real.exp (c * u x)) := by
    rw [heq]
    exact continuous_mul_of_tsupport_subset hΩ hpre hfa hfa_supp
  have hsupp : tsupport (fun x ↦ |φ x| ^ a / ρ x ^ s * Real.exp (c * u x)) ⊆ tsupport φ :=
    closure_minimal (fun _ hx ↦ subset_tsupport φ fun h0 ↦ by
      simp [h0, Real.zero_rpow ha.ne'] at hx) (isClosed_tsupport φ)
  exact ⟨hcont, hφc.of_isClosed_subset (isClosed_tsupport _) hsupp⟩

private lemma memLp_abs_rpow_div_rpow_mul_exp_rpow
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] {Ω : Set M} (hΩ : IsOpen Ω)
    {u ρ φ : M → ℝ} (hu : Continuous u) (hρ : ContinuousOn ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω)
    {a s c e r : ℝ} (ha : 0 < a) (he : 0 < e) :
    MemLp (fun x ↦ (|φ x| ^ a / ρ x ^ s * Real.exp (c * u x)) ^ e) (ENNReal.ofReal r) μ := by
  obtain ⟨hc, hcs⟩ := continuous_hasCompactSupport_abs_rpow_div_rpow_mul_exp hΩ hu hρ hρpos
    hφ hφc hφsupp (a := a) (s := s) (c := c) ha
  have h0 : (fun y : ℝ ↦ y ^ e) 0 = 0 := Real.zero_rpow he.ne'
  have hcs_e : HasCompactSupport ((fun y : ℝ ↦ y ^ e) ∘
      fun x ↦ |φ x| ^ a / ρ x ^ s * Real.exp (c * u x)) :=
    hcs.comp_left h0
  exact (hc.rpow_const (p := e) fun _ ↦ Or.inr he.le).memLp_of_hasCompactSupport hcs_e

private lemma integral_abs_rpow_div_rpow_mul_exp_interp
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] {Ω : Set M} (hΩ : IsOpen Ω)
    {u ρ φ : M → ℝ} (hu : Continuous u) (hρ : ContinuousOn ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω)
    {p s c θ : ℝ} (hp : 0 < p) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∫ x, |φ x| ^ p / ρ x ^ (θ * s) * Real.exp (c * u x) ∂μ ≤
      (∫ x, |φ x| ^ p / ρ x ^ s * Real.exp (c * u x) ∂μ) ^ θ *
        (∫ x, |φ x| ^ p * Real.exp (c * u x) ∂μ) ^ (1 - θ) := by
  let w : M → ℝ := fun x ↦ Real.exp (c * u x)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let a' : ℝ := 1 / θ
  let b' : ℝ := 1 / (1 - θ)
  have hconj : a'.HolderConjugate b' :=
    { inv_add_inv_eq_inv := by simp [a', b']
      left_pos := one_div_pos.mpr hθ0
      right_pos := one_div_pos.mpr h1θ }
  let f : M → ℝ := fun x ↦ (|φ x| ^ p / ρ x ^ s * w x) ^ θ
  let g : M → ℝ := fun x ↦ (|φ x| ^ p * w x) ^ (1 - θ)
  have hf_mem : MemLp f (ENNReal.ofReal a') μ :=
    memLp_abs_rpow_div_rpow_mul_exp_rpow μ hΩ hu hρ hρpos hφ hφc hφsupp hp hθ0
  have hg_mem : MemLp g (ENNReal.ofReal b') μ := by
    have h0 := memLp_abs_rpow_div_rpow_mul_exp_rpow (r := b') μ hΩ hu hρ hρpos hφ hφc hφsupp
      (a := p) (s := 0) (c := c) hp h1θ
    simpa [g, w] using h0
  have hf0 : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun x ↦
    Real.rpow_nonneg (abs_rpow_div_rpow_mul_exp_nonneg hρpos hφsupp hp.ne' x) _
  have hg0 : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall fun x ↦
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) _
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj hf0 hg0 hf_mem hg_mem
  have hfg_eq : (fun x ↦ f x * g x) = fun x ↦ |φ x| ^ p / ρ x ^ (θ * s) * w x := by
    funext x
    by_cases hx : x ∈ Ω
    · have hρx := hρpos x hx
      have hnonneg : 0 ≤ |φ x| ^ p * w x :=
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le
      have hdiv_rw : |φ x| ^ p / ρ x ^ s * w x = (|φ x| ^ p * w x) / ρ x ^ s := by ring
      dsimp [f, g]
      rw [hdiv_rw, Real.div_rpow hnonneg (Real.rpow_pos_of_pos hρx s).le, div_mul_eq_mul_div,
        ← Real.rpow_add' hnonneg (by norm_num : θ + (1 - θ) ≠ 0), add_sub_cancel, Real.rpow_one,
        ← Real.rpow_mul hρx.le, mul_comm s θ]
      ring
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
      simp [f, g, h0, Real.zero_rpow hp.ne', Real.zero_rpow hθ0.ne', Real.zero_rpow h1θ.ne']
  have hfa_eq : (fun x ↦ f x ^ a') = fun x ↦ |φ x| ^ p / ρ x ^ s * w x := by
    funext x
    dsimp [f, a']
    rw [← Real.rpow_mul (abs_rpow_div_rpow_mul_exp_nonneg hρpos hφsupp hp.ne' x),
      mul_one_div_cancel hθ0.ne', Real.rpow_one]
  have hgb_eq : (fun x ↦ g x ^ b') = fun x ↦ |φ x| ^ p * w x := by
    funext x
    dsimp [g, b']
    rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le),
      mul_one_div_cancel h1θ.ne', Real.rpow_one]
  rw [hfg_eq, hfa_eq, hgb_eq] at hhold
  simpa only [a', b', one_div, inv_inv] using hhold

private lemma le_div_rpow_of_mul_le_mul_rpow {x K A q : ℝ}
    (hx : 0 ≤ x) (hK : 0 < K) (hA : 0 ≤ A) (hq : 0 < q)
    (h : K * x ≤ A * x ^ ((q - 1) / q)) :
    x ≤ (A / K) ^ q := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact Real.rpow_nonneg (div_nonneg hA hK.le) _
  · have hsplit : x = x ^ (1 / q) * x ^ ((q - 1) / q) := by
      rw [← Real.rpow_add hpos]
      have hsum : 1 / q + (q - 1) / q = 1 := by field_simp [hq.ne']; ring
      rw [hsum, Real.rpow_one]
    have hqpow_pos : 0 < x ^ ((q - 1) / q) := Real.rpow_pos_of_pos hpos _
    have hcomb : (K * x ^ (1 / q)) * x ^ ((q - 1) / q) ≤ A * x ^ ((q - 1) / q) := by
      calc (K * x ^ (1 / q)) * x ^ ((q - 1) / q) = K * x := by rw [mul_assoc, ← hsplit]
        _ ≤ A * x ^ ((q - 1) / q) := h
    have hstep1 := le_of_mul_le_mul_right hcomb hqpow_pos
    have hstep2 : x ^ (1 / q) ≤ A / K := by
      calc x ^ (1 / q) = K⁻¹ * (K * x ^ (1 / q)) := by field_simp [hK.ne']
        _ ≤ K⁻¹ * A := mul_le_mul_of_nonneg_left hstep1 (inv_pos.mpr hK).le
        _ = A / K := by ring
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hx _) hstep2 hq.le
    rwa [← Real.rpow_mul hx, one_div_mul_cancel hq.ne', Real.rpow_one] at hrpow

end LpHardyHelpers

section WeakPrep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma thm2_weak_prep (lam mu p q : ℝ) {Ω : Set M}
    (u : M → ℝ) {ρ φ : M → ℝ} (hp : 1 < p) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ContMDiff I 𝓘(ℝ) 1 (fun x ↦ |φ x| ^ p) ∧
      HasCompactSupport (fun x ↦ |φ x| ^ p) ∧
      tsupport (fun x ↦ |φ x| ^ p) ⊆ Ω ∧
      (∀ x, affineGrad I lam mu u (fun _ : M ↦ (1 : ℝ)) x = 0) ∧
      ((fun x ↦ ρ x ^ (1 - q - 1) * |φ x| ^ p *
          Real.exp ((affineTau E lam mu + lam - mu) * u x)) =
        fun x ↦ |φ x| ^ p / ρ x ^ q * Real.exp ((affineTau E lam mu + lam - mu) * u x)) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hpne : p ≠ 0 := (zero_lt_one.trans hp).ne'
  refine ⟨contMDiff_abs_rpow hp hφ, hasCompactSupport_abs_rpow hpne hφc,
    (tsupport_abs_rpow_subset hpne).trans hφsupp, fun x ↦ ?_, funext fun x ↦ ?_⟩
  · simp [affineGrad_def, TauCeti.Manifold.mgradient_const]
  · by_cases hx : x ∈ Ω
    · have h1 : ρ x ^ (1 - q - 1) = (ρ x ^ q)⁻¹ := by
        rw [← Real.rpow_neg (hρpos x hx).le]; congr 1; ring
      rw [h1, div_eq_mul_inv]; ring
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
      simp [h0, Real.zero_rpow hpne]

end WeakPrep

section Thm2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma integral_abs_rpow_mgradient_affineGrad_rho_le (lam mu p q : ℝ) {Ω : Set M}
    (hΩ : IsOpen Ω) {u ρ φ : M → ℝ} (hp : 1 < p)
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    |∫ x, ρ x ^ (1 - q) *
        inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ |φ y| ^ p) x)
          (affineGrad I lam mu u ρ x) *
        Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M| ≤
      p * ∫ x, |φ x| ^ (p - 1) / ρ x ^ (q - 1) * ‖affineGrad I lam mu u φ x‖ *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let μ := TauCeti.riemannianVolume I M
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpt (x : M) :
      ‖ρ x ^ (1 - q) * inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ |φ y| ^ p) x)
          (affineGrad I lam mu u ρ x) * Real.exp (affineTau E lam mu * u x)‖ ≤
        p * (|φ x| ^ (p - 1) / ρ x ^ (q - 1) * ‖affineGrad I lam mu u φ x‖ *
          Real.exp ((affineTau E lam mu + lam - mu) * u x)) := by
    by_cases hx : x ∈ Ω
    · have hmg : TauCeti.Manifold.mgradient I (fun y ↦ |φ y| ^ p) x =
          (p * |φ x| ^ (p - 2) * φ x) • TauCeti.Manifold.mgradient I φ x :=
        mgradient_abs_rpow hp ((hφ x).mdifferentiableAt one_ne_zero)
      have hgrad_rel : TauCeti.Manifold.mgradient I φ x =
          Real.exp ((lam - mu) * u x) • affineGrad I lam mu u φ x := by
        rw [affineGrad_def, smul_smul, ← Real.exp_add,
          show (lam - mu) * u x + (mu - lam) * u x = 0 by ring, Real.exp_zero, one_smul]
      have hexp : Real.exp ((lam - mu) * u x) * Real.exp (affineTau E lam mu * u x) =
          Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
        rw [← Real.exp_add]; congr 1; ring
      have habs_phi : |(|φ x| ^ (p - 2) * φ x)| = |φ x| ^ (p - 1) := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        by_cases hφx : φ x = 0
        · simp [hφx, Real.zero_rpow hp1.ne']
        · calc |φ x| ^ (p - 2) * |φ x| = |φ x| ^ (p - 2) * |φ x| ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = |φ x| ^ ((p - 2) + 1) := (Real.rpow_add (abs_pos.mpr hφx) (p - 2) 1).symm
            _ = |φ x| ^ (p - 1) := by ring_nf
      have hpow_rho : ρ x ^ (1 - q) = (ρ x ^ (q - 1))⁻¹ := by
        rw [← Real.rpow_neg (hρpos x hx).le]; congr 1; ring
      have hcs := abs_real_inner_le_norm (affineGrad I lam mu u φ x) (affineGrad I lam mu u ρ x)
      rw [hgrad1 x hx, mul_one] at hcs
      rw [Real.norm_eq_abs, hmg, hgrad_rel, real_inner_smul_left, real_inner_smul_left]
      have hrewrite :
          ρ x ^ (1 - q) * ((p * |φ x| ^ (p - 2) * φ x) * (Real.exp ((lam - mu) * u x) *
            inner ℝ (affineGrad I lam mu u φ x) (affineGrad I lam mu u ρ x))) *
            Real.exp (affineTau E lam mu * u x) =
          p * ((|φ x| ^ (p - 2) * φ x) * (ρ x ^ (q - 1))⁻¹ *
            inner ℝ (affineGrad I lam mu u φ x) (affineGrad I lam mu u ρ x) *
            Real.exp ((affineTau E lam mu + lam - mu) * u x)) := by
        rw [← hexp, hpow_rho]; ring
      rw [hrewrite, abs_mul, abs_of_pos hp0, abs_mul, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _),
        abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos (hρpos x hx) _)), habs_phi]
      have hmul_le : |φ x| ^ (p - 1) * (ρ x ^ (q - 1))⁻¹ *
            |inner ℝ (affineGrad I lam mu u φ x) (affineGrad I lam mu u ρ x)| ≤
          |φ x| ^ (p - 1) / ρ x ^ (q - 1) * ‖affineGrad I lam mu u φ x‖ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hcs
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (inv_nonneg.mpr (Real.rpow_nonneg
            (hρpos x hx).le _)))
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hmul_le (Real.exp_pos _).le) hp0.le
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
      have hmg : TauCeti.Manifold.mgradient I (fun y ↦ |φ y| ^ p) x = 0 :=
        mgradient_eq_zero_of_notMem_tsupport fun h ↦
          hx (hφsupp (tsupport_abs_rpow_subset hp0.ne' h))
      simp [h0, hmg, Real.zero_rpow hp1.ne']
  have hint_rhs : Integrable (fun x ↦ p * (|φ x| ^ (p - 1) / ρ x ^ (q - 1) *
      ‖affineGrad I lam mu u φ x‖ * Real.exp ((affineTau E lam mu + lam - mu) * u x))) μ := by
    obtain ⟨hc1, hcs1⟩ := continuous_hasCompactSupport_abs_rpow_div_rpow_mul_exp hΩ hu.continuous
      hρ.continuousOn hρpos hφ.continuous hφc hφsupp (a := p - 1) (s := q - 1)
      (c := affineTau E lam mu + lam - mu) hp1
    have hgn : Continuous (fun x ↦ ‖affineGrad I lam mu u φ x‖) :=
      continuous_norm_affineGrad_of_tsupport_subset lam mu hΩ hu hφ hφsupp
    have heq : (fun x ↦ p * (|φ x| ^ (p - 1) / ρ x ^ (q - 1) *
          ‖affineGrad I lam mu u φ x‖ * Real.exp ((affineTau E lam mu + lam - mu) * u x))) =
        fun x ↦ p * (|φ x| ^ (p - 1) / ρ x ^ (q - 1) *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) *
          ‖affineGrad I lam mu u φ x‖) := by funext x; ring
    rw [heq]
    exact (continuous_const.mul (hc1.mul hgn)).integrable_of_hasCompactSupport
      hcs1.mul_right.mul_left
  have hint_lhs : Integrable (fun x ↦ ρ x ^ (1 - q) *
      inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ |φ y| ^ p) x) (affineGrad I lam mu u ρ x) *
      Real.exp (affineTau E lam mu * u x)) μ := by
    have hsupp_abs : tsupport (fun y ↦ |φ y| ^ p) ⊆ Ω :=
      (tsupport_abs_rpow_subset hp0.ne').trans hφsupp
    refine integrable_of_continuousOn_of_eq_zero_outside
      (hasCompactSupport_abs_rpow hp0.ne' hφc) hΩ hsupp_abs ?_ fun x hx ↦ ?_
    · have hρb : ContinuousOn (fun x ↦ ρ x ^ (1 - q)) Ω :=
        (contMDiffOn_rpow_of_ne (1 - q) hρ fun x hx ↦ (hρpos x hx).ne').continuousOn
      have h1 := continuousOn_mgradient hΩ (contMDiff_abs_rpow hp hφ).contMDiffOn
      have h2 := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn hρ
      have hexp : ContinuousOn (fun x ↦ Real.exp (affineTau E lam mu * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact (hρb.mul (h1.inner_bundle h2)).mul hexp
    · rw [mgradient_eq_zero_of_notMem_tsupport hx, inner_zero_left, mul_zero, zero_mul]
  have h1 := (MeasureTheory.norm_integral_le_integral_norm _).trans
    (MeasureTheory.integral_mono hint_lhs.norm hint_rhs hpt)
  rwa [Real.norm_eq_abs, MeasureTheory.integral_const_mul] at h1

omit [T2Space M] in
private lemma thm2_holder_step (lam mu p q K : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u ρ φ : M → ℝ} (hp : 1 < p) (hq1 : 1 ≤ q) (hqp : q ≤ p) (hK : 0 < K)
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω)
    (hineq : K * ∫ x, |φ x| ^ p / ρ x ^ q * Real.exp ((affineTau E lam mu + lam - mu) * u x)
        ∂TauCeti.riemannianVolume I M ≤
      p * ∫ x, |φ x| ^ (p - 1) / ρ x ^ (q - 1) * ‖affineGrad I lam mu u φ x‖ *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M) :
    ∫ x, |φ x| ^ p / ρ x ^ q * Real.exp ((affineTau E lam mu + lam - mu) * u x)
        ∂TauCeti.riemannianVolume I M ≤
      (p / K) ^ q *
        (∫ x, ‖affineGrad I lam mu u φ x‖ ^ p * Real.exp ((affineTau E lam mu + lam - mu) * u x)
          ∂TauCeti.riemannianVolume I M) ^ (q / p) *
        (∫ x, |φ x| ^ p * Real.exp ((affineTau E lam mu + lam - mu) * u x)
          ∂TauCeti.riemannianVolume I M) ^ ((p - q) / p) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let μ := TauCeti.riemannianVolume I M
  let w : M → ℝ := fun x ↦ Real.exp ((affineTau E lam mu + lam - mu) * u x)
  let Is (s : ℝ) : ℝ := ∫ x, |φ x| ^ p / ρ x ^ s * w x ∂μ
  let G : ℝ := ∫ x, ‖affineGrad I lam mu u φ x‖ ^ p * w x ∂μ
  let I0 : ℝ := ∫ x, |φ x| ^ p * w x ∂μ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hw_pos : ∀ x, 0 < w x := fun x ↦ Real.exp_pos _
  have hw_cont : Continuous w := Real.continuous_exp.comp (continuous_const.mul hu.continuous)
  have hIs_nonneg (s : ℝ) : 0 ≤ Is s :=
    MeasureTheory.integral_nonneg (abs_rpow_div_rpow_mul_exp_nonneg hρpos hφsupp hp0.ne')
  have hG_nonneg : 0 ≤ G := MeasureTheory.integral_nonneg fun x ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw_pos x).le
  have hI0_eq : I0 = Is 0 := by simp [I0, Is]
  have hI0_nonneg : 0 ≤ I0 := hI0_eq ▸ hIs_nonneg 0
  let p' : ℝ := p / (p - 1)
  have hpconj : p.HolderConjugate p' :=
    { inv_add_inv_eq_inv := by dsimp [p']; field_simp [hp0.ne', hp1.ne']; ring
      left_pos := hp0
      right_pos := div_pos hp0 hp1 }
  let f : M → ℝ := fun x ↦ ‖affineGrad I lam mu u φ x‖ * w x ^ (1 / p)
  let g : M → ℝ := fun x ↦ |φ x| ^ (p - 1) / ρ x ^ (q - 1) * w x ^ ((p - 1) / p)
  have hf_cont : Continuous f := (continuous_norm_affineGrad_of_tsupport_subset lam mu hΩ hu hφ
    hφsupp).mul (hw_cont.rpow_const fun x ↦ Or.inl (hw_pos x).ne')
  have hf_cs : HasCompactSupport f := by
    have hn : HasCompactSupport (fun x ↦ ‖affineGrad I lam mu u φ x‖) := by
      refine (hasCompactSupport_affineGrad I lam mu u hφc).of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _))
      exact subset_tsupport _ fun h0 ↦ hx (by dsimp; rw [h0]; exact norm_zero)
    exact hn.mul_right
  have hg_cont_cs : Continuous g ∧ HasCompactSupport g := by
    have hg_eq : g = fun x ↦ |φ x| ^ (p - 1) / ρ x ^ (q - 1) *
        Real.exp (((p - 1) / p * (affineTau E lam mu + lam - mu)) * u x) := by
      funext x; dsimp [g, w]; rw [← Real.exp_mul]; congr 2; ring
    rw [hg_eq]
    exact continuous_hasCompactSupport_abs_rpow_div_rpow_mul_exp hΩ hu.continuous hρ.continuousOn
      hρpos hφ.continuous hφc hφsupp hp1
  have hf_mem : MemLp f (ENNReal.ofReal p) μ := hf_cont.memLp_of_hasCompactSupport hf_cs
  have hg_mem : MemLp g (ENNReal.ofReal p') μ :=
    hg_cont_cs.1.memLp_of_hasCompactSupport hg_cont_cs.2
  have hf0 : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun x ↦
    mul_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos (hw_pos x) _).le
  have hg0 : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall fun x ↦ by
    change 0 ≤ g x
    have hpow : w x ^ ((p - 1) / p) =
        Real.exp (((p - 1) / p * (affineTau E lam mu + lam - mu)) * u x) := by
      dsimp [w]; rw [← Real.exp_mul]; congr 1; ring
    have hgx : g x = |φ x| ^ (p - 1) / ρ x ^ (q - 1) *
        Real.exp (((p - 1) / p * (affineTau E lam mu + lam - mu)) * u x) := by
      dsimp [g]; rw [hpow]
    rw [hgx]
    exact abs_rpow_div_rpow_mul_exp_nonneg hρpos hφsupp hp1.ne' x
  have hholder1 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpconj hf0 hg0 hf_mem hg_mem
  have hfg_eq : (fun x ↦ f x * g x) = fun x ↦ |φ x| ^ (p - 1) / ρ x ^ (q - 1) *
      ‖affineGrad I lam mu u φ x‖ * w x := by
    funext x
    have hweq : w x ^ (1 / p) * w x ^ ((p - 1) / p) = w x := by
      rw [← Real.rpow_add (hw_pos x)]
      have hexp1 : 1 / p + (p - 1) / p = 1 := by field_simp [hp0.ne']; ring
      rw [hexp1, Real.rpow_one]
    calc f x * g x = |φ x| ^ (p - 1) / ρ x ^ (q - 1) * ‖affineGrad I lam mu u φ x‖ *
          (w x ^ (1 / p) * w x ^ ((p - 1) / p)) := by dsimp [f, g]; ring
      _ = _ := by rw [hweq]
  have hfp_eq : (fun x ↦ f x ^ p) = fun x ↦ ‖affineGrad I lam mu u φ x‖ ^ p * w x := by
    funext x; dsimp [f]
    rw [Real.mul_rpow (norm_nonneg _) (Real.rpow_pos_of_pos (hw_pos x) _).le,
      ← Real.rpow_mul (hw_pos x).le]
    have hexp1 : 1 / p * p = 1 := by field_simp [hp0.ne']
    rw [hexp1, Real.rpow_one]
  let r : ℝ := p * (q - 1) / (p - 1)
  have hgp_eq : (fun x ↦ g x ^ p') = fun x ↦ |φ x| ^ p / ρ x ^ r * w x := by
    funext x
    by_cases hx : x ∈ Ω
    · have hρ0 : 0 ≤ ρ x := (hρpos x hx).le
      have hp_exp : (p - 1) * p' = p := by dsimp [p']; field_simp [hp1.ne']
      have hr_exp : (q - 1) * p' = r := by dsimp [p', r]; ring
      have hw_exp : ((p - 1) / p) * p' = 1 := by dsimp [p']; field_simp [hp0.ne', hp1.ne']
      dsimp [g]
      rw [Real.mul_rpow (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg hρ0 _)) (Real.rpow_pos_of_pos (hw_pos x) _).le,
        Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hρ0 _),
        ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hρ0, ← Real.rpow_mul (hw_pos x).le,
        hp_exp, hr_exp, hw_exp, Real.rpow_one]
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
      have hp'0 : p' ≠ 0 := (div_pos hp0 hp1).ne'
      simp [g, h0, Real.zero_rpow hp1.ne', Real.zero_rpow hp'0, Real.zero_rpow hp0.ne']
  rw [hfg_eq, hfp_eq, hgp_eq] at hholder1
  change K * Is q ≤ p * ∫ x, |φ x| ^ (p - 1) / ρ x ^ (q - 1) *
    ‖affineGrad I lam mu u φ x‖ * w x ∂μ at hineq
  have hineq1 : K * Is q ≤ p * G ^ (1 / p) * Is r ^ ((p - 1) / p) := by
    have h1p' : 1 / p' = (p - 1) / p := by dsimp [p']; field_simp [hp0.ne', hp1.ne']
    change ∫ x, _ ∂μ ≤ G ^ (1 / p) * Is r ^ (1 / p') at hholder1
    rw [h1p'] at hholder1
    nlinarith
  rcases eq_or_lt_of_le hq1 with rfl | hq1_lt
  · have hr0 : r = 0 := by simp [r]
    rw [hr0, ← hI0_eq] at hineq1
    have hdiv : Is 1 ≤ (p / K) * G ^ (1 / p) * I0 ^ ((p - 1) / p) := by
      calc Is 1 = K⁻¹ * (K * Is 1) := by field_simp [hK.ne']
        _ ≤ K⁻¹ * (p * G ^ (1 / p) * I0 ^ ((p - 1) / p)) :=
          mul_le_mul_of_nonneg_left hineq1 (inv_pos.mpr hK).le
        _ = (p / K) * G ^ (1 / p) * I0 ^ ((p - 1) / p) := by ring
    change Is 1 ≤ (p / K) ^ (1 : ℝ) * G ^ (1 / p) * I0 ^ ((p - 1) / p)
    rwa [Real.rpow_one]
  · rcases eq_or_lt_of_le hqp with rfl | hqp_lt
    · have hrp : r = q := by dsimp [r]; field_simp [hp1.ne']
      rw [hrp] at hineq1
      have hres := le_div_rpow_of_mul_le_mul_rpow (hIs_nonneg q) hK
        (mul_nonneg hp0.le (Real.rpow_nonneg hG_nonneg _)) hq0 hineq1
      rw [mul_div_right_comm,
        Real.mul_rpow (div_pos hp0 hK).le (Real.rpow_nonneg hG_nonneg _),
        ← Real.rpow_mul hG_nonneg, one_div_mul_cancel hq0.ne', Real.rpow_one] at hres
      change Is q ≤ (q / K) ^ q * G ^ (q / q) * I0 ^ ((q - q) / q)
      rwa [div_self hq0.ne', sub_self, zero_div, Real.rpow_zero, Real.rpow_one, mul_one]
    · let θ : ℝ := p * (q - 1) / ((p - 1) * q)
      have hθ0 : 0 < θ := div_pos (mul_pos hp0 (sub_pos.mpr hq1_lt)) (mul_pos hp1 hq0)
      have h1θ : 1 - θ = (p - q) / ((p - 1) * q) := by
        dsimp [θ]; field_simp [hp1.ne', hq0.ne']; ring
      have hθ1 : θ < 1 := sub_pos.mp (h1θ ▸ div_pos (sub_pos.mpr hqp_lt) (mul_pos hp1 hq0))
      have hinterp := integral_abs_rpow_div_rpow_mul_exp_interp μ hΩ hu.continuous hρ.continuousOn
        hρpos hφ.continuous hφc hφsupp (s := q) (c := affineTau E lam mu + lam - mu) hp0 hθ0 hθ1
      have hθq : θ * q = r := by dsimp [θ, r]; field_simp [hp1.ne', hq0.ne']
      rw [hθq] at hinterp
      have hIsr_rpow := Real.rpow_le_rpow (hIs_nonneg r) hinterp (div_pos hp1 hp0).le
      rw [Real.mul_rpow (Real.rpow_nonneg (hIs_nonneg q) _) (Real.rpow_nonneg hI0_nonneg _),
        ← Real.rpow_mul (hIs_nonneg q), ← Real.rpow_mul hI0_nonneg] at hIsr_rpow
      have he1 : θ * ((p - 1) / p) = (q - 1) / q := by
        dsimp [θ]; field_simp [hp0.ne', hp1.ne', hq0.ne']
      have he2 : (1 - θ) * ((p - 1) / p) = (p - q) / (p * q) := by
        rw [h1θ]; field_simp [hp0.ne', hp1.ne', hq0.ne']
      rw [he1, he2] at hIsr_rpow
      have hcomb : K * Is q ≤
          (p * G ^ (1 / p) * I0 ^ ((p - q) / (p * q))) * Is q ^ ((q - 1) / q) := by
        calc K * Is q ≤ p * G ^ (1 / p) * Is r ^ ((p - 1) / p) := hineq1
          _ ≤ p * G ^ (1 / p) * (Is q ^ ((q - 1) / q) * I0 ^ ((p - q) / (p * q))) :=
            mul_le_mul_of_nonneg_left hIsr_rpow
              (mul_nonneg hp0.le (Real.rpow_nonneg hG_nonneg _))
          _ = _ := by ring
      have hA_nn : 0 ≤ p * G ^ (1 / p) * I0 ^ ((p - q) / (p * q)) :=
        mul_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg hG_nonneg _))
          (Real.rpow_nonneg hI0_nonneg _)
      have hres := le_div_rpow_of_mul_le_mul_rpow (hIs_nonneg q) hK hA_nn hq0 hcomb
      have hdiv_rw : (p * G ^ (1 / p) * I0 ^ ((p - q) / (p * q))) / K =
          (p / K) * G ^ (1 / p) * I0 ^ ((p - q) / (p * q)) := by ring
      rw [hdiv_rw, Real.mul_rpow (mul_nonneg (div_pos hp0 hK).le (Real.rpow_nonneg hG_nonneg _))
          (Real.rpow_nonneg hI0_nonneg _),
        Real.mul_rpow (div_pos hp0 hK).le (Real.rpow_nonneg hG_nonneg _),
        ← Real.rpow_mul hG_nonneg, ← Real.rpow_mul hI0_nonneg] at hres
      have hgp : 1 / p * q = q / p := by ring
      have hi0p : (p - q) / (p * q) * q = (p - q) / p := by field_simp [hp0.ne', hq0.ne']
      rwa [hgp, hi0p] at hres

private lemma thm2_le_ge_one (lam mu p q C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u ρ φ : M → ℝ} (hp : 1 < p) (hq1 : 1 ≤ q) (hqp : q ≤ p) (hK : 0 < q - C - 1)
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianLe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ∫ x, |φ x| ^ p / ρ x ^ q * Real.exp ((affineTau E lam mu + lam - mu) * u x)
        ∂TauCeti.riemannianVolume I M ≤
      (p / (q - C - 1)) ^ q *
        (∫ x, ‖affineGrad I lam mu u φ x‖ ^ p * Real.exp ((affineTau E lam mu + lam - mu) * u x)
          ∂TauCeti.riemannianVolume I M) ^ (q / p) *
        (∫ x, |φ x| ^ p * Real.exp ((affineTau E lam mu + lam - mu) * u x)
          ∂TauCeti.riemannianVolume I M) ^ ((p - q) / p) := by
  obtain ⟨hη, hηc, hηsupp, hga, hrhs_eq⟩ := thm2_weak_prep lam mu p q u hp hρpos hφ hφc hφsupp
  have hweak := neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_le lam mu C (1 - q) hΩ hu
    (contMDiffOn_const (c := (1 : ℝ))) (fun _ _ ↦ zero_le_one) hρ hρpos hgrad1 hΔ
    hη hηc hηsupp (fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
  simp only [one_mul, hga, inner_zero_left, mul_zero, zero_mul, MeasureTheory.integral_zero,
    add_zero, hrhs_eq] at hweak
  have habs := integral_abs_rpow_mgradient_affineGrad_rho_le lam mu p q hΩ hp hu hρ hρpos hgrad1
    hφ hφc hφsupp
  have hle_abs := le_abs_self (∫ x, ρ x ^ (1 - q) *
    inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ |φ y| ^ p) x) (affineGrad I lam mu u ρ x) *
    Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M)
  have hineq : (q - C - 1) * ∫ x, |φ x| ^ p / ρ x ^ q *
      Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      p * ∫ x, |φ x| ^ (p - 1) / ρ x ^ (q - 1) * ‖affineGrad I lam mu u φ x‖ *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
    linarith [show -(C + (1 - q)) = q - C - 1 by ring]
  exact thm2_holder_step lam mu p q (q - C - 1) hΩ hp hq1 hqp hK hu hρ hρpos hφ hφc hφsupp hineq

/-- **Affine $L^p$-Hardy inequality**, subharmonic weight case (`thm2(i)`):
when $\Delta^D \rho \leq \frac{C}{\rho}V^{\lambda-\mu}$, $1 < p$, $0 \leq q \leq p$, and
$q - C - 1 > 0$,
$$\int_M \frac{|\phi|^p}{\rho^q} V^{\tau+\lambda-\mu}\,dv_g \leq
\left(\frac{p}{q-C-1}\right)^q
\left(\int_M |\nabla^D\phi|^p V^{\tau+\lambda-\mu}\,dv_g\right)^{\frac{q}{p}}
\left(\int_M |\phi|^p V^{\tau+\lambda-\mu}\,dv_g\right)^{\frac{p-q}{p}}.$$ -/
theorem thm2_le (lam mu p q C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u ρ φ : M → ℝ} (hp : 1 < p) (hq0 : 0 ≤ q) (hqp : q ≤ p) (hK : 0 < q - C - 1)
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianLe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ∫ x, |φ x| ^ p / ρ x ^ q * Real.exp ((affineTau E lam mu + lam - mu) * u x)
        ∂TauCeti.riemannianVolume I M ≤
      (p / (q - C - 1)) ^ q *
        (∫ x, ‖affineGrad I lam mu u φ x‖ ^ p * Real.exp ((affineTau E lam mu + lam - mu) * u x)
          ∂TauCeti.riemannianVolume I M) ^ (q / p) *
        (∫ x, |φ x| ^ p * Real.exp ((affineTau E lam mu + lam - mu) * u x)
          ∂TauCeti.riemannianVolume I M) ^ ((p - q) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · simp [hp0.ne']
  · by_cases hq1 : 1 ≤ q
    · exact thm2_le_ge_one lam mu p q C hΩ hp hq1 hqp hK hu hρ hρpos hgrad1 hΔ hφ hφc hφsupp
    · have hqlt1 : q < 1 := lt_of_not_ge hq1
      have hK1 : 0 < 1 - C - 1 := by linarith
      have h1 := thm2_le_ge_one lam mu p 1 C hΩ hp le_rfl hp.le hK1 hu hρ hρpos hgrad1 hΔ
        hφ hφc hφsupp
      let μ := TauCeti.riemannianVolume I M
      let w : M → ℝ := fun x ↦ Real.exp ((affineTau E lam mu + lam - mu) * u x)
      have hhold := integral_abs_rpow_div_rpow_mul_exp_interp μ hΩ hu.continuous hρ.continuousOn
        hρpos hφ.continuous hφc hφsupp (s := 1) (c := affineTau E lam mu + lam - mu)
        hp0 hqpos hqlt1
      simp only [mul_one, Real.rpow_one] at hhold h1
      have hI0_nn : 0 ≤ ∫ x, |φ x| ^ p * w x ∂μ := MeasureTheory.integral_nonneg fun x ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le
      have hG_nn : 0 ≤ ∫ x, ‖affineGrad I lam mu u φ x‖ ^ p * w x ∂μ :=
        MeasureTheory.integral_nonneg fun x ↦
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
      have hI1_nn : 0 ≤ ∫ x, |φ x| ^ p / ρ x * w x ∂μ :=
        MeasureTheory.integral_nonneg fun x ↦ show 0 ≤ |φ x| ^ p / ρ x * w x from by
          simpa only [Real.rpow_one] using
            abs_rpow_div_rpow_mul_exp_nonneg (s := 1) (c := affineTau E lam mu + lam - mu)
              hρpos hφsupp hp0.ne' x
      have hpow_q := Real.rpow_le_rpow hI1_nn h1 hqpos.le
      rw [Real.mul_rpow (mul_nonneg (div_pos hp0 hK1).le (Real.rpow_nonneg hG_nn _))
          (Real.rpow_nonneg hI0_nn _),
        Real.mul_rpow (div_pos hp0 hK1).le (Real.rpow_nonneg hG_nn _),
        ← Real.rpow_mul hG_nn, ← Real.rpow_mul hI0_nn] at hpow_q
      have hconst : (p / (1 - C - 1)) ^ q ≤ (p / (q - C - 1)) ^ q :=
        Real.rpow_le_rpow (div_pos hp0 hK1).le
          (div_le_div_of_nonneg_left hp0.le hK (by linarith)) hqpos.le
      have hcomb : ∫ x, |φ x| ^ p / ρ x ^ q * w x ∂μ ≤
          (p / (1 - C - 1)) ^ q * (∫ x, ‖affineGrad I lam mu u φ x‖ ^ p * w x ∂μ) ^ (1 / p * q) *
            ((∫ x, |φ x| ^ p * w x ∂μ) ^ ((p - 1) / p * q) *
              (∫ x, |φ x| ^ p * w x ∂μ) ^ (1 - q)) := by
        calc ∫ x, |φ x| ^ p / ρ x ^ q * w x ∂μ
            ≤ (∫ x, |φ x| ^ p / ρ x * w x ∂μ) ^ q * (∫ x, |φ x| ^ p * w x ∂μ) ^ (1 - q) := hhold
          _ ≤ ((p / (1 - C - 1)) ^ q *
                (∫ x, ‖affineGrad I lam mu u φ x‖ ^ p * w x ∂μ) ^ (1 / p * q) *
                (∫ x, |φ x| ^ p * w x ∂μ) ^ ((p - 1) / p * q)) *
                (∫ x, |φ x| ^ p * w x ∂μ) ^ (1 - q) :=
              mul_le_mul_of_nonneg_right hpow_q (Real.rpow_nonneg hI0_nn _)
          _ = _ := by ring
      have hexp_sum : (p - 1) / p * q + (1 - q) = (p - q) / p := by
        field_simp [hp0.ne']; ring
      have hexp_ne : (p - 1) / p * q + (1 - q) ≠ 0 := by
        rw [hexp_sum]
        exact (div_pos (sub_pos.mpr (hqlt1.trans hp)) hp0).ne'
      have hexp_I0 : (∫ x, |φ x| ^ p * w x ∂μ) ^ ((p - 1) / p * q) *
            (∫ x, |φ x| ^ p * w x ∂μ) ^ (1 - q) =
          (∫ x, |φ x| ^ p * w x ∂μ) ^ ((p - q) / p) := by
        rw [← Real.rpow_add' hI0_nn hexp_ne, hexp_sum]
      have hgp : 1 / p * q = q / p := by ring
      rw [hexp_I0, hgp] at hcomb
      exact hcomb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hG_nn _)) (Real.rpow_nonneg hI0_nn _))

/-- **Affine $L^p$-Hardy inequality**, superharmonic weight case (`thm2(ii)`): when $\Delta^D
\rho \geq \frac{C}{\rho}V^{\lambda-\mu}$, $1 < p$,
$(q = 0 \lor 1 \leq q) \land q \leq p$, and $C + 1 - q > 0$,
$$\int_M \frac{|\phi|^p}{\rho^q} V^{\tau+\lambda-\mu}\,dv_g \leq
\left(\frac{p}{C+1-q}\right)^q
\left(\int_M |\nabla^D\phi|^p V^{\tau+\lambda-\mu}\,dv_g\right)^{\frac{q}{p}}
\left(\int_M |\phi|^p V^{\tau+\lambda-\mu}\,dv_g\right)^{\frac{p-q}{p}}.$$
(Note: the source paper states `0 ≤ q ≤ p`, which fails for `0 < q < 1`; see
`README.md#formalization-notes`.) -/
theorem thm2_ge (lam mu p q C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u ρ φ : M → ℝ} (hp : 1 < p) (hq : q = 0 ∨ 1 ≤ q) (hqp : q ≤ p) (hK : 0 < C + 1 - q)
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ∫ x, |φ x| ^ p / ρ x ^ q * Real.exp ((affineTau E lam mu + lam - mu) * u x)
        ∂TauCeti.riemannianVolume I M ≤
      (p / (C + 1 - q)) ^ q *
        (∫ x, ‖affineGrad I lam mu u φ x‖ ^ p * Real.exp ((affineTau E lam mu + lam - mu) * u x)
          ∂TauCeti.riemannianVolume I M) ^ (q / p) *
        (∫ x, |φ x| ^ p * Real.exp ((affineTau E lam mu + lam - mu) * u x)
          ∂TauCeti.riemannianVolume I M) ^ ((p - q) / p) := by
  rcases hq with rfl | hq1
  · simp [(zero_lt_one.trans hp).ne']
  · obtain ⟨hη, hηc, hηsupp, hga, hlhs_eq⟩ := thm2_weak_prep lam mu p q u hp hρpos hφ hφc hφsupp
    have hweak := neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_ge lam mu C (1 - q) hΩ hu
      (contMDiffOn_const (c := (1 : ℝ))) (fun _ _ ↦ zero_le_one) hρ hρpos hgrad1 hΔ
      hη hηc hηsupp (fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
    simp only [one_mul, hga, inner_zero_left, mul_zero, zero_mul, MeasureTheory.integral_zero,
      add_zero, hlhs_eq] at hweak
    have habs := integral_abs_rpow_mgradient_affineGrad_rho_le lam mu p q hΩ hp hu hρ hρpos hgrad1
      hφ hφc hφsupp
    have hle_abs := neg_le_abs (∫ x, ρ x ^ (1 - q) *
      inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ |φ y| ^ p) x) (affineGrad I lam mu u ρ x) *
      Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M)
    have hineq : (C + 1 - q) * ∫ x, |φ x| ^ p / ρ x ^ q *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
        p * ∫ x, |φ x| ^ (p - 1) / ρ x ^ (q - 1) * ‖affineGrad I lam mu u φ x‖ *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
      linarith [show C + (1 - q) = C + 1 - q by ring]
    exact thm2_holder_step lam mu p q (C + 1 - q) hΩ hp hq1 hqp hK hu hρ hρpos hφ hφc hφsupp hineq

end Thm2

end Papers.arxiv_2402_01101

end
