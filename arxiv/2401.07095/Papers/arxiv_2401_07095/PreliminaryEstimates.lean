module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On global
   solutions of quasilinear second-order elliptic inequalities", arXiv:2401.07095 (v1),
   https://arxiv.org/abs/2401.07095. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.CaratheodoryKato
public import PaperLib.Analysis.EllipticPDE.CaratheodoryWeakHarnack
public import PaperLib.Analysis.EllipticPDE.QuasilinearCaccioppoli
public import Papers.arxiv_2401_07095.Basic

import PaperLib.Analysis.NonlinearPotentialPDE.MoserCaccioppoli

/-!
# Preliminary Estimates for Global Carathéodory Elliptic Supersolutions

Under standard Lean axioms, this module formalizes all preliminary estimates of Section 3 of
Kon'kov–Shishkov (`arXiv:2401.07095v1`):

1. **Euclidean annuli** `annulus N r = Metric.ball 0 (2 * r) \ Metric.ball 0 r` and their
   volume formula `volume_annulus_eq`.
2. **Generalized Kato inequality** (`lemma_3_1`, `\label{L3.1}`) and **sublevel truncation
   supersolution** (`corollary_3_1`, `\label{C3.1}`): `u_ε = min u ε` satisfies
   `-div A(x, ∇ u_ε) ≥ χ_{Ω_ε} f(u)` in `ℝ^[N]`.
3. **Scale-invariant weak Harnack inequality** (`lemma_3_2`, `\label{L3.2}`) and the positivity
   dichotomy `ae_pos_of_isGlobalHomogSupersol_of_not_ae_zero`: every non-zero nonnegative global
   homogeneous supersolution has strictly positive essential infimum on every ball `B(0, r)` and
   is positive a.e. on `ℝ^[N]`.
4. **Scale-invariant annular Caccioppoli estimate** (`lemma_3_3`, `\label{L3.3}`) for `λ > p - 1`.
5. **Asymptotic full density of sublevel sets** (`lemma_3_4`, `\label{L3.4}`):
   `lim_{r → ∞} volume(Ω_ε ∩ B_r) / volume(B_r) = 1`, together with the quantitative lower density
   bounds on both balls `B_r` and annuli `A_r` (`exists_r0_sublevel_ball_annulus_density`).
6. **Combined integral-to-infimum estimate** (`corollary_3_2`, `\label{C3.2}`):
   `|B_r|⁻¹ ∫_{Ω_ε ∩ B_r} f(u) ≤ C r^{-p} (essInfBall 0 r u_ε)^{p - 1}`.

## Main declarations

* `Papers.«arxiv-2401.07095».annulus`, `Papers.«arxiv-2401.07095».mem_annulus_iff`,
  `Papers.«arxiv-2401.07095».volume_annulus_eq`
* `Papers.«arxiv-2401.07095».lemma_3_1`
* `Papers.«arxiv-2401.07095».corollary_3_1`
* `Papers.«arxiv-2401.07095».lemma_3_2`,
  `Papers.«arxiv-2401.07095».ae_pos_of_isGlobalHomogSupersol_of_not_ae_zero`
* `Papers.«arxiv-2401.07095».lemma_3_3`
* `Papers.«arxiv-2401.07095».lemma_3_4`,
  `Papers.«arxiv-2401.07095».exists_r0_sublevel_ball_annulus_density`
* `Papers.«arxiv-2401.07095».corollary_3_2`

## Source correspondence

* `main.tex` (`arXiv:2401.07095v1`) Section 3 (`\label{L3.1}`,
  `\label{C3.1}`, `\label{L3.2}`, `\label{L3.3}`, `\label{L3.4}`, `\label{C3.2}`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2401_07095

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

/-! ### 1. Euclidean Annuli and Volume Identities -/

section Annulus

/-- Origin-centered open-minus-open dyadic annulus `A_r = B(0, 2 r) \ B(0, r)` in `ℝ^[N]`. -/
def annulus (N : ℕ) (r : ℝ) : Set ℝ^[N] :=
  Metric.ball (0 : ℝ^[N]) (2 * r) \ Metric.ball (0 : ℝ^[N]) r

/-- Definitional equality for `annulus`. -/
theorem annulus_def (N : ℕ) (r : ℝ) :
    annulus N r = Metric.ball (0 : ℝ^[N]) (2 * r) \ Metric.ball (0 : ℝ^[N]) r := by rfl

/-- Membership characterization for `annulus`. -/
@[simp, grind =]
theorem mem_annulus_iff {N : ℕ} {r : ℝ} {x : ℝ^[N]} :
    x ∈ annulus N r ↔ r ≤ ‖x‖ ∧ ‖x‖ < 2 * r := by
  simp only [annulus, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt, and_comm]

/-- `annulus N r` is measurable. -/
theorem measurableSet_annulus (N : ℕ) (r : ℝ) : MeasurableSet (annulus N r) :=
  measurableSet_ball.diff measurableSet_ball

/-- Real Lebesgue volume of `Metric.ball x₀ r` scales as `r ^ N * volume.real (ball 0 1)`. -/
theorem volume_real_ball_eq {N : ℕ} (x₀ : ℝ^[N]) {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball x₀ r)).toReal = r ^ N * (volume (Metric.ball (0 : ℝ^[N]) 1)).toReal := by
  rw [TauCeti.PDE.volume_ball_eq_ofReal_pow x₀ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le N)]

/-- Real Lebesgue volume of `annulus N r` equals
`(2 ^ N - 1) * (volume (Metric.ball (0 : ℝ^[N]) r)).toReal`. -/
theorem volume_annulus_eq {N : ℕ} {r : ℝ} (hr : 0 < r) :
    (volume (annulus N r)).toReal =
      ((2 : ℝ) ^ N - 1) * (volume (Metric.ball (0 : ℝ^[N]) r)).toReal := by
  have hsub : Metric.ball (0 : ℝ^[N]) r ⊆ Metric.ball (0 : ℝ^[N]) (2 * r) :=
    Metric.ball_subset_ball (by linarith)
  have hdiff : volume (annulus N r) =
      volume (Metric.ball (0 : ℝ^[N]) (2 * r)) - volume (Metric.ball (0 : ℝ^[N]) r) :=
    measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne
  rw [hdiff, ENNReal.toReal_sub_of_le (measure_mono hsub) measure_ball_lt_top.ne,
    volume_real_ball_eq 0 (by positivity), volume_real_ball_eq 0 hr, mul_pow]
  ring

private lemma nullMeasurableSet_sublevelSet_of_isLocW1pOn {N : ℕ} {p ε : ℝ}
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]}
    (hloc : EllipticPDE.IsLocW1pOn p (⊤ : Opens ℝ^[N]) u grad_u) :
    NullMeasurableSet (sublevelSet ε u) volume := by
  have hm : AEMeasurable u volume := by
    have h1 := (EllipticPDE.isLocW1pOn_iff.mp hloc).1.locallyIntegrableOn.aestronglyMeasurable
    simpa only [Opens.coe_top, Measure.restrict_univ] using h1.aemeasurable
  have heq : sublevelSet ε u = u ⁻¹' Iio ε := by rw [sublevelSet_def]; rfl
  rw [heq]
  exact hm.nullMeasurable measurableSet_Iio

end Annulus

/-! ### 2. Generalized Kato Inequality and Sublevel Truncation (Lemma 3.1, Corollary 3.1) -/

section KatoAndTruncation

/-- **Generalized Kato inequality**: if `v ∈ W^{1,p}_loc(Ω)` satisfies `div A(x, ∇v) ≥ a` in an
open set `Ω ⊆ ℝ^[N]`, then its positive part `v₊ = max v 0` satisfies
`div A(x, ∇v₊) ≥ 1_{Ω ∩ {v > 0}} a` in `Ω`. -/
theorem lemma_3_1 {N : ℕ} {Ω : Opens ℝ^[N]} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p C₁ C₂ : ℝ}
    (hA : EllipticPDE.IsCaratheodoryPElliptic (Ω : Set ℝ^[N]) A p C₁ C₂)
    {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ}
    (hsub : EllipticPDE.IsCaratheodoryDivSubsol Ω A p v grad_v a) :
    EllipticPDE.IsCaratheodoryDivSubsol Ω A p (fun x ↦ max (v x) 0)
      (((Ω : Set ℝ^[N]) ∩ {x | 0 < v x}).indicator grad_v)
      (((Ω : Set ℝ^[N]) ∩ {x | 0 < v x}).indicator a) :=
  EllipticPDE.caratheodory_generalized_kato hA hsub

/-- **Sublevel truncation supersolution**: if `u` is a nonnegative global supersolution of
`-div A(x, ∇u) ≥ f(u)` in `ℝ^[N]`, then for any `ε ≥ 0` the sublevel truncation `u_ε = min u ε`
(`= χ_{Ω_ε} u + (1 - χ_{Ω_ε}) ε`) is nonnegative a.e. and satisfies
`-div A(x, ∇u_ε) ≥ χ_{Ω_ε} f(u)` in `ℝ^[N]`. -/
theorem corollary_3_1 {N : ℕ} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p C₁ C₂ ε : ℝ}
    (hA : EllipticPDE.IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂)
    (hε : 0 ≤ ε) {f : ℝ → ℝ} {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]}
    (hsol : IsGlobalSupersol A p f u grad_u) :
    (∀ᵐ x ∂volume, 0 ≤ sublevelTrunc ε u x) ∧
      EllipticPDE.IsCaratheodoryEllipticSupersol (⊤ : Opens ℝ^[N]) A p
        (sublevelTrunc ε u)
        ((sublevelSet ε u).indicator grad_u)
        ((sublevelSet ε u).indicator (fun x ↦ f (u x))) := by
  obtain ⟨hu_nn, hsup⟩ := isGlobalSupersol_iff.mp hsol
  have hA_top : EllipticPDE.IsCaratheodoryPElliptic ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]) A p C₁ C₂ := by
    simpa only [Opens.coe_top] using hA
  have hmin := EllipticPDE.caratheodory_supersol_min_const hA_top hsup ε
  have hset : {x : ℝ^[N] | x ∈ ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]) ∧ u x < ε} = sublevelSet ε u := by
    ext x; simp [mem_sublevelSet_iff]
  rw [hset, ← sublevelTrunc_def] at hmin
  exact ⟨sublevelTrunc_ae_nonneg_of_ae_nonneg hε hu_nn, hmin⟩

/-- Under `f ≥ 0` on `[0, ∞)` and `ε ≥ 0`, the sublevel truncation `sublevelTrunc ε u` of a global
supersolution is also a nonnegative global homogeneous supersolution `-div A(x, ∇u_ε) ≥ 0`. -/
theorem isGlobalHomogSupersol_sublevelTrunc {N : ℕ} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p C₁ C₂ ε : ℝ}
    (hA : EllipticPDE.IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂)
    (hε : 0 ≤ ε) {f : ℝ → ℝ} (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t)
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]}
    (hsol : IsGlobalSupersol A p f u grad_u) :
    IsGlobalHomogSupersol A p (sublevelTrunc ε u) ((sublevelSet ε u).indicator grad_u) := by
  obtain ⟨hu_nn, _⟩ := isGlobalSupersol_iff.mp hsol
  obtain ⟨hnn, hsup⟩ := corollary_3_1 hA hε hsol
  have hsup' := EllipticPDE.isCaratheodoryEllipticSupersol_iff.mp hsup
  refine isGlobalHomogSupersol_iff.mpr ⟨hnn, EllipticPDE.isCaratheodoryEllipticSupersol_iff.mpr
    ⟨hsup'.1, locallyIntegrableOn_const 0, fun φ hφ ↦ ?_⟩⟩
  obtain ⟨hiA, _, hle⟩ := hsup'.2.2 φ hφ
  have hi0 : Integrable (fun x : ℝ^[N] ↦ (0 : ℝ^[N] → ℝ) x * φ x)
      (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])) := by
    have heq : (fun x : ℝ^[N] ↦ (0 : ℝ^[N] → ℝ) x * φ x) = 0 := by ext x; simp
    rw [heq]
    exact integrable_zero ℝ^[N] ℝ (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]))
  refine ⟨hiA, hi0, ?_⟩
  have h0_le : 0 ≤ ∫ x in ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]),
      (sublevelSet ε u).indicator (fun z ↦ f (u z)) x * φ x ∂volume := by
    refine integral_nonneg_of_ae ?_
    have hu_top : ∀ᵐ x ∂(volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])), 0 ≤ u x := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hu_nn
    filter_upwards [hu_top] with x hx
    exact mul_nonneg (indicator_nonneg (fun _ _ ↦ hf_nonneg (u x) hx) x) (hφ x)
  simpa using h0_le.trans hle

end KatoAndTruncation

/-! ### 3. Weak Harnack and Annular Caccioppoli Estimates (Lemmas 3.2 and 3.3) -/

section WeakHarnackAndCaccioppoli

/-- **Scale-invariant weak Harnack inequality**: for `1 < p < N`, `C₁, C₂ > 0`, and
`0 < lam < N * (p - 1) / (N - p)`, there exists `C > 0` (depending only on `N, p, lam, C₁, C₂`)
such that for every Carathéodory `p`-elliptic operator `A` on `ℝ^[N]`, every nonnegative global
homogeneous supersolution `u` of `-div A(x, ∇u) ≥ 0`, and every `r > 0`, `u ^ lam` is integrable
on `B(0, 2 r)` and
`(|B(0, 2 r)|⁻¹ ∫_{B(0, 2 r)} u ^ lam) ^ (1 / lam) ≤ C * essInfBall 0 r u`. -/
theorem lemma_3_2 {N : ℕ} {p C₁ C₂ lam : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hlam : 0 < lam)
    (hlam_hi : lam < (N : ℝ) * (p - 1) / ((N : ℝ) - p)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]},
        EllipticPDE.IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂ →
        IsGlobalHomogSupersol A p u grad_u →
        ∀ {r : ℝ}, 0 < r →
          IntegrableOn (fun x ↦ u x ^ lam) (Metric.ball (0 : ℝ^[N]) (2 * r)) volume ∧
          (((volume (Metric.ball (0 : ℝ^[N]) (2 * r))).toReal)⁻¹ *
              ∫ x in Metric.ball (0 : ℝ^[N]) (2 * r), u x ^ lam ∂volume) ^ (1 / lam) ≤
            C * essInfBall (0 : ℝ^[N]) r u := by
  have : NeZero N := ⟨by
    intro h0; subst h0; simp at hpN; linarith⟩
  obtain ⟨C, hC, hWH⟩ := EllipticPDE.caratheodory_weakHarnack_global_real (N := N) hp hC₁ hC₂
    hlam (fun _ ↦ hlam_hi)
  refine ⟨C, hC, fun {_ u _} hA hsol {r} hr ↦ ?_⟩
  obtain ⟨hu_nn, hsup⟩ := isGlobalHomogSupersol_iff.mp hsol
  exact hWH hA hsup hu_nn (Eventually.of_forall fun _ ↦ le_rfl) (0 : ℝ^[N]) hr

/-- **Positivity dichotomy**: for `p < N` and any Carathéodory `p`-elliptic operator `A` on
`ℝ^[N]`, every non-zero nonnegative global homogeneous supersolution `u` has
`0 < essInfBall 0 r u` for every `r > 0` and satisfies `0 < u x` for a.e. `x ∈ ℝ^[N]`. -/
theorem ae_pos_of_isGlobalHomogSupersol_of_not_ae_zero {N : ℕ} {p C₁ C₂ : ℝ}
    (hpN : p < (N : ℝ)) {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]}
    (hA : EllipticPDE.IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂)
    (hsol : IsGlobalHomogSupersol A p u grad_u) (hne : ¬ (u =ᵐ[volume] 0)) :
    (∀ r > 0, 0 < essInfBall (0 : ℝ^[N]) r u) ∧ (∀ᵐ x ∂volume, 0 < u x) := by
  have : NeZero N := ⟨by
    intro h0; subst h0; simp at hpN
    linarith [(EllipticPDE.isCaratheodoryPElliptic_iff.mp hA).1]⟩
  obtain ⟨hu_nn, hsup⟩ := isGlobalHomogSupersol_iff.mp hsol
  exact EllipticPDE.caratheodory_ae_pos_of_not_ae_zero hA hsup hu_nn
    (Eventually.of_forall fun _ ↦ le_rfl) hne

/-- **Scale-invariant annular Caccioppoli inequality**: for `N ≥ 1`, `1 < p`, `C₁, C₂ > 0`, and
`p - 1 < lam`, there exists `C > 0` (depending only on `N, p, lam, C₁, C₂`) such that for every
nonnegative global weak supersolution `-div A(x, ∇u) ≥ a` (`a ≥ 0` a.e.) with
`u ^ lam ∈ L¹_loc(ℝ^[N])` and every `r > 0`,
`|B(0, r)|⁻¹ ∫_{B(0, r)} a ≤ C * r ^ (-p) * (|A_r|⁻¹ ∫_{A_r} u ^ lam) ^ ((p - 1) / lam)`. -/
theorem lemma_3_3 {N : ℕ} [NeZero N] {p C₁ C₂ lam : ℝ} (hp : 1 < p) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hlam : p - 1 < lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ},
        EllipticPDE.IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂ →
        EllipticPDE.IsCaratheodoryEllipticSupersol (⊤ : Opens ℝ^[N]) A p u grad_u a →
        (∀ᵐ x ∂volume, 0 ≤ u x) →
        (∀ᵐ x ∂volume, 0 ≤ a x) →
        LocallyIntegrable (fun x ↦ u x ^ lam) volume →
        ∀ {r : ℝ}, 0 < r →
          ((volume (Metric.ball (0 : ℝ^[N]) r)).toReal)⁻¹ *
              ∫ x in Metric.ball (0 : ℝ^[N]) r, a x ∂volume ≤
            C * r ^ (-p) *
              (((volume (annulus N r)).toReal)⁻¹ *
                ∫ x in annulus N r, u x ^ lam ∂volume) ^ ((p - 1) / lam) := by
  obtain ⟨C, hC, hcac⟩ := EllipticPDE.caratheodory_annular_caccioppoli (N := N) hp hC₁ hC₂ hlam
  refine ⟨C, hC, fun {_ u _ _} hA hsol hu ha hloc {r} hr ↦ ?_⟩
  have hB2 : IntegrableOn (fun x ↦ u x ^ lam) (Metric.ball (0 : ℝ^[N]) (2 * r)) volume :=
    (hloc.integrableOn_isCompact (isCompact_closedBall 0 (2 * r))).mono_set ball_subset_closedBall
  simpa only [annulus_def, Measure.real] using
    hcac (by simpa only [Opens.coe_top] using hA) hsol (x₀ := (0 : ℝ^[N])) hr (Set.subset_univ _)
      (ae_mono Measure.restrict_le_self hu) (ae_mono Measure.restrict_le_self ha) hB2

end WeakHarnackAndCaccioppoli

/-! ### 4. Asymptotic Full Density of Sublevel Sets (Lemma 3.4) -/

section SublevelDensity

/-- For any nonnegative function `u` with `essInfUniv u = 0`, `essInfBall 0 r u → 0` as
`r → ∞`. -/
theorem tendsto_essInfBall_zero_of_essInfUniv_zero {N : ℕ} {u : ℝ^[N] → ℝ}
    (hu : ∀ᵐ x ∂volume, 0 ≤ u x) (hinf : essInfUniv u = 0) :
    Tendsto (fun r : ℝ ↦ essInfBall (0 : ℝ^[N]) r u) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hnot_all : ¬ (∀ r : ℝ, 0 < r → δ ≤ essInfBall (0 : ℝ^[N]) r u) := by
    intro hall
    have hball_ae : ∀ k : ℕ,
        ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^[N]) ((k : ℝ) + 1))), δ ≤ u x := fun k ↦ by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      exact (le_essInfBall_iff hk (ae_mono Measure.restrict_le_self hu)).mp (hall _ hk)
    have huniv_ae : ∀ᵐ x ∂volume, δ ≤ u x := by
      have hcover : (Set.univ : Set ℝ^[N]) ⊆ ⋃ k : ℕ, Metric.ball (0 : ℝ^[N]) ((k : ℝ) + 1) := by
        intro x _
        obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
        exact mem_iUnion.mpr ⟨k, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
      have hnull : ∀ k : ℕ,
          volume ({x : ℝ^[N] | ¬ (δ ≤ u x)} ∩ Metric.ball (0 : ℝ^[N]) ((k : ℝ) + 1)) = 0 :=
        fun k ↦ by
          have h := ae_iff.mp (hball_ae k)
          rwa [Measure.restrict_apply' measurableSet_ball] at h
      have hsub : {x : ℝ^[N] | ¬ (δ ≤ u x)} ⊆
          ⋃ k : ℕ, ({x : ℝ^[N] | ¬ (δ ≤ u x)} ∩ Metric.ball (0 : ℝ^[N]) ((k : ℝ) + 1)) := by
        intro x hx
        obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover (mem_univ x))
        exact mem_iUnion.mpr ⟨k, hx, hk⟩
      exact ae_iff.mpr (measure_mono_null hsub (measure_iUnion_null hnull))
    have hle : δ ≤ essInfUniv u := (le_essInfUniv_iff hu).mpr huniv_ae
    linarith
  push Not at hnot_all
  obtain ⟨r₀, hr₀, hlt⟩ := hnot_all
  refine ⟨r₀, fun r hr ↦ ?_⟩
  have hmono : essInfBall (0 : ℝ^[N]) r u ≤ essInfBall (0 : ℝ^[N]) r₀ u :=
    essInfBall_mono_radius hr₀ hr (ae_mono Measure.restrict_le_self hu)
  have hnn : 0 ≤ essInfBall (0 : ℝ^[N]) r u :=
    essInfBall_nonneg_of_ae_nonneg (hr₀.trans_le hr) (ae_mono Measure.restrict_le_self hu)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hmono.trans_lt hlt

/-- **Asymptotic full density of sublevel sets**: for `1 < p < N`, `C₁, C₂, ε > 0`, any
Carathéodory `p`-elliptic operator `A` on `ℝ^[N]`, and any nonnegative global homogeneous
supersolution `u` of `-div A(x, ∇u) ≥ 0` with `essInfUniv u = 0`, the sublevel set
`Ω_ε = {x | u x < ε}` has asymptotic density `1` in `B(0, r)` as `r → ∞`:
`lim_{r → ∞} volume(Ω_ε ∩ B_r) / volume(B_r) = 1`. -/
theorem lemma_3_4 {N : ℕ} {p C₁ C₂ ε : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε)
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]}
    (hA : EllipticPDE.IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂)
    (hsol : IsGlobalHomogSupersol A p u grad_u) (hinf : essInfUniv u = 0) :
    Tendsto (fun r : ℝ ↦
      (volume (sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) r)).toReal /
        (volume (Metric.ball (0 : ℝ^[N]) r)).toReal) atTop (𝓝 1) := by
  set lam : ℝ := (p - 1) / 2
  have hlam : 0 < lam := half_pos (sub_pos.mpr hp)
  have hlam_hi : lam < (N : ℝ) * (p - 1) / ((N : ℝ) - p) := by
    have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
    rw [lt_div_iff₀ hNp]
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hp0 : 0 < p := zero_lt_one.trans hp
    dsimp only [lam]; nlinarith
  obtain ⟨C, hC, hWH⟩ := lemma_3_2 (N := N) hp hpN hC₁ hC₂ hlam hlam_hi
  obtain ⟨hu_nn, hsup⟩ := isGlobalHomogSupersol_iff.mp hsol
  have hnull_Ω : NullMeasurableSet (sublevelSet ε u) volume :=
    nullMeasurableSet_sublevelSet_of_isLocW1pOn
      (EllipticPDE.isCaratheodoryEllipticSupersol_iff.mp hsup).1
  have hcompl_le : ∀ r > 0,
      (volume (Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u)).toReal /
          (volume (Metric.ball (0 : ℝ^[N]) r)).toReal ≤
        (C * essInfBall (0 : ℝ^[N]) (r / 2) u / ε) ^ lam := fun r hr ↦ by
    have hr2 : 0 < r / 2 := half_pos hr
    obtain ⟨hint, hwh⟩ := hWH hA hsol hr2
    rw [show 2 * (r / 2) = r by ring] at hint hwh
    have hBr_0 : volume (Metric.ball (0 : ℝ^[N]) r) ≠ 0 := (measure_ball_pos volume 0 hr).ne'
    have hBr_top : volume (Metric.ball (0 : ℝ^[N]) r) ≠ ⊤ := measure_ball_lt_top.ne
    have hBr_pos : 0 < (volume (Metric.ball (0 : ℝ^[N]) r)).toReal :=
      ENNReal.toReal_pos hBr_0 hBr_top
    have hdiff_sub : Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u ⊆ Metric.ball (0 : ℝ^[N]) r :=
      Set.sdiff_subset
    have hdiff_lt_top : volume (Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u) ≠ ⊤ :=
      ((measure_mono hdiff_sub).trans_lt measure_ball_lt_top).ne
    have hdiff_meas : NullMeasurableSet (Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u) volume :=
      measurableSet_ball.nullMeasurableSet.diff hnull_Ω
    have hint_diff : IntegrableOn (fun x ↦ u x ^ lam)
        (Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u) volume :=
      hint.mono_set hdiff_sub
    have hlow_int : ε ^ lam * (volume (Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u)).toReal ≤
        ∫ x in Metric.ball (0 : ℝ^[N]) r, u x ^ lam ∂volume := by
      have h1 : ε ^ lam * (volume (Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u)).toReal =
          ∫ _ in Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u, ε ^ lam ∂volume := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      have h2 : ∫ _ in Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u, ε ^ lam ∂volume ≤
          ∫ x in Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u, u x ^ lam ∂volume := by
        refine setIntegral_mono_ae_restrict (integrableOn_const hdiff_lt_top) hint_diff ?_
        filter_upwards [ae_restrict_mem₀ hdiff_meas] with x hx
        have hge : ε ≤ u x := not_lt.mp (fun h ↦ hx.2 (mem_sublevelSet_iff.mpr h))
        exact Real.rpow_le_rpow hε.le hge hlam.le
      have h3 : ∫ x in Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u, u x ^ lam ∂volume ≤
          ∫ x in Metric.ball (0 : ℝ^[N]) r, u x ^ lam ∂volume :=
        setIntegral_mono_set hint (ae_mono Measure.restrict_le_self (hu_nn.mono fun x hx ↦
          Real.rpow_nonneg hx lam)) hdiff_sub.eventuallySubset
      exact (h1.trans_le h2).trans h3
    have hwh_pow : ((volume (Metric.ball (0 : ℝ^[N]) r)).toReal)⁻¹ *
        ∫ x in Metric.ball (0 : ℝ^[N]) r, u x ^ lam ∂volume ≤
        (C * essInfBall (0 : ℝ^[N]) (r / 2) u) ^ lam := by
      have hm_nn : 0 ≤ essInfBall (0 : ℝ^[N]) (r / 2) u :=
        essInfBall_nonneg_of_ae_nonneg hr2 (ae_mono Measure.restrict_le_self hu_nn)
      have havg_nn : 0 ≤ ((volume (Metric.ball (0 : ℝ^[N]) r)).toReal)⁻¹ *
          ∫ x in Metric.ball (0 : ℝ^[N]) r, u x ^ lam ∂volume :=
        mul_nonneg (inv_nonneg.mpr hBr_pos.le) (integral_nonneg_of_ae (ae_mono
          Measure.restrict_le_self (hu_nn.mono fun x hx ↦ Real.rpow_nonneg hx lam)))
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg havg_nn _) hwh hlam.le
      rwa [← Real.rpow_mul havg_nn, one_div_mul_cancel hlam.ne', Real.rpow_one] at hp
    have hdiv_le : ε ^ lam * ((volume (Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u)).toReal /
        (volume (Metric.ball (0 : ℝ^[N]) r)).toReal) ≤
        (C * essInfBall (0 : ℝ^[N]) (r / 2) u) ^ lam := by
      calc ε ^ lam * ((volume (Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u)).toReal /
              (volume (Metric.ball (0 : ℝ^[N]) r)).toReal)
          = ((volume (Metric.ball (0 : ℝ^[N]) r)).toReal)⁻¹ *
              (ε ^ lam * (volume (Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u)).toReal) := by
            rw [div_eq_inv_mul]; ring
        _ ≤ ((volume (Metric.ball (0 : ℝ^[N]) r)).toReal)⁻¹ *
              ∫ x in Metric.ball (0 : ℝ^[N]) r, u x ^ lam ∂volume :=
            mul_le_mul_of_nonneg_left hlow_int (inv_nonneg.mpr hBr_pos.le)
        _ ≤ (C * essInfBall (0 : ℝ^[N]) (r / 2) u) ^ lam := hwh_pow
    have hm_nn : 0 ≤ essInfBall (0 : ℝ^[N]) (r / 2) u :=
      essInfBall_nonneg_of_ae_nonneg hr2 (ae_mono Measure.restrict_le_self hu_nn)
    rw [Real.div_rpow (mul_nonneg hC.le hm_nn) hε.le, le_div_iff₀ (Real.rpow_pos_of_pos hε lam),
      mul_comm]
    exact hdiv_le
  have hcompl_zero : Tendsto (fun r : ℝ ↦
      (volume (Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u)).toReal /
        (volume (Metric.ball (0 : ℝ^[N]) r)).toReal) atTop (𝓝 0) := by
    have hinf_half : Tendsto (fun r : ℝ ↦ essInfBall (0 : ℝ^[N]) (r / 2) u) atTop (𝓝 0) :=
      (tendsto_essInfBall_zero_of_essInfUniv_zero hu_nn hinf).comp
        (Filter.tendsto_id.atTop_div_const two_pos)
    have hbound_zero : Tendsto (fun r : ℝ ↦
        (C * essInfBall (0 : ℝ^[N]) (r / 2) u / ε) ^ lam) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ C * essInfBall (0 : ℝ^[N]) (r / 2) u / ε) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_div] using (tendsto_const_nhds.mul hinf_half).div_const ε
      have hcont : Continuous fun t : ℝ ↦ t ^ lam :=
        continuous_id.rpow_const fun _ ↦ Or.inr hlam.le
      have h2 := (hcont.tendsto 0).comp h1
      simpa only [Function.comp_def, Real.zero_rpow hlam.ne'] using h2
    refine squeeze_zero' (Eventually.of_forall fun r ↦ by positivity) ?_ hbound_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact hcompl_le r hr
  have heq : (fun r : ℝ ↦
        1 - (volume (Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u)).toReal /
          (volume (Metric.ball (0 : ℝ^[N]) r)).toReal) =ᶠ[atTop]
      (fun r : ℝ ↦
        (volume (sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) r)).toReal /
          (volume (Metric.ball (0 : ℝ^[N]) r)).toReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hBr_0 : volume (Metric.ball (0 : ℝ^[N]) r) ≠ 0 := (measure_ball_pos volume 0 hr).ne'
    have hBr_top : volume (Metric.ball (0 : ℝ^[N]) r) ≠ ⊤ := measure_ball_lt_top.ne
    have hBr_pos : 0 < (volume (Metric.ball (0 : ℝ^[N]) r)).toReal :=
      ENNReal.toReal_pos hBr_0 hBr_top
    have hsplit : volume (Metric.ball (0 : ℝ^[N]) r) =
        volume (Metric.ball (0 : ℝ^[N]) r ∩ sublevelSet ε u) +
          volume (Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u) :=
      (measure_inter_add_sdiff₀ (Metric.ball (0 : ℝ^[N]) r) hnull_Ω).symm
    have htoReal : (volume (Metric.ball (0 : ℝ^[N]) r)).toReal =
        (volume (sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) r)).toReal +
          (volume (Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u)).toReal := by
      rw [hsplit, Set.inter_comm (Metric.ball (0 : ℝ^[N]) r) (sublevelSet ε u),
        ENNReal.toReal_add ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
          ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne]
    field_simp [hBr_pos.ne']
    linarith
  have hsub1 : Tendsto (fun r : ℝ ↦
      1 - (volume (Metric.ball (0 : ℝ^[N]) r \ sublevelSet ε u)).toReal /
        (volume (Metric.ball (0 : ℝ^[N]) r)).toReal) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hcompl_zero
  exact hsub1.congr' heq

/-- Quantitative lower density bound for sublevel sets on balls and annuli: for `1 < p < N`,
`C₁, C₂, ε > 0`, any Carathéodory `p`-elliptic operator `A` on `ℝ^[N]`, and any nonnegative global
homogeneous supersolution `u` of `-div A(x, ∇u) ≥ 0` with `essInfUniv u = 0`, there exist `r₀ > 0`
and `c_vol > 0` such that for every `r ≥ r₀`, both `sublevelSet ε u ∩ B(0, r)` and
`sublevelSet ε u ∩ A_r` have Lebesgue measure at least `c_vol * r ^ N` (and in particular have
nonzero measure). -/
theorem exists_r0_sublevel_ball_annulus_density {N : ℕ} {p C₁ C₂ ε : ℝ} (hp : 1 < p)
    (hpN : p < (N : ℝ)) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε)
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]}
    (hA : EllipticPDE.IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂)
    (hsol : IsGlobalHomogSupersol A p u grad_u) (hinf : essInfUniv u = 0) :
    ∃ r₀ c_vol : ℝ, 0 < r₀ ∧ 0 < c_vol ∧
      ∀ r ≥ r₀,
        c_vol * r ^ N ≤ (volume (sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) r)).toReal ∧
        c_vol * r ^ N ≤ (volume (sublevelSet ε u ∩ annulus N r)).toReal := by
  have hN1 : 1 ≤ N := by
    by_contra hlt; push Not at hlt
    have h0 : N = 0 := Nat.lt_one_iff.mp hlt
    subst h0; simp at hpN; linarith
  have hlim := lemma_3_4 hp hpN hC₁ hC₂ hε hA hsol hinf
  set δ : ℝ := (1 : ℝ) / (2 * (2 : ℝ) ^ N)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hlim) δ hδ_pos
  set r₀ : ℝ := max R₁ 1
  have hr₀ : 0 < r₀ := lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1)
  set ω : ℝ := (volume (Metric.ball (0 : ℝ^[N]) 1)).toReal
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set c_vol : ℝ := ω / 2
  have hc_pos : 0 < c_vol := half_pos hω_pos
  obtain ⟨_, hsup⟩ := isGlobalHomogSupersol_iff.mp hsol
  have hnull_Ω : NullMeasurableSet (sublevelSet ε u) volume :=
    nullMeasurableSet_sublevelSet_of_isLocW1pOn
      (EllipticPDE.isCaratheodoryEllipticSupersol_iff.mp hsup).1
  refine ⟨r₀, c_vol, hr₀, hc_pos, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hr₀.trans_le hr
  have hr_ge : R₁ ≤ r := (le_max_left R₁ 1).trans hr
  have h2r_ge : R₁ ≤ 2 * r := hr_ge.trans (by linarith)
  have h1 := hR₁ r hr_ge
  have h2 := hR₁ (2 * r) h2r_ge
  rw [Real.dist_eq] at h1 h2
  have hrat_r : 1 - δ ≤ (volume (sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) r)).toReal /
      (volume (Metric.ball (0 : ℝ^[N]) r)).toReal := by linarith [(abs_lt.mp h1).1]
  have hrat_2r : 1 - δ ≤ (volume (sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) (2 * r))).toReal /
      (volume (Metric.ball (0 : ℝ^[N]) (2 * r))).toReal := by linarith [(abs_lt.mp h2).1]
  have hBr_eq : (volume (Metric.ball (0 : ℝ^[N]) r)).toReal = r ^ N * ω :=
    volume_real_ball_eq 0 hr_pos
  have hB2r_eq : (volume (Metric.ball (0 : ℝ^[N]) (2 * r))).toReal = (2 : ℝ) ^ N * (r ^ N * ω) := by
    rw [volume_real_ball_eq 0 (by positivity), mul_pow, mul_assoc]
  have hBr_pos : 0 < (volume (Metric.ball (0 : ℝ^[N]) r)).toReal := by rw [hBr_eq]; positivity
  have hB2r_pos : 0 < (volume (Metric.ball (0 : ℝ^[N]) (2 * r))).toReal := by
    rw [hB2r_eq]; positivity
  have h2N_ge : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ one_le_two hN1
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have hball_bd :
      c_vol * r ^ N ≤ (volume (sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) r)).toReal := by
    have hmul := (le_div_iff₀ hBr_pos).mp hrat_r
    rw [hBr_eq] at hmul
    have : 1 / 2 ≤ 1 - δ := by linarith
    dsimp only [c_vol]
    nlinarith [mul_pos (pow_pos hr_pos N) hω_pos]
  have hann_bd : c_vol * r ^ N ≤ (volume (sublevelSet ε u ∩ annulus N r)).toReal := by
    have hsplit_set : sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) (2 * r) =
        (sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) r) ∪ (sublevelSet ε u ∩ annulus N r) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_union, annulus, Set.mem_sdiff]
      constructor
      · intro ⟨hΩ, h2r⟩
        by_cases hr_m : x ∈ Metric.ball (0 : ℝ^[N]) r
        · exact Or.inl ⟨hΩ, hr_m⟩
        · exact Or.inr ⟨hΩ, h2r, hr_m⟩
      · rintro (⟨hΩ, hr_m⟩ | ⟨hΩ, h2r, _⟩)
        · exact ⟨hΩ, Metric.ball_subset_ball (by linarith) hr_m⟩
        · exact ⟨hΩ, h2r⟩
    have hsub_meas : volume (sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) (2 * r)) ≤
        volume (sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) r) +
          volume (sublevelSet ε u ∩ annulus N r) := by
      rw [hsplit_set]; exact measure_union_le _ _
    have hfin_r : volume (sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) r) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
    have hfin_ann : volume (sublevelSet ε u ∩ annulus N r) ≠ ⊤ :=
      ((measure_mono (Set.inter_subset_right.trans Set.sdiff_subset)).trans_lt
        measure_ball_lt_top).ne
    have htoR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_r, hfin_ann⟩) hsub_meas
    rw [ENNReal.toReal_add hfin_r hfin_ann] at htoR
    have hle_Br : (volume (sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) r)).toReal ≤ r ^ N * ω := by
      rw [← hBr_eq]
      exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
    have hge_B2r : (1 - δ) * ((2 : ℝ) ^ N * (r ^ N * ω)) ≤
        (volume (sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) (2 * r))).toReal := by
      have hmul := (le_div_iff₀ hB2r_pos).mp hrat_2r
      rwa [hB2r_eq] at hmul
    have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hδ_mul : δ * (2 : ℝ) ^ N = 1 / 2 := by
      dsimp only [δ]; field_simp [h2N_pos.ne']
    have hcoeff : 1 / 2 ≤ (1 - δ) * (2 : ℝ) ^ N - 1 := by
      have : (1 - δ) * (2 : ℝ) ^ N - 1 = (2 : ℝ) ^ N - δ * (2 : ℝ) ^ N - 1 := by ring
      rw [this, hδ_mul]; linarith
    have hprod_pos : 0 < r ^ N * ω := mul_pos (pow_pos hr_pos N) hω_pos
    have h1_le : (1 / 2) * (r ^ N * ω) ≤
        ((1 - δ) * (2 : ℝ) ^ N - 1) * (r ^ N * ω) := by nlinarith
    dsimp only [c_vol]
    nlinarith
  exact ⟨hball_bd, hann_bd⟩

end SublevelDensity

/-! ### 5. Combined Integral-to-Infimum Estimate (Corollary 3.2) -/

section CombinedEstimate

/-- **Combined integral-to-infimum estimate**: for `1 < p < N` and `C₁, C₂ > 0`, there exists
`C > 0` (depending only on `N, p, C₁, C₂`) such that for every `ε > 0`, every Carathéodory
`p`-elliptic operator `A` on `ℝ^[N]`, every `f : ℝ → ℝ` with `∀ t ≥ 0, 0 ≤ f t`, every nonnegative
global supersolution `u` of `-div A(x, ∇u) ≥ f(u)`, and every `r > 0`,
`|B(0, r)|⁻¹ ∫_{Ω_ε ∩ B(0, r)} f(u) ≤`
`C * r ^ (-p) * (essInfBall 0 r (sublevelTrunc ε u)) ^ (p - 1)`. -/
theorem corollary_3_2 {N : ℕ} {p C₁ C₂ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∀ {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {f : ℝ → ℝ} {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]},
          EllipticPDE.IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂ →
          (∀ t ≥ 0, 0 ≤ f t) →
          IsGlobalSupersol A p f u grad_u →
          ∀ {r : ℝ}, 0 < r →
            ((volume (Metric.ball (0 : ℝ^[N]) r)).toReal)⁻¹ *
                ∫ x in sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) r, f (u x) ∂volume ≤
              C * r ^ (-p) * (essInfBall (0 : ℝ^[N]) r (sublevelTrunc ε u)) ^ (p - 1) := by
  have hN1 : 1 ≤ N := by
    by_contra hlt; push Not at hlt
    have h0 : N = 0 := Nat.lt_one_iff.mp hlt
    subst h0; simp at hpN; linarith
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN1⟩
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  have hcrit : p - 1 < (N : ℝ) * (p - 1) / ((N : ℝ) - p) := by
    rw [lt_div_iff₀ hNp]; have hp0 : 0 < p := zero_lt_one.trans hp; nlinarith
  set lam : ℝ := (p - 1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)) / 2
  have hlam_gt : p - 1 < lam := by dsimp only [lam]; linarith
  have hlam_pos : 0 < lam := hp1_pos.trans hlam_gt
  have hlam_hi : lam < (N : ℝ) * (p - 1) / ((N : ℝ) - p) := by dsimp only [lam]; linarith
  obtain ⟨C₂, hC₂_pos, hWH⟩ := lemma_3_2 (N := N) hp hpN hC₁ hC₂ hlam_pos hlam_hi
  obtain ⟨C₃, hC₃_pos, hcac⟩ := lemma_3_3 (N := N) hp hC₁ hC₂ hlam_gt
  have h2N_gt : (1 : ℝ) < (2 : ℝ) ^ N := by
    calc (1 : ℝ) < 2 := one_lt_two
      _ = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ one_le_two hN1
  have hden_pos : 0 < (2 : ℝ) ^ N - 1 := sub_pos.mpr h2N_gt
  set K_vol : ℝ := (2 : ℝ) ^ N / ((2 : ℝ) ^ N - 1)
  have hK_pos : 0 < K_vol := div_pos (pow_pos two_pos N) hden_pos
  set C : ℝ := C₃ * K_vol ^ ((p - 1) / lam) * C₂ ^ (p - 1)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun {ε} hε {A f u grad_u} hA hf_nn hsol {r} hr ↦ ?_⟩
  obtain ⟨hu_nn, hsup⟩ := isGlobalSupersol_iff.mp hsol
  obtain ⟨huε_nn, hsupε⟩ := corollary_3_1 hA hε.le hsol
  have hhomε := isGlobalHomogSupersol_sublevelTrunc hA hε.le hf_nn hsol
  have hnull_Ω : NullMeasurableSet (sublevelSet ε u) volume :=
    nullMeasurableSet_sublevelSet_of_isLocW1pOn
      (EllipticPDE.isCaratheodoryEllipticSupersol_iff.mp hsup).1
  have ha_nn : ∀ᵐ x ∂volume, 0 ≤ (sublevelSet ε u).indicator (fun z ↦ f (u z)) x :=
    hu_nn.mono fun x hx ↦ indicator_nonneg (fun _ _ ↦ hf_nn (u x) hx) x
  have huε_loc : LocallyIntegrable (fun x ↦ sublevelTrunc ε u x ^ lam) volume := by
    have hm : AEStronglyMeasurable (sublevelTrunc ε u) volume := by
      have hlocε := (EllipticPDE.isCaratheodoryEllipticSupersol_iff.mp hsupε).1
      have h1 := (EllipticPDE.isLocW1pOn_iff.mp hlocε).1.locallyIntegrableOn.aestronglyMeasurable
      simpa only [Opens.coe_top, Measure.restrict_univ] using h1
    have hmlam : AEStronglyMeasurable (fun x ↦ sublevelTrunc ε u x ^ lam) volume :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hlam_pos.le).comp_aestronglyMeasurable hm
    rw [locallyIntegrable_iff]
    intro K hK
    refine ((locallyIntegrable_const (ε ^ lam)).integrableOn_isCompact hK).mono' hmlam.restrict ?_
    filter_upwards [ae_mono Measure.restrict_le_self huε_nn] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx lam)]
    exact Real.rpow_le_rpow hx (sublevelTrunc_le ε u x) hlam_pos.le
  have hcac_r := hcac hA hsupε huε_nn ha_nn huε_loc hr
  obtain ⟨hint_2r, hwh_r⟩ := hWH hA hhomε hr
  have hint_eq : ∫ x in Metric.ball (0 : ℝ^[N]) r,
      (sublevelSet ε u).indicator (fun z ↦ f (u z)) x ∂volume =
      ∫ x in sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) r, f (u x) ∂volume := by
    obtain ⟨t, htm, hteq⟩ := hnull_Ω
    have hind_ae : (sublevelSet ε u).indicator (fun z ↦ f (u z))
        =ᵐ[volume.restrict (Metric.ball (0 : ℝ^[N]) r)]
        t.indicator (fun z ↦ f (u z)) := by
      refine ae_mono Measure.restrict_le_self (hteq.mono fun x hx ↦ ?_)
      by_cases h : x ∈ sublevelSet ε u
      · rw [indicator_of_mem h, indicator_of_mem (hx.mp h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt hx.mpr h)]
    have hinter_ae : (sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) r : Set ℝ^[N])
        =ᵐ[volume] (Metric.ball (0 : ℝ^[N]) r ∩ t : Set ℝ^[N]) := by
      rw [Set.inter_comm (Metric.ball (0 : ℝ^[N]) r) t]
      exact hteq.inter (Eventually.of_forall fun _ ↦ Iff.rfl)
    rw [integral_congr_ae hind_ae, setIntegral_indicator htm,
      setIntegral_congr_set hinter_ae.symm]
  rw [hint_eq] at hcac_r
  have hann_sub : annulus N r ⊆ Metric.ball (0 : ℝ^[N]) (2 * r) := Set.sdiff_subset
  have hint_ann_le : ∫ x in annulus N r, sublevelTrunc ε u x ^ lam ∂volume ≤
      ∫ x in Metric.ball (0 : ℝ^[N]) (2 * r), sublevelTrunc ε u x ^ lam ∂volume :=
    setIntegral_mono_set hint_2r (ae_mono Measure.restrict_le_self
      (huε_nn.mono fun x hx ↦ Real.rpow_nonneg hx lam)) hann_sub.eventuallySubset
  have hvol_ratio : ((volume (annulus N r)).toReal)⁻¹ =
      K_vol * ((volume (Metric.ball (0 : ℝ^[N]) (2 * r))).toReal)⁻¹ := by
    have hBr_pos : 0 < (volume (Metric.ball (0 : ℝ^[N]) r)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
    have h2r_eq : (volume (Metric.ball (0 : ℝ^[N]) (2 * r))).toReal =
        (2 : ℝ) ^ N * (volume (Metric.ball (0 : ℝ^[N]) r)).toReal := by
      rw [volume_real_ball_eq 0 (by positivity), volume_real_ball_eq 0 hr, mul_pow, mul_assoc]
    have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    rw [volume_annulus_eq hr, h2r_eq]
    dsimp only [K_vol]
    field_simp [hBr_pos.ne', hden_pos.ne', h2N_pos.ne']
  have havg_ann_le : ((volume (annulus N r)).toReal)⁻¹ *
      ∫ x in annulus N r, sublevelTrunc ε u x ^ lam ∂volume ≤
      K_vol * (((volume (Metric.ball (0 : ℝ^[N]) (2 * r))).toReal)⁻¹ *
        ∫ x in Metric.ball (0 : ℝ^[N]) (2 * r), sublevelTrunc ε u x ^ lam ∂volume) := by
    rw [hvol_ratio, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hint_ann_le (inv_nonneg.mpr ENNReal.toReal_nonneg)) hK_pos.le
  have havg_ann_nn : 0 ≤ ((volume (annulus N r)).toReal)⁻¹ *
      ∫ x in annulus N r, sublevelTrunc ε u x ^ lam ∂volume :=
    mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg_of_ae (ae_mono Measure.restrict_le_self
        (huε_nn.mono fun x hx ↦ Real.rpow_nonneg hx lam)))
  have havg_2r_nn : 0 ≤ ((volume (Metric.ball (0 : ℝ^[N]) (2 * r))).toReal)⁻¹ *
      ∫ x in Metric.ball (0 : ℝ^[N]) (2 * r), sublevelTrunc ε u x ^ lam ∂volume :=
    mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg_of_ae (ae_mono Measure.restrict_le_self
        (huε_nn.mono fun x hx ↦ Real.rpow_nonneg hx lam)))
  have hpow_le : (((volume (annulus N r)).toReal)⁻¹ *
      ∫ x in annulus N r, sublevelTrunc ε u x ^ lam ∂volume) ^ ((p - 1) / lam) ≤
      K_vol ^ ((p - 1) / lam) * (C₂ * essInfBall (0 : ℝ^[N]) r (sublevelTrunc ε u)) ^ (p - 1) := by
    calc (((volume (annulus N r)).toReal)⁻¹ *
            ∫ x in annulus N r, sublevelTrunc ε u x ^ lam ∂volume) ^ ((p - 1) / lam)
        ≤ (K_vol * (((volume (Metric.ball (0 : ℝ^[N]) (2 * r))).toReal)⁻¹ *
            ∫ x in Metric.ball (0 : ℝ^[N]) (2 * r),
              sublevelTrunc ε u x ^ lam ∂volume)) ^ ((p - 1) / lam) :=
          Real.rpow_le_rpow havg_ann_nn havg_ann_le (by positivity)
      _ = K_vol ^ ((p - 1) / lam) *
            ((((volume (Metric.ball (0 : ℝ^[N]) (2 * r))).toReal)⁻¹ *
              ∫ x in Metric.ball (0 : ℝ^[N]) (2 * r),
                sublevelTrunc ε u x ^ lam ∂volume) ^ (1 / lam)) ^ (p - 1) := by
          rw [Real.mul_rpow hK_pos.le havg_2r_nn, ← Real.rpow_mul havg_2r_nn,
            one_div_mul_eq_div]
      _ ≤ K_vol ^ ((p - 1) / lam) *
            (C₂ * essInfBall (0 : ℝ^[N]) r (sublevelTrunc ε u)) ^ (p - 1) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Real.rpow_nonneg havg_2r_nn _) hwh_r hp1_pos.le)
            (Real.rpow_nonneg hK_pos.le _)
  have hm_nn : 0 ≤ essInfBall (0 : ℝ^[N]) r (sublevelTrunc ε u) :=
    essInfBall_nonneg_of_ae_nonneg hr (ae_mono Measure.restrict_le_self huε_nn)
  calc ((volume (Metric.ball (0 : ℝ^[N]) r)).toReal)⁻¹ *
          ∫ x in sublevelSet ε u ∩ Metric.ball (0 : ℝ^[N]) r, f (u x) ∂volume
      ≤ C₃ * r ^ (-p) * (K_vol ^ ((p - 1) / lam) *
          (C₂ * essInfBall (0 : ℝ^[N]) r (sublevelTrunc ε u)) ^ (p - 1)) :=
        hcac_r.trans (mul_le_mul_of_nonneg_left hpow_le
          (mul_nonneg hC₃_pos.le (Real.rpow_nonneg hr.le (-p))))
    _ = C * r ^ (-p) * (essInfBall (0 : ℝ^[N]) r (sublevelTrunc ε u)) ^ (p - 1) := by
        rw [Real.mul_rpow hC₂_pos.le hm_nn]; dsimp only [C]; ring

end CombinedEstimate

end Papers.arxiv_2401_07095

end
