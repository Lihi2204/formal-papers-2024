module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "Operator valued analogues of multidimensional refined Bohr's inequalities",
   arXiv:2411.01677, https://arxiv.org/abs/2411.01677. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.SummingPolynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2411_01677.CircularDomains

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Homogeneous Polynomial Expansions and Complex Hahn–Banach Disk Surjection

This module formalizes the homogeneous polynomial expansion machinery of Section 3 and the
functional-analytic Section 6 convexity sharpness tool of Allu, Biswas, and Mandal,
*Operator valued analogues of multidimensional refined Bohr's inequalities* (`arXiv:2411.01677v1`):

1. The homogeneous Taylor polynomial terms
   $P_k(z) = \frac{1}{k!} \left.\frac{d^k}{dt^k} f(t z)\right|_{t=0}$ (`homogPolyTerm`),
   slice-radius containment (`exists_gt_one_ball_smul_subset`), holomorphic slice regularity
   (`differentiableOn_slice_ball`), identification with `TauCeti.ContinuousHomogeneousPoly`
   elements (`exists_continuousHomogeneousPoly_eq_homogPolyTerm`), global unconditional convergence
   $f(z) = \sum_{k=0}^\infty P_k(z)$ (`hasSum_homogPolyTerm`), absolute norm summability
   $\sum_{k=0}^\infty \|P_k(z)\| < \infty$ (`summable_norm_homogPolyTerm`), and the linear
   pullback formula (`homogPolyTerm_comp_clm`).
2. The complex Hahn–Banach unit-disk surjection theorem (`exists_clm_mapsTo_and_image_eq_ball`):
   every proper convex complete circular domain $\Omega \subsetneq V$ admits a continuous complex
   linear functional $\varphi : V \toL[\mathbb{C}] \mathbb{C}$ mapping $\Omega$ surjectively onto
   the open unit disk $B(0, 1)$.

## Main declarations

* `Papers.arxiv_2411_01677.homogPolyTerm`, `homogPolyTerm_def`, `homogPolyTerm_zero`,
  `homogPolyTerm_zero_right`, `homogPolyTerm_smul`, `norm_homogPolyTerm_smul`,
  `homogPolyTerm_comp_clm`.
* `Papers.arxiv_2411_01677.exists_gt_one_ball_smul_subset`, `differentiableOn_slice_ball`,
  `exists_continuousHomogeneousPoly_eq_homogPolyTerm`, `hasSum_slice_homogPolyTerm`,
  `hasSum_homogPolyTerm`, `summable_norm_homogPolyTerm`.
* `Papers.arxiv_2411_01677.exists_clm_mapsTo_and_image_eq_ball`.

## Source correspondence

In `Allu-Biswas-Mandal.tex`:

* Section 3, eq. `(3.3)` (lines 150–152) and Section 6, eqs. `(6.1)`–`(6.2)`
  (lines 419–421): `homogPolyTerm`, `exists_gt_one_ball_smul_subset`,
  `differentiableOn_slice_ball`, `exists_continuousHomogeneousPoly_eq_homogPolyTerm`,
  `hasSum_slice_homogPolyTerm`, `hasSum_homogPolyTerm`, `summable_norm_homogPolyTerm`,
  `homogPolyTerm_comp_clm`.
* Section 6 convexity sharpness reduction (lines 426–435): `exists_clm_mapsTo_and_image_eq_ball`.

## Formalization notes

* In Section 6 (lines 426–435), the convexity sharpness argument represents an open convex circular
  domain $\Omega$ directly as an intersection of open disk slabs $|\sum_j \alpha_j z_j| < 1$.
  `exists_clm_mapsTo_and_image_eq_ball` supplies the exact complex Hahn–Banach functional
  $\varphi : V \toL[\mathbb{C}] \mathbb{C}$ with $\varphi(\Omega) = B(0, 1)$ for every proper
  ($\Omega \ne V$) convex complete circular domain.
-/

public section

namespace Papers.arxiv_2411_01677

open Filter Metric Set
open scoped Topology

/-! ### 1. Homogeneous Taylor Polynomial Terms Along Complex Lines -/

section HomogPolyBasic

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma deriv_comp_const_mul_any (g : ℂ → E) (c x : ℂ) :
    deriv (fun t : ℂ ↦ g (c * t)) x = c • deriv g (c * x) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hg : DifferentiableAt ℂ g (c * x)
    · simpa only [Function.comp_def, mul_one] using
        (hg.hasDerivAt.scomp x ((hasDerivAt_id x).const_mul c)).deriv
    · have hng : ¬ DifferentiableAt ℂ (fun t : ℂ ↦ g (c * t)) x := by
        intro hd
        have hx_eq : c⁻¹ * (c * x) = x := inv_mul_cancel_left₀ hc x
        rw [← hx_eq] at hd
        have hcomp := hd.comp (c * x) (differentiableAt_id.const_mul c⁻¹)
        have heq : ((fun t : ℂ ↦ g (c * t)) ∘ fun w : ℂ ↦ c⁻¹ * w) = g :=
          funext fun w ↦ by simp [← mul_assoc, mul_inv_cancel₀ hc]
        exact hg (heq ▸ hcomp)
      rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hng,
        smul_zero]

private lemma iteratedDeriv_comp_const_mul_any (g : ℂ → E) (c : ℂ) :
    ∀ (k : ℕ) (x : ℂ), iteratedDeriv k (fun t : ℂ ↦ g (c * t)) x =
      c ^ k • iteratedDeriv k g (c * x)
  | 0, _ => by simp
  | k + 1, x => by
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun t : ℂ ↦ g (c * t)) =
        c ^ k • fun y : ℂ ↦ iteratedDeriv k g (c * y) from
      funext (iteratedDeriv_comp_const_mul_any g c k),
      deriv_const_smul_field, deriv_comp_const_mul_any, ← iteratedDeriv_succ, smul_smul, pow_succ]

/-- The $k$-th homogeneous Taylor polynomial term
$P_k(z) = \frac{1}{k!} \left.\frac{d^k}{dt^k} f(t \cdot z)\right|_{t = 0}$ of $f : V \to E$ along
complex lines through the origin. -/
noncomputable def homogPolyTerm (f : V → E) (k : ℕ) (z : V) : E :=
  (k.factorial : ℂ)⁻¹ • iteratedDeriv k (fun t : ℂ ↦ f (t • z)) 0

/-- Definitional unfolding of `homogPolyTerm`. -/
theorem homogPolyTerm_def (f : V → E) (k : ℕ) (z : V) :
    homogPolyTerm f k z = (k.factorial : ℂ)⁻¹ • iteratedDeriv k (fun t : ℂ ↦ f (t • z)) 0 := by
  rw [homogPolyTerm]

/-- Evaluating the degree-zero homogeneous term yields `f 0`. -/
@[simp]
theorem homogPolyTerm_zero (f : V → E) (z : V) : homogPolyTerm f 0 z = f 0 := by
  simp [homogPolyTerm_def]

/-- Positive-degree homogeneous terms vanish at `0`. -/
@[simp]
theorem homogPolyTerm_zero_right (f : V → E) {k : ℕ} (hk : 1 ≤ k) :
    homogPolyTerm f k 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simp [homogPolyTerm_def, iteratedDeriv_succ']

/-- Scalar homogeneity of `homogPolyTerm`: $P_k(c \cdot z) = c^k \cdot P_k(z)$. -/
@[simp]
theorem homogPolyTerm_smul (f : V → E) (k : ℕ) (c : ℂ) (z : V) :
    homogPolyTerm f k (c • z) = c ^ k • homogPolyTerm f k z := by
  rw [homogPolyTerm_def, homogPolyTerm_def]
  have hfun : (fun t : ℂ ↦ f (t • (c • z))) = fun t : ℂ ↦ f ((c * t) • z) :=
    funext fun _ ↦ by rw [smul_smul, mul_comm]
  rw [hfun, iteratedDeriv_comp_const_mul_any (fun t : ℂ ↦ f (t • z)) c k 0, mul_zero, smul_comm]

/-- Norm homogeneity $\|P_k(c \cdot z)\| = \|c\|^k \|P_k(z)\|$ of `homogPolyTerm`. -/
theorem norm_homogPolyTerm_smul (f : V → E) (k : ℕ) (c : ℂ) (z : V) :
    ‖homogPolyTerm f k (c • z)‖ = ‖c‖ ^ k * ‖homogPolyTerm f k z‖ := by
  rw [homogPolyTerm_smul, norm_smul, norm_pow]

/-- Linear pullback formula for `homogPolyTerm`: composing $\chi : \mathbb{C} \to E$ with a
continuous complex linear functional $\varphi : V \toL[\mathbb{C}] \mathbb{C}$ yields
$P_k(\chi \circ \varphi)(z) = (\varphi(z))^k \cdot \frac{1}{k!} \chi^{(k)}(0)$. -/
@[simp]
theorem homogPolyTerm_comp_clm (χ : ℂ → E) (φ : V →L[ℂ] ℂ) (k : ℕ) (z : V) :
    homogPolyTerm (χ ∘ φ) k z = (φ z) ^ k • ((k.factorial : ℂ)⁻¹ • iteratedDeriv k χ 0) := by
  rw [homogPolyTerm_def]
  have hfun : (fun t : ℂ ↦ (χ ∘ φ) (t • z)) = fun t : ℂ ↦ χ (φ z * t) :=
    funext fun _ ↦ by simp [mul_comm]
  rw [hfun, iteratedDeriv_comp_const_mul_any χ (φ z) k 0, mul_zero, smul_comm]

end HomogPolyBasic

/-! ### 2. Complex Slice Radii and Polynomial Expansion on Complete Circular Domains -/

section SliceRadius

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- For every point $z$ of a complete circular domain $\Omega \subseteq V$, the open complex disk
$B(0, R)$ of some radius $R > 1$ maps into $\Omega$ under $t \mapsto t \cdot z$. -/
theorem exists_gt_one_ball_smul_subset {Ω : Set V} (hΩ : IsCompleteCircularDomain Ω) {z : V}
    (hz : z ∈ Ω) : ∃ R > (1 : ℝ), ∀ t ∈ ball (0 : ℂ) R, t • z ∈ Ω := by
  let U : Set ℂ := (fun t : ℂ ↦ t • z) ⁻¹' Ω
  have hU_open : IsOpen U := hΩ.isOpen.preimage (continuous_id.smul continuous_const)
  have hclosed_sub : closedBall (0 : ℂ) 1 ⊆ U := fun t ht ↦
    hΩ.balanced.smul_mem (mem_closedBall_zero_iff.mp ht) hz
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hU_open hclosed_sub
  refine ⟨1 + δ, by linarith, fun t ht ↦ hthick ?_⟩
  rw [mem_ball_zero_iff] at ht
  by_cases ht1 : ‖t‖ ≤ 1
  · exact self_subset_thickening hδ _ (mem_closedBall_zero_iff.mpr ht1)
  · push Not at ht1
    have ht_pos : 0 < ‖t‖ := zero_lt_one.trans ht1
    let u : ℂ := (‖t‖ : ℂ)⁻¹ * t
    have hu : u ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]
      simp only [u, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      exact (inv_mul_cancel₀ ht_pos.ne').le
    rw [mem_thickening_iff]
    refine ⟨u, hu, ?_⟩
    rw [dist_eq_norm]
    have hsub : t - u = ((1 - ‖t‖⁻¹ : ℝ) : ℂ) * t := by dsimp [u]; push_cast; ring
    have h1_nonneg : 0 ≤ 1 - ‖t‖⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht1.le)
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1_nonneg]
    have hmul : (1 - ‖t‖⁻¹) * ‖t‖ = ‖t‖ - 1 := by field_simp [ht_pos.ne']
    linarith

end SliceRadius

section HomogPolyAnalytic

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- For every $w$ in a complete circular domain $\Omega$ and every complex differentiable function
$f : V \to E$ on $\Omega$, the complex slice $t \mapsto f(t \cdot w)$ is complex differentiable on
the open unit disk $B(0, 1)$. -/
theorem differentiableOn_slice_ball {Ω : Set V} (hΩ : IsCompleteCircularDomain Ω) {f : V → E}
    (hf : DifferentiableOn ℂ f Ω) {w : V} (hw : w ∈ Ω) :
    DifferentiableOn ℂ (fun t : ℂ ↦ f (t • w)) (ball 0 1) :=
  hf.comp (differentiable_id.smul_const w).differentiableOn fun _ ht ↦
    hΩ.balanced.smul_mem (mem_ball_zero_iff.mp ht).le hw

private noncomputable def mkFiniteCLM {m : ℕ} (w : Fin m → V) : (Fin m → ℂ) →L[ℂ] V :=
  ∑ r : Fin m, (ContinuousLinearMap.proj (R := ℂ) r).smulRight (w r)

private lemma mkFiniteCLM_single {m : ℕ} [DecidableEq (Fin m)] (w : Fin m → V) (r : Fin m) :
    mkFiniteCLM w (Pi.single r 1) = w r := by
  simp only [mkFiniteCLM, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs; simp [Pi.single_eq_of_ne hs]
  · intro hr; exact absurd (Finset.mem_univ r) hr

variable [CompleteSpace E]

private lemma exists_continuousHomogeneousPoly_comp_clm {Ω : Set V} (hΩ : IsOpen Ω)
    (h0 : (0 : V) ∈ Ω) {f : V → E} (hf : DifferentiableOn ℂ f Ω) (k : ℕ) {m : ℕ}
    (L : (Fin m → ℂ) →L[ℂ] V) :
    ∃ Q : PaperLib.ContinuousHomogeneousPoly ℂ k (Fin m → ℂ) E,
      ∀ w : Fin m → ℂ, Q w = homogPolyTerm f k (L w) := by
  let g : (Fin m → ℂ) → E := f ∘ L
  have hU_open : IsOpen (L ⁻¹' Ω) := hΩ.preimage L.continuous
  have h0U : (0 : Fin m → ℂ) ∈ L ⁻¹' Ω := by simp [h0]
  have hg_diff : DifferentiableOn ℂ g (L ⁻¹' Ω) :=
    hf.comp L.differentiableOn (mapsTo_preimage _ _)
  obtain ⟨p, hp⟩ := hg_diff.analyticAt_of_finiteDimensional (hU_open.mem_nhds h0U)
  refine ⟨PaperLib.ContinuousHomogeneousPoly.ofMultilinear (p k), fun w ↦ ?_⟩
  rw [PaperLib.ContinuousHomogeneousPoly.ofMultilinear_apply]
  let u : ℂ →L[ℂ] (Fin m → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight w
  have hp' : HasFPowerSeriesAt g p (u 0) := by simpa [u] using hp
  obtain ⟨r', hr'⟩ := hp'.compContinuousLinearMap (u := u)
  have hiter := hr'.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin k ↦ (1 : ℂ))
  have hgu : g ∘ u = fun t : ℂ ↦ f (t • L w) := funext fun t ↦ by simp [g, u]
  have hterm : ((p.compContinuousLinearMap u) k) (fun _ : Fin k ↦ (1 : ℂ)) =
      p k (fun _ : Fin k ↦ w) := by
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
    congr 1; ext; simp [u]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [homogPolyTerm_def, ← hgu, iteratedDeriv_eq_iteratedFDeriv, hiter]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hfac, one_smul]

private lemma exists_norm_homogPolyTerm_le {Ω : Set V} (hΩ : IsOpen Ω) (h0 : (0 : V) ∈ Ω)
    {f : V → E} (hf : DifferentiableOn ℂ f Ω) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ z : V, ‖homogPolyTerm f k z‖ ≤ C * ‖z‖ ^ k := by
  have hf_cont : ContinuousAt f 0 := (hf.differentiableAt (hΩ.mem_nhds h0)).continuousAt
  have hnhds : Ω ∩ (f ⁻¹' ball (f 0) 1) ∈ 𝓝 (0 : V) :=
    Filter.inter_mem (hΩ.mem_nhds h0)
      (hf_cont.preimage_mem_nhds (ball_mem_nhds (f 0) zero_lt_one))
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  let M : ℝ := ‖f 0‖ + 1
  have hM_nonneg : 0 ≤ M := by positivity
  have hbound_ball : ∀ z : V, ‖z‖ ≤ r → ‖homogPolyTerm f k z‖ ≤ M := by
    intro z hz
    let g : ℂ → E := fun t ↦ f (t • z)
    have hg_diff : DifferentiableOn ℂ g (closedBall 0 1) := by
      refine hf.comp (differentiable_id.smul_const z).differentiableOn fun t ht ↦ ?_
      refine (hR_sub ?_).1
      rw [mem_ball_zero_iff, norm_smul]
      calc
        ‖t‖ * ‖z‖ ≤ 1 * r :=
          mul_le_mul (mem_closedBall_zero_iff.mp ht) hz (norm_nonneg _) zero_le_one
        _ < R := by dsimp [r]; linarith
    have hcif := hg_diff.circleIntegral_one_div_sub_center_pow_smul zero_lt_one k
    have hg_sphere : ∀ t ∈ sphere (0 : ℂ) 1, ‖(1 / (t - 0) ^ (k + 1)) • g t‖ ≤ M := by
      intro t ht
      have ht_norm : ‖t‖ = 1 := mem_sphere_zero_iff_norm.mp ht
      have htz_mem : t • z ∈ ball (0 : V) R := by
        rw [mem_ball_zero_iff, norm_smul, ht_norm, one_mul]
        exact hz.trans_lt (by dsimp [r]; linarith)
      have hdist : ‖f (t • z) - f 0‖ < 1 := by simpa [dist_eq_norm] using (hR_sub htz_mem).2
      have htri := norm_sub_norm_le (f (t • z)) (f 0)
      have hft_le : ‖f (t • z)‖ ≤ M := by dsimp [M]; linarith
      simpa [g, norm_smul, ht_norm] using hft_le
    have hint_le := circleIntegral.norm_integral_le_of_norm_le_const zero_lt_one.le hg_sphere
    have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
    rw [hcif, norm_smul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_natCast] at hint_le
    rw [homogPolyTerm_def, norm_smul, norm_inv, Complex.norm_natCast]
    have hrewrite :
        2 * Real.pi / (k.factorial : ℝ) * ‖iteratedDeriv k g 0‖ =
          2 * Real.pi * ((k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k g 0‖) := by ring
    rw [hrewrite] at hint_le; nlinarith
  refine ⟨M / r ^ k, div_nonneg hM_nonneg (pow_nonneg hr_pos.le k), fun z ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa [homogPolyTerm_zero] using hbound_ball 0 (by simpa using hr_pos.le)
  · by_cases hz0 : z = 0
    · subst hz0
      simp [homogPolyTerm_zero_right f (Nat.one_le_iff_ne_zero.mpr hk0), zero_pow hk0]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let c : ℂ := ((r / ‖z‖ : ℝ) : ℂ)
      have hc_norm : ‖c‖ = r / ‖z‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr_pos.le hz_pos.le)]
      have hbd := hbound_ball (c • z)
        (by rw [norm_smul, hc_norm, div_mul_cancel₀ _ hz_pos.ne'])
      rw [norm_homogPolyTerm_smul, hc_norm, div_pow] at hbd
      rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hz_pos k)] at hbd
      rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hr_pos k)]; exact hbd

/-- **Continuous homogeneous polynomial certificate.** If $f : V \to E$ is complex differentiable
on an open neighborhood $\Omega$ of $0$ with $E$ complete, then for every $k \in \mathbb{N}$ its
$k$-th slice Taylor term `homogPolyTerm f k` is represented by a genuine continuous $k$-homogeneous
polynomial in `TauCeti.ContinuousHomogeneousPoly ℂ k V E`. -/
theorem exists_continuousHomogeneousPoly_eq_homogPolyTerm {Ω : Set V} (hΩ : IsOpen Ω)
    (h0 : (0 : V) ∈ Ω) {f : V → E} (hf : DifferentiableOn ℂ f Ω) (k : ℕ) :
    ∃ P : PaperLib.ContinuousHomogeneousPoly ℂ k V E, ∀ z : V, P z = homogPolyTerm f k z := by
  let B : (Fin k → V) → E := fun v ↦
    ((2 : ℂ) ^ k * (k.factorial : ℂ))⁻¹ •
      ∑ ε : Fin k → ℤˣ,
        (∏ j : Fin k, ((ε j : ℤ) : ℂ)) •
          homogPolyTerm f k (∑ j : Fin k, ((ε j : ℤ) : ℂ) • v j)
  have hB_pullback {m : ℕ} (L : (Fin m → ℂ) →L[ℂ] V) :
      ∃ Q : PaperLib.ContinuousHomogeneousPoly ℂ k (Fin m → ℂ) E,
        (∀ w : Fin m → ℂ, Q w = homogPolyTerm f k (L w)) ∧
          ∀ u : Fin k → (Fin m → ℂ),
            PaperLib.ContinuousHomogeneousPoly.polarize Q u = B (L ∘ u) := by
    obtain ⟨Q, hQ⟩ := exists_continuousHomogeneousPoly_comp_clm hΩ h0 hf k L
    refine ⟨Q, hQ, fun u ↦ ?_⟩
    rw [PaperLib.ContinuousHomogeneousPoly.polarize_apply]; dsimp [B]
    congr 1; refine Finset.sum_congr rfl fun ε _ ↦ ?_; rw [hQ, map_sum]; simp
  have hB_diag (z : V) : B (fun _ : Fin k ↦ z) = homogPolyTerm f k z := by
    let L : (Fin 1 → ℂ) →L[ℂ] V :=
      (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1)).smulRight z
    obtain ⟨Q, hQ, hpol⟩ := hB_pullback L
    have hLz : L (fun _ : Fin 1 ↦ (1 : ℂ)) = z := by simp [L]
    have hcomp : L ∘ (fun _ : Fin k ↦ fun _ : Fin 1 ↦ (1 : ℂ)) = fun _ : Fin k ↦ z :=
      funext fun _ ↦ hLz
    rw [← hcomp, ← hpol, PaperLib.ContinuousHomogeneousPoly.polarize_diag, hQ, hLz]
  have hB_add [DecidableEq (Fin k)] (v : Fin k → V) (i : Fin k) (x y : V) :
      B (Function.update v i (x + y)) =
        B (Function.update v i x) + B (Function.update v i y) := by
    classical
    let w : Fin (k + 2) → V := Fin.snoc (Fin.snoc v x) y
    let L := mkFiniteCLM w
    obtain ⟨Q, _, hpol⟩ := hB_pullback L
    let u₀ : Fin k → (Fin (k + 2) → ℂ) := fun j ↦ Pi.single j.castSucc.castSucc 1
    let ex : Fin (k + 2) → ℂ := Pi.single (Fin.last k).castSucc 1
    let ey : Fin (k + 2) → ℂ := Pi.single (Fin.last (k + 1)) 1
    have hLu₀ (j : Fin k) : L (u₀ j) = v j := by simp [L, u₀, w, mkFiniteCLM_single]
    have hLex : L ex = x := by simp [L, ex, w, mkFiniteCLM_single]
    have hLey : L ey = y := by simp [L, ey, w, mkFiniteCLM_single]
    have hupd_x : L ∘ Function.update u₀ i ex = Function.update v i x := funext fun j ↦ by
      by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
    have hupd_y : L ∘ Function.update u₀ i ey = Function.update v i y := funext fun j ↦ by
      by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
    have hupd_xy : L ∘ Function.update u₀ i (ex + ey) = Function.update v i (x + y) :=
      funext fun j ↦ by
        by_cases hji : j = i <;> [subst hji; skip] <;> simp [*, map_add]
    rw [← hupd_xy, ← hupd_x, ← hupd_y, ← hpol, ← hpol, ← hpol]
    exact (PaperLib.ContinuousHomogeneousPoly.polarize Q).map_update_add u₀ i ex ey
  have hB_smul [DecidableEq (Fin k)] (v : Fin k → V) (i : Fin k) (c : ℂ) (x : V) :
      B (Function.update v i (c • x)) = c • B (Function.update v i x) := by
    classical
    let w : Fin (k + 1) → V := Fin.snoc v x
    let L := mkFiniteCLM w
    obtain ⟨Q, _, hpol⟩ := hB_pullback L
    let u₀ : Fin k → (Fin (k + 1) → ℂ) := fun j ↦ Pi.single j.castSucc 1
    let ex : Fin (k + 1) → ℂ := Pi.single (Fin.last k) 1
    have hLu₀ (j : Fin k) : L (u₀ j) = v j := by simp [L, u₀, w, mkFiniteCLM_single]
    have hLex : L ex = x := by simp [L, ex, w, mkFiniteCLM_single]
    have hupd_x : L ∘ Function.update u₀ i ex = Function.update v i x := funext fun j ↦ by
      by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
    have hupd_cx : L ∘ Function.update u₀ i (c • ex) = Function.update v i (c • x) :=
      funext fun j ↦ by by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
    rw [← hupd_cx, ← hupd_x, ← hpol, ← hpol]
    exact (PaperLib.ContinuousHomogeneousPoly.polarize Q).map_update_smul u₀ i c ex
  let B_multi : MultilinearMap (RingHom.id ℂ) (fun _ : Fin k ↦ V) E :=
    { toFun := B
      map_update_add' := fun {dec} v i x y ↦ hB_add v i x y
      map_update_smul' := fun {dec} v i c x ↦ hB_smul v i c x }
  obtain ⟨C, hC_nn, hC_bd⟩ := exists_norm_homogPolyTerm_le hΩ h0 hf k
  let K : ℝ := (k.factorial : ℝ)⁻¹ * C * (k : ℝ) ^ k
  have hK_nn : 0 ≤ K := by positivity
  have hB_unit : ∀ u : Fin k → V, (∀ j, ‖u j‖ ≤ 1) → ‖B_multi u‖ ≤ K := by
    intro u hu
    change ‖B u‖ ≤ K; dsimp [B]
    rw [norm_smul, norm_inv, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast]
    have hsum_le :
        ‖∑ ε : Fin k → ℤˣ, (∏ j : Fin k, ((ε j : ℤ) : ℂ)) •
            homogPolyTerm f k (∑ j : Fin k, ((ε j : ℤ) : ℂ) • u j)‖ ≤
          (2 : ℝ) ^ k * (C * (k : ℝ) ^ k) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm (ε : Fin k → ℤˣ) :
          ‖(∏ j : Fin k, ((ε j : ℤ) : ℂ)) •
              homogPolyTerm f k (∑ j : Fin k, ((ε j : ℤ) : ℂ) • u j)‖ ≤
            C * (k : ℝ) ^ k := by
        have hunit (j : Fin k) : ‖((ε j : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]
        have hprod_one : ‖∏ j : Fin k, ((ε j : ℤ) : ℂ)‖ = 1 := by
          rw [norm_prod]; exact Finset.prod_eq_one fun j _ ↦ hunit j
        have hvec_le : ‖∑ j : Fin k, ((ε j : ℤ) : ℂ) • u j‖ ≤ k := by
          refine (norm_sum_le _ _).trans ?_
          have h1 : ∀ j ∈ (Finset.univ : Finset (Fin k)), ‖((ε j : ℤ) : ℂ) • u j‖ ≤ 1 :=
            fun j _ ↦ by rw [norm_smul, hunit j, one_mul]; exact hu j
          simpa using Finset.sum_le_sum h1
        rw [norm_smul, hprod_one, one_mul]
        exact (hC_bd _).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hvec_le k) hC_nn)
      exact (Finset.sum_le_sum (s := Finset.univ) fun ε _ ↦ hterm ε).trans_eq
        (by simp [Fintype.card_fin])
    have h2k_pos : (0 : ℝ) < 2 ^ k := by positivity
    calc
      (2 ^ k * (k.factorial : ℝ))⁻¹ *
          ‖∑ ε : Fin k → ℤˣ, (∏ j : Fin k, ((ε j : ℤ) : ℂ)) •
              homogPolyTerm f k (∑ j : Fin k, ((ε j : ℤ) : ℂ) • u j)‖
          ≤ (2 ^ k * (k.factorial : ℝ))⁻¹ * ((2 : ℝ) ^ k * (C * (k : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = K := by dsimp [K]; field_simp [h2k_pos.ne']
  have hB_bound : ∀ v : Fin k → V, ‖B_multi v‖ ≤ K * ∏ j : Fin k, ‖v j‖ := by
    intro v
    by_cases hzero : ∃ j : Fin k, v j = 0
    · obtain ⟨j, hj⟩ := hzero
      rw [B_multi.map_coord_zero j hj, norm_zero]
      exact mul_nonneg hK_nn (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    · push Not at hzero
      let u : Fin k → V := fun j ↦ (‖v j‖ : ℂ)⁻¹ • v j
      have hu_le (j : Fin k) : ‖u j‖ ≤ 1 := by
        simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
        exact (inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hzero j))).le
      have hv_eq : v = fun j ↦ (‖v j‖ : ℂ) • u j := funext fun j ↦ by
        simp only [u, smul_smul]
        have hnz : (‖v j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hzero j))
        rw [mul_inv_cancel₀ hnz, one_smul]
      conv_lhs => rw [hv_eq]
      rw [B_multi.map_smul_univ, norm_smul, norm_prod]
      simp only [RingHom.id_apply]
      have hprod_eq : (∏ j : Fin k, ‖(‖v j‖ : ℂ)‖) = ∏ j : Fin k, ‖v j‖ :=
        Finset.prod_congr rfl fun _ _ ↦ by simp
      rw [hprod_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB_unit u hu_le)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  refine ⟨PaperLib.ContinuousHomogeneousPoly.ofMultilinear (B_multi.mkContinuous K hB_bound),
    fun z ↦ ?_⟩
  rw [PaperLib.ContinuousHomogeneousPoly.ofMultilinear_apply]; exact hB_diag z

/-- Power series expansion of the complex slice $t \mapsto f(t \cdot z)$ on $\overline{B(0, 1)}$
for any complex differentiable function $f : V \to E$ on a complete circular domain $\Omega$ and
any $z \in \Omega$. -/
theorem hasSum_slice_homogPolyTerm {Ω : Set V} (hΩ : IsCompleteCircularDomain Ω) {f : V → E}
    (hf : DifferentiableOn ℂ f Ω) {z : V} (hz : z ∈ Ω) {t : ℂ} (ht : t ∈ closedBall (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ t ^ k • homogPolyTerm f k z) (f (t • z)) := by
  obtain ⟨R, hR1, hR_sub⟩ := exists_gt_one_ball_smul_subset hΩ hz
  let g : ℂ → E := fun w ↦ f (w • z)
  have hg_diff : DifferentiableOn ℂ g (ball 0 R) :=
    hf.comp (differentiable_id.smul_const z).differentiableOn hR_sub
  have ht_mem : t ∈ ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp ht).trans_lt hR1)
  refine (Complex.hasSum_taylorSeries_on_ball hg_diff ht_mem).congr_fun fun k ↦ ?_
  rw [homogPolyTerm_def, sub_zero, smul_comm]

/-- **Global homogeneous polynomial expansion on a complete circular domain.** For every complex
differentiable function $f : V \to E$ on a complete circular domain $\Omega \subseteq V$ ($E$
complete) and every $z \in \Omega$, the homogeneous series $\sum_{k=0}^\infty P_k(z)$ converges
unconditionally to $f(z)$. -/
theorem hasSum_homogPolyTerm {Ω : Set V} (hΩ : IsCompleteCircularDomain Ω) {f : V → E}
    (hf : DifferentiableOn ℂ f Ω) {z : V} (hz : z ∈ Ω) :
    HasSum (fun k : ℕ ↦ homogPolyTerm f k z) (f z) := by
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  simpa using hasSum_slice_homogPolyTerm hΩ hf hz h1

/-- **Absolute norm summability of homogeneous terms on a complete circular domain.** For every
complex differentiable function $f : V \to E$ on a complete circular domain $\Omega \subseteq V$
($E$ complete) and every $z \in \Omega$, the norm series $\sum_{k=0}^\infty \|P_k(z)\|$ is
summable. -/
theorem summable_norm_homogPolyTerm {Ω : Set V} (hΩ : IsCompleteCircularDomain Ω) {f : V → E}
    (hf : DifferentiableOn ℂ f Ω) {z : V} (hz : z ∈ Ω) :
    Summable (fun k : ℕ ↦ ‖homogPolyTerm f k z‖) := by
  obtain ⟨R, hR1, hR_sub⟩ := exists_gt_one_ball_smul_subset hΩ hz
  let g : ℂ → E := fun w ↦ f (w • z)
  have hg_diff : DifferentiableOn ℂ g (ball 0 R) :=
    hf.comp (differentiable_id.smul_const z).differentiableOn hR_sub
  let ρ : ℝ := (1 + R) / 2
  have hρ1 : 1 < ρ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ1
  have hρR : ρ < R := by dsimp [ρ]; linarith
  have hρ_mem : (ρ : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]; exact hρR
  have hsum_ρ := Complex.hasSum_taylorSeries_on_ball hg_diff hρ_mem
  have hlim : Tendsto (fun k : ℕ ↦ ‖(ρ : ℂ) ^ k • homogPolyTerm f k z‖) atTop (𝓝 0) := by
    have hcongr : (fun k : ℕ ↦ ‖(ρ : ℂ) ^ k • homogPolyTerm f k z‖) =
        fun k : ℕ ↦ ‖(k.factorial : ℂ)⁻¹ • ((ρ : ℂ) - 0) ^ k • iteratedDeriv k g 0‖ :=
      funext fun k ↦ by rw [homogPolyTerm_def, sub_zero, smul_comm]
    rw [hcongr]
    simpa using hsum_ρ.summable.tendsto_atTop_zero.norm
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
  have hgeom : Summable (fun k : ℕ ↦ C * ρ⁻¹ ^ k) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hρ_pos.le)
      (inv_lt_one_of_one_lt₀ hρ1)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
  have hk_le : ρ ^ k * ‖homogPolyTerm f k z‖ ≤ C := by
    simpa [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le] using
      mem_closedBall_zero_iff.mp (hC ⟨k, rfl⟩)
  have hsplit : ‖homogPolyTerm f k z‖ = (ρ ^ k * ‖homogPolyTerm f k z‖) * ρ⁻¹ ^ k := by
    rw [mul_right_comm, ← mul_pow, mul_inv_cancel₀ hρ_pos.ne', one_pow, one_mul]
  rw [hsplit]; exact mul_le_mul_of_nonneg_right hk_le (pow_nonneg (inv_nonneg.mpr hρ_pos.le) k)

end HomogPolyAnalytic

/-! ### 3. Complex Hahn–Banach Surjection onto the Open Unit Disk -/

section HahnBanachDisk

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma complex_smul_decomp (c : ℂ) (x : V) :
    c • x = c.re • x + c.im • (Complex.I • x) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

private noncomputable def complexifyRealDual (L : StrongDual ℝ V) : V →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (L v : ℂ) - Complex.I * (L (Complex.I • v) : ℂ)
      map_add' := fun x y ↦ by simp only [smul_add, map_add, Complex.ofReal_add]; ring
      map_smul' := fun c x ↦ by
        have hIcx : Complex.I • (c • x) = (-c.im) • x + c.re • (Complex.I • x) := by
          rw [smul_smul, complex_smul_decomp (Complex.I * c) x]; simp
        conv_lhs => rw [hIcx, complex_smul_decomp c x]
        simp only [map_add, map_smul, smul_eq_mul, RingHom.id_apply, Complex.ofReal_add,
          Complex.ofReal_mul, Complex.ofReal_neg]
        apply Complex.ext <;> simp }
    (2 * ‖L‖)
    (fun v ↦ by
      have h1 : ‖(L v : ℂ)‖ ≤ ‖L‖ * ‖v‖ := by
        simpa [Complex.norm_real] using L.le_opNorm v
      have h2 : ‖Complex.I * (L (Complex.I • v) : ℂ)‖ ≤ ‖L‖ * ‖v‖ := by
        simpa [norm_mul, Complex.norm_real, norm_smul] using L.le_opNorm (Complex.I • v)
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring)))

private lemma complexifyRealDual_re (L : StrongDual ℝ V) (v : V) :
    (complexifyRealDual L v).re = L v := by simp [complexifyRealDual]

private lemma exists_balanced_phase_align {Ω : Set V} (hbal : Balanced ℂ Ω) (ψ : V →L[ℂ] ℂ)
    {z : V} (hz : z ∈ Ω) : ∃ z₀ ∈ Ω, ψ z₀ = (‖ψ z‖ : ℂ) := by
  by_cases h0 : ψ z = 0
  · exact ⟨0, by simpa using hbal.smul_mem (a := (0 : ℂ)) (by simp) hz, by simp [h0]⟩
  · have hpos : 0 < ‖ψ z‖ := norm_pos_iff.mpr h0
    let u : ℂ := star (ψ z) / (‖ψ z‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by simp [u, div_self hpos.ne']
    refine ⟨u • z, hbal.smul_mem hu_norm.le hz, ?_⟩
    rw [map_smul, smul_eq_mul]; dsimp [u]
    rw [div_mul_eq_mul_div, Complex.conj_mul', pow_two,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]

/-- **Complex Hahn–Banach unit-disk surjection theorem.** Every proper ($\Omega \ne V$) convex
complete circular domain $\Omega \subseteq V$ in a complex normed space admits a continuous complex
linear functional $\varphi : V \toL[\mathbb{C}] \mathbb{C}$ mapping $\Omega$ into $B(0, 1)$ with
exact image $\varphi(\Omega) = B(0, 1)$. -/
theorem exists_clm_mapsTo_and_image_eq_ball {Ω : Set V} (hΩ : IsCompleteCircularDomain Ω)
    (hconv : Convex ℝ Ω) (hne : Ω ≠ univ) :
    ∃ φ : V →L[ℂ] ℂ, MapsTo φ Ω (ball 0 1) ∧ φ '' Ω = ball (0 : ℂ) 1 := by
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, w₀ ∉ Ω := not_forall.mp fun h ↦ hne (eq_univ_of_forall h)
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hconv hΩ.isOpen hw₀
  have hw₀_pos : 0 < L w₀ := by simpa using hL 0 hΩ.zero_mem
  let ψ : V →L[ℂ] ℂ := complexifyRealDual L
  have hψ_re : ∀ v : V, (ψ v).re = L v := complexifyRealDual_re L
  have hψ_w₀_ne : ψ w₀ ≠ 0 := fun h0 ↦ by
    have hre := hψ_re w₀; rw [h0, Complex.zero_re] at hre; linarith
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hψ_w₀_ne (by simp [h0])
  have hψ_lt_Lw₀ : ∀ z ∈ Ω, ‖ψ z‖ < L w₀ := by
    intro z hz
    obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := exists_balanced_phase_align hΩ.balanced ψ hz
    have hre : ‖ψ z‖ = L z₀ := by
      have h := hψ_re z₀; rwa [hz₀_eq, Complex.ofReal_re] at h
    exact hre ▸ hL z₀ hz₀_mem
  let S : Set ℝ := (fun z : V ↦ ‖ψ z‖) '' Ω
  have hS_ne : S.Nonempty := ⟨0, ⟨0, hΩ.zero_mem, by simp⟩⟩
  have hS_bdd : BddAbove S := ⟨L w₀, by rintro _ ⟨z, hz, rfl⟩; exact (hψ_lt_Lw₀ z hz).le⟩
  let M : ℝ := sSup S
  have hM_pos : 0 < M := by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hΩ.isOpen 0 hΩ.zero_mem
    have hw₀_norm_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
    let t : ℝ := δ / (2 * ‖w₀‖)
    have ht_pos : 0 < t := by positivity
    let z₁ : V := (t : ℂ) • w₀
    have hz₁_mem : z₁ ∈ Ω := hδ_sub <| by
      rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have hmul : t * ‖w₀‖ = δ / 2 := by dsimp [t]; field_simp [hw₀_norm_pos.ne']
      linarith
    have hz₁_pos : 0 < ‖ψ z₁‖ := by
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact mul_pos ht_pos (norm_pos_iff.mpr hψ_w₀_ne)
    exact hz₁_pos.trans_le (le_csSup hS_bdd ⟨z₁, hz₁_mem, rfl⟩)
  let φ : V →L[ℂ] ℂ := ((M : ℂ)⁻¹) • ψ
  have hφ_norm (v : V) : ‖φ v‖ = M⁻¹ * ‖ψ v‖ := by
    simp [φ, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
  have hψ_lt_M : ∀ z ∈ Ω, ‖ψ z‖ < M := by
    let v₁ : V := (ψ w₀)⁻¹ • w₀
    have hψ_v₁ : ψ v₁ = 1 := by simp [v₁, inv_mul_cancel₀ hψ_w₀_ne]
    have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by simp [h0] at hψ_v₁
    have hv₁_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁_ne
    intro z hz
    obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := exists_balanced_phase_align hΩ.balanced ψ hz
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hΩ.isOpen z₀ hz₀_mem
    let s : ℝ := ε / (2 * ‖v₁‖)
    have hs_pos : 0 < s := by positivity
    let z' : V := z₀ + (s : ℂ) • v₁
    have hz'_mem : z' ∈ Ω := hε_sub <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hs_pos.le]
      have hmul : s * ‖v₁‖ = ε / 2 := by dsimp [s]; field_simp [hv₁_pos.ne']
      linarith
    have hψ_z' : ‖ψ z'‖ = ‖ψ z‖ + s := by
      have heq : ψ z' = ((‖ψ z‖ + s : ℝ) : ℂ) := by simp [z', hz₀_eq, hψ_v₁]
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hz'_le : ‖ψ z'‖ ≤ M := le_csSup hS_bdd ⟨z', hz'_mem, rfl⟩; linarith
  have hmaps : MapsTo φ Ω (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, hφ_norm]
    exact (inv_mul_lt_iff₀ hM_pos).mpr (by simpa using hψ_lt_M z hz)
  refine ⟨φ, hmaps, Subset.antisymm (mapsTo_iff_image_subset.mp hmaps) fun w hw ↦ ?_⟩
  rw [mem_ball_zero_iff] at hw
  have hwM_lt : ‖w‖ * M < M := by nlinarith
  obtain ⟨_, ⟨z, hz, rfl⟩, hw_lt_ψ⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hwM_lt
  have hφz_gt : ‖w‖ < ‖φ z‖ := by
    rw [hφ_norm]; exact (lt_inv_mul_iff₀ hM_pos).mpr (by linarith)
  have hφz_pos : 0 < ‖φ z‖ := (norm_nonneg w).trans_lt hφz_gt
  have hc_le : ‖w / φ z‖ ≤ 1 := by rw [norm_div]; exact ((div_lt_one hφz_pos).mpr hφz_gt).le
  refine ⟨(w / φ z) • z, hΩ.balanced.smul_mem hc_le hz, ?_⟩
  rw [map_smul, smul_eq_mul]; exact div_mul_cancel₀ w (norm_ne_zero_iff.mp hφz_pos.ne')

end HahnBanachDisk

end Papers.arxiv_2411_01677
