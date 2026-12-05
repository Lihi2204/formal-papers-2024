module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiyu Liu, Wenlong Yang, "Asymptotic
   symmetry of solutions for reaction-diffusion equations via elliptic geometry",
   arXiv:2409.05366 (v1), https://arxiv.org/abs/2409.05366. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05366.EllipticGeometry
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Interior caloric `C^{2,1}` Lipschitz smoothing

This module formalizes the interior caloric `C^{2,1}` space-time Lipschitz smoothing estimate for
bounded solutions of the homogeneous heat equation on `B_{R₂}(0) × (0, T)` in Liu and Yang
(`arXiv:2409.05366v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_05366.caloric_interior_c21_lipschitz_bounds`: interior space-time `C^{2,1}`
  bound and Lipschitz estimate for caloric functions on `B_{R₂}(0) × (0, T)`.

## Source correspondence

* Parabolic compactness and interior regularity infrastructure for `\label{omegau_definition}` and
  `\label{main_problem}` in `arXiv:2409.05366v1`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2409_05366

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Convolution Gradient RealInnerProductSpace

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Extended heat-kernel derivatives and parametric integral bounds -/

private theorem rpow_neg_mul_exp_neg_div_le {p a r : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (hr : 0 < r) :
    r ^ (-p) * Real.exp (-a / (8 * r)) ≤ max 1 ((Nat.ceil p).factorial * (8 / a) ^ Nat.ceil p) := by
  by_cases hr1 : 1 ≤ r
  · exact (mul_le_mul ((Real.rpow_neg hr.le p).trans_le (inv_le_one_of_one_le₀
      (Real.one_le_rpow hr1 hp))) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ha.le) (by positivity))) (Real.exp_pos _).le zero_le_one).trans (by simp)
  · push Not at hr1; set q := Nat.ceil p; set u := a / (8 * r); have hu : 0 < u := by positivity
    have hpow : r ^ (-p) ≤ (r ^ q)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hr.le]
      exact Real.rpow_le_rpow_of_exponent_ge hr hr1.le (neg_le_neg (Nat.le_ceil p))
    have hexp : Real.exp (-a / (8 * r)) ≤ (q.factorial : ℝ) / u ^ q := by
      rw [show -a / (8 * r) = -u by ring, Real.exp_neg]; simpa [one_div, inv_div] using
        inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp u hu.le q)
    have heq : (r ^ q)⁻¹ * ((q.factorial : ℝ) / u ^ q) = (q.factorial : ℝ) * (8 / a) ^ q := by
      dsimp [u]; rw [div_pow, div_pow, mul_pow]
      field_simp [pow_ne_zero q hr.ne', pow_ne_zero q ha.ne']
    exact (heq ▸ mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)).trans (le_max_right _ _)
private theorem sep_rpow_exp_le {N : ℕ} {p δ₀ d₀ r : ℝ} {z : Euc N} (hp : 0 ≤ p) (hδ₀ : 0 < δ₀)
    (hd₀ : 0 < d₀) (hr : 0 < r) (hsep : δ₀ ≤ r ∨ d₀ ≤ ‖z‖) : r ^ (-p) *
      Real.exp (-‖z‖ ^ 2 / (8 * r)) ≤
      max (δ₀ ^ (-p)) (max 1 ((Nat.ceil p).factorial * (8 / d₀ ^ 2) ^ Nat.ceil p)) := by
  rcases hsep with hrδ | hzd
  · have hpow : r ^ (-p) ≤ δ₀ ^ (-p) := (Real.rpow_neg hr.le p).trans_le ((inv_anti₀
      (Real.rpow_pos_of_pos hδ₀ p) (Real.rpow_le_rpow hδ₀.le hrδ hp)).trans_eq
        (Real.rpow_neg hδ₀.le p).symm)
    exact (mul_le_mul hpow (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) (Real.exp_pos _).le (by positivity)).trans
        (by simp)
  · have hexp : Real.exp (-‖z‖ ^ 2 / (8 * r)) ≤ Real.exp (-d₀ ^ 2 / (8 * r)) := Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (sq_le_sq₀ hd₀.le (norm_nonneg z) |>.mpr hzd))
        (by positivity))
    exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans
      ((rpow_neg_mul_exp_neg_div_le hp (sq_pos_of_pos hd₀) hr).trans (le_max_right _ _))
private theorem prod_norm_cons {N m : ℕ} (v : Euc N) (u : Fin m → Euc N) :
    (∏ j : Fin (m + 1), ‖Fin.cons (α := fun _ ↦ Euc N) v u j‖) = ‖v‖ * ∏ j : Fin m, ‖u j‖ := by
  rw [Fin.prod_univ_succ]; simp
private def extHeatMultilinear {N : ℕ} (m : ℕ) (r : ℝ) (z : Euc N) : (Euc N) [×m]→L[ℝ] ℝ :=
  if 0 < r then iteratedFDeriv ℝ m (TauCeti.heatKernel r) z else 0
private def extHeatDeriv {N : ℕ} (m : ℕ) (r : ℝ) (z : Euc N) (u : Fin m → Euc N) : ℝ :=
  extHeatMultilinear m r z u
private def extHeatFDeriv {N : ℕ} (m : ℕ) (r : ℝ) (z : Euc N) (u : Fin m → Euc N) : Euc N →L[ℝ] ℝ :=
  if 0 < r then (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Euc N) ℝ u).comp
    (fderiv ℝ (iteratedFDeriv ℝ m (TauCeti.heatKernel r)) z) else 0
private def extHeatTimeDeriv {N : ℕ} (m : ℕ) (r : ℝ) (z : Euc N) (u : Fin m → Euc N) : ℝ :=
  if 0 < r then (iteratedDeriv 1 (fun t ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel t) z) r) u else 0
private theorem extHeatFDeriv_apply {N : ℕ} (m : ℕ) (r : ℝ) (z v : Euc N) (u : Fin m → Euc N) :
    extHeatFDeriv m r z u v = extHeatDeriv (m + 1) r z (Fin.cons v u) := by
  dsimp [extHeatFDeriv, extHeatDeriv, extHeatMultilinear]; split_ifs with hr; swap; · simp
  simpa using (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := TauCeti.heatKernel r) (x := z)
    (Fin.cons v u)).symm
private theorem hasFDerivAt_extHeatDeriv_sub {N : ℕ} (m : ℕ) (r : ℝ) (x y : Euc N)
    (u : Fin m → Euc N) :
    HasFDerivAt (fun x' ↦ extHeatDeriv m r (x' - y) u) (extHeatFDeriv m r (x - y) u) x := by
  dsimp [extHeatDeriv, extHeatMultilinear, extHeatFDeriv]; split_ifs with hr; swap
  · simpa using hasFDerivAt_const (0 : ℝ) x
  have hdiff := (TauCeti.contDiff_heatKernel (E := Euc N) (k := (⊤ : ℕ∞))
    r).differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m)) (x - y)
  have hsub : HasFDerivAt (fun x' : Euc N ↦ x' - y) (ContinuousLinearMap.id ℝ (Euc N)) x := by
    simpa using (hasFDerivAt_id x).sub_const y
  simpa [Function.comp_def] using (((ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin m ↦ Euc N) ℝ u).hasFDerivAt.comp (x - y) hdiff.hasFDerivAt).comp x hsub)
private theorem exists_norm_iteratedDeriv_heatKernel_sep_le (N j m : ℕ) {δ₀ d₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hd₀ : 0 < d₀) : ∃ B > 0, ∀ r > 0, ∀ z : Euc N, (δ₀ ≤ r ∨ d₀ ≤ ‖z‖) →
      ‖iteratedDeriv j (fun t ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel t) z) r‖ ≤ B := by
  obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le (E := Euc N) j m
  let p : ℝ := (N + m + 2 * j : ℝ) / 2; let M : ℝ :=
    max (δ₀ ^ (-p)) (max 1 ((Nat.ceil p).factorial * (8 / d₀ ^ 2) ^ Nat.ceil p))
  have hM : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  refine ⟨1 + max 0 C * M, by positivity, fun r hr z hsep ↦ ?_⟩; have h0 := hC r hr z
  rw [show (Module.finrank ℝ (Euc N) : ℝ) = N by simp [finrank_euclideanSpace],
    show -(N + m + 2 * (j : ℝ)) / 2 = -p by dsimp [p]; ring] at h0
  linarith [h0, (mul_le_mul_of_nonneg_right (le_max_right 0 C) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (sep_rpow_exp_le (p := p) (by positivity) hδ₀ hd₀ hr hsep)
      (le_max_left 0 C))]
private theorem exists_sep_bounds_extHeatDeriv (N m : ℕ) {δ₀ d₀ : ℝ} (hδ₀ : 0 < δ₀) (hd₀ : 0 < d₀) :
    ∃ B > 0, ∀ r : ℝ, ∀ z : Euc N, (δ₀ ≤ r ∨ d₀ ≤ ‖z‖) → ∀ u : Fin m → Euc N,
      |extHeatDeriv m r z u| ≤ B * ∏ i, ‖u i‖ ∧ ‖extHeatFDeriv m r z u‖ ≤ B * ∏ i, ‖u i‖ ∧
      |extHeatTimeDeriv m r z u| ≤ B * ∏ i, ‖u i‖ := by
  obtain ⟨B₀, hB₀p, hB₀⟩ := exists_norm_iteratedDeriv_heatKernel_sep_le N 0 m hδ₀ hd₀
  obtain ⟨B₁, hB₁p, hB₁⟩ := exists_norm_iteratedDeriv_heatKernel_sep_le N 0 (m + 1) hδ₀ hd₀
  obtain ⟨B₂, hB₂p, hB₂⟩ := exists_norm_iteratedDeriv_heatKernel_sep_le N 1 m hδ₀ hd₀
  let B := B₀ + B₁ + B₂; have hBp := add_pos (add_pos hB₀p hB₁p) hB₂p
  refine ⟨B, hBp, fun r z hsep u ↦ ?_⟩
  have hprod : 0 ≤ ∏ i, ‖u i‖ := Finset.prod_nonneg fun i _ ↦ norm_nonneg (u i)
  refine ⟨?_, ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBp.le hprod) fun v ↦ ?_, ?_⟩
  · dsimp [extHeatDeriv, extHeatMultilinear]; split_ifs with hr; swap
    · rw [zero_apply, abs_zero]; positivity
    rw [← Real.norm_eq_abs]; have h0 := hB₀ r hr z hsep; simp only [iteratedDeriv_zero] at h0
    exact (ContinuousMultilinearMap.le_opNorm _ u).trans
      (mul_le_mul_of_nonneg_right (by linarith) hprod)
  · rw [extHeatFDeriv_apply, Real.norm_eq_abs]; dsimp [extHeatDeriv, extHeatMultilinear]
    split_ifs with hr; swap; · rw [zero_apply, abs_zero]; positivity
    rw [← Real.norm_eq_abs]; have h1 := hB₁ r hr z hsep; simp only [iteratedDeriv_zero] at h1
    have hb := (ContinuousMultilinearMap.le_opNorm _ (Fin.cons (α := fun _ ↦ Euc N) v u)).trans
      (mul_le_mul_of_nonneg_right (show _ ≤ B by linarith)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    rw [prod_norm_cons] at hb
    linarith [show B * (‖v‖ * ∏ i, ‖u i‖) = B * (∏ i, ‖u i‖) * ‖v‖ by ring]
  · dsimp [extHeatTimeDeriv]; split_ifs with hr; swap; · rw [abs_zero]; positivity
    rw [← Real.norm_eq_abs]; exact (ContinuousMultilinearMap.le_opNorm _ u).trans
      (mul_le_mul_of_nonneg_right (by linarith [hB₂ r hr z hsep]) hprod)
private theorem norm_extHeatMultilinear_le_mul_rpow {N : ℕ} (m : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ K ≥ 0, ∀ r : ℝ, ∀ z : Euc N, d ≤ ‖z‖ → ‖extHeatMultilinear m r z‖ ≤ K * r ^ (2 : ℕ) := by
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le (E := Euc N) 0 m
  let p : ℝ := (N + m : ℝ) / 2; let M : ℝ := max ((1 : ℝ) ^ (-(p + 2)))
    (max 1 ((Nat.ceil (p + 2)).factorial * (8 / d ^ 2) ^ Nat.ceil (p + 2)))
  have hM : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  refine ⟨max 0 C₀ * M, by positivity, fun r z hz ↦ ?_⟩
  dsimp [extHeatMultilinear]; split_ifs with hr; swap; · simp only [norm_zero]; positivity
  have h0 := hC₀ r hr z; rw [iteratedDeriv_zero, Nat.cast_zero, mul_zero, add_zero,
    show (Module.finrank ℝ (Euc N) : ℝ) = N by simp [finrank_euclideanSpace],
    show -(N + m : ℝ) / 2 = -p by dsimp [p]; ring] at h0
  have hpow : r ^ (-p) = r ^ (2 : ℕ) * r ^ (-(p + 2)) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]; congr 1; push_cast; ring
  have hsep_M : r ^ (-(p + 2)) * Real.exp (-‖z‖ ^ 2 / (8 * r)) ≤ M :=
    sep_rpow_exp_le (p := p + 2) (by positivity) zero_lt_one hd hr (Or.inr hz)
  have h1 := mul_le_mul (le_max_right 0 C₀)
    (mul_le_mul_of_nonneg_left hsep_M (pow_nonneg hr.le 2)) (by positivity) (le_max_left 0 C₀)
  linarith [h0, h1, show C₀ * r ^ (-p) * Real.exp (-‖z‖ ^ 2 / (8 * r)) =
    C₀ * (r ^ (2 : ℕ) * (r ^ (-(p + 2)) * Real.exp (-‖z‖ ^ 2 / (8 * r)))) by rw [hpow]; ring,
    show max 0 C₀ * (r ^ (2 : ℕ) * M) = (max 0 C₀ * M) * r ^ (2 : ℕ) by ring]
private theorem hasDerivAt_extHeatDeriv_sub_of_sep {N : ℕ} (m : ℕ) {s τ : ℝ} {z : Euc N}
    (hsep : 0 < s - τ ∨ 0 < ‖z‖) (u : Fin m → Euc N) :
    HasDerivAt (fun s' ↦ extHeatDeriv m (s' - τ) z u) (extHeatTimeDeriv m (s - τ) z u) s := by
  suffices h : ∀ r, (0 < r ∨ 0 < ‖z‖) →
      HasDerivAt (fun r' ↦ extHeatDeriv m r' z u) (extHeatTimeDeriv m r z u) r by
    simpa using (h (s - τ) hsep).comp_sub_const s τ
  intro r hrsep; rcases lt_trichotomy r 0 with hrlt | rfl | hrgt
  · rw [show extHeatTimeDeriv m r z u = 0 by simp [extHeatTimeDeriv, not_lt.mpr hrlt.le]]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem
      (Iio_mem_nhds hrlt) fun r' hr' ↦ by
        simp [extHeatDeriv, extHeatMultilinear, not_lt.mpr hr'.out.le])
  · obtain ⟨K₀, hK₀, hbound⟩ := norm_extHeatMultilinear_le_mul_rpow m (hrsep.resolve_left
      (lt_irrefl 0))
    have hprod : 0 ≤ ∏ i, ‖u i‖ := Finset.prod_nonneg fun i _ ↦ norm_nonneg (u i)
    let K := K₀ * ∏ i, ‖u i‖; rw [show extHeatTimeDeriv m 0 z u = 0 by simp [extHeatTimeDeriv],
      hasDerivAt_iff_tendsto_slope_zero]
    have hsqz (t : ℝ) : ‖t⁻¹ • (extHeatDeriv m (0 + t) z u - extHeatDeriv m 0 z u)‖ ≤ K * ‖t‖ := by
      rw [zero_add, show extHeatDeriv m 0 z u = 0 by simp [extHeatDeriv, extHeatMultilinear],
        sub_zero, smul_eq_mul, norm_mul, norm_inv]; by_cases ht : t = 0; · subst ht; simp
      have h1 : ‖extHeatDeriv m t z u‖ ≤ K * ‖t‖ ^ 2 := ((ContinuousMultilinearMap.le_opNorm _
        u).trans (mul_le_mul_of_nonneg_right (hbound t z le_rfl) hprod)).trans_eq
          (by simp [K, sq_abs]; ring)
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
        (by field_simp [norm_ne_zero_iff.mpr ht])
    exact squeeze_zero_norm hsqz (by simpa using ((continuous_const.fun_mul continuous_norm :
      Continuous fun t : ℝ ↦ K * ‖t‖).tendsto 0).mono_left nhdsWithin_le_nhds)
  · let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Euc N) ℝ u
    have hev := Filter.eventually_of_mem (Ioi_mem_nhds hrgt) fun r' hr' ↦
      show extHeatDeriv m r' z u = L (iteratedFDeriv ℝ m (TauCeti.heatKernel r') z) by
        simp [L, extHeatDeriv, extHeatMultilinear, hr'.out]
    rw [show extHeatTimeDeriv m r z u = L (deriv (fun t ↦
      iteratedFDeriv ℝ m (TauCeti.heatKernel t) z) r) by
        simp [L, extHeatTimeDeriv, hrgt, iteratedDeriv_one]]
    exact (L.hasFDerivAt.comp_hasDerivAt r (TauCeti.differentiableAt_iteratedFDeriv_heatKernel
      hrgt m z).hasDerivAt).congr_of_eventuallyEq hev
private theorem continuousAt_extHeatMultilinear {N : ℕ} (m : ℕ) {r : ℝ} {z : Euc N}
    (hsep : 0 < r ∨ 0 < ‖z‖) :
    ContinuousAt (fun q : ℝ × Euc N ↦ extHeatMultilinear m q.1 q.2) (r, z) := by
  rcases lt_trichotomy r 0 with hrlt | rfl | hrgt
  · exact (continuousAt_const : ContinuousAt (fun _ : ℝ × Euc N ↦ (0 : (Euc N) [×m]→L[ℝ] ℝ))
      (r, z)).congr_of_eventuallyEq (Filter.eventually_of_mem
        ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hrlt, trivial⟩) fun q hq ↦ by
          simp [extHeatMultilinear, not_lt.mpr hq.1.out.le])
  · let d : ℝ := ‖z‖ / 2; have hd : 0 < d := half_pos (hsep.resolve_left (lt_irrefl 0))
    obtain ⟨K, _, hbound⟩ := norm_extHeatMultilinear_le_mul_rpow (N := N) m hd
    rw [ContinuousAt, show extHeatMultilinear m 0 z = 0 by simp [extHeatMultilinear]]
    have hsqz : ∀ᶠ q : ℝ × Euc N in 𝓝 (0, z),
        ‖extHeatMultilinear m q.1 q.2‖ ≤ K * q.1 ^ (2 : ℕ) := by
      filter_upwards [prod_mem_nhds (ball_mem_nhds 0 hd) (ball_mem_nhds z hd)] with q hq
      have hdist : ‖q.2 - z‖ < d := by simpa [dist_eq_norm] using hq.2
      exact hbound q.1 q.2 <| by
        dsimp [d] at hdist ⊢; linarith [norm_sub_rev q.2 z ▸ norm_le_insert' z q.2]
    exact squeeze_zero_norm' hsqz (by simpa using ((continuous_const.fun_mul
      (continuous_fst.pow 2) : Continuous fun q : ℝ × Euc N ↦ K * q.1 ^ (2 : ℕ))).tendsto (0, z))
  · have hev : (fun q : ℝ × Euc N ↦ extHeatMultilinear m q.1 q.2) =ᶠ[𝓝 (r, z)] fun q ↦
        q.1 ^ (-(N + m : ℝ) / 2) • iteratedFDeriv ℝ m (TauCeti.heatKernel 1)
          (q.1 ^ (-1 / 2 : ℝ) • q.2) := by
      filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hrgt, trivial⟩] with q hq
      dsimp [extHeatMultilinear]; simp only [hq.1.out, ↓reduceIte]
      rw [TauCeti.iteratedFDeriv_heatKernel_eq_rpow_smul hq.1.out.le m q.2, finrank_euclideanSpace,
        Fintype.card_fin]
    have hc3 := (TauCeti.contDiff_heatKernel (E := Euc N) (k := (⊤ : ℕ∞))
      1).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))
    exact ((continuousAt_fst.rpow_const (Or.inl hrgt.ne')).smul (hc3.continuousAt.comp
      ((continuousAt_fst.rpow_const (Or.inl hrgt.ne')).smul
        continuousAt_snd))).congr_of_eventuallyEq hev
private theorem clm_eq_sum_basis {N : ℕ} (L : Euc N →L[ℝ] ℝ) : L = ∑ i : Fin N,
    L (EuclideanSpace.basisFun (Fin N) ℝ i) • innerSL ℝ (EuclideanSpace.basisFun (Fin N) ℝ i) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  ext v; simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  conv_lhs => rw [← b.sum_repr v, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, b.repr_apply_apply, smul_eq_mul, mul_comm]
private def extHeatIntegral {N : ℕ} (K : Set (ℝ × Euc N)) (w : ℝ × Euc N → ℝ) (m : ℕ)
    (u : Fin m → Euc N) (x : Euc N) (s : ℝ) : ℝ :=
  ∫ p in K, w p * extHeatDeriv m (s - p.1) (x - p.2) u
private theorem continuousOn_extHeatDeriv_const {N : ℕ} {K : Set (ℝ × Euc N)} (m : ℕ)
    (u : Fin m → Euc N) {x : Euc N} {s : ℝ} (hsep : ∀ p ∈ K, 0 < s - p.1 ∨ 0 < ‖x - p.2‖) :
    ContinuousOn (fun p ↦ extHeatDeriv m (s - p.1) (x - p.2) u) K := by
  have hsub : Continuous (fun p : ℝ × Euc N ↦ (s - p.1, x - p.2)) :=
    (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Euc N) ℝ u).continuous.comp_continuousOn
    fun p hp ↦ (ContinuousAt.comp_of_eq (continuousAt_extHeatMultilinear m (hsep p hp))
      (hsub.continuousAt (x := p)) rfl).continuousWithinAt
private theorem continuousOn_extHeatFDeriv_const {N : ℕ} {K : Set (ℝ × Euc N)} (m : ℕ)
    (u : Fin m → Euc N) {x : Euc N} {s : ℝ} (hsep : ∀ p ∈ K, 0 < s - p.1 ∨ 0 < ‖x - p.2‖) :
    ContinuousOn (fun p ↦ extHeatFDeriv m (s - p.1) (x - p.2) u) K := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ; refine (continuousOn_finsetSum
    (Finset.univ : Finset (Fin N)) fun i _ ↦ (continuousOn_extHeatDeriv_const (m + 1)
      (Fin.cons (b i) u) hsep).smul (continuousOn_const (c := innerSL ℝ (b i)))).congr fun p _ ↦ ?_
  rw [clm_eq_sum_basis (extHeatFDeriv m (s - p.1) (x - p.2) u)]
  exact Finset.sum_congr rfl fun i _ ↦ by dsimp; rw [extHeatFDeriv_apply]
private theorem hasFDerivAt_extHeatIntegral {N : ℕ} {K : Set (ℝ × Euc N)} (hk : IsCompact K)
    (hkm : MeasurableSet K) {w : ℝ × Euc N → ℝ} (hw : ContinuousOn w K) (m : ℕ) (u : Fin m → Euc N)
    {R_a δ₀ d₀ s : ℝ} (hδ₀ : 0 < δ₀) (hd₀ : 0 < d₀)
    (hsep : ∀ x ∈ ball (0 : Euc N) R_a, ∀ p ∈ K, δ₀ ≤ s - p.1 ∨ d₀ ≤ ‖x - p.2‖)
    {x₀ : Euc N} (hx₀ : x₀ ∈ ball 0 R_a) :
    DifferentiableAt ℝ (fun x ↦ extHeatIntegral K w m u x s) x₀ ∧ ∀ v : Euc N,
      fderiv ℝ (fun x ↦ extHeatIntegral K w m u x s) x₀ v =
        extHeatIntegral K w (m + 1) (Fin.cons v u) x₀ s := by
  obtain ⟨B, _, hB⟩ := exists_sep_bounds_extHeatDeriv N m hδ₀ hd₀
  obtain ⟨M_dom, hM_dom⟩ := hk.exists_bound_of_continuousOn
    ((continuous_abs.comp_continuousOn hw).mul continuousOn_const :
      ContinuousOn (fun p ↦ |w p| * (B * ∏ j, ‖u j‖)) K)
  have hsep_pos : ∀ x ∈ ball (0 : Euc N) R_a, ∀ p ∈ K, 0 < s - p.1 ∨ 0 < ‖x - p.2‖ :=
    fun x hx p hp ↦ (hsep x hx p hp).imp (lt_of_lt_of_le hδ₀) (lt_of_lt_of_le hd₀)
  have hU : ball (0 : Euc N) R_a ∈ 𝓝 x₀ := isOpen_ball.mem_nhds hx₀
  let F (x : Euc N) (p : ℝ × Euc N) := w p * extHeatDeriv m (s - p.1) (x - p.2) u
  let F' (x : Euc N) (p : ℝ × Euc N) := w p • extHeatFDeriv m (s - p.1) (x - p.2) u
  have hF_c (x) (hx : x ∈ ball 0 R_a) : ContinuousOn (F x) K :=
    hw.mul (continuousOn_extHeatDeriv_const m u (hsep_pos x hx))
  have hF'_c : ContinuousOn (F' x₀) K :=
    hw.smul (continuousOn_extHeatFDeriv_const m u (hsep_pos x₀ hx₀))
  have hderiv : HasFDerivAt (fun x ↦ extHeatIntegral K w m u x s) (∫ p in K, F' x₀ p) x₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F') (μ := volume.restrict K)
      (bound := fun _ ↦ M_dom) hU
      (by filter_upwards [hU] with x hx using (hF_c x hx).aestronglyMeasurable hkm)
      ((hF_c x₀ hx₀).integrableOn_compact hk) (hF'_c.aestronglyMeasurable hkm)
      (by filter_upwards [ae_restrict_mem hkm] with p hp x hx; dsimp [F']; rw [norm_smul,
            Real.norm_eq_abs]; exact (mul_le_mul_of_nonneg_left (hB _ _ (hsep x hx p hp) u).2.1
              (abs_nonneg _)).trans ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM_dom p hp)))
      (integrableOn_const hk.measure_lt_top.ne)
      (by filter_upwards [ae_restrict_mem hkm] with p hp x hx using
          (hasFDerivAt_extHeatDeriv_sub m (s - p.1) x p.2 u).const_mul (w p))
  refine ⟨hderiv.differentiableAt, fun v ↦ ?_⟩; rw [hderiv.fderiv,
    ContinuousLinearMap.integral_apply (hF'_c.integrableOn_compact hk)]
  exact setIntegral_congr_fun hkm fun p _ ↦ by simp [F', extHeatFDeriv_apply]
private theorem exists_extHeatIntegral_scalar_lip {N : ℕ} {K : Set (ℝ × Euc N)} (hk : IsCompact K)
    (k : ℕ) {R R_a δ_t T₁ δ₀ d₀ : ℝ} (hRR_a : R < R_a) (hδ₀ : 0 < δ₀) (hd₀ : 0 < d₀)
    (hsep : ∀ x ∈ ball (0 : Euc N) R_a, ∀ s ∈ Icc δ_t T₁, ∀ p ∈ K, δ₀ ≤ s - p.1 ∨ d₀ ≤ ‖x - p.2‖) :
    ∃ C_k > 0, ∀ {w : ℝ × Euc N → ℝ} {M_w : ℝ} (u : Fin k → Euc N), 0 ≤ M_w → ContinuousOn w K →
      (∀ p ∈ K, |w p| ≤ M_w) → (∀ x ∈ closedBall (0 : Euc N) R, ∀ s ∈ Icc δ_t T₁,
        |extHeatIntegral K w k u x s| ≤ C_k * M_w * ∏ j, ‖u j‖) ∧
      (∀ x₁ ∈ closedBall (0 : Euc N) R, ∀ x₂ ∈ closedBall (0 : Euc N) R,
       ∀ s₁ ∈ Icc δ_t T₁, ∀ s₂ ∈ Icc δ_t T₁,
        |extHeatIntegral K w k u x₁ s₁ - extHeatIntegral K w k u x₂ s₂| ≤
          C_k * M_w * (∏ j, ‖u j‖) * (‖x₁ - x₂‖ + |s₁ - s₂|)) := by
  obtain ⟨B, hBpos, hB⟩ := exists_sep_bounds_extHeatDeriv N k hδ₀ hd₀
  let C_k := 1 + volume.real K * B; have hCle : volume.real K * B ≤ C_k := by dsimp [C_k]; linarith
  have hsub : closedBall (0 : Euc N) R ⊆ ball 0 R_a := closedBall_subset_ball hRR_a
  refine ⟨C_k, by linarith [mul_nonneg (measureReal_nonneg (μ := volume) (s := K)) hBpos.le],
    fun {w M_w} u hMw hw hw_le ↦ ?_⟩
  have hUp : 0 ≤ ∏ j, ‖u j‖ := Finset.prod_nonneg fun j _ ↦ norm_nonneg (u j)
  refine ⟨fun x hx s hs ↦ ?_, fun x₁ hx₁ x₂ hx₂ s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  · dsimp [extHeatIntegral]; rw [← Real.norm_eq_abs]
    have hb := norm_setIntegral_le_of_norm_le_const (f := fun p ↦
      w p * extHeatDeriv k (s - p.1) (x - p.2) u) (hk.measure_lt_top : volume K < ⊤) fun p hp ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hw_le p hp) (hB _ _ (hsep x (hsub hx) s hs p hp) u).1 (abs_nonneg _) hMw
    linarith [hb, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle hMw) hUp, show
      (M_w * (B * ∏ j, ‖u j‖)) * volume.real K = (volume.real K * B) * M_w * ∏ j, ‖u j‖ by ring]
  · have hint (x) (hx : x ∈ closedBall 0 R) (s) (hs : s ∈ Icc δ_t T₁) :
        IntegrableOn (fun p ↦ w p * extHeatDeriv k (s - p.1) (x - p.2) u) K volume :=
      (hw.mul (continuousOn_extHeatDeriv_const k u fun p hp ↦ (hsep x (hsub hx) s hs p hp).imp
        (lt_of_lt_of_le hδ₀) (lt_of_lt_of_le hd₀))).integrableOn_compact hk
    dsimp [extHeatIntegral]
    rw [← integral_sub (hint x₁ hx₁ s₁ hs₁) (hint x₂ hx₂ s₂ hs₂), ← Real.norm_eq_abs]
    have hpt : ∀ p ∈ K, ‖w p * extHeatDeriv k (s₁ - p.1) (x₁ - p.2) u -
        w p * extHeatDeriv k (s₂ - p.1) (x₂ - p.2) u‖ ≤
          M_w * (B * (∏ j, ‖u j‖) * (‖x₁ - x₂‖ + |s₁ - s₂|)) := fun p hp ↦ by
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      have hxd := (convex_closedBall (0 : Euc N) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun x _ ↦ (hasFDerivAt_extHeatDeriv_sub k (s₁ - p.1) x p.2 u).hasFDerivWithinAt)
        (fun x hx ↦ (hB _ _ (hsep x (hsub hx) s₁ hs₁ p hp) u).2.1) hx₂ hx₁
      have hsd := (convex_Icc δ_t T₁).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hasDerivAt_extHeatDeriv_sub_of_sep k ((hsep x₂ (hsub hx₂) s hs p hp).imp
          (lt_of_lt_of_le hδ₀) (lt_of_lt_of_le hd₀)) u).hasDerivWithinAt)
        (fun s hs ↦ by simpa [Real.norm_eq_abs] using
          (hB _ _ (hsep x₂ (hsub hx₂) s hs p hp) u).2.2) hs₂ hs₁
      simp only [Real.norm_eq_abs] at hxd hsd
      exact mul_le_mul (hw_le p hp) ((abs_sub_le _ _ _).trans (by linarith)) (abs_nonneg _) hMw
    have hd_nn : 0 ≤ ‖x₁ - x₂‖ + |s₁ - s₂| := add_nonneg (norm_nonneg _) (abs_nonneg _)
    linarith [norm_setIntegral_le_of_norm_le_const (hk.measure_lt_top : volume K < ⊤) hpt,
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle hMw) hUp) hd_nn,
      show (M_w * (B * (∏ j, ‖u j‖) * (‖x₁ - x₂‖ + |s₁ - s₂|))) * volume.real K =
        (volume.real K * B) * M_w * (∏ j, ‖u j‖) * (‖x₁ - x₂‖ + |s₁ - s₂|) by ring]

/-! ### Section 3: Interior caloric `C^{2,1}` Lipschitz smoothing -/

private theorem eventuallyEq_gradient_laplacian {N : ℕ} {f g : Euc N → ℝ} {x : Euc N}
    (h : f =ᶠ[𝓝 x] g) : ∇ f x = ∇ g x ∧ Δ f x = Δ g x :=
  ⟨ext_inner_right ℝ fun v ↦ by rw [inner_gradient_left, inner_gradient_left, h.fderiv_eq], by
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, Filter.EventuallyEq.fderiv_eq
      (h.eventually_nhds.mono fun _ hy ↦ Filter.EventuallyEq.fderiv_eq hy)]⟩
private theorem heatKernel_conv_eq_setIntegral {N : ℕ} {R_b r : ℝ} {f : Euc N → ℝ}
    (hf : ∀ y ∉ closedBall (0 : Euc N) R_b, f y = 0) (x : Euc N) :
    (TauCeti.heatKernel r ⋆ f) x = ∫ y in closedBall 0 R_b, TauCeti.heatKernel r (x - y) * f y := by
  rw [convolution_def]; simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have h1 := integral_sub_left_eq_self (fun y ↦ TauCeti.heatKernel r (x - y) * f y) volume x
  simp only [sub_sub_cancel] at h1
  rw [h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [hf y hy]]
private theorem tendsto_cutoff_heatKernel_integral {N : ℕ} {R_b t_1 s : ℝ} (ht₁s : t_1 < s)
    {g : Euc N → ℝ → ℝ} (hg_supp : ∀ y ∉ closedBall (0 : Euc N) R_b, ∀ τ, g y τ = 0)
    (hg_cont : ContinuousOn (Function.uncurry g) (closedBall (0 : Euc N) R_b ×ˢ Icc t_1 s))
    (hg_s : Continuous (fun y ↦ g y s)) (x : Euc N) :
    Tendsto (fun τ ↦ ∫ y in closedBall 0 R_b, TauCeti.heatKernel (s - τ) (x - y) * g y τ)
      (𝓝[<] s) (𝓝 (g x s)) := by
  let g₀ : Euc N → ℝ := fun y ↦ g y s; obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : Euc N) R_b).exists_bound_of_continuousOn hg_s.continuousOn
  have hg₀_bdd (y : Euc N) : ‖g₀ y‖ ≤ max 0 M₀ := by
    by_cases hy : y ∈ closedBall 0 R_b; · exact (hM₀ y hy).trans (le_max_right 0 M₀)
    · simp [g₀, hg_supp y hy s]
  have h_sub : Tendsto (fun τ : ℝ ↦ (s - τ, x)) (𝓝[<] s) (𝓝[>] 0 ×ˢ 𝓝 x) :=
    (tendsto_nhdsWithin_iff.mpr ⟨sub_self s ▸ ((continuous_const.sub continuous_id :
        Continuous fun τ : ℝ ↦ s - τ).tendsto s).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun τ hτ ↦ sub_pos.mpr hτ.out⟩).prodMk tendsto_const_nhds
  have hlim₀ : Tendsto (fun τ ↦ ∫ y in closedBall 0 R_b,
      TauCeti.heatKernel (s - τ) (x - y) * g₀ y) (𝓝[<] s) (𝓝 (g x s)) :=
    ((TauCeti.tendsto_heatKernel_convolution hg_s.aestronglyMeasurable
      (ae_of_all _ hg₀_bdd) hg_s.continuousAt).comp h_sub).congr fun τ ↦
        heatKernel_conv_eq_setIntegral (fun y hy ↦ hg_supp y hy s) x
  have hlim_d : Tendsto (fun τ ↦ ∫ y in closedBall 0 R_b,
      TauCeti.heatKernel (s - τ) (x - y) * (g y τ - g₀ y)) (𝓝[<] s) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
      (((isCompact_closedBall (0 : Euc N) R_b).prod isCompact_Icc).uniformContinuousOn_of_continuous
        hg_cont) (ε / 2) (half_pos hε)
    filter_upwards [Ioo_mem_nhdsLT (max_lt ht₁s (sub_lt_self s hδ))] with τ hτ
    have hd_le : ∀ y, ‖g y τ - g₀ y‖ ≤ ε / 2 := fun y ↦ by
      by_cases hy : y ∈ closedBall 0 R_b
      · refine (hδ_uc (y, τ) ⟨hy, (max_lt_iff.mp hτ.1).1.le, hτ.2.le⟩
          (y, s) ⟨hy, ht₁s.le, le_rfl⟩ ?_).le
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
          abs_of_neg (sub_neg.mpr hτ.2)]; linarith [(max_lt_iff.mp hτ.1).2]
      · simp [g₀, hg_supp y hy τ, hg_supp y hy s, (half_pos hε).le]
    rw [dist_zero_right, ← heatKernel_conv_eq_setIntegral
      (fun y hy ↦ by simp [g₀, hg_supp y hy τ, hg_supp y hy s]) x]
    exact (TauCeti.norm_heatKernel_convolution_le (sub_pos.mpr hτ.2)
      (ae_of_all _ hd_le) x).trans_lt (half_lt_self hε)
  simpa only [add_zero] using (hlim₀.add hlim_d).congr' <|
    Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₁s) fun τ hτ ↦ by
      have hcτ : ContinuousOn (fun y ↦ g y τ) (closedBall 0 R_b) :=
        hg_cont.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, hτ.1.le, hτ.2.le⟩
      have hKc : ContinuousOn (fun y ↦ TauCeti.heatKernel (s - τ) (x - y)) (closedBall 0 R_b) :=
        ((TauCeti.contDiff_heatKernel (E := Euc N) (k := 2) (s - τ)).continuous.comp
          (continuous_const.sub continuous_id)).continuousOn
      have hi₀ : IntegrableOn (fun y ↦ TauCeti.heatKernel (s - τ) (x - y) * g₀ y)
          (closedBall 0 R_b) volume :=
        (hKc.mul hg_s.continuousOn).integrableOn_compact (isCompact_closedBall 0 R_b)
      have hid : IntegrableOn (fun y ↦ TauCeti.heatKernel (s - τ) (x - y) * (g y τ - g₀ y))
          (closedBall 0 R_b) volume :=
        (hKc.mul (hcτ.sub hg_s.continuousOn)).integrableOn_compact (isCompact_closedBall 0 R_b)
      rw [← integral_add hi₀ hid]
      exact setIntegral_congr_fun measurableSet_closedBall fun y _ ↦ by dsimp [g₀]; ring
private abbrev cutoffSliceIntegrand {N : ℕ} (χ_x : Euc N → ℝ) (χ_t : ℝ → ℝ) (h : Euc N → ℝ → ℝ)
    (s τ : ℝ) (x y : Euc N) : ℝ :=
  h y τ * (χ_x y * deriv χ_t τ + χ_t τ * Δ χ_x y) * extHeatDeriv 0 (s - τ) (x - y) ![] +
    ∑ i : Fin N, h y τ * (-2 * χ_t τ * ⟪EuclideanSpace.basisFun (Fin N) ℝ i, ∇ χ_x y⟫_ℝ) *
      extHeatDeriv 1 (s - τ) (x - y) ![EuclideanSpace.basisFun (Fin N) ℝ i]
private theorem cutoff_heat_slice_deriv_eq {N : ℕ} {R_b R_z R_c R₂ s τ₀ T : ℝ} (hRb_z : R_b < R_z)
    (hRc_2 : R_c < R₂) (hτ₀s : τ₀ < s) (hτ₀_T : τ₀ ∈ Ioo 0 T) {χ_x : Euc N → ℝ}
    (hχx : ContDiff ℝ 2 χ_x) (hχxc : HasCompactSupport χ_x)
    (hχx_supp : ∀ y ∉ closedBall (0 : Euc N) R_b, χ_x y = 0) (ζ : ContDiffBump (0 : Euc N))
    (hζ_in : ζ.rIn = R_z) (hζ_out : ζ.rOut = R_c) {χ_t : ℝ → ℝ} {h : Euc N → ℝ → ℝ}
    (hh : IsParabolicC21On (ball 0 R₂) (Ioo 0 T) h)
    (hpde : ∀ x ∈ ball (0 : Euc N) R₂, ∀ s ∈ Ioo 0 T, deriv (h x) s - Δ (fun y ↦ h y s) x = 0)
    (x : Euc N) : ∫ y in closedBall 0 R_b,
      (-Δ (TauCeti.heatKernel (s - τ₀) : Euc N → ℝ) (x - y) * (χ_x y * χ_t τ₀ * h y τ₀) +
        TauCeti.heatKernel (s - τ₀) (x - y) *
          (χ_x y * (deriv χ_t τ₀ * h y τ₀ + χ_t τ₀ * deriv (h y) τ₀))) =
      ∫ y in closedBall 0 R_b, cutoffSliceIntegrand χ_x χ_t h s τ₀ x y := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ; let r := s - τ₀
  have hrpos : 0 < r := sub_pos.mpr hτ₀s; let u_τ : Euc N → ℝ := fun y ↦ ζ y * h y τ₀
  have hRb_2 : R_b < R₂ := (hRb_z.trans (hζ_in ▸ hζ_out ▸ ζ.rIn_lt_rOut)).trans hRc_2
  have hζ_zero {z : Euc N} (hz : z ∉ closedBall (0 : Euc N) R_c) : ζ z = 0 :=
    ζ.zero_of_le_dist (by rw [hζ_out, dist_zero_right]; exact le_of_not_ge (by simpa using hz))
  have hu_τ : ContDiff ℝ 2 u_τ := by
    rw [contDiff_iff_contDiffAt]; intro y; by_cases hy : y ∈ ball (0 : Euc N) R₂
    · exact (ζ.contDiff (n := 2)).contDiffAt.mul (hh.contDiffAt hy hτ₀_T)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.eventually_of_mem
        (isClosed_closedBall.isOpen_compl.mem_nhds fun hcb ↦
          hy (closedBall_subset_ball hRc_2 hcb)) fun z hz ↦ by simp [u_τ, hζ_zero hz])
  have huc_τ : HasCompactSupport u_τ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R_c) fun y hy ↦ by by_contra hnc; exact hy (by simp [u_τ, hζ_zero hnc])
  have hu_eq (y : Euc N) (hy : y ∈ closedBall 0 R_b) :
      u_τ y = h y τ₀ ∧ Δ u_τ y = Δ (fun z ↦ h z τ₀) y := by
    have hev : u_τ =ᶠ[𝓝 y] fun z ↦ h z τ₀ := Filter.eventually_of_mem
      (isOpen_ball.mem_nhds (closedBall_subset_ball hRb_z hy)) fun z hz ↦ by
        simp [u_τ, ζ.one_of_mem_closedBall (hζ_in ▸ ball_subset_closedBall hz)]
    exact ⟨hev.self_of_nhds, (eventuallyEq_gradient_laplacian hev).2⟩
  let G : Euc N → ℝ := fun y ↦ TauCeti.heatKernel r (x - y); have hG : ContDiff ℝ 2 G :=
    (TauCeti.contDiff_heatKernel (E := Euc N) (k := 2) r).comp (contDiff_const.sub contDiff_id)
  have hlapG (y : Euc N) : Δ G y = Δ (TauCeti.heatKernel r : Euc N → ℝ) (x - y) := by
    have hG_eq : G = fun z ↦ TauCeti.heatKernel r (z + -x) := funext fun z ↦ by
      dsimp [G]; rw [← TauCeti.heatKernel_neg r (z + -x)]; congr 1; abel
    rw [hG_eq, TauCeti.laplacian_comp_add_right]; dsimp; rw [TauCeti.laplacian_heatKernel,
      TauCeti.laplacian_heatKernel, show y + -x = -(x - y) by abel, norm_neg,
      TauCeti.heatKernel_neg]
  have hgradG (y : Euc N) :
      ⟪∇ G y, ∇ χ_x y⟫_ℝ = -fderiv ℝ (TauCeti.heatKernel r : Euc N → ℝ) (x - y) (∇ χ_x y) := by
    rw [inner_gradient_left]; have hdG := (((TauCeti.contDiff_heatKernel (E := Euc N) (k := 2)
      r).differentiable (by norm_num) (x - y)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_sub x)).fderiv
    change fderiv ℝ G y = _ at hdG; rw [hdG]; simp
  have hfd_sum (y : Euc N) : fderiv ℝ (TauCeti.heatKernel r : Euc N → ℝ) (x - y) (∇ χ_x y) =
      ∑ i : Fin N, ⟪b i, ∇ χ_x y⟫_ℝ * extHeatDeriv 1 r (x - y) ![b i] := by
    conv_lhs => rw [clm_eq_sum_basis (fderiv ℝ (TauCeti.heatKernel r : Euc N → ℝ) (x - y))]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [b, extHeatDeriv, extHeatMultilinear, hrpos, iteratedFDeriv_one_apply, mul_comm]
  let φ : Euc N → ℝ := fun y ↦ G y * χ_x y
  have hφ : ContDiff ℝ 2 φ := hG.mul hχx; have hφc : HasCompactSupport φ := hχxc.mul_left
  have hg1 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume) hu_τ
    (hφ.of_le (by norm_num)) hφc
  have hg2 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume) hφ
    (hu_τ.of_le (by norm_num)) huc_τ
  have hsym : ∫ y, φ y * Δ u_τ y = ∫ y, u_τ y * Δ φ y := by
    linarith [integral_congr_ae (ae_of_all volume fun y ↦ real_inner_comm (∇ φ y) (∇ u_τ y))]
  let ψ : Euc N → ℝ := fun y ↦ (G y * χ_x y * deriv χ_t τ₀ - χ_t τ₀ * Δ G y * χ_x y) * u_τ y
  have hi1 : Integrable fun y ↦ φ y * Δ u_τ y :=
    (hφ.continuous.mul hu_τ.continuous_laplacian).integrable_of_hasCompactSupport hφc.mul_right
  have hi3 : Integrable fun y ↦ u_τ y * Δ φ y :=
    (hu_τ.continuous.mul hφ.continuous_laplacian).integrable_of_hasCompactSupport huc_τ.mul_right
  have hiψ : Integrable ψ := ((((hG.continuous.mul hχx.continuous).mul continuous_const).sub
    ((continuous_const.mul hG.continuous_laplacian).mul hχx.continuous)).mul
      hu_τ.continuous).integrable_of_hasCompactSupport huc_τ.mul_left
  rw [show s - τ₀ = r from rfl, setIntegral_congr_fun measurableSet_closedBall fun y hy ↦
    show _ = χ_t τ₀ * (φ y * Δ u_τ y) + ψ y by
      have hpde_y : deriv (h y) τ₀ = Δ u_τ y := (sub_eq_zero.mp
        (hpde y (closedBall_subset_ball hRb_2 hy) τ₀ hτ₀_T)).trans (hu_eq y hy).2.symm
      rw [← (hu_eq y hy).1, hpde_y, ← hlapG y]; dsimp [φ, ψ, G]; ring,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [φ, ψ, hχx_supp y hy],
    integral_add (hi1.const_mul _) hiψ, integral_const_mul, hsym, ← integral_const_mul,
    ← integral_add (hi3.const_mul _) hiψ,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 R_b) fun y hy ↦ by
      have h0 : φ =ᶠ[𝓝 y] fun _ ↦ 0 := Filter.eventually_of_mem
        (isClosed_closedBall.isOpen_compl.mem_nhds hy) fun z hz ↦ by simp [φ, hχx_supp z hz]
      have hl0 : Δ φ y = 0 :=
        (eventuallyEq_gradient_laplacian h0).2.trans (by simp [TauCeti.laplacian_eq_traceL])
      simp [hl0, ψ, hχx_supp y hy]]
  refine setIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_
  have hleib : Δ φ y = G y * Δ χ_x y + 2 * ⟪∇ G y, ∇ χ_x y⟫_ℝ + χ_x y * Δ G y :=
    (hG.contDiffAt (x := y)).laplacian_fun_mul (hχx.contDiffAt (x := y))
  have hk0 : extHeatDeriv 0 r (x - y) ![] = G y := by
    simp [G, extHeatDeriv, extHeatMultilinear, hrpos]
  have hrhs_sum : (∑ i : Fin N, h y τ₀ * (-2 * χ_t τ₀ * ⟪b i, ∇ χ_x y⟫_ℝ) *
      extHeatDeriv 1 r (x - y) ![b i]) =
      -2 * χ_t τ₀ * h y τ₀ * ∑ i : Fin N, ⟪b i, ∇ χ_x y⟫_ℝ * extHeatDeriv 1 r (x - y) ![b i] := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  dsimp only [ψ, cutoffSliceIntegrand]
  rw [show s - τ₀ = r from rfl, (hu_eq y hy).1, hleib, hgradG y, hfd_sum y, hk0, hrhs_sum]; ring
private theorem hasDerivAt_cutoff_heat_slice {N : ℕ} {R_b R_z R_c R₂ t_0 s T : ℝ}
    (hRb_z : R_b < R_z) (hRc_2 : R_c < R₂) (hRb : 0 < R_b) (ht0 : 0 < t_0) (hsT : s < T)
    {χ_x : Euc N → ℝ} (hχx : ContDiff ℝ 2 χ_x) (hχxc : HasCompactSupport χ_x)
    (hχx_supp : ∀ y ∉ closedBall (0 : Euc N) R_b, χ_x y = 0) (ζ : ContDiffBump (0 : Euc N))
    (hζ_in : ζ.rIn = R_z) (hζ_out : ζ.rOut = R_c) {χ_t : ℝ → ℝ} (hχt : ContDiff ℝ 2 χ_t)
    {h : Euc N → ℝ → ℝ} (hh : IsParabolicC21On (ball 0 R₂) (Ioo 0 T) h)
    (hpde : ∀ x ∈ ball (0 : Euc N) R₂, ∀ s ∈ Ioo 0 T, deriv (h x) s - Δ (fun y ↦ h y s) x = 0)
    (x : Euc N) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo (t_0 / 2) s) :
    HasDerivAt (fun τ ↦ ∫ y in closedBall 0 R_b,
        TauCeti.heatKernel (s - τ) (x - y) * (χ_x y * χ_t τ * h y τ))
      (∫ y in closedBall 0 R_b, cutoffSliceIntegrand χ_x χ_t h s τ₀ x y) τ₀ := by
  have hRb_2 : R_b < R₂ := (hRb_z.trans (hζ_in ▸ hζ_out ▸ ζ.rIn_lt_rOut)).trans hRc_2
  let a_0 := t_0 / 4; have ha0 : a_0 < τ₀ := by dsimp [a_0]; linarith [hτ₀.1]
  let b_0 := (τ₀ + s) / 2; have hb0 : τ₀ < b_0 := by dsimp [b_0]; linarith [hτ₀.2]
  have hU : Ioo a_0 b_0 ∈ 𝓝 τ₀ := Ioo_mem_nhds ha0 hb0
  let K_loc := Icc a_0 b_0 ×ˢ closedBall (0 : Euc N) R_b
  obtain ⟨F_0, hF0_def⟩ : ∃ f : ℝ → Euc N → ℝ, f = fun τ y ↦
    TauCeti.heatKernel (s - τ) (x - y) * (χ_x y * χ_t τ * h y τ) := ⟨_, rfl⟩
  obtain ⟨F_d, hFd_def⟩ : ∃ f : ℝ → Euc N → ℝ, f = fun τ y ↦
    -Δ (TauCeti.heatKernel (s - τ) : Euc N → ℝ) (x - y) * (χ_x y * χ_t τ * h y τ) +
      TauCeti.heatKernel (s - τ) (x - y) *
        (χ_x y * (deriv χ_t τ * h y τ + χ_t τ * deriv (h y) τ)) := ⟨_, rfl⟩
  have hdom : ∀ q ∈ K_loc, q.2 ∈ ball (0 : Euc N) R₂ ∧ q.1 ∈ Ioo 0 T ∧ 0 < s - q.1 := fun q hq ↦
    ⟨closedBall_subset_ball hRb_2 hq.2, ⟨by linarith [hq.1.1, show a_0 = t_0 / 4 from rfl],
      by linarith [hq.1.2, hτ₀.2, hsT, show b_0 = (τ₀ + s) / 2 from rfl]⟩,
      by linarith [hq.1.2, hτ₀.2, show b_0 = (τ₀ + s) / 2 from rfl]⟩
  have hHK_c : ContinuousOn (fun q : ℝ × Euc N ↦ TauCeti.heatKernel (s - q.1) (x - q.2)) K_loc :=
    (continuousOn_extHeatDeriv_const (x := x) 0 ![] fun q hq ↦ Or.inl (hdom q hq).2.2).congr
      fun q hq ↦ by simp [extHeatDeriv, extHeatMultilinear, (hdom q hq).2.2]
  have hlapHK_c : ContinuousOn (fun q : ℝ × Euc N ↦
      Δ (TauCeti.heatKernel (s - q.1) : Euc N → ℝ) (x - q.2)) K_loc := by
    refine (ContinuousOn.mul (fun q hq ↦ ?_) hHK_c).congr fun q _ ↦
      TauCeti.laplacian_heatKernel (s - q.1) (x - q.2)
    have hr_ne := (hdom q hq).2.2.ne'
    have hcr : ContinuousWithinAt (fun p : ℝ × Euc N ↦ s - p.1) K_loc q :=
      (continuous_const.sub continuous_fst).continuousWithinAt
    exact (((((continuous_const.sub continuous_snd).norm.pow 2).continuousWithinAt).div
      (continuousWithinAt_const.mul (hcr.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero 2
        hr_ne))).sub (continuousWithinAt_const.div (continuousWithinAt_const.mul hcr)
          (mul_ne_zero two_ne_zero hr_ne)))
  have hh_loc : ContinuousOn (fun q : ℝ × Euc N ↦ h q.2 q.1) K_loc :=
    hh.continuousOn.comp continuous_swap.continuousOn fun q hq ↦ ⟨(hdom q hq).1, (hdom q hq).2.1⟩
  have hdh_loc : ContinuousOn (fun q : ℝ × Euc N ↦ deriv (h q.2) q.1) K_loc :=
    hh.continuousOn_deriv_time.comp continuous_swap.continuousOn
      fun q hq ↦ ⟨(hdom q hq).1, (hdom q hq).2.1⟩
  have hF0_c : ContinuousOn (Function.uncurry F_0) K_loc := by
    rw [hF0_def]; intro q hq; exact (hHK_c q hq).mul
      ((((hχx.continuous.comp continuous_snd).continuousWithinAt.mul
        (hχt.continuous.comp continuous_fst).continuousWithinAt)).mul (hh_loc q hq))
  have hFd_c : ContinuousOn (Function.uncurry F_d) K_loc := by
    rw [hFd_def]; intro q hq
    have hc_x := (hχx.continuous.comp continuous_snd).continuousWithinAt (s := K_loc) (x := q)
    have hc_t := (hχt.continuous.comp continuous_fst).continuousWithinAt (s := K_loc) (x := q)
    have hc_dt := ((hχt.continuous_deriv (by norm_num)).comp continuous_fst).continuousWithinAt
      (s := K_loc) (x := q)
    exact ((hlapHK_c q hq).neg.mul ((hc_x.mul hc_t).mul (hh_loc q hq))).add
      ((hHK_c q hq).mul (hc_x.mul ((hc_dt.mul (hh_loc q hq)).add (hc_t.mul (hdh_loc q hq)))))
  obtain ⟨M_d, hM_d⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall 0 R_b)).exists_bound_of_continuousOn hFd_c
  have hF_c_τ : ∀ τ ∈ Ioo a_0 b_0, ContinuousOn (F_0 τ) (closedBall 0 R_b) := fun τ hτ ↦
    hF0_c.comp ((continuous_const : Continuous fun _ : Euc N ↦ τ).prodMk continuous_id).continuousOn
      fun y hy ↦ ⟨⟨hτ.1.le, hτ.2.le⟩, hy⟩
  have hm1 : ∀ᶠ τ in 𝓝 τ₀, AEStronglyMeasurable (F_0 τ) (volume.restrict (closedBall 0 R_b)) := by
    filter_upwards [hU] with τ hτ using (hF_c_τ τ hτ).aestronglyMeasurable measurableSet_closedBall
  have hm2 : AEStronglyMeasurable (F_d τ₀) (volume.restrict (closedBall 0 R_b)) :=
    (hFd_c.comp ((continuous_const : Continuous fun _ : Euc N ↦ τ₀).prodMk
      continuous_id).continuousOn fun y hy ↦ ⟨⟨ha0.le, hb0.le⟩, hy⟩).aestronglyMeasurable
        measurableSet_closedBall
  have hdom_ae : ∀ᵐ y ∂volume.restrict (closedBall 0 R_b), ∀ τ ∈ Ioo a_0 b_0, ‖F_d τ y‖ ≤ M_d := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy τ hτ using
      hM_d (τ, y) ⟨⟨hτ.1.le, hτ.2.le⟩, hy⟩
  have hderiv_ae : ∀ᵐ y ∂volume.restrict (closedBall 0 R_b), ∀ τ ∈ Ioo a_0 b_0,
      HasDerivAt (fun r ↦ F_0 r y) (F_d τ y) τ := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy τ hτ
    rw [hF0_def, hFd_def]; dsimp only; have hd := hdom (τ, y) ⟨⟨hτ.1.le, hτ.2.le⟩, hy⟩
    obtain ⟨L_val, hL_val⟩ : ∃ v : ℝ,
        Δ (TauCeti.heatKernel (s - τ) : Euc N → ℝ) (x - y) = v := ⟨_, rfl⟩
    rw [hL_val]
    have hd1 : HasDerivAt (fun r ↦ TauCeti.heatKernel (s - r) (x - y)) (-L_val) τ := by
      have hk : HasDerivAt (fun r ↦ TauCeti.heatKernel r (x - y)) L_val (s - τ) := by
        rw [← hL_val]; exact TauCeti.hasDerivAt_heatKernel hd.2.2 (x - y)
      simpa only [Function.comp_def, mul_neg_one] using hk.comp τ ((hasDerivAt_id τ).const_sub s)
    have hd2 : HasDerivAt (fun r ↦ χ_x y * χ_t r * h y r)
        (χ_x y * (deriv χ_t τ * h y τ + χ_t τ * deriv (h y) τ)) τ := by
      simpa only [mul_assoc, mul_add] using
        (((hχt.differentiable (by norm_num) τ).hasDerivAt.fun_mul
          (hh.differentiableAt_time hd.1 hd.2.1).hasDerivAt).const_mul (χ_x y))
    exact hd1.fun_mul hd2
  have hparam : HasDerivAt (fun τ ↦ ∫ y in closedBall 0 R_b, F_0 τ y)
      (∫ y in closedBall 0 R_b, F_d τ₀ y) τ₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hm1
      ((hF_c_τ τ₀ ⟨ha0, hb0⟩).integrableOn_compact (isCompact_closedBall 0 R_b)) hm2 hdom_ae
      (integrableOn_const (isCompact_closedBall 0 R_b).measure_lt_top.ne) hderiv_ae).2
  rw [hF0_def, hFd_def] at hparam; dsimp only at hparam
  exact hparam.congr_deriv (cutoff_heat_slice_deriv_eq hRb_z hRc_2 hτ₀.2
    (hdom (τ₀, 0) ⟨⟨ha0.le, hb0.le⟩, mem_closedBall_self hRb.le⟩).2.1 hχx hχxc hχx_supp ζ hζ_in
    hζ_out hh hpde x)

/-- **Interior caloric `C^{2,1}` smoothing estimate**: any bounded `C^{2,1}` solution `h` of the
homogeneous heat equation `∂_s h - Δ h = 0` on `ball 0 R₂ × (0, T)` enjoys uniform bounds and
uniform space-time Lipschitz bounds on `h`, `fderiv ℝ (h · s) x`, `fderiv ℝ (fderiv ℝ (h · s)) x`,
and `deriv (h x) s` over any compact interior subcylinder `closedBall 0 R × [δ_t, T₁]`
(`0 < R < R₂`, `0 < δ_t ≤ T₁ < T`), with constant depending only on `(N, R, R₂, δ_t, T₁, T)`. -/
theorem caloric_interior_c21_lipschitz_bounds {N : ℕ} {R R₂ δ_t T₁ T : ℝ}
    (hR : 0 < R) (hRR₂ : R < R₂) (hδ_t : 0 < δ_t) (hδT₁ : δ_t ≤ T₁) (hT₁T : T₁ < T) :
    ∃ C_cal > 0, ∀ {h : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {M_h : ℝ}, 0 ≤ M_h →
      IsParabolicC21On (Metric.ball 0 R₂) (Set.Ioo 0 T) h →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R₂, ∀ s ∈ Set.Ioo 0 T, |h x s| ≤ M_h) →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R₂, ∀ s ∈ Set.Ioo 0 T,
        deriv (h x) s - Δ (fun y ↦ h y s) x = 0) →
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R, ∀ s ∈ Set.Icc δ_t T₁,
        ‖fderiv ℝ (fun y ↦ h y s) x‖ ≤ C_cal * M_h ∧
        ‖fderiv ℝ (fderiv ℝ (fun y ↦ h y s)) x‖ ≤ C_cal * M_h ∧
        |deriv (h x) s| ≤ C_cal * M_h) ∧
      (∀ x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
       ∀ x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
       ∀ s₁ ∈ Set.Icc δ_t T₁, ∀ s₂ ∈ Set.Icc δ_t T₁,
        ‖fderiv ℝ (fun y ↦ h y s₁) x₁ - fderiv ℝ (fun y ↦ h y s₂) x₂‖ ≤
          C_cal * M_h * (‖x₁ - x₂‖ + |s₁ - s₂|) ∧
        ‖fderiv ℝ (fderiv ℝ (fun y ↦ h y s₁)) x₁ - fderiv ℝ (fderiv ℝ (fun y ↦ h y s₂)) x₂‖ ≤
          C_cal * M_h * (‖x₁ - x₂‖ + |s₁ - s₂|) ∧
        |deriv (h x₁) s₁ - deriv (h x₂) s₂| ≤ C_cal * M_h * (‖x₁ - x₂‖ + |s₁ - s₂|)) := by
  let d_R := (R₂ - R) / 8; have hd_R : 0 < d_R := by dsimp [d_R]; linarith
  let R_a := R + d_R; let R_in := R + 3 * d_R; let R_b := R + 4 * d_R; let R_z := R + 5 * d_R
  let R_c := R + 6 * d_R; let t_0 := δ_t / 4; let t_1 := δ_t / 2; let t_2 := 3 * δ_t / 4
  let η := min (δ_t / 8) ((T - T₁) / 4); have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hη_δ : η ≤ δ_t / 8 := min_le_left _ _; have hη_T : η ≤ (T - T₁) / 4 := min_le_right _ _
  let T_a := T₁ + η / 2; let c_t := (t_1 + T₁) / 2; let r_t_in := (T₁ - t_1) / 2 + η
  let χ_xb : ContDiffBump (0 : Euc N) := ⟨R_in, R_b, by positivity, by dsimp [R_in, R_b]; linarith⟩
  let ζ : ContDiffBump (0 : Euc N) := ⟨R_z, R_c, by positivity, by dsimp [R_z, R_c]; linarith⟩
  let χ_tb : ContDiffBump c_t := ⟨r_t_in, r_t_in + η, by dsimp [r_t_in, t_1]; linarith, by linarith⟩
  let χ_x : Euc N → ℝ := ⇑χ_xb; let χ_t : ℝ → ℝ := ⇑χ_tb
  have hχx2 : ContDiff ℝ 2 χ_x := χ_xb.contDiff; have hχt2 : ContDiff ℝ 2 χ_t := χ_tb.contDiff
  have hχx_supp : ∀ y ∉ closedBall (0 : Euc N) R_b, χ_x y = 0 := fun y hy ↦
    χ_xb.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_not_ge (by simpa [χ_xb] using hy))
  have hχ_t_zero : ∀ τ < t_0, χ_t τ = 0 := fun τ hτ ↦ χ_tb.zero_of_le_dist <| by
    rw [Real.dist_eq, abs_of_neg (by dsimp [c_t, t_0, t_1] at hτ ⊢; linarith)]
    dsimp [χ_tb, r_t_in, c_t, t_0, t_1] at hτ ⊢; linarith
  have hχ_t_one : ∀ τ ∈ Icc t_1 T_a, χ_t =ᶠ[𝓝 τ] 1 := fun τ hτ ↦
    χ_tb.eventuallyEq_one_of_mem_ball <| by
      rw [mem_ball, Real.dist_eq, abs_lt]
      dsimp [χ_tb, r_t_in, c_t, T_a, t_1] at hτ ⊢; constructor <;> linarith [hτ.1, hτ.2]
  let K : Set (ℝ × Euc N) :=
    (Icc (t_0 / 2) t_1 ×ˢ closedBall 0 R_b) ∪ (Icc t_1 T_a ×ˢ (closedBall 0 R_b \ ball 0 R_in))
  have hk : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall 0 R_b)).union
    (isCompact_Icc.prod ((isCompact_closedBall 0 R_b).diff isOpen_ball))
  have hkm : MeasurableSet K := (measurableSet_Icc.prod measurableSet_closedBall).union
    (measurableSet_Icc.prod (measurableSet_closedBall.diff measurableSet_ball))
  have hsep : ∀ x ∈ ball (0 : Euc N) R_a, ∀ s ∈ Ioo t_2 T_a, ∀ p ∈ K,
      δ_t / 4 ≤ s - p.1 ∨ 2 * d_R ≤ ‖x - p.2‖ := by
    rintro x hx s hs p (⟨hp1, _⟩ | ⟨_, hp2⟩)
    · left; dsimp [t_1, t_2] at hp1 hs; linarith [hs.1, hp1.2]
    · right; have h1 : ‖x‖ < R_a := by simpa using hx
      have h2 : R_in ≤ ‖p.2‖ := by simpa using hp2.2
      dsimp [R_a, R_in] at h1 h2; linarith [norm_sub_rev x p.2 ▸ norm_sub_norm_le p.2 x]
  let b := EuclideanSpace.basisFun (Fin N) ℝ; have hgeom : R < R_a ∧ t_2 < δ_t ∧ T₁ < T_a :=
    ⟨by dsimp [R_a]; linarith, by dsimp [t_2]; linarith, by dsimp [T_a]; linarith⟩
  choose C_k hCk_pos hCk using fun k ↦ exists_extHeatIntegral_scalar_lip hk k hgeom.1
    (by positivity) (by positivity) fun x hx s hs ↦
      hsep x hx s (Icc_subset_Ioo hgeom.2.1 hgeom.2.2 hs)
  have hgrad_c := (toDual ℝ (Euc N)).symm.continuous.comp (hχx2.continuous_fderiv (by norm_num))
  let α₀ : ℝ × Euc N → ℝ := fun p ↦ χ_x p.2 * deriv χ_t p.1 + χ_t p.1 * Δ χ_x p.2
  let α₁ : Fin N → ℝ × Euc N → ℝ := fun i p ↦ -2 * χ_t p.1 * ⟪b i, ∇ χ_x p.2⟫_ℝ
  have hα₀_c : Continuous α₀ := ((hχx2.continuous.comp continuous_snd).mul
    ((hχt2.continuous_deriv (by norm_num)).comp continuous_fst)).add
    ((hχt2.continuous.comp continuous_fst).mul (hχx2.continuous_laplacian.comp continuous_snd))
  have hα₁_c (i : Fin N) : Continuous (α₁ i) := (continuous_const.mul (hχt2.continuous.comp
    continuous_fst)).mul ((innerSL ℝ (b i)).continuous.comp (hgrad_c.comp continuous_snd))
  obtain ⟨A₀, hA₀⟩ := hk.exists_bound_of_continuousOn hα₀_c.continuousOn; let M_α₀ := max 0 A₀
  obtain ⟨A₁, hA₁⟩ := hk.exists_bound_of_continuousOn (f := fun p ↦ 2 * |χ_t p.1| * ‖∇ χ_x p.2‖)
    (((continuous_const.mul (continuous_abs.comp (hχt2.continuous.comp continuous_fst))).mul
      (hgrad_c.norm.comp continuous_snd)).continuousOn)
  let M_α₁ := max 0 A₁; let C_m := max (C_k 1) (max (C_k 2) (C_k 3))
  have hCmp : 0 < C_m := (hCk_pos 1).trans_le (le_max_left _ _)
  let C_sp := 1 + C_m * (M_α₀ + N * M_α₁); have hRb_2 : R_b < R₂ := by dsimp [R_b, d_R]; linarith
  have hC_sp : 0 < C_sp := by dsimp [C_sp, M_α₀, M_α₁]; positivity
  let N_tr := ‖TauCeti.traceL (E := Euc N) (F := ℝ)‖; let C_cal := max 1 (1 + N_tr) * C_sp
  refine ⟨C_cal, by positivity, fun {h M_h} hMh hh h_bdd hpde ↦ ?_⟩
  let Q : Set (ℝ × Euc N) := Icc (t_0 / 2) T_a ×ˢ closedBall 0 R_b
  have hQm : MeasurableSet Q := measurableSet_Icc.prod measurableSet_closedBall
  have hKQ : K ⊆ Q := fun p hp ↦ hp.elim
    (fun ⟨hp1, hp2⟩ ↦ ⟨⟨hp1.1, by dsimp [t_1, T_a] at hp1 ⊢; linarith [hp1.2]⟩, hp2⟩)
    (fun ⟨hp1, hp2⟩ ↦ ⟨⟨by dsimp [t_0, t_1] at hp1 ⊢; linarith [hp1.1], hp1.2⟩, hp2.1⟩)
  have hQ_dom : ∀ p ∈ Q, p.2 ∈ ball (0 : Euc N) R₂ ∧ p.1 ∈ Ioo 0 T := fun p hp ↦
    ⟨closedBall_subset_ball hRb_2 hp.2, ⟨by linarith [hp.1.1, show t_0 = δ_t / 4 from rfl],
      by linarith [hp.1.2, show T_a = T₁ + η / 2 from rfl]⟩⟩
  have hh_Q := hh.continuousOn.comp continuous_swap.continuousOn fun p hp ↦ hQ_dom p hp
  let w₀ (p : ℝ × Euc N) := h p.2 p.1 * α₀ p; let w₁ i (p : ℝ × Euc N) := h p.2 p.1 * α₁ i p
  have hw₀_K : ContinuousOn w₀ K := (hh_Q.mul hα₀_c.continuousOn).mono hKQ
  have hw₁_K : ∀ i, ContinuousOn (w₁ i) K := fun i ↦ (hh_Q.mul (hα₁_c i).continuousOn).mono hKQ
  have hw₀_le : ∀ p ∈ K, |w₀ p| ≤ (M_α₀ * M_h) := fun p hp ↦ by
    rw [abs_mul, mul_comm]; exact mul_le_mul ((hA₀ p hp).trans (le_max_right 0 A₀))
      (h_bdd p.2 (hQ_dom p (hKQ hp)).1 p.1 (hQ_dom p (hKQ hp)).2) (abs_nonneg _) (le_max_left 0 A₀)
  have hw₁_le : ∀ i, ∀ p ∈ K, |w₁ i p| ≤ (M_α₁ * M_h) := fun i p hp ↦ by
    rw [abs_mul, mul_comm]; have h1 : |α₁ i p| ≤ 2 * |χ_t p.1| * ‖∇ χ_x p.2‖ := by
      dsimp [α₁]; rw [abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two]
      exact mul_le_mul_of_nonneg_left
        (by simpa [b.norm_eq_one i] using abs_real_inner_le_norm (b i) (∇ χ_x p.2)) (by positivity)
    exact mul_le_mul ((h1.trans ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hA₁ p hp))).trans
      (le_max_right 0 A₁)) (h_bdd p.2 (hQ_dom p (hKQ hp)).1 p.1 (hQ_dom p (hKQ hp)).2)
        (abs_nonneg _) (le_max_left 0 A₁)
  let S (k : ℕ) (u₀ : Fin k → Euc N) (u₁ : Fin N → Fin (k + 1) → Euc N) (x : Euc N) (s : ℝ) :=
    extHeatIntegral K w₀ k u₀ x s + ∑ i : Fin N, extHeatIntegral K (w₁ i) (k + 1) (u₁ i) x s
  have hrep : ∀ x ∈ ball (0 : Euc N) R_a, ∀ s ∈ Ioo t_2 T_a,
      h x s = S 0 ![] (fun i ↦ ![b i]) x s := by
    intro x hx s hs; have hsep_K : ∀ p ∈ K, 0 < s - p.1 ∨ 0 < ‖x - p.2‖ := fun p hp ↦
      (hsep x hx s hs p hp).imp (lt_of_lt_of_le (by positivity)) (lt_of_lt_of_le (by positivity))
    let Φ : ℝ × Euc N → ℝ := fun p ↦ w₀ p * extHeatDeriv 0 (s - p.1) (x - p.2) ![] +
      ∑ i : Fin N, w₁ i p * extHeatDeriv 1 (s - p.1) (x - p.2) ![b i]
    have hi0 : IntegrableOn (fun p ↦ w₀ p * extHeatDeriv 0 (s - p.1) (x - p.2) ![]) K volume :=
      (hw₀_K.mul (continuousOn_extHeatDeriv_const 0 ![] hsep_K)).integrableOn_compact hk
    have hi1 (i) : IntegrableOn (fun p ↦ w₁ i p * extHeatDeriv 1 (s - p.1) (x - p.2) ![b i])
        K volume :=
      ((hw₁_K i).mul (continuousOn_extHeatDeriv_const 1 ![b i] hsep_K)).integrableOn_compact hk
    have hΦ_int_K : IntegrableOn Φ K volume := hi0.add (integrable_finsetSum _ fun i _ ↦ hi1 i)
    have hind_QK : Q.indicator Φ = K.indicator Φ := by
      ext p; by_cases hpK : p ∈ K; · rw [indicator_of_mem (hKQ hpK), indicator_of_mem hpK]
      by_cases hpQ : p ∈ Q; swap; · simp [hpK, hpQ]
      have hp1 : p.1 ∈ Icc t_1 T_a :=
        ⟨(not_le.mp fun hle ↦ hpK (Or.inl ⟨⟨hpQ.1.1, hle⟩, hpQ.2⟩)).le, hpQ.1.2⟩
      have hev_x := χ_xb.eventuallyEq_one_of_mem_ball
        (by_contra fun hnb ↦ hpK (Or.inr ⟨hp1, hpQ.2, hnb⟩))
      have hl0 : Δ χ_x p.2 = 0 :=
        (eventuallyEq_gradient_laplacian hev_x).2.trans (by simp [TauCeti.laplacian_eq_traceL])
      simp [hpK, hpQ, Φ, w₀, w₁, α₀, α₁, χ_x, (hχ_t_one p.1 hp1).deriv_eq, hev_x.fderiv_eq, hl0]
    have hΦ_int_Q : IntegrableOn Φ Q volume :=
      (integrable_indicator_iff hQm).mp (hind_QK ▸ (integrable_indicator_iff hkm).mpr hΦ_int_K)
    have ht02_s : t_0 / 2 < s := by dsimp [t_0, t_2] at hs ⊢; linarith [hs.1]
    have h_fub : ∫ p in K, Φ p = ∫ τ in (t_0 / 2)..s, ∫ y in closedBall 0 R_b, Φ (τ, y) := by
      rw [← integral_indicator hkm, ← hind_QK, integral_indicator hQm]; dsimp only [Q]
      rw [show (volume : Measure (ℝ × Euc N)) = volume.prod volume from rfl,
        setIntegral_prod Φ hΦ_int_Q, intervalIntegral.integral_of_le ht02_s.le,
        ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc,
        ← integral_indicator measurableSet_Icc]
      congr 1; ext τ; by_cases hτs : τ ∈ Icc (t_0 / 2) s; · simp [hτs, hτs.1, hτs.2.trans hs.2.le]
      by_cases hτT : τ ∈ Icc (t_0 / 2) T_a; swap; · simp [hτs, hτT]
      simp [hτs, hτT, Φ, extHeatDeriv, extHeatMultilinear,
        not_lt.mpr (not_le.mp fun hle ↦ hτs ⟨hτT.1, hle⟩).le]
    let g_cut : Euc N → ℝ → ℝ := fun y τ ↦ χ_x y * χ_t τ * h y τ
    have hg_supp y (hy : y ∉ closedBall 0 R_b) τ : g_cut y τ = 0 := by simp [g_cut, hχx_supp y hy]
    have hI_left : Tendsto (fun τ ↦ ∫ y in closedBall 0 R_b,
        TauCeti.heatKernel (s - τ) (x - y) * g_cut y τ) (𝓝[>] (t_0 / 2)) (𝓝 0) :=
      tendsto_const_nhds.congr' <| Filter.eventually_of_mem
        (nhdsWithin_le_nhds (Iio_mem_nhds (show t_0 / 2 < t_0 by dsimp [t_0]; linarith)))
        fun τ hτ ↦ by simp [g_cut, hχ_t_zero τ hτ.out]
    have hg_cont : ContinuousOn (Function.uncurry g_cut) (closedBall 0 R_b ×ˢ Icc t_1 s) :=
      fun q hq ↦ (((hχx2.continuous.comp continuous_fst).continuousWithinAt.mul
        (hχt2.continuous.comp continuous_snd).continuousWithinAt).mul
          (hh.continuousOn.mono (fun r (hr : r ∈ closedBall (0 : Euc N) R_b ×ˢ Icc t_1 s) ↦
            ⟨closedBall_subset_ball hRb_2 hr.1, by linarith [hr.2.1, show t_1 = δ_t / 2 from rfl],
             by linarith [hr.2.2, hs.2, show T_a = T₁ + η / 2 from rfl]⟩) q hq))
    have hg_s : Continuous (fun y ↦ g_cut y s) := by
      rw [continuous_iff_continuousAt]; intro y; by_cases hy : y ∈ ball (0 : Euc N) R₂
      · exact (hχx2.continuous.mul continuous_const).continuousAt.mul (hh.contDiffAt hy
          ⟨by linarith [hs.1, show t_2 = 3 * δ_t / 4 from rfl],
           by linarith [hs.2, show T_a = T₁ + η / 2 from rfl]⟩).continuousAt
      · exact (continuousAt_const : ContinuousAt (fun _ : Euc N ↦ (0 : ℝ)) y).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds fun hcb ↦
            hy (closedBall_subset_ball hRb_2 hcb)) fun z hz ↦ hg_supp z hz s)
    have hI_right : Tendsto (fun τ ↦ ∫ y in closedBall 0 R_b,
        TauCeti.heatKernel (s - τ) (x - y) * g_cut y τ) (𝓝[<] s) (𝓝 (h x s)) := by
      have hχx1 : χ_x x = 1 := χ_xb.one_of_mem_closedBall
        (ball_subset_closedBall (ball_subset_ball (by dsimp [R_a, R_in]; linarith) hx))
      have hχt1 : χ_t s = 1 := by simpa using (hχ_t_one s
        ⟨by dsimp [t_1, t_2] at hs ⊢; linarith [hs.1], hs.2.le⟩).self_of_nhds
      simpa [g_cut, hχx1, hχt1] using tendsto_cutoff_heatKernel_integral
        (by dsimp [t_1, t_2] at hs ⊢; linarith [hs.1]) hg_supp hg_cont hg_s x
    have hI_int : IntervalIntegrable (fun τ ↦ ∫ y in closedBall 0 R_b, Φ (τ, y))
        volume (t_0 / 2) s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht02_s.le]
      have hp : Integrable Φ ((volume.prod volume).restrict
          (Ioc (t_0 / 2) s ×ˢ closedBall 0 R_b)) := hΦ_int_Q.mono_set
        (prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2.le)) Subset.rfl)
      rw [← Measure.prod_restrict] at hp; exact hp.integral_prod_left
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht02_s
      (fun τ₀ hτ₀ ↦ hasDerivAt_cutoff_heat_slice (R_z := R_z) (R_c := R_c)
        (by dsimp [R_b, R_z]; linarith) (by dsimp [R_c, d_R]; linarith) (by dsimp [R_b]; linarith)
        (by dsimp [t_0]; linarith) (by linarith [hs.2, show T_a = T₁ + η / 2 from rfl]) hχx2
        χ_xb.hasCompactSupport hχx_supp ζ rfl rfl hχt2 hh hpde x hτ₀) hI_int hI_left hI_right
    linarith [h_fub, show ∫ p in K, Φ p = S 0 ![] (fun i ↦ ![b i]) x s by
      dsimp [Φ, S, extHeatIntegral]; rw [integral_add hi0 (integrable_finsetSum _ fun i _ ↦ hi1 i),
        integral_finsetSum _ fun i _ ↦ hi1 i]]
  have hMw₀ := mul_nonneg (le_max_left 0 A₀) hMh; have hMw₁ := mul_nonneg (le_max_left 0 A₁) hMh
  have hdS {k : ℕ} (u₀ : Fin k → Euc N) (u₁ : Fin N → Fin (k + 1) → Euc N) {s : ℝ}
      (hs : s ∈ Ioo t_2 T_a) {y : Euc N} (hy : y ∈ ball 0 R_a) :
      DifferentiableAt ℝ (fun z ↦ S k u₀ u₁ z s) y ∧ ∀ v, fderiv ℝ (fun z ↦ S k u₀ u₁ z s) y v =
        S (k + 1) (Fin.cons v u₀) (fun i ↦ Fin.cons v (u₁ i)) y s := by
    have hs_sep := fun z hz ↦ hsep z hz s hs; have h0 := hasFDerivAt_extHeatIntegral hk hkm
      hw₀_K k u₀ (by positivity) (by positivity) hs_sep hy
    have h1 := fun i ↦ hasFDerivAt_extHeatIntegral hk hkm (hw₁_K i) (k + 1) (u₁ i)
      (by positivity) (by positivity) hs_sep hy
    refine ⟨h0.1.add (DifferentiableAt.fun_sum fun i _ ↦ (h1 i).1), fun v ↦ ?_⟩; dsimp only [S]
    rw [fderiv_fun_add h0.1 (DifferentiableAt.fun_sum fun i _ ↦ (h1 i).1),
      fderiv_fun_sum fun i _ ↦ (h1 i).1]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, h0.2 v]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ (h1 i).2 v)
  have hrep_derivs : ∀ x ∈ closedBall (0 : Euc N) R, ∀ s ∈ Icc δ_t T₁,
      (∀ v, fderiv ℝ (fun y ↦ h y s) x v = S 1 (Fin.cons v ![]) (fun i ↦ Fin.cons v ![b i]) x s) ∧
      (∀ v' v, fderiv ℝ (fderiv ℝ (fun y ↦ h y s)) x v' v =
        S 2 (Fin.cons v' (Fin.cons v ![])) (fun i ↦ Fin.cons v' (Fin.cons v ![b i])) x s) := by
    intro x hx s hs; have hx_a : x ∈ ball (0 : Euc N) R_a := closedBall_subset_ball hgeom.1 hx
    have hs_a : s ∈ Ioo t_2 T_a := Icc_subset_Ioo hgeom.2.1 hgeom.2.2 hs
    have hev_h := Filter.eventually_of_mem (isOpen_ball.mem_nhds hx_a) fun y hy ↦ hrep y hy s hs_a
    have hev_fd : fderiv ℝ (fun y ↦ h y s) =ᶠ[𝓝 x] fun y ↦
        ∑ j : Fin N, S 1 (Fin.cons (b j) ![]) (fun i ↦ Fin.cons (b j) ![b i]) y s •
          innerSL ℝ (b j) := by
      filter_upwards [hev_h.eventually_nhds, isOpen_ball.mem_nhds hx_a] with y hy1 hy2
      rw [Filter.EventuallyEq.fderiv_eq hy1, clm_eq_sum_basis (fderiv ℝ _ y)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [(hdS ![] (fun i ↦ ![b i]) hs_a hy2).2 (b j)]
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ h y s)) x :=
      ((HasFDerivAt.fun_sum fun j _ ↦ ((hdS (Fin.cons (b j) ![])
        (fun i ↦ Fin.cons (b j) ![b i]) hs_a hx_a).1).hasFDerivAt.smul_const
          (innerSL ℝ (b j))).congr_of_eventuallyEq hev_fd).differentiableAt
    refine ⟨fun v ↦ by rw [Filter.EventuallyEq.fderiv_eq hev_h,
      (hdS ![] (fun i ↦ ![b i]) hs_a hx_a).2 v], fun v' v ↦ ?_⟩
    have hev_v : (fun y ↦ fderiv ℝ (fun z ↦ h z s) y v) =ᶠ[𝓝 x]
        fun y ↦ S 1 (Fin.cons v ![]) (fun i ↦ Fin.cons v ![b i]) y s := by
      filter_upwards [hev_h.eventually_nhds, isOpen_ball.mem_nhds hx_a] with y hy1 hy2
      rw [Filter.EventuallyEq.fderiv_eq hy1, (hdS ![] (fun i ↦ ![b i]) hs_a hy2).2 v]
    have hclm := congrArg (fun L : Euc N →L[ℝ] ℝ ↦ L v')
      (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hd2.hasFDerivAt).fderiv)
    change fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z s) y v) x v' =
      fderiv ℝ (fderiv ℝ (fun z ↦ h z s)) x v' v at hclm
    rw [← hclm, hev_v.fderiv_eq, (hdS (Fin.cons v ![]) (fun i ↦ Fin.cons v ![b i]) hs_a hx_a).2 v']
  have hp0 (v : Euc N) := (prod_norm_cons v ![]).trans (show _ = ‖v‖ by simp)
  have hp1 i (v : Euc N) := (prod_norm_cons v ![b i]).trans (show _ = ‖v‖ by simp [b.norm_eq_one i])
  have hp2 (v' v : Euc N) := (prod_norm_cons v' (Fin.cons v ![])).trans (congrArg _ (hp0 v))
  have hp3 i (v' v : Euc N) := (prod_norm_cons v' (Fin.cons v ![b i])).trans (congrArg _ (hp1 i v))
  have h_time_eq : ∀ x ∈ closedBall (0 : Euc N) R, ∀ s ∈ Icc δ_t T₁,
      deriv (h x) s = TauCeti.traceL (fderiv ℝ (fderiv ℝ (fun y ↦ h y s)) x) := fun x hx s hs ↦ by
    rw [sub_eq_zero.mp (hpde x (closedBall_subset_ball hRR₂ hx) s
      ⟨lt_of_lt_of_le hδ_t hs.1, lt_of_le_of_lt hs.2 hT₁T⟩), TauCeti.laplacian_eq_traceL]
  have hsp_le : C_sp * M_h ≤ C_cal * M_h :=
    mul_le_mul_of_nonneg_right (by dsimp [C_cal]; nlinarith [le_max_left 1 (1 + N_tr)]) hMh
  have htr_le : N_tr * (C_sp * M_h) ≤ C_cal * M_h := by
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show N_tr ≤ max 1 (1 + N_tr) by linarith [le_max_right 1 (1 + N_tr)]) hC_sp.le) hMh,
      show N_tr * (C_sp * M_h) = (N_tr * C_sp) * M_h by ring]
  have h2m : C_k 2 ≤ C_m := (le_max_left _ _).trans (le_max_right _ _)
  have h3m : C_k 3 ≤ C_m := (le_max_right _ _).trans (le_max_right _ _)
  have halg {A B U : ℝ} (hA : A ≤ C_m) (hB : B ≤ C_m) (hU : 0 ≤ U) :
      A * (M_α₀ * M_h) * U + ∑ _i : Fin N, B * (M_α₁ * M_h) * U ≤ C_sp * M_h * U := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hle : A * M_α₀ + N * (B * M_α₁) ≤ C_sp := by
      dsimp [C_sp]; linarith [mul_le_mul_of_nonneg_right hA (le_max_left 0 A₀),
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB (le_max_left 0 A₁))
          (Nat.cast_nonneg (α := ℝ) N),
        show C_m * (M_α₀ + N * M_α₁) = C_m * M_α₀ + N * (C_m * M_α₁) by ring]
    nlinarith [hle, mul_nonneg hMh hU]
  have hS (k : ℕ) (hk0 : C_k k ≤ C_m) (hk1 : C_k (k + 1) ≤ C_m) {u₀ : Fin k → Euc N}
      {u₁ : Fin N → Fin (k + 1) → Euc N} {U : ℝ} (hU : 0 ≤ U) (hu₀ : ∏ j, ‖u₀ j‖ = U)
      (hu₁ : ∀ i, ∏ j, ‖u₁ i j‖ = U) :
      (∀ x ∈ closedBall (0 : Euc N) R, ∀ s ∈ Icc δ_t T₁, ‖S k u₀ u₁ x s‖ ≤ C_sp * M_h * U) ∧
      (∀ x₁ ∈ closedBall (0 : Euc N) R, ∀ x₂ ∈ closedBall (0 : Euc N) R,
       ∀ s₁ ∈ Icc δ_t T₁, ∀ s₂ ∈ Icc δ_t T₁,
        ‖S k u₀ u₁ x₁ s₁ - S k u₀ u₁ x₂ s₂‖ ≤ C_sp * M_h * U * (‖x₁ - x₂‖ + |s₁ - s₂|)) := by
    refine ⟨fun x hx s hs ↦ ?_, fun x₁ hx₁ x₂ hx₂ s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    · have h0 := (hCk k u₀ hMw₀ hw₀_K hw₀_le).1 x hx s hs
      have hi := fun i ↦ (hCk (k + 1) (u₁ i) hMw₁ (hw₁_K i) (hw₁_le i)).1 x hx s hs
      simp only [← Real.norm_eq_abs, hu₀, hu₁] at h0 hi
      exact ((norm_add_le _ _).trans (add_le_add h0 ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ ↦ hi i)))).trans (halg hk0 hk1 hU)
    · have hD : 0 ≤ ‖x₁ - x₂‖ + |s₁ - s₂| := add_nonneg (norm_nonneg _) (abs_nonneg _)
      dsimp only [S]; rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
      have h0 := (hCk k u₀ hMw₀ hw₀_K hw₀_le).2 x₁ hx₁ x₂ hx₂ s₁ hs₁ s₂ hs₂
      rw [← Real.norm_eq_abs, hu₀, mul_assoc (C_k k * (M_α₀ * M_h))] at h0
      refine ((norm_add_le _ _).trans (add_le_add h0 ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)))).trans
          ((halg hk0 hk1 (mul_nonneg hU hD)).trans_eq (mul_assoc (C_sp * M_h) U _).symm)
      have hi := (hCk (k + 1) (u₁ i) hMw₁ (hw₁_K i) (hw₁_le i)).2 x₁ hx₁ x₂ hx₂ s₁ hs₁ s₂ hs₂
      rwa [← Real.norm_eq_abs, hu₁ i, mul_assoc (C_k (k + 1) * (M_α₁ * M_h))] at hi
  refine ⟨fun x hx s hs ↦ ?_, fun x₁ hx₁ x₂ hx₂ s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  · have ⟨he1, he2⟩ := hrep_derivs x hx s hs
    have hb1 : ‖fderiv ℝ (fun y ↦ h y s) x‖ ≤ C_sp * M_h :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
        rw [he1 v]; exact (hS 1 (le_max_left _ _) h2m (norm_nonneg v) (hp0 v) (hp1 · v)).1 x hx s hs
    have hb2 : ‖fderiv ℝ (fderiv ℝ (fun y ↦ h y s)) x‖ ≤ C_sp * M_h :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v' ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
          rw [he2 v' v]; exact ((hS 2 h2m h3m (by positivity) (hp2 v' v)
            (hp3 · v' v)).1 x hx s hs).trans_eq (by ring)
    refine ⟨hb1.trans hsp_le, hb2.trans hsp_le, ?_⟩; rw [h_time_eq x hx s hs, ← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_left hb2 (norm_nonneg _)).trans htr_le)
  · have ⟨he1_1, he2_1⟩ := hrep_derivs x₁ hx₁ s₁ hs₁
    have ⟨he1_2, he2_2⟩ := hrep_derivs x₂ hx₂ s₂ hs₂
    set D := ‖x₁ - x₂‖ + |s₁ - s₂|; have hD : 0 ≤ D := add_nonneg (norm_nonneg _) (abs_nonneg _)
    have hl1 : ‖fderiv ℝ (fun y ↦ h y s₁) x₁ - fderiv ℝ (fun y ↦ h y s₂) x₂‖ ≤ C_sp * M_h * D :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
        rw [sub_apply, he1_1 v, he1_2 v]; exact ((hS 1 (le_max_left _ _) h2m (norm_nonneg v)
          (hp0 v) (hp1 · v)).2 x₁ hx₁ x₂ hx₂ s₁ hs₁ s₂ hs₂).trans_eq (by ring)
    have hl2 : ‖fderiv ℝ (fderiv ℝ (fun y ↦ h y s₁)) x₁ -
        fderiv ℝ (fderiv ℝ (fun y ↦ h y s₂)) x₂‖ ≤ C_sp * M_h * D :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v' ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
          rw [sub_apply, sub_apply, he2_1 v' v, he2_2 v' v]; exact ((hS 2 h2m h3m (by positivity)
            (hp2 v' v) (hp3 · v' v)).2 x₁ hx₁ x₂ hx₂ s₁ hs₁ s₂ hs₂).trans_eq (by ring)
    refine ⟨hl1.trans (mul_le_mul_of_nonneg_right hsp_le hD),
      hl2.trans (mul_le_mul_of_nonneg_right hsp_le hD), ?_⟩
    rw [h_time_eq x₁ hx₁ s₁ hs₁, h_time_eq x₂ hx₂ s₂ hs₂, ← map_sub, ← Real.norm_eq_abs]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hl2
      (norm_nonneg _))).trans (by linarith [mul_le_mul_of_nonneg_right htr_le hD,
        show N_tr * (C_sp * M_h * D) = (N_tr * (C_sp * M_h)) * D by ring])

end Papers.arxiv_2409_05366
end
