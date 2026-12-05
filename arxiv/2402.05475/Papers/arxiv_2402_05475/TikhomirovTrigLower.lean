module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kushpel, "Optimal linear
   approximation and isometric extensions", arXiv:2402.05475v1, https://arxiv.org/abs/2402.05475.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.05475/README.md.
-/

public import Papers.arxiv_2402_05475.MultiplierTailBounds
public import PaperLib.Analysis.Normed.BestApproximation

import PaperLib.Topology.BorsukUlam.OctahedralTucker
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.MeasureTheory.Function.Lp.StrictConvex

/-!
# Tikhomirov's Borsuk–Ulam Lower Bound and Trigonometric $L^p$ Width Estimates

Tikhomirov's lower bound on Kolmogorov $n$-widths in strictly convex Banach spaces and dual
trigonometric lower bounds on `CircleHaarLp` supporting Section 3 of Alexander Kushpel,
*"Optimal linear approximation and isometric extensions"* (`arXiv:2402.05475v1`), proved under
standard Lean axioms:

1. **Continuity of finite-dimensional Chebyshev projection and Tikhomirov's theorem**:
   `continuous_chebyshevProj_of_finiteDimensional` and `tikhomirov_kolmogorovWidth_ge` (via
   Borsuk–Ulam `exists_zero_of_continuous_odd_sphere_finrank`).
2. **Trigonometric subspace embedding and finite-frequency multiplier inversion**:
   `trigMode`, `trigEmbedFin`, `injective_trigEmbedFin`, `trigInvMultiplier`, and
   `isShiftedMultiplierOf_trigInvMultiplier`.
3. **Trigonometric Kolmogorov-width lower bounds**:
   - `exists_const_mul_le_kolmogorovWidth_multiplierClassHaar_trig_of_le`: `c * lam (n / 2 + 1)`
     lower bound for all positive antitone `lam` when `1 < r₁ ≤ r₂ < ∞` (used for `0 < γ < 1`).
   - `exists_const_mul_le_kolmogorovWidth_multiplierClassHaar_exp_ge_one`: explicit
     `((1 - exp (-μ)) / 8) * exp (-μ * (n / 2 + 1) ^ γ)` lower bound for `γ ≥ 1`, `μ > 0`, and
     all `1 ≤ r₁ ≤ ∞`, `1 < r₂ < ∞`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2402_05475

/-! ### 1. Continuity of Finite-Dimensional Chebyshev Projections and Tikhomirov's Theorem -/

section TikhomirovTheorem

/-- Continuity of the Chebyshev metric projection onto a finite-dimensional Chebyshev subspace of
a real normed space. -/
theorem continuous_chebyshevProj_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (hV : NormedSpace.IsChebyshev (V : Set E)) :
    Continuous (NormedSpace.chebyshevProj hV) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_contra hnot
  rw [Metric.continuousAt_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hε⟩ := hnot
  choose u hu_dist hu_far using fun k : ℕ ↦
    hε (1 / ((k : ℝ) + 1)) (by positivity)
  let _ : ProperSpace V := FiniteDimensional.proper ℝ V
  let R : ℝ := 2 * (‖x₀‖ + 1)
  let y : ℕ → V := fun k ↦
    ⟨NormedSpace.chebyshevProj hV (u k), NormedSpace.chebyshevProj_mem hV (u k)⟩
  have hy_ball : ∀ k : ℕ, y k ∈ Metric.closedBall (0 : V) R := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖NormedSpace.chebyshevProj hV (u k)‖ ≤ 2 * (‖x₀‖ + 1)
    have hproj := Submodule.norm_chebyshevProj_sub_le hV (u k) V.zero_mem
    rw [sub_zero, sub_zero] at hproj
    have hu_norm : ‖u k‖ ≤ ‖x₀‖ + 1 := by
      have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hsub : ‖u k - x₀‖ < 1 := ((dist_eq_norm (u k) x₀) ▸ hu_dist k).trans_le hk1
      calc ‖u k‖ = ‖(u k - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖u k - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ ‖x₀‖ + 1 := by linarith
    exact hproj.trans (by linarith)
  obtain ⟨z, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : V) R).tendsto_subseq hy_ball
  have hu_lim : Tendsto u atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
    refine ⟨K, fun k hk ↦ (hu_dist k).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (by omega : K + 1 ≤ k + 1))).trans hK.le
  have huφ : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 x₀) :=
    hu_lim.comp hφ_mono.tendsto_atTop
  have hyφ : Tendsto (fun k ↦ (y (φ k) : E)) atTop (𝓝 (z : E)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hφ_lim
  have hmin : ∀ v ∈ V, ‖x₀ - (z : E)‖ ≤ ‖x₀ - v‖ := fun v hv ↦ by
    refine le_of_tendsto_of_tendsto (huφ.sub hyφ).norm (huφ.sub tendsto_const_nhds).norm
      (Eventually.of_forall fun k ↦ ?_)
    exact NormedSpace.norm_sub_chebyshevProj_le hV (u (φ k)) hv
  have hz_eq : (z : E) = NormedSpace.chebyshevProj hV x₀ :=
    (NormedSpace.eq_chebyshevProj_iff_forall_norm_sub_le hV).mpr ⟨z.2, hmin⟩
  have hdist_zero :
      Tendsto (fun k ↦ dist (NormedSpace.chebyshevProj hV (u (φ k)))
        (NormedSpace.chebyshevProj hV x₀)) atTop (𝓝 0) := by
    rw [← hz_eq]
    simpa [y, dist_self] using (hyφ.dist (tendsto_const_nhds (x := (z : E))))
  rw [Metric.tendsto_atTop] at hdist_zero
  obtain ⟨k, hk⟩ := hdist_zero ε hε_pos
  have hfar := hu_far (φ k)
  have hnear : dist (NormedSpace.chebyshevProj hV (u (φ k)))
      (NormedSpace.chebyshevProj hV x₀) < ε := by
    simpa [Real.dist_eq] using hk k le_rfl
  linarith

/-- **Tikhomirov's theorem**: if an `(n + 1)`-dimensional subspace `LinearMap.range e` intersects
`Metric.closedBall 0 r₀` inside a bounded subset `A` of a strictly convex real normed space `E`,
then `r₀ ≤ Metric.kolmogorovWidth ℝ A n`. -/
theorem tikhomirov_kolmogorovWidth_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    {A : Set E} (hA : Bornology.IsBounded A) {n : ℕ} {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (e : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] E) (he : Function.Injective e)
    (hball : Metric.closedBall (0 : E) r₀ ∩ (LinearMap.range e : Set E) ⊆ A) :
    r₀ ≤ Metric.kolmogorovWidth ℝ A n := by
  rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
  · exact Metric.kolmogorovWidth_nonneg ℝ A n
  · refine (Metric.le_kolmogorovWidth_iff hA).mpr fun V hV ↦ ?_
    have : FiniteDimensional ℝ V :=
      Module.rank_lt_aleph0_iff.mp (hV.trans_lt Cardinal.natCast_lt_aleph0)
    have hfinrank : Module.finrank ℝ V ≤ n := by
      rw [← Module.finrank_eq_rank] at hV
      exact_mod_cast hV
    have hVc : NormedSpace.IsChebyshev (V : Set E) :=
      (Submodule.isChebyshev_iff_isProximinal V).mpr
        (Submodule.isProximinal_of_finiteDimensional V)
    let w : EuclideanSpace ℝ (Fin (n + 1)) → E := fun u ↦ (r₀ / ‖e u‖) • e u
    have he_cont : Continuous e := e.continuous_of_finiteDimensional
    have he_ne (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : e u.1 ≠ 0 := by
      intro h0
      have hu1 : ‖u.1‖ = 1 := by simp
      have hu0 : u.1 = 0 := he (h0.trans (map_zero e).symm)
      rw [hu0, norm_zero] at hu1
      norm_num at hu1
    have hw_norm (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ‖w u.1‖ = r₀ := by
      have hne : ‖e u.1‖ ≠ 0 := norm_ne_zero_iff.mpr (he_ne u)
      dsimp [w]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr₀ (norm_nonneg _)),
        div_mul_cancel₀ _ hne]
    let ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → V := fun u ↦
      ⟨NormedSpace.chebyshevProj hVc (w u.1), NormedSpace.chebyshevProj_mem hVc (w u.1)⟩
    have hw_cont :
        Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ w u.1) := by
      have h1 : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ e u.1) :=
        he_cont.comp continuous_subtype_val
      have hden : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ‖e u.1‖ ≠ 0 :=
        fun u ↦ norm_ne_zero_iff.mpr (he_ne u)
      exact (continuous_const.div h1.norm hden).smul h1
    have hψ_cont : Continuous ψ :=
      ((continuous_chebyshevProj_of_finiteDimensional V hVc).comp hw_cont).subtype_mk _
    have hψ_odd : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ψ (-u) = -ψ u := by
      intro u
      ext
      have hwu : w (-u.1) = (-1 : ℝ) • w u.1 := by
        dsimp [w]
        rw [map_neg, norm_neg, neg_one_smul, smul_neg]
      change NormedSpace.chebyshevProj hVc (w (-u.1)) = -(NormedSpace.chebyshevProj hVc (w u.1))
      rw [hwu, Submodule.chebyshevProj_smul hVc (-1) (w u.1), neg_one_smul]
    obtain ⟨u, hu_zero⟩ := exists_zero_of_continuous_odd_sphere_finrank hfinrank hψ_cont hψ_odd
    have hproj_zero : NormedSpace.chebyshevProj hVc (w u.1) = 0 := congrArg Subtype.val hu_zero
    have hw_mem : w u.1 ∈ A := by
      refine hball ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, hw_norm u]
      · exact ⟨(r₀ / ‖e u.1‖) • u.1, map_smul e _ _⟩
    have hdist : Metric.infDist (w u.1) (V : Set E) = r₀ := by
      rw [← NormedSpace.norm_sub_chebyshevProj_eq_infDist hVc (w u.1), hproj_zero, sub_zero,
        hw_norm u]
    exact hdist ▸ Metric.infDist_le_worstApproxError
      (Metric.bddAbove_image_infDist_of_isBounded hA V) hw_mem

end TikhomirovTheorem

/-! ### 2. Trigonometric Subspace Embedding and Finite-Frequency Multiplier Inversion -/

section TrigSubspaceInversion

local instance instFactPosTwoPiTrig : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The `i`-th real trigonometric basis element in `CircleHaarLp r` (`1 ≤ r ≤ ∞`), pairing
`cos ((i / 2 + 1) x)` (`i` even) and `sin ((i / 2 + 1) x)` (`i` odd). -/
noncomputable def trigMode (r : ℝ≥0∞) [Fact (1 ≤ r)] (i : ℕ) : CircleHaarLp r :=
  if i % 2 = 0 then
    ContinuousMap.toLp r AddCircle.haarAddCircle ℝ
      (AddCircle.realFourierCos (2 * Real.pi) (i / 2 + 1))
  else
    ContinuousMap.toLp r AddCircle.haarAddCircle ℝ
      (AddCircle.realFourierSin (2 * Real.pi) (i / 2 + 1))

private lemma realCosCoeff_trigMode (r : ℝ≥0∞) [Fact (1 ≤ r)] (i j : ℕ) :
    AddCircle.realCosCoeff (trigMode r i) j =
      if i % 2 = 0 ∧ j = i / 2 + 1 then 1 else 0 := by
  by_cases hi : i % 2 = 0
  · rw [trigMode, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      AddCircle.realCosCoeff_congr_ae (ContinuousMap.coeFn_toLp _ _),
      realCosCoeff_realFourierCos (by omega) j]
    simp [hi]
  · rw [trigMode, ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
      AddCircle.realCosCoeff_congr_ae (ContinuousMap.coeFn_toLp _ _),
      realCosCoeff_realFourierSin (by omega) j]
    simp [hi]

private lemma realSinCoeff_trigMode (r : ℝ≥0∞) [Fact (1 ≤ r)] (i j : ℕ) :
    AddCircle.realSinCoeff (trigMode r i) j =
      if i % 2 = 1 ∧ j = i / 2 + 1 then 1 else 0 := by
  by_cases hi : i % 2 = 0
  · have hne : i % 2 ≠ 1 := by omega
    rw [trigMode, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      AddCircle.realSinCoeff_congr_ae (ContinuousMap.coeFn_toLp _ _),
      realSinCoeff_realFourierCos (by omega) j]
    simp [hne]
  · have hi1 : i % 2 = 1 := by omega
    rw [trigMode, ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
      AddCircle.realSinCoeff_congr_ae (ContinuousMap.coeFn_toLp _ _),
      realSinCoeff_realFourierSin (by omega) j]
    simp [hi1]

/-- Canonical `(n + 1)`-dimensional linear embedding of `EuclideanSpace ℝ (Fin (n + 1))` into the
mean-zero trigonometric polynomial subspace of `CircleHaarLp r` with frequencies in
`1 .. n / 2 + 1`. -/
noncomputable def trigEmbedFin (n : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] CircleHaarLp r where
  toFun u := ∑ i : Fin (n + 1), u i • trigMode r i.1
  map_add' u v := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]

private lemma realCosCoeff_trigEmbedFin (n : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (u : EuclideanSpace ℝ (Fin (n + 1))) (j : ℕ) :
    AddCircle.realCosCoeff (trigEmbedFin n r u) j =
      ∑ i : Fin (n + 1), if i.1 % 2 = 0 ∧ j = i.1 / 2 + 1 then u i else 0 := by
  rw [← realCosCoeffCLM_apply j r]
  dsimp only [trigEmbedFin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, realCosCoeffCLM_apply, realCosCoeff_trigMode]
  split_ifs <;> simp

private lemma realSinCoeff_trigEmbedFin (n : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (u : EuclideanSpace ℝ (Fin (n + 1))) (j : ℕ) :
    AddCircle.realSinCoeff (trigEmbedFin n r u) j =
      ∑ i : Fin (n + 1), if i.1 % 2 = 1 ∧ j = i.1 / 2 + 1 then u i else 0 := by
  rw [← realSinCoeffCLM_apply j r]
  dsimp only [trigEmbedFin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, realSinCoeffCLM_apply, realSinCoeff_trigMode]
  split_ifs <;> simp

/-- `trigEmbedFin n r` is injective for every `n : ℕ` and `1 ≤ r ≤ ∞`. -/
theorem injective_trigEmbedFin (n : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    Function.Injective (trigEmbedFin n r) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  ext i₀
  change u i₀ = 0
  by_cases hi₀ : i₀.1 % 2 = 0
  · have hc := realCosCoeff_trigEmbedFin n r u (i₀.1 / 2 + 1)
    rw [hu, ← realCosCoeffCLM_apply (i₀.1 / 2 + 1) r 0, map_zero] at hc
    have hsum :
        (∑ i : Fin (n + 1), if i.1 % 2 = 0 ∧ i₀.1 / 2 + 1 = i.1 / 2 + 1 then u i else 0) =
          u i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hii₀
        refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hii₀
        exact Fin.ext (by omega)
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsum] at hc
    exact hc.symm
  · have hi₀1 : i₀.1 % 2 = 1 := by omega
    have hs := realSinCoeff_trigEmbedFin n r u (i₀.1 / 2 + 1)
    rw [hu, ← realSinCoeffCLM_apply (i₀.1 / 2 + 1) r 0, map_zero] at hs
    have hsum :
        (∑ i : Fin (n + 1), if i.1 % 2 = 1 ∧ i₀.1 / 2 + 1 = i.1 / 2 + 1 then u i else 0) =
          u i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀1]
      · intro i _ hii₀
        refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hii₀
        exact Fin.ext (by omega)
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsum] at hs
    exact hs.symm

private lemma realCosCoeff_range_trigEmbedFin_zero {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {f : CircleHaarLp r} (hf : f ∈ LinearMap.range (trigEmbedFin n r)) :
    AddCircle.realCosCoeff f 0 = 0 := by
  rcases hf with ⟨u, rfl⟩
  rw [realCosCoeff_trigEmbedFin]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  refine ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ by omega

private lemma realCoeff_range_trigEmbedFin_gt {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {f : CircleHaarLp r} (hf : f ∈ LinearMap.range (trigEmbedFin n r))
    {k : ℕ} (hk : n / 2 + 1 < k) :
    AddCircle.realCosCoeff f k = 0 ∧ AddCircle.realSinCoeff f k = 0 := by
  rcases hf with ⟨u, rfl⟩
  rw [realCosCoeff_trigEmbedFin, realSinCoeff_trigEmbedFin]
  refine ⟨Finset.sum_eq_zero fun i _ ↦ ?_, Finset.sum_eq_zero fun i _ ↦ ?_⟩
  · refine ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ ?_
    have hi_le : i.1 / 2 + 1 ≤ n / 2 + 1 := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
    omega
  · refine ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ ?_
    have hi_le : i.1 / 2 + 1 ≤ n / 2 + 1 := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
    omega

/-- Finite-frequency inverse multiplier polynomial in `CircleHaarLp r₁` for frequencies
`1 .. M` with shifted rotation `-β`. -/
noncomputable def trigInvMultiplier (lam : ℕ → ℝ) (β : ℝ) (r₁ : ℝ≥0∞) [Fact (1 ≤ r₁)]
    (M : ℕ) (a b : ℕ → ℝ) : CircleHaarLp r₁ :=
  ∑ k ∈ Finset.Icc 1 M,
    (lam k)⁻¹ •
      ((a k * Real.cos (β * Real.pi / 2) + b k * Real.sin (β * Real.pi / 2)) •
          ContinuousMap.toLp r₁ AddCircle.haarAddCircle ℝ
            (AddCircle.realFourierCos (2 * Real.pi) k) +
        (-a k * Real.sin (β * Real.pi / 2) + b k * Real.cos (β * Real.pi / 2)) •
          ContinuousMap.toLp r₁ AddCircle.haarAddCircle ℝ
            (AddCircle.realFourierSin (2 * Real.pi) k))

private lemma sum_Icc_ite_eq {M j : ℕ} (v : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 M, if j = k then v k else 0) = if j ∈ Finset.Icc 1 M then v j else 0 := by
  split_ifs with hj
  · exact (Finset.sum_eq_single j
      (fun k _ hkj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkj)
      (fun h ↦ absurd hj h)).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  · exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h.symm ▸ hk) hj

private lemma realCosCoeff_trigInvMultiplier (lam : ℕ → ℝ) (β : ℝ) (r₁ : ℝ≥0∞) [Fact (1 ≤ r₁)]
    (M : ℕ) (a b : ℕ → ℝ) (j : ℕ) :
    AddCircle.realCosCoeff (trigInvMultiplier lam β r₁ M a b) j =
      if j ∈ Finset.Icc 1 M then
        (lam j)⁻¹ * (a j * Real.cos (β * Real.pi / 2) + b j * Real.sin (β * Real.pi / 2))
      else 0 := by
  rw [← realCosCoeffCLM_apply j r₁, trigInvMultiplier, map_sum]
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 M) :
      realCosCoeffCLM j r₁ ((lam k)⁻¹ •
        ((a k * Real.cos (β * Real.pi / 2) + b k * Real.sin (β * Real.pi / 2)) •
            ContinuousMap.toLp r₁ AddCircle.haarAddCircle ℝ
              (AddCircle.realFourierCos (2 * Real.pi) k) +
          (-a k * Real.sin (β * Real.pi / 2) + b k * Real.cos (β * Real.pi / 2)) •
            ContinuousMap.toLp r₁ AddCircle.haarAddCircle ℝ
              (AddCircle.realFourierSin (2 * Real.pi) k))) =
        if j = k then
          (lam k)⁻¹ * (a k * Real.cos (β * Real.pi / 2) + b k * Real.sin (β * Real.pi / 2))
        else 0 := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      realCosCoeffCLM_apply, realCosCoeffCLM_apply,
      AddCircle.realCosCoeff_congr_ae (ContinuousMap.coeFn_toLp _ _),
      AddCircle.realCosCoeff_congr_ae (ContinuousMap.coeFn_toLp _ _),
      realCosCoeff_realFourierCos hk1 j, realCosCoeff_realFourierSin hk1 j]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, sum_Icc_ite_eq]

private lemma realSinCoeff_trigInvMultiplier (lam : ℕ → ℝ) (β : ℝ) (r₁ : ℝ≥0∞) [Fact (1 ≤ r₁)]
    (M : ℕ) (a b : ℕ → ℝ) (j : ℕ) :
    AddCircle.realSinCoeff (trigInvMultiplier lam β r₁ M a b) j =
      if j ∈ Finset.Icc 1 M then
        (lam j)⁻¹ * (-a j * Real.sin (β * Real.pi / 2) + b j * Real.cos (β * Real.pi / 2))
      else 0 := by
  rw [← realSinCoeffCLM_apply j r₁, trigInvMultiplier, map_sum]
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 M) :
      realSinCoeffCLM j r₁ ((lam k)⁻¹ •
        ((a k * Real.cos (β * Real.pi / 2) + b k * Real.sin (β * Real.pi / 2)) •
            ContinuousMap.toLp r₁ AddCircle.haarAddCircle ℝ
              (AddCircle.realFourierCos (2 * Real.pi) k) +
          (-a k * Real.sin (β * Real.pi / 2) + b k * Real.cos (β * Real.pi / 2)) •
            ContinuousMap.toLp r₁ AddCircle.haarAddCircle ℝ
              (AddCircle.realFourierSin (2 * Real.pi) k))) =
        if j = k then
          (lam k)⁻¹ * (-a k * Real.sin (β * Real.pi / 2) + b k * Real.cos (β * Real.pi / 2))
        else 0 := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      realSinCoeffCLM_apply, realSinCoeffCLM_apply,
      AddCircle.realSinCoeff_congr_ae (ContinuousMap.coeFn_toLp _ _),
      AddCircle.realSinCoeff_congr_ae (ContinuousMap.coeFn_toLp _ _),
      realSinCoeff_realFourierCos hk1 j, realSinCoeff_realFourierSin hk1 j]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, sum_Icc_ite_eq]

private lemma isShiftedMultiplierOf_trigInvMultiplier {lam : ℕ → ℝ} (β : ℝ)
    {r₁ r₂ : ℝ≥0∞} [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)] {n : ℕ}
    (hlam_ne : ∀ k : ℕ, 1 ≤ k → lam k ≠ 0)
    {f : CircleHaarLp r₂} (hf : f ∈ LinearMap.range (trigEmbedFin n r₂)) :
    IsShiftedMultiplierOf lam β
      (trigInvMultiplier lam β r₁ (n / 2 + 1) (AddCircle.realCosCoeff f)
        (AddCircle.realSinCoeff f))
      f := by
  refine isShiftedMultiplierOf_iff.mpr ⟨realCosCoeff_range_trigEmbedFin_zero hf, fun k hk ↦ ?_⟩
  rw [realCosCoeff_trigInvMultiplier, realSinCoeff_trigInvMultiplier]
  by_cases hkM : k ≤ n / 2 + 1
  · have hk_mem : k ∈ Finset.Icc 1 (n / 2 + 1) := Finset.mem_Icc.mpr ⟨hk, hkM⟩
    simp only [hk_mem, ↓reduceIte]
    have hlamk : lam k ≠ 0 := hlam_ne k hk
    have htrig := Real.sin_sq_add_cos_sq (β * Real.pi / 2)
    constructor
    · calc AddCircle.realCosCoeff f k
          = (lam k * (lam k)⁻¹) *
              ((AddCircle.realCosCoeff f k * Real.cos (β * Real.pi / 2) +
                AddCircle.realSinCoeff f k * Real.sin (β * Real.pi / 2)) *
                Real.cos (β * Real.pi / 2) -
              (-AddCircle.realCosCoeff f k * Real.sin (β * Real.pi / 2) +
                AddCircle.realSinCoeff f k * Real.cos (β * Real.pi / 2)) *
                Real.sin (β * Real.pi / 2)) := by
            rw [mul_inv_cancel₀ hlamk, one_mul]
            linear_combination -(AddCircle.realCosCoeff f k) * htrig
        _ = lam k * ((lam k)⁻¹ * (AddCircle.realCosCoeff f k * Real.cos (β * Real.pi / 2) +
              AddCircle.realSinCoeff f k * Real.sin (β * Real.pi / 2)) *
              Real.cos (β * Real.pi / 2) -
            (lam k)⁻¹ * (-AddCircle.realCosCoeff f k * Real.sin (β * Real.pi / 2) +
              AddCircle.realSinCoeff f k * Real.cos (β * Real.pi / 2)) *
              Real.sin (β * Real.pi / 2)) := by ring
    · calc AddCircle.realSinCoeff f k
          = (lam k * (lam k)⁻¹) *
              ((AddCircle.realCosCoeff f k * Real.cos (β * Real.pi / 2) +
                AddCircle.realSinCoeff f k * Real.sin (β * Real.pi / 2)) *
                Real.sin (β * Real.pi / 2) +
              (-AddCircle.realCosCoeff f k * Real.sin (β * Real.pi / 2) +
                AddCircle.realSinCoeff f k * Real.cos (β * Real.pi / 2)) *
                Real.cos (β * Real.pi / 2)) := by
            rw [mul_inv_cancel₀ hlamk, one_mul]
            linear_combination -(AddCircle.realSinCoeff f k) * htrig
        _ = lam k * ((lam k)⁻¹ * (AddCircle.realCosCoeff f k * Real.cos (β * Real.pi / 2) +
              AddCircle.realSinCoeff f k * Real.sin (β * Real.pi / 2)) *
              Real.sin (β * Real.pi / 2) +
            (lam k)⁻¹ * (-AddCircle.realCosCoeff f k * Real.sin (β * Real.pi / 2) +
              AddCircle.realSinCoeff f k * Real.cos (β * Real.pi / 2)) *
              Real.cos (β * Real.pi / 2)) := by ring
  · have hzero := realCoeff_range_trigEmbedFin_gt hf (by omega : n / 2 + 1 < k)
    have hk_not : k ∉ Finset.Icc 1 (n / 2 + 1) := by simp [Finset.mem_Icc]; omega
    simp [hk_not, hzero.1, hzero.2]

end TrigSubspaceInversion

/-! ### 3. Trigonometric Kolmogorov-Width Lower Bounds -/

section TrigKolmogorovLowerBounds

local instance instFactPosTwoPiTrigLow : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma coeFn_trigInvMultiplier (lam : ℕ → ℝ) (β : ℝ) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (M : ℕ) (a b : ℕ → ℝ) :
    (trigInvMultiplier lam β r M a b : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ ∑ k ∈ Finset.Icc 1 M,
        (lam k)⁻¹ *
          ((a k * Real.cos (β * Real.pi / 2) + b k * Real.sin (β * Real.pi / 2)) *
              AddCircle.realFourierCos (2 * Real.pi) k x +
            (-a k * Real.sin (β * Real.pi / 2) + b k * Real.cos (β * Real.pi / 2)) *
              AddCircle.realFourierSin (2 * Real.pi) k x) := by
  let term : ℕ → CircleHaarLp r := fun k ↦
    (lam k)⁻¹ •
      ((a k * Real.cos (β * Real.pi / 2) + b k * Real.sin (β * Real.pi / 2)) •
          ContinuousMap.toLp r AddCircle.haarAddCircle ℝ
            (AddCircle.realFourierCos (2 * Real.pi) k) +
        (-a k * Real.sin (β * Real.pi / 2) + b k * Real.cos (β * Real.pi / 2)) •
          ContinuousMap.toLp r AddCircle.haarAddCircle ℝ
            (AddCircle.realFourierSin (2 * Real.pi) k))
  let termFn : ℕ → AddCircle (2 * Real.pi) → ℝ := fun k x ↦
    (lam k)⁻¹ *
      ((a k * Real.cos (β * Real.pi / 2) + b k * Real.sin (β * Real.pi / 2)) *
          AddCircle.realFourierCos (2 * Real.pi) k x +
        (-a k * Real.sin (β * Real.pi / 2) + b k * Real.cos (β * Real.pi / 2)) *
          AddCircle.realFourierSin (2 * Real.pi) k x)
  have hterm (k : ℕ) :
      (term k : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle] termFn k := by
    let cCos := ContinuousMap.toLp r (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
      (AddCircle.realFourierCos (2 * Real.pi) k)
    let cSin := ContinuousMap.toLp r (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
      (AddCircle.realFourierSin (2 * Real.pi) k)
    let c₁ := a k * Real.cos (β * Real.pi / 2) + b k * Real.sin (β * Real.pi / 2)
    let c₂ := -a k * Real.sin (β * Real.pi / 2) + b k * Real.cos (β * Real.pi / 2)
    filter_upwards [Lp.coeFn_smul (lam k)⁻¹ (c₁ • cCos + c₂ • cSin),
      Lp.coeFn_add (c₁ • cCos) (c₂ • cSin), Lp.coeFn_smul c₁ cCos, Lp.coeFn_smul c₂ cSin,
      ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := r) AddCircle.haarAddCircle
        (AddCircle.realFourierCos (2 * Real.pi) k),
      ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := r) AddCircle.haarAddCircle
        (AddCircle.realFourierSin (2 * Real.pi) k)] with x h0 h1 h2 h3 h4 h5
    change ((lam k)⁻¹ • (c₁ • cCos + c₂ • cSin) : CircleHaarLp r) x = termFn k x
    rw [h0, Pi.smul_apply, smul_eq_mul, h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, h4, h5]
  have hsum : ∀ s : Finset ℕ,
      ((∑ k ∈ s, term k : CircleHaarLp r) : AddCircle (2 * Real.pi) → ℝ) =ᵐ[
        AddCircle.haarAddCircle] fun x ↦ ∑ k ∈ s, termFn k x := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℝ r AddCircle.haarAddCircle
    | @insert k s hks ih =>
      rw [Finset.sum_insert hks]
      filter_upwards [Lp.coeFn_add (term k) (∑ m ∈ s, term m), hterm k, ih] with
        x hadd hk_ae htail
      rw [hadd, Pi.add_apply, hk_ae, htail, Finset.sum_insert hks]
  exact hsum (Finset.Icc 1 M)

private lemma norm_trigInvMultiplier_le_of_le {lam : ℕ → ℝ} {β : ℝ} {r₁ r₂ : ℝ≥0∞}
    [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)] (hr₁₂ : r₁ ≤ r₂) (M : ℕ) (a b : ℕ → ℝ) :
    ‖trigInvMultiplier lam β r₁ M a b‖ ≤ ‖trigInvMultiplier lam β r₂ M a b‖ := by
  have hae : (trigInvMultiplier lam β r₁ M a b : AddCircle (2 * Real.pi) → ℝ) =ᵐ[
      AddCircle.haarAddCircle] (trigInvMultiplier lam β r₂ M a b : AddCircle (2 * Real.pi) → ℝ) :=
    (coeFn_trigInvMultiplier lam β r₁ M a b).trans (coeFn_trigInvMultiplier lam β r₂ M a b).symm
  have hel : eLpNorm (trigInvMultiplier lam β r₁ M a b : AddCircle (2 * Real.pi) → ℝ) r₁
        AddCircle.haarAddCircle ≤
      eLpNorm (trigInvMultiplier lam β r₂ M a b : AddCircle (2 * Real.pi) → ℝ) r₂
        AddCircle.haarAddCircle := by
    rw [eLpNorm_congr_ae hae]
    exact MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le hr₁₂
  rw [Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top hel

private lemma trigInvMultiplier_eq_sum_harmBlockLp {lam : ℕ → ℝ} {β : ℝ} {r₂ : ℝ≥0∞}
    [Fact (1 ≤ r₂)] (hr₂1 : 1 < r₂) (hr₂_top : r₂ ≠ ∞) (M : ℕ) (f : CircleHaarLp r₂) :
    trigInvMultiplier lam β r₂ M (AddCircle.realCosCoeff f) (AddCircle.realSinCoeff f) =
      ∑ k ∈ Finset.Icc 1 M,
        (lam k)⁻¹ • AddCircle.harmBlockLp k
          (AddCircle.phaseShiftLp (2 * Real.pi) r₂ hr₂1 hr₂_top (-β) f) := by
  let g := AddCircle.phaseShiftLp (2 * Real.pi) r₂ hr₂1 hr₂_top (-β) f
  have hrhs_eq :
      (∑ k ∈ Finset.Icc 1 M, (lam k)⁻¹ • AddCircle.harmBlockLp k g) =
        ∑ k ∈ Finset.Icc 1 M, (lam k)⁻¹ • harmBlockLpCLM k r₂ r₂ g :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [harmBlockLpCLM_self_eq (Finset.mem_Icc.mp ‹_›).1 r₂ g]
  rw [hrhs_eq]
  refine ext_realCosSinCoeff_Lp ?_ ?_ ?_
  · rw [realCosCoeff_trigInvMultiplier]
    simp only [Finset.mem_Icc, nonpos_iff_eq_zero, one_ne_zero, false_and, ↓reduceIte]
    symm
    rw [← realCosCoeffCLM_apply 0 r₂, map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : (0 : ℕ) ≠ k := by have := (Finset.mem_Icc.mp hk).1; omega
    rw [map_smul, smul_eq_mul, realCosCoeffCLM_apply,
      realCosCoeff_harmBlockLpCLM (Finset.mem_Icc.mp hk).1 r₂ r₂ g 0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk0, mul_zero]
  · intro j hj
    rw [realCosCoeff_trigInvMultiplier]
    conv_rhs => rw [← realCosCoeffCLM_apply j r₂, map_sum]
    have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 M) :
        realCosCoeffCLM j r₂ ((lam k)⁻¹ • harmBlockLpCLM k r₂ r₂ g) =
          if j = k then (lam k)⁻¹ * AddCircle.realCosCoeff g k else 0 := by
      rw [map_smul, smul_eq_mul, realCosCoeffCLM_apply,
        realCosCoeff_harmBlockLpCLM (Finset.mem_Icc.mp hk).1 r₂ r₂ g j]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, sum_Icc_ite_eq]
    split_ifs with hjM
    · rw [realCosCoeff_phaseShiftLp r₂ hr₂1 hr₂_top (-β) f hj]
      simp only [neg_mul, neg_div, Real.cos_neg, Real.sin_neg]
      ring
    · rfl
  · intro j hj
    rw [realSinCoeff_trigInvMultiplier]
    conv_rhs => rw [← realSinCoeffCLM_apply j r₂, map_sum]
    have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 M) :
        realSinCoeffCLM j r₂ ((lam k)⁻¹ • harmBlockLpCLM k r₂ r₂ g) =
          if j = k then (lam k)⁻¹ * AddCircle.realSinCoeff g k else 0 := by
      rw [map_smul, smul_eq_mul, realSinCoeffCLM_apply,
        realSinCoeff_harmBlockLpCLM (Finset.mem_Icc.mp hk).1 r₂ r₂ g j]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, sum_Icc_ite_eq]
    split_ifs with hjM
    · rw [realSinCoeff_phaseShiftLp r₂ hr₂1 hr₂_top (-β) f hj]
      simp only [neg_mul, neg_div, Real.cos_neg, Real.sin_neg]
      ring
    · rfl

/-- **Trigonometric Tikhomirov–Stechkin lower bound (`1 < r₁ ≤ r₂ < ∞`)**:
there exists `c > 0` (depending only on `r₂`) such that for every positive antitone `lam` on
`Set.Ici 1`, every `β : ℝ`, every bounded `multiplierClassHaar lam β r₁ r₂`, and every `n : ℕ`,
`c * lam (n / 2 + 1) ≤ Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β r₁ r₂) n`. -/
theorem exists_const_mul_le_kolmogorovWidth_multiplierClassHaar_trig_of_le
    {r₁ r₂ : ℝ≥0∞} [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)]
    (hr₁1 : 1 < r₁) (hr₂_top : r₂ ≠ ∞) (hr₁₂ : r₁ ≤ r₂) :
    ∃ c > 0, ∀ {lam : ℕ → ℝ} (β : ℝ),
      (∀ k, 1 ≤ k → 0 < lam k) → AntitoneOn lam (Set.Ici 1) →
      Bornology.IsBounded (multiplierClassHaar lam β r₁ r₂) →
      ∀ n : ℕ, c * lam (n / 2 + 1) ≤
        Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β r₁ r₂) n := by
  have hr₂1 : 1 < r₂ := hr₁1.trans_le hr₁₂
  obtain ⟨C_S, hCS_pos, hCS⟩ :=
    AddCircle.exists_norm_sum_Icc_smul_harmBlockLp_le (2 * Real.pi) r₂ hr₂1 hr₂_top
  obtain ⟨C_P, hCP_pos, hCP⟩ := AddCircle.exists_norm_phaseShiftLp_le (2 * Real.pi) r₂ hr₂1 hr₂_top
  let c : ℝ := (2 * C_S * C_P)⁻¹
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun {lam} β hlam_pos hlam_anti hbdd n ↦ ?_⟩
  let M : ℕ := n / 2 + 1
  have hM1 : 1 ≤ M := by omega
  let r₀ : ℝ := c * lam M
  have hlamM_pos : 0 < lam M := hlam_pos M hM1
  have hr₀_pos : 0 < r₀ := mul_pos hc_pos hlamM_pos
  let _ : StrictConvexSpace ℝ (CircleHaarLp r₂) :=
    MeasureTheory.Lp.strictConvexSpace hr₂1 hr₂_top
  refine tikhomirov_kolmogorovWidth_ge hbdd hr₀_pos.le (trigEmbedFin n r₂)
    (injective_trigEmbedFin n r₂) ?_
  rintro f ⟨hf_ball, hf_range⟩
  have hf_norm : ‖f‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hf_ball
  let φ₁ : CircleHaarLp r₁ :=
    trigInvMultiplier lam β r₁ M (AddCircle.realCosCoeff f) (AddCircle.realSinCoeff f)
  let φ₂ : CircleHaarLp r₂ :=
    trigInvMultiplier lam β r₂ M (AddCircle.realCosCoeff f) (AddCircle.realSinCoeff f)
  let g : CircleHaarLp r₂ := AddCircle.phaseShiftLp (2 * Real.pi) r₂ hr₂1 hr₂_top (-β) f
  have hφ_norm : ‖φ₁‖ ≤ 1 := by
    have hnorm_le := norm_trigInvMultiplier_le_of_le (lam := lam) (β := β) hr₁₂ M
      (AddCircle.realCosCoeff f) (AddCircle.realSinCoeff f)
    have hφ₂_eq : φ₂ = ∑ k ∈ Finset.Icc 1 M, (lam k)⁻¹ • AddCircle.harmBlockLp k g :=
      trigInvMultiplier_eq_sum_harmBlockLp hr₂1 hr₂_top M f
    have hμ_nn : ∀ k ∈ Finset.Icc 1 M, 0 ≤ (lam k)⁻¹ := fun k hk ↦
      inv_nonneg.mpr (hlam_pos k (Finset.mem_Icc.mp hk).1).le
    have hμ_mono : MonotoneOn (fun k ↦ (lam k)⁻¹) (Set.Icc 1 M) := fun j hj k hk hjk ↦
      inv_anti₀ (hlam_pos k hk.1) (hlam_anti hj.1 hk.1 hjk)
    have hstech := hCS (le_refl 1) hM1 hμ_nn hμ_mono g
    have hg_norm : ‖g‖ ≤ C_P * ‖f‖ :=
      ((AddCircle.phaseShiftLp (2 * Real.pi) r₂ hr₂1 hr₂_top (-β)).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (hCP (-β)) (norm_nonneg f))
    calc ‖φ₁‖ ≤ ‖φ₂‖ := hnorm_le
      _ ≤ 2 * C_S * (lam M)⁻¹ * ‖g‖ := by simpa [hφ₂_eq] using hstech
      _ ≤ 2 * C_S * (lam M)⁻¹ * (C_P * ‖f‖) :=
          mul_le_mul_of_nonneg_left hg_norm (by positivity)
      _ ≤ 2 * C_S * (lam M)⁻¹ * (C_P * (c * lam M)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf_norm hCP_pos.le)
            (by positivity)
      _ = (2 * C_S * C_P * c) * ((lam M)⁻¹ * lam M) := by ring
      _ = 1 := by
          dsimp [c]
          rw [mul_inv_cancel₀ (by positivity), inv_mul_cancel₀ hlamM_pos.ne', one_mul]
  rw [mem_multiplierClassHaar_iff]
  exact ⟨φ₁, hφ_norm,
    isShiftedMultiplierOf_trigInvMultiplier β (fun k hk ↦ (hlam_pos k hk).ne') hf_range⟩

private lemma norm_toLp_abs_le_one {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (fC : C(AddCircle (2 * Real.pi), ℝ)) (hf : ∀ x, |fC x| ≤ 1) :
    ‖ContinuousMap.toLp r (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ fC‖ ≤ 1 := by
  have hae : (ContinuousMap.toLp r (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ fC :
      AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle] fC :=
    ContinuousMap.coeFn_toLp _ _
  have hel : eLpNorm (ContinuousMap.toLp r (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ fC :
      AddCircle (2 * Real.pi) → ℝ) r AddCircle.haarAddCircle ≤ 1 := by
    rw [eLpNorm_congr_ae hae]
    have hbd := MeasureTheory.eLpNorm_le_of_ae_bound (p := r)
      (μ := AddCircle.haarAddCircle (T := 2 * Real.pi)) fC.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf x)
    have huniv : AddCircle.haarAddCircle (T := 2 * Real.pi) Set.univ = 1 := measure_univ
    rw [huniv, ENNReal.one_rpow, one_mul, ENNReal.ofReal_one] at hbd
    exact hbd
  rw [Lp.norm_def]
  have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hel
  simpa using h1

private lemma abs_two_mul_integral_mul_le {r : ℝ≥0∞} [hr : Fact (1 ≤ r)] (f : CircleHaarLp r)
    {w : AddCircle (2 * Real.pi) → ℝ} (hw : ∀ x, |w x| ≤ 1) :
    |2 * ∫ x : AddCircle (2 * Real.pi), f x * w x ∂AddCircle.haarAddCircle| ≤ 2 * ‖f‖ := by
  have hf_int : Integrable (f : AddCircle (2 * Real.pi) → ℝ) AddCircle.haarAddCircle :=
    (Lp.memLp f).integrable hr.out
  have hf_L1 : ∫ x : AddCircle (2 * Real.pi), |f x| ∂AddCircle.haarAddCircle ≤ ‖f‖ := by
    have he := eLpNorm_le_eLpNorm_of_exponent_le (f := (f : AddCircle (2 * Real.pi) → ℝ))
      (μ := AddCircle.haarAddCircle (T := 2 * Real.pi)) hr.out
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
      ← ofReal_integral_norm_eq_lintegral_eNorm hf_int] at he
    have htoReal := ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top he
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ← Lp.norm_def] at htoReal
    simpa [Real.norm_eq_abs] using htoReal
  have hint : |∫ x : AddCircle (2 * Real.pi), f x * w x ∂AddCircle.haarAddCircle| ≤
      ∫ x : AddCircle (2 * Real.pi), |f x| ∂AddCircle.haarAddCircle := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) hf_int.abs ?_)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hw x)
  rw [abs_mul, abs_of_pos zero_lt_two]
  exact mul_le_mul_of_nonneg_left (hint.trans hf_L1) zero_le_two

private lemma abs_realCosCoeff_le_two_mul_norm {r : ℝ≥0∞} [hr : Fact (1 ≤ r)]
    (f : CircleHaarLp r) (k : ℕ) : |AddCircle.realCosCoeff f k| ≤ 2 * ‖f‖ := by
  rw [realCosCoeff_eq_two_mul_integral ((Lp.memLp f).integrable hr.out)]
  refine abs_two_mul_integral_mul_le f fun x ↦ ?_
  rw [AddCircle.realFourierCos_apply]
  exact (Complex.abs_re_le_norm _).trans (by simp)

private lemma abs_realSinCoeff_le_two_mul_norm {r : ℝ≥0∞} [hr : Fact (1 ≤ r)]
    (f : CircleHaarLp r) (k : ℕ) : |AddCircle.realSinCoeff f k| ≤ 2 * ‖f‖ := by
  rw [realSinCoeff_eq_two_mul_integral ((Lp.memLp f).integrable hr.out)]
  refine abs_two_mul_integral_mul_le f fun x ↦ ?_
  rw [AddCircle.realFourierSin_apply]
  exact (Complex.abs_im_le_norm _).trans (by simp)

private lemma norm_trigInvMultiplier_le_sum {lam : ℕ → ℝ} (β : ℝ) {r₁ r₂ : ℝ≥0∞}
    [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)] (hlam_pos : ∀ k, 1 ≤ k → 0 < lam k)
    (M : ℕ) (f : CircleHaarLp r₂) :
    ‖trigInvMultiplier lam β r₁ M (AddCircle.realCosCoeff f) (AddCircle.realSinCoeff f)‖ ≤
      (∑ k ∈ Finset.Icc 1 M, (lam k)⁻¹) * (8 * ‖f‖) := by
  rw [trigInvMultiplier]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hlam_nn : 0 ≤ (lam k)⁻¹ := inv_nonneg.mpr (hlam_pos k hk1).le
  rw [norm_smul, Real.norm_of_nonneg hlam_nn]
  refine mul_le_mul_of_nonneg_left ?_ hlam_nn
  have hcos_le : ‖ContinuousMap.toLp r₁ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
      (AddCircle.realFourierCos (2 * Real.pi) k)‖ ≤ 1 :=
    norm_toLp_abs_le_one _ fun x ↦ by
      rw [AddCircle.realFourierCos_apply]; exact (Complex.abs_re_le_norm _).trans (by simp)
  have hsin_le : ‖ContinuousMap.toLp r₁ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
      (AddCircle.realFourierSin (2 * Real.pi) k)‖ ≤ 1 :=
    norm_toLp_abs_le_one _ fun x ↦ by
      rw [AddCircle.realFourierSin_apply]; exact (Complex.abs_im_le_norm _).trans (by simp)
  have ha := abs_realCosCoeff_le_two_mul_norm f k
  have hb := abs_realSinCoeff_le_two_mul_norm f k
  let c₁ := AddCircle.realCosCoeff f k * Real.cos (β * Real.pi / 2) +
    AddCircle.realSinCoeff f k * Real.sin (β * Real.pi / 2)
  let c₂ := -AddCircle.realCosCoeff f k * Real.sin (β * Real.pi / 2) +
    AddCircle.realSinCoeff f k * Real.cos (β * Real.pi / 2)
  have hc₁ : |c₁| ≤ 4 * ‖f‖ := by
    calc |c₁| ≤ |AddCircle.realCosCoeff f k * Real.cos (β * Real.pi / 2)| +
            |AddCircle.realSinCoeff f k * Real.sin (β * Real.pi / 2)| := abs_add_le _ _
      _ = |AddCircle.realCosCoeff f k| * |Real.cos (β * Real.pi / 2)| +
            |AddCircle.realSinCoeff f k| * |Real.sin (β * Real.pi / 2)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (2 * ‖f‖) * 1 + (2 * ‖f‖) * 1 :=
          add_le_add (mul_le_mul ha (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
            (mul_le_mul hb (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity))
      _ = 4 * ‖f‖ := by ring
  have hc₂ : |c₂| ≤ 4 * ‖f‖ := by
    calc |c₂| ≤ |-AddCircle.realCosCoeff f k * Real.sin (β * Real.pi / 2)| +
            |AddCircle.realSinCoeff f k * Real.cos (β * Real.pi / 2)| := abs_add_le _ _
      _ = |AddCircle.realCosCoeff f k| * |Real.sin (β * Real.pi / 2)| +
            |AddCircle.realSinCoeff f k| * |Real.cos (β * Real.pi / 2)| := by
          rw [abs_mul, abs_mul, abs_neg]
      _ ≤ (2 * ‖f‖) * 1 + (2 * ‖f‖) * 1 :=
          add_le_add (mul_le_mul ha (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity))
            (mul_le_mul hb (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
      _ = 4 * ‖f‖ := by ring
  calc ‖c₁ • ContinuousMap.toLp r₁ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
          (AddCircle.realFourierCos (2 * Real.pi) k) +
        c₂ • ContinuousMap.toLp r₁ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
          (AddCircle.realFourierSin (2 * Real.pi) k)‖
      ≤ |c₁| * ‖ContinuousMap.toLp r₁ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
            (AddCircle.realFourierCos (2 * Real.pi) k)‖ +
          |c₂| * ‖ContinuousMap.toLp r₁ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℝ
            (AddCircle.realFourierSin (2 * Real.pi) k)‖ :=
        (norm_add_le _ _).trans_eq
          (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
    _ ≤ (4 * ‖f‖) * 1 + (4 * ‖f‖) * 1 :=
        add_le_add (mul_le_mul hc₁ hcos_le (norm_nonneg _) (by positivity))
          (mul_le_mul hc₂ hsin_le (norm_nonneg _) (by positivity))
    _ = 8 * ‖f‖ := by ring

/-- **Trigonometric Tikhomirov lower bound for `exp (-μ k ^ γ)` with `γ ≥ 1` and all
`1 ≤ r₁ ≤ ∞`, `1 < r₂ < ∞`**:
`((1 - Real.exp (-μ)) / 8) * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) ≤`
`Metric.kolmogorovWidth ℝ (multiplierClassHaar (fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)) β r₁ r₂) n`.
-/
theorem exists_const_mul_le_kolmogorovWidth_multiplierClassHaar_exp_ge_one
    {r₁ r₂ : ℝ≥0∞} [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)]
    (hr₂1 : 1 < r₂) (hr₂_top : r₂ ≠ ∞) {γ μ : ℝ} (hγ : 1 ≤ γ) (hμ : 0 < μ)
    (β : ℝ) (n : ℕ)
    (hbdd : Bornology.IsBounded
      (multiplierClassHaar (fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)) β r₁ r₂)) :
    ((1 - Real.exp (-μ)) / 8) * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) ≤
      Metric.kolmogorovWidth ℝ
        (multiplierClassHaar (fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)) β r₁ r₂) n := by
  let lam : ℕ → ℝ := fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)
  let M : ℕ := n / 2 + 1
  let qg : ℝ := Real.exp (-μ)
  have hqg_pos : 0 < qg := Real.exp_pos (-μ)
  have hqg_lt1 : qg < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ)
  let r₀ : ℝ := ((1 - qg) / 8) * Real.exp (-μ * (M : ℝ) ^ γ)
  have hr₀_pos : 0 < r₀ := by
    have h1 : 0 < 1 - qg := sub_pos.mpr hqg_lt1
    dsimp [r₀]
    positivity
  let _ : StrictConvexSpace ℝ (CircleHaarLp r₂) :=
    MeasureTheory.Lp.strictConvexSpace hr₂1 hr₂_top
  refine tikhomirov_kolmogorovWidth_ge hbdd hr₀_pos.le (trigEmbedFin n r₂)
    (injective_trigEmbedFin n r₂) ?_
  rintro f ⟨hf_ball, hf_range⟩
  have hf_norm : ‖f‖ ≤ r₀ := by
    rw [Metric.mem_closedBall, dist_zero_right] at hf_ball
    exact hf_ball
  let φ₁ : CircleHaarLp r₁ :=
    trigInvMultiplier lam β r₁ M (AddCircle.realCosCoeff f) (AddCircle.realSinCoeff f)
  have hinv_sum : ∑ k ∈ Finset.Icc 1 M, (lam k)⁻¹ ≤
      Real.exp (μ * (M : ℝ) ^ γ) * (1 - qg)⁻¹ := by
    have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 M) :
        (lam k)⁻¹ ≤ Real.exp (μ * (M : ℝ) ^ γ) * qg ^ (M - k) := by
      have hk_mem := Finset.mem_Icc.mp hk
      have hsup : (k : ℝ) ^ γ + ((M - k : ℕ) : ℝ) ≤ (M : ℝ) ^ γ := by
        have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hk_mem.1
        have hM_cast : ((k - 1 + 1 + (M - k) : ℕ) : ℝ) = (M : ℝ) := by
          exact_mod_cast (by omega : k - 1 + 1 + (M - k) = M)
        have h := nat_add_rpow_ge_add_nat_of_one_le hγ (k - 1) (M - k)
        rwa [hk_cast, hM_cast] at h
      dsimp [lam, qg]
      rw [← Real.exp_neg, neg_mul, neg_neg, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hk_le : (k : ℝ) ^ γ ≤ (M : ℝ) ^ γ - ((M - k : ℕ) : ℝ) := by linarith
      nlinarith [hμ, hk_le]
    have hgeom : ∑ k ∈ Finset.Icc 1 M, qg ^ (M - k) ≤ (1 - qg)⁻¹ := by
      have himg : (Finset.Icc 1 M).image (fun k ↦ M - k) ⊆ Finset.range M := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        have hk_mem := Finset.mem_Icc.mp hk
        rw [Finset.mem_range]
        omega
      have heq : ∑ k ∈ Finset.Icc 1 M, qg ^ (M - k) =
          ∑ j ∈ (Finset.Icc 1 M).image (fun k ↦ M - k), qg ^ j :=
        (Finset.sum_image (f := fun j : ℕ ↦ qg ^ j) fun a ha b hb hab ↦ by
          have ha_mem := Finset.mem_Icc.mp ha
          have hb_mem := Finset.mem_Icc.mp hb
          omega).symm
      rw [heq]
      exact ((Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity).trans
        ((summable_geometric_of_lt_one hqg_pos.le hqg_lt1).sum_le_tsum (Finset.range M)
          fun _ _ ↦ by positivity)).trans_eq (tsum_geometric_of_lt_one hqg_pos.le hqg_lt1)
    calc ∑ k ∈ Finset.Icc 1 M, (lam k)⁻¹
        ≤ ∑ k ∈ Finset.Icc 1 M, Real.exp (μ * (M : ℝ) ^ γ) * qg ^ (M - k) :=
          Finset.sum_le_sum hterm
      _ = Real.exp (μ * (M : ℝ) ^ γ) * ∑ k ∈ Finset.Icc 1 M, qg ^ (M - k) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (μ * (M : ℝ) ^ γ) * (1 - qg)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
  have hφ_norm : ‖φ₁‖ ≤ 1 := by
    have hbound := norm_trigInvMultiplier_le_sum (lam := lam) β (r₁ := r₁)
      (fun k _ ↦ Real.exp_pos _) M f
    have h1 : Real.exp (μ * (M : ℝ) ^ γ) * Real.exp (-μ * (M : ℝ) ^ γ) = 1 := by
      rw [← Real.exp_add, show μ * (M : ℝ) ^ γ + -μ * (M : ℝ) ^ γ = 0 by ring, Real.exp_zero]
    have h1qg : 1 - qg ≠ 0 := (sub_pos.mpr hqg_lt1).ne'
    calc ‖φ₁‖ ≤ (∑ k ∈ Finset.Icc 1 M, (lam k)⁻¹) * (8 * ‖f‖) := hbound
      _ ≤ (Real.exp (μ * (M : ℝ) ^ γ) * (1 - qg)⁻¹) * (8 * r₀) :=
          mul_le_mul hinv_sum (mul_le_mul_of_nonneg_left hf_norm (by norm_num))
            (by positivity) (by positivity)
      _ = (Real.exp (μ * (M : ℝ) ^ γ) * Real.exp (-μ * (M : ℝ) ^ γ)) *
            ((1 - qg)⁻¹ * (1 - qg)) := by dsimp [r₀]; ring
      _ = 1 := by rw [h1, inv_mul_cancel₀ h1qg, mul_one]
  rw [mem_multiplierClassHaar_iff]
  exact ⟨φ₁, hφ_norm,
    isShiftedMultiplierOf_trigInvMultiplier β (fun k _ ↦ (Real.exp_pos _).ne') hf_range⟩

end TrigKolmogorovLowerBounds

end Papers.arxiv_2402_05475
