module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.WeightedEllipticBochner
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# $C_c^1$ Inclusion and Lax--Milgram Weak Drift-Laplacian Solver on `WeightedH1`

Inclusion of compactly supported $C^1$ scalar functions into `WeightedH1 μ` and Lax--Milgram
existence of weak drift-Laplacian solutions on `WeightedH1 μ` for mean-zero $L^2(\mu)$ sources,
supporting Proposition 1 Part B of Thomas A. Courtade and Max Fathi, *Stability of the
Poincaré--Korn inequality* (`arXiv:2405.01441v1`, `main.tex`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01441.WeightedH1.ofContDiffCompactSupport`: inclusion of $C_c^1$ scalar
  functions into `WeightedH1 μ`.
- `Papers.arxiv_2405_01441.WeightedH1.exists_weak_drift_laplacian_sol`: Lax--Milgram weak
  drift-Laplacian solver on `WeightedH1 μ` for mean-zero right-hand sides $f_0 \in L^2_0(\mu)$.

## Source correspondence

- `main.tex`, Proposition 1 (`lines 109--113`), citing
  Carrapatoso--Dolbeault--Hérau--Mischler--Mouhot `[CDHMM, Theorem 1]`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  RealInnerProductSpace

private lemma hasCompactSupport_of_zero_off' {α β : Type*} [TopologicalSpace α] [T2Space α]
    [Zero β] {K : Set α} (hK : IsCompact K) {f : α → β} (hf : ∀ x ∉ K, f x = 0) :
    HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
    by_contra fun hxK ↦ hx (hf x hxK)

private lemma hasCompactSupport_gradient_of' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (gradient u) :=
  hasCompactSupport_of_zero_off' (hu.fderiv ℝ).isCompact fun x hx ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hf0 : fderiv ℝ u x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [inner_gradient_left, hf0, zero_apply, inner_zero_left]

/-! ### 3. $C_c^1$ Inclusion and Weak Drift-Laplacian Solver on `WeightedH1 μ` -/

namespace WeightedH1

private lemma exists_weightedH1_of_tendsto_ofTestFunction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (β : ℕ → 𝓓((⊤ : Opens E), ℝ)) (v : Lp ℝ 2 μ) (w : Lp E 2 μ)
    (hv : Tendsto (fun k ↦ valL (ofTestFunction (β k) : WeightedH1 μ)) atTop (𝓝 v))
    (hw : Tendsto (fun k ↦ gradL (ofTestFunction (β k) : WeightedH1 μ)) atTop (𝓝 w)) :
    ∃ θ : WeightedH1 μ, valL θ = v ∧ gradL θ = w := by
  let θk : ℕ → WeightedH1 μ := fun k ↦ ofTestFunction (β k)
  have hcauchy : CauchySeq θk := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hw.cauchySeq (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun j hj k hk ↦ ?_⟩
    have hd₁ : ‖valL (θk j) - valL (θk k)‖ < ε / 2 := by
      simpa only [dist_eq_norm] using
        hN₁ j ((le_max_left N₁ N₂).trans hj) k ((le_max_left N₁ N₂).trans hk)
    have hd₂ : ‖gradL (θk j) - gradL (θk k)‖ < ε / 2 := by
      simpa only [dist_eq_norm] using
        hN₂ j ((le_max_right N₁ N₂).trans hj) k ((le_max_right N₁ N₂).trans hk)
    have hsq : ‖θk j - θk k‖ ^ 2 =
        ‖valL (θk j) - valL (θk k)‖ ^ 2 + ‖gradL (θk j) - gradL (θk k)‖ ^ 2 := by
      rw [norm_sq_eq, map_sub, map_sub]
    have hle : ‖θk j - θk k‖ ≤ ‖valL (θk j) - valL (θk k)‖ + ‖gradL (θk j) - gradL (θk k)‖ := by
      nlinarith [norm_nonneg (θk j - θk k), norm_nonneg (valL (θk j) - valL (θk k)),
        norm_nonneg (gradL (θk j) - gradL (θk k))]
    rw [dist_eq_norm]
    linarith
  obtain ⟨θ, hθ⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨θ, tendsto_nhds_unique ((valL.continuous.tendsto θ).comp hθ) hv,
    tendsto_nhds_unique ((gradL.continuous.tendsto θ).comp hθ) hw⟩

/-- Any $C^1$ compactly supported scalar function belongs to `WeightedH1 μ` under
$d\mu = e^{-\phi}\,dx$. -/
theorem ofContDiffCompactSupport {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Continuous φ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasureOnCompacts μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∃ θ : WeightedH1 μ, valL θ =ᵐ[μ] g ∧ gradL θ =ᵐ[μ] gradient g := by
  let E := EuclideanSpace ℝ (Fin n)
  have hg' : ContDiff ℝ 1 (g : E → ℝ) := hg
  have hgrad_cont : Continuous (gradient (g : E → ℝ)) :=
    ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).continuous.comp
      (hg'.continuous_fderiv one_ne_zero)
  have hgrad_supp : HasCompactSupport (gradient (g : E → ℝ)) := hasCompactSupport_gradient_of' hgc
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : E)
  obtain ⟨R', hR'⟩ := hgrad_supp.isCompact.isBounded.subset_closedBall (0 : E)
  let R₀ : ℝ := max (max R R') 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hg_sub : tsupport (g : E → ℝ) ⊆ Metric.closedBall (0 : E) R₀ :=
    hR.trans (Metric.closedBall_subset_closedBall
      ((le_max_left R R').trans (le_max_left _ 1)))
  have hgg_sub : tsupport (gradient (g : E → ℝ)) ⊆ Metric.closedBall (0 : E) R₀ :=
    hR'.trans (Metric.closedBall_subset_closedBall
      ((le_max_right R R').trans (le_max_left _ 1)))
  let ζ : ContDiffBump (0 : E) :=
    { rIn := R₀
      rOut := R₀ + 1
      rIn_pos := hR₀_pos
      rIn_lt_rOut := by linarith }
  obtain ⟨Bζ, hBζ_nn, _, hgradζ⟩ := (ζ.contDiff (n := 1)).exists_abs_le_and_norm_gradient_le
    ζ.hasCompactSupport
  -- Embed `g` into `TauCeti.W1p volume ⊤ 2` and approximate in `W^{1,2}(ℝⁿ)`.
  have hg_vol : MemLp (g : E → ℝ) 2 (volume.restrict ((⊤ : Opens E) : Set E)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact hg'.continuous.memLp_of_hasCompactSupport hgc
  have hgg_vol : MemLp (gradient (g : E → ℝ)) 2 (volume.restrict ((⊤ : Opens E) : Set E)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact hgrad_cont.memLp_of_hasCompactSupport hgrad_supp
  have hweak : TauCeti.HasWeakFDerivOn volume (⊤ : Opens E) (hg_vol.toLp g)
      (fun x ↦ innerSL ℝ (hgg_vol.toLp (gradient g) x)) := by
    have hcl : TauCeti.HasWeakFDerivOn volume (⊤ : Opens E) (g : E → ℝ) (fderiv ℝ (g : E → ℝ)) :=
      TauCeti.hasWeakFDerivOn_of_differentiableOn
        (((hg'.continuous_fderiv one_ne_zero).locallyIntegrable).locallyIntegrableOn _)
        fun x _ ↦ hg'.differentiable one_ne_zero x
    refine (hcl.congr_ae hg_vol.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hgg_vol.coeFn_toLp] with x hx
    ext v
    change (fderiv ℝ (g : E → ℝ) x) v = ⟪(hgg_vol.toLp (gradient (g : E → ℝ)) : E → E) x, v⟫_ℝ
    rw [hx, inner_gradient_left]
  let g_top : TauCeti.W1p volume (⊤ : Opens E) 2 :=
    TauCeti.W1p.mk (hg_vol.toLp g) (hgg_vol.toLp (gradient g)) hweak
  obtain ⟨α, hα_tend⟩ : ∃ α : ℕ → 𝓓((⊤ : Opens E), ℝ),
      Tendsto (fun k ↦ TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 (α k))
        atTop (𝓝 g_top) := by
    have hdense := TauCeti.W1p.denseRange_ofTestFunctionₗ_top (E := E) (mu := volume)
      (p := 2) (by norm_num) g_top
    have hdist (k : ℕ) : ∃ φk : 𝓓((⊤ : Opens E), ℝ),
        dist (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 φk) g_top <
          ((k : ℝ) + 1)⁻¹ := by
      obtain ⟨y, ⟨φk, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hdense ((k : ℝ) + 1)⁻¹ (by positivity)
      exact ⟨φk, by rwa [dist_comm]⟩
    choose α hα using hdist
    refine ⟨α, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (hα k).trans_le ?_⟩
    rw [one_div] at hN
    exact (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN.le
  let β : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun k ↦
    ⟨fun x ↦ ζ x * α k x, ζ.contDiff.mul (α k).contDiff,
      (α k).hasCompactSupport.mul_left, Set.subset_univ _⟩
  have hg_μ : MemLp (g : E → ℝ) 2 μ := hg'.continuous.memLp_of_hasCompactSupport hgc
  have hgg_μ : MemLp (gradient (g : E → ℝ)) 2 μ :=
    hgrad_cont.memLp_of_hasCompactSupport hgrad_supp
  let g_val : Lp ℝ 2 μ := hg_μ.toLp g
  let g_grad : Lp E 2 μ := hgg_μ.toLp (gradient g)
  let θk : ℕ → WeightedH1 μ := fun k ↦ ofTestFunction (β k)
  -- Uniform density bound on `closedBall 0 (R₀ + 1)`.
  have hcomp_B : IsCompact (Metric.closedBall (0 : E) (R₀ + 1)) :=
    isCompact_closedBall 0 (R₀ + 1)
  have hne_B : (Metric.closedBall (0 : E) (R₀ + 1)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨x₀, _, hx₀⟩ := hcomp_B.exists_isMaxOn hne_B
    (Real.continuous_exp.comp hφ.neg).continuousOn
  let Mφ : ℝ := Real.exp (-φ x₀)
  have hMφ_pos : 0 < Mφ := Real.exp_pos _
  have hva : volume ≪ μ := by
    have hmeas : Measurable (fun x : E ↦ ENNReal.ofReal (Real.exp (-φ x))) :=
      (Real.continuous_exp.comp hφ.neg).measurable.ennreal_ofReal
    refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
    rw [hμ, withDensity_apply _ hs, lintegral_eq_zero_iff hmeas] at hμs
    have hae0 : ∀ᵐ x ∂volume.restrict s, False := by
      filter_upwards [hμs] with x hx
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos (-φ x))).ne' hx
    rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hae0
  have hζg_val (x : E) : ζ x * g x = g x := by
    by_cases hx : x ∈ tsupport (g : E → ℝ)
    · rw [ζ.one_of_mem_closedBall (hg_sub hx), one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hζg_grad (x : E) :
      ζ x • gradient (g : E → ℝ) x + g x • gradient ζ x = gradient (g : E → ℝ) x := by
    have hd : HasGradientAt (fun y : E ↦ ζ y * g y)
        (ζ x • gradient (g : E → ℝ) x + g x • gradient ζ x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h1 := ((ζ.contDiff (n := 1)).differentiable one_ne_zero x).hasGradientAt.hasFDerivAt
      have h2 := (hg'.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt
      refine (h1.mul h2).congr_fderiv ?_
      ext v
      dsimp only [E] at *
      simp only [add_apply, smul_apply,
        InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left,
        RCLike.conj_to_real, smul_eq_mul]
    rw [funext hζg_val] at hd
    exact hd.gradient.symm
  have hgrad_β (k : ℕ) (x : E) :
      gradient (β k : E → ℝ) x =
        ζ x • gradient (α k : E → ℝ) x + α k x • gradient ζ x := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := ((ζ.contDiff (n := 1)).differentiable one_ne_zero x).hasGradientAt.hasFDerivAt
    have h2 := ((α k).contDiff.differentiable (by simp) x).hasGradientAt.hasFDerivAt
    refine (h1.mul h2).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul]
  have hgradζ_out (x : E) (hxB : x ∉ Metric.closedBall (0 : E) (R₀ + 1)) :
      gradient ζ x = 0 := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hf0 : fderiv ℝ (ζ : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport fun hf ↦
      hxB (ζ.tsupport_eq ▸ tsupport_fderiv_subset ℝ hf)
    rw [inner_gradient_left, hf0, zero_apply, inner_zero_left]
  have hζ_out (x : E) (hxB : x ∉ Metric.closedBall (0 : E) (R₀ + 1)) : ζ x = 0 := by
    have hx_ball : x ∉ Metric.ball (0 : E) (R₀ + 1) :=
      fun hb ↦ hxB (Metric.ball_subset_closedBall hb)
    by_contra hne
    exact hx_ball (ζ.support_eq ▸ Function.mem_support.mpr hne)
  have hpt_le (k : ℕ) (x : E) :
      Real.exp (-φ x) * (((β k : E → ℝ) x - g x) ^ 2 +
        ‖gradient (β k : E → ℝ) x - gradient (g : E → ℝ) x‖ ^ 2) ≤
      Mφ * ((1 + 2 * Bζ ^ 2) * ((α k : E → ℝ) x - g x) ^ 2 +
        2 * ‖gradient (α k : E → ℝ) x - gradient (g : E → ℝ) x‖ ^ 2) := by
    by_cases hxB : x ∈ Metric.closedBall (0 : E) (R₀ + 1)
    · have hexp : Real.exp (-φ x) ≤ Mφ := hx₀ hxB
      have hζ1 : |ζ x| ≤ 1 := abs_le.mpr ⟨by linarith [ζ.nonneg' x], ζ.le_one⟩
      have hv_eq : (β k : E → ℝ) x - g x = ζ x * ((α k : E → ℝ) x - g x) := by
        change ζ x * α k x - g x = _
        conv_lhs => rw [← hζg_val x]
        ring
      have hg_eq : gradient (β k : E → ℝ) x - gradient (g : E → ℝ) x =
          ζ x • (gradient (α k : E → ℝ) x - gradient (g : E → ℝ) x) +
            ((α k : E → ℝ) x - g x) • gradient ζ x := by
        rw [hgrad_β k x]
        conv_lhs => rw [← hζg_grad x]
        module
      have hv_sq : ((β k : E → ℝ) x - g x) ^ 2 ≤ ((α k : E → ℝ) x - g x) ^ 2 := by
        rw [hv_eq, mul_pow]
        have hζ2 : ζ x ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hζ1 2
        nlinarith [sq_nonneg ((α k : E → ℝ) x - g x)]
      have hg_sq : ‖gradient (β k : E → ℝ) x - gradient (g : E → ℝ) x‖ ^ 2 ≤
          2 * ‖gradient (α k : E → ℝ) x - gradient (g : E → ℝ) x‖ ^ 2 +
            2 * Bζ ^ 2 * ((α k : E → ℝ) x - g x) ^ 2 := by
        rw [hg_eq]
        let A := ‖ζ x • (gradient (α k : E → ℝ) x - gradient (g : E → ℝ) x)‖
        let B := ‖((α k : E → ℝ) x - g x) • gradient ζ x‖
        have htri : ‖ζ x • (gradient (α k : E → ℝ) x - gradient (g : E → ℝ) x) +
            ((α k : E → ℝ) x - g x) • gradient ζ x‖ ≤ A + B := norm_add_le _ _
        have hAB : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A - B)]
        have hA : A ≤ ‖gradient (α k : E → ℝ) x - gradient (g : E → ℝ) x‖ := by
          dsimp [A]; rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) hζ1
        have hB : B ≤ |(α k : E → ℝ) x - g x| * Bζ := by
          dsimp [B]; rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hgradζ x) (abs_nonneg _)
        have hA2 : A ^ 2 ≤ ‖gradient (α k : E → ℝ) x - gradient (g : E → ℝ) x‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hA 2
        have hB2 : B ^ 2 ≤ Bζ ^ 2 * ((α k : E → ℝ) x - g x) ^ 2 := by
          calc B ^ 2 ≤ (|(α k : E → ℝ) x - g x| * Bζ) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hB 2
            _ = Bζ ^ 2 * ((α k : E → ℝ) x - g x) ^ 2 := by rw [mul_pow, sq_abs]; ring
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by linarith)
      have hsum_le : ((β k : E → ℝ) x - g x) ^ 2 +
          ‖gradient (β k : E → ℝ) x - gradient (g : E → ℝ) x‖ ^ 2 ≤
          (1 + 2 * Bζ ^ 2) * ((α k : E → ℝ) x - g x) ^ 2 +
            2 * ‖gradient (α k : E → ℝ) x - gradient (g : E → ℝ) x‖ ^ 2 := by linarith
      exact mul_le_mul hexp hsum_le (add_nonneg (sq_nonneg _) (sq_nonneg _)) hMφ_pos.le
    · have hζ0 := hζ_out x hxB
      have hgradζ0 := hgradζ_out x hxB
      have hxR₀ : x ∉ Metric.closedBall (0 : E) R₀ := fun hr ↦
        hxB (Metric.closedBall_subset_closedBall (by linarith) hr)
      have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hxR₀ (hg_sub h))
      have hgg0 : gradient (g : E → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h ↦ hxR₀ (hgg_sub h))
      have hβ0 : (β k : E → ℝ) x = 0 := by change ζ x * α k x = 0; simp [hζ0]
      have hgβ0 : gradient (β k : E → ℝ) x = 0 := by rw [hgrad_β, hζ0, hgradζ0]; simp
      rw [hβ0, hg0, hgβ0, hgg0]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_zero,
        add_zero, mul_zero]
      positivity
  have hnorm_le (k : ℕ) :
      ‖valL (θk k) - g_val‖ ^ 2 + ‖gradL (θk k) - g_grad‖ ^ 2 ≤
        Mφ * ((1 + 2 * Bζ ^ 2) *
          ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 (α k)) -
            TauCeti.W1p.value g_top‖ ^ 2 +
          2 * ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 (α k)) -
            TauCeti.W1p.gradient g_top‖ ^ 2) := by
    have hv_lhs : ‖valL (θk k) - g_val‖ ^ 2 =
        ∫ x, Real.exp (-φ x) * ((β k : E → ℝ) x - g x) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, integral_withDensity_exp_neg hφ hμ]
      refine integral_congr_ae ?_
      filter_upwards [hva.ae_eq (Lp.coeFn_sub (valL (θk k)) g_val),
        hva.ae_eq (valL_ofTestFunction (β k)), hva.ae_eq hg_μ.coeFn_toLp] with x hsub hx1 hx2
      simp only [smul_eq_mul]
      rw [hsub, Pi.sub_apply, hx1, hx2, Real.norm_eq_abs, sq_abs]
    have hg_lhs : ‖gradL (θk k) - g_grad‖ ^ 2 =
        ∫ x, Real.exp (-φ x) * ‖gradient (β k : E → ℝ) x - gradient (g : E → ℝ) x‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, integral_withDensity_exp_neg hφ hμ]
      refine integral_congr_ae ?_
      filter_upwards [hva.ae_eq (Lp.coeFn_sub (gradL (θk k)) g_grad),
        hva.ae_eq (gradL_ofTestFunction (β k)), hva.ae_eq hgg_μ.coeFn_toLp] with x hsub hx1 hx2
      simp only [smul_eq_mul]
      rw [hsub, Pi.sub_apply, hx1, hx2]
    have hv_norm :
        ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 (α k)) -
          TauCeti.W1p.value g_top‖ ^ 2 = ∫ x, ((α k : E → ℝ) x - g x) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      simp only [Opens.coe_top, Measure.restrict_univ]
      have ha1 := TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (α k)
      have ha2 : (TauCeti.W1p.value g_top : E → ℝ) =ᵐ[volume] g := by
        dsimp [g_top]; rw [TauCeti.W1p.value_mk]
        simpa [Opens.coe_top, Measure.restrict_univ] using hg_vol.coeFn_toLp
      have hsub := Lp.coeFn_sub
        (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 (α k)))
        (TauCeti.W1p.value g_top)
      simp only [Opens.coe_top, Measure.restrict_univ] at hsub
      refine integral_congr_ae ?_
      filter_upwards [hsub, ha1, ha2] with x hx h1 h2
      rw [hx, Pi.sub_apply, h1, h2, Real.norm_eq_abs, sq_abs]
    have hg_norm :
        ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 (α k)) -
          TauCeti.W1p.gradient g_top‖ ^ 2 =
          ∫ x, ‖gradient (α k : E → ℝ) x - gradient (g : E → ℝ) x‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      simp only [Opens.coe_top, Measure.restrict_univ]
      have ha1 := TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (α k)
      have ha2 : (TauCeti.W1p.gradient g_top : E → E) =ᵐ[volume] gradient (g : E → ℝ) := by
        dsimp [g_top]; rw [TauCeti.W1p.gradient_mk]
        simpa [Opens.coe_top, Measure.restrict_univ] using hgg_vol.coeFn_toLp
      have hsub := Lp.coeFn_sub
        (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 (α k)))
        (TauCeti.W1p.gradient g_top)
      simp only [Opens.coe_top, Measure.restrict_univ] at hsub
      refine integral_congr_ae ?_
      filter_upwards [hsub, ha1, ha2] with x hx h1 h2
      rw [hx, Pi.sub_apply, h1, h2]
    have hint_lhs₁ : Integrable (fun x ↦ Real.exp (-φ x) * ((β k : E → ℝ) x - g x) ^ 2) volume :=
      ((Real.continuous_exp.comp hφ.neg).mul
        (((β k).continuous.sub hg'.continuous).pow 2)).integrable_of_hasCompactSupport <|
        hasCompactSupport_of_zero_off' hcomp_B fun x hxB ↦ by
          have hxR₀ : x ∉ Metric.closedBall (0 : E) R₀ := fun hr ↦
            hxB (Metric.closedBall_subset_closedBall (by linarith) hr)
          have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hxR₀ (hg_sub h))
          have hβ0 : (β k : E → ℝ) x = 0 := by change ζ x * α k x = 0; simp [hζ_out x hxB]
          simp [hβ0, hg0]
    have hint_lhs₂ : Integrable (fun x ↦ Real.exp (-φ x) *
        ‖gradient (β k : E → ℝ) x - gradient (g : E → ℝ) x‖ ^ 2) volume := by
      have hgb_cont : Continuous (gradient (β k : E → ℝ)) :=
        ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).continuous.comp
          ((β k).contDiff.continuous_fderiv (by simp))
      refine ((Real.continuous_exp.comp hφ.neg).mul
        ((hgb_cont.sub hgrad_cont).norm.pow 2)).integrable_of_hasCompactSupport ?_
      refine hasCompactSupport_of_zero_off' hcomp_B fun x hxB ↦ ?_
      have hxR₀ : x ∉ Metric.closedBall (0 : E) R₀ := fun hr ↦
        hxB (Metric.closedBall_subset_closedBall (by linarith) hr)
      have hgg0 : gradient (g : E → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h ↦ hxR₀ (hgg_sub h))
      have hgβ0 : gradient (β k : E → ℝ) x = 0 := by
        rw [hgrad_β, hζ_out x hxB, hgradζ_out x hxB]; simp
      simp [hgβ0, hgg0]
    have hint_v : Integrable (fun x ↦ ((α k : E → ℝ) x - g x) ^ 2) volume :=
      (((α k).continuous.sub hg'.continuous).pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_of_zero_off' ((α k).hasCompactSupport.isCompact.union hgc.isCompact)
          fun x hx ↦ by
            have h1 : (α k : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport
              fun h ↦ hx (Set.mem_union_left _ h)
            have h2 : g x = 0 := image_eq_zero_of_notMem_tsupport
              fun h ↦ hx (Set.mem_union_right _ h)
            simp [h1, h2])
    have hint_g :
        Integrable (fun x ↦ ‖gradient (α k : E → ℝ) x - gradient (g : E → ℝ) x‖ ^ 2) volume := by
      have hga_cont : Continuous (gradient (α k : E → ℝ)) :=
        ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).continuous.comp
          ((α k).contDiff.continuous_fderiv (by simp))
      refine ((hga_cont.sub hgrad_cont).norm.pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_of_zero_off'
          ((hasCompactSupport_gradient_of' (α k).hasCompactSupport).isCompact.union
            hgrad_supp.isCompact) fun x hx ↦ ?_)
      have h1 : gradient (α k : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport
        fun h ↦ hx (Set.mem_union_left _ h)
      have h2 : gradient (g : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport
        fun h ↦ hx (Set.mem_union_right _ h)
      simp [h1, h2]
    have hint_rhs : Integrable (fun x ↦ Mφ * ((1 + 2 * Bζ ^ 2) * ((α k : E → ℝ) x - g x) ^ 2 +
        2 * ‖gradient (α k : E → ℝ) x - gradient (g : E → ℝ) x‖ ^ 2)) volume :=
      ((hint_v.const_mul (1 + 2 * Bζ ^ 2)).add (hint_g.const_mul 2)).const_mul Mφ
    rw [hv_lhs, hg_lhs, ← integral_add hint_lhs₁ hint_lhs₂, hv_norm, hg_norm]
    have hcomb : (fun x ↦ Real.exp (-φ x) * ((β k : E → ℝ) x - g x) ^ 2 +
        Real.exp (-φ x) * ‖gradient (β k : E → ℝ) x - gradient (g : E → ℝ) x‖ ^ 2) =
        fun x ↦ Real.exp (-φ x) * (((β k : E → ℝ) x - g x) ^ 2 +
          ‖gradient (β k : E → ℝ) x - gradient (g : E → ℝ) x‖ ^ 2) := by
      funext x; ring
    have hint_lhs : Integrable (fun x ↦ Real.exp (-φ x) * (((β k : E → ℝ) x - g x) ^ 2 +
        ‖gradient (β k : E → ℝ) x - gradient (g : E → ℝ) x‖ ^ 2)) volume :=
      hcomb ▸ hint_lhs₁.add hint_lhs₂
    simp_rw [← mul_add]
    have hle := integral_mono hint_lhs hint_rhs (hpt_le k)
    rwa [integral_const_mul, integral_add (hint_v.const_mul _) (hint_g.const_mul _),
      integral_const_mul, integral_const_mul] at hle
  have htend_v : Tendsto
      (fun k ↦ ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 (α k)) -
        TauCeti.W1p.value g_top‖ ^ 2) atTop (𝓝 0) := by
    have h := (TauCeti.W1p.valueL.continuous.tendsto g_top).comp hα_tend
    simp only [Function.comp_def, TauCeti.W1p.valueL_apply] at h
    rw [tendsto_iff_norm_sub_tendsto_zero] at h
    simpa using h.pow 2
  have htend_g : Tendsto
      (fun k ↦ ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 (α k)) -
        TauCeti.W1p.gradient g_top‖ ^ 2) atTop (𝓝 0) := by
    have h := (TauCeti.W1p.gradientL.continuous.tendsto g_top).comp hα_tend
    simp only [Function.comp_def, TauCeti.W1p.gradientL_apply] at h
    rw [tendsto_iff_norm_sub_tendsto_zero] at h
    simpa using h.pow 2
  have htend_rhs : Tendsto (fun k ↦ Mφ * ((1 + 2 * Bζ ^ 2) *
      ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 (α k)) -
        TauCeti.W1p.value g_top‖ ^ 2 +
      2 * ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 (α k)) -
        TauCeti.W1p.gradient g_top‖ ^ 2)) atTop (𝓝 0) := by
    simpa using ((htend_v.const_mul (1 + 2 * Bζ ^ 2)).add (htend_g.const_mul 2)).const_mul Mφ
  have hv_sq_tend : Tendsto (fun k ↦ ‖valL (θk k) - g_val‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
      (fun _ ↦ sq_nonneg _) fun k ↦
        (le_add_of_nonneg_right (sq_nonneg _)).trans (hnorm_le k)
  have hg_sq_tend : Tendsto (fun k ↦ ‖gradL (θk k) - g_grad‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
      (fun _ ↦ sq_nonneg _) fun k ↦
        (le_add_of_nonneg_left (sq_nonneg _)).trans (hnorm_le k)
  have hv_tend : Tendsto (fun k ↦ valL (θk k)) atTop (𝓝 g_val) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.sqrt_sq (norm_nonneg _)] using hv_sq_tend.sqrt
  have hg_tend : Tendsto (fun k ↦ gradL (θk k)) atTop (𝓝 g_grad) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.sqrt_sq (norm_nonneg _)] using hg_sq_tend.sqrt
  obtain ⟨θ, hθv, hθg⟩ :=
    exists_weightedH1_of_tendsto_ofTestFunction β g_val g_grad hv_tend hg_tend
  exact ⟨θ, hθv ▸ hg_μ.coeFn_toLp, hθg ▸ hgg_μ.coeFn_toLp⟩

private lemma exists_const_weightedH1 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] [IsFiniteMeasureOnCompacts μ] (c : ℝ) :
    ∃ cH1 : WeightedH1 μ, valL cH1 =ᵐ[μ] (fun _ ↦ c) ∧ gradL cH1 = 0 := by
  let c_lp : Lp ℝ 2 μ := (memLp_const c).toLp (fun _ ↦ c)
  let χ : ContDiffBump (0 : E) :=
    { rIn := 1
      rOut := 2
      rIn_pos := zero_lt_one
      rIn_lt_rOut := one_lt_two }
  obtain ⟨Bχ, _, _, hgradχ⟩ := (χ.contDiff (n := 1)).exists_abs_le_and_norm_gradient_le
    χ.hasCompactSupport
  let r : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hr_pos (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    simpa [r, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let βc : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun k ↦
    { toFun := fun x ↦ c * χ (r k • x)
      contDiff' := contDiff_const.mul (χ.contDiff.comp (contDiff_const.smul contDiff_id))
      hasCompactSupport' := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : E) (2 * ((k : ℝ) + 1))) fun x hx ↦ ?_
        rw [Function.mem_support] at hx
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hlt
        push Not at hlt
        have hdist : χ.rOut ≤ dist (r k • x) 0 := by
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (hr_pos k).le]
          dsimp only [χ, r]
          have hne : (k : ℝ) + 1 ≠ 0 := by positivity
          have heq : 2 * ((k : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ = 2 := by field_simp
          nlinarith [hr_pos k]
        exact hx (by simp [χ.zero_of_le_dist hdist])
      tsupport_subset' := Set.subset_univ _ }
  have hβc_grad (k : ℕ) (x : E) :
      gradient (βc k : E → ℝ) x = (c * r k) • gradient χ (r k • x) := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun y : E ↦ r k • y) (r k • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul (r k)
    have h2 := ((χ.contDiff (n := 1)).differentiable one_ne_zero
      (r k • x)).hasGradientAt.hasFDerivAt
    refine ((h2.comp x h1).const_mul c).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, smul_eq_mul]
    ring
  have hc_val_tend :
      Tendsto (fun k ↦ valL (ofTestFunction (βc k) : WeightedH1 μ)) atTop (𝓝 c_lp) := by
    have hsq_tend : Tendsto
        (fun k ↦ ‖valL (ofTestFunction (βc k) : WeightedH1 μ) - c_lp‖ ^ 2) atTop (𝓝 0) := by
      have heq (k : ℕ) :
          ‖valL (ofTestFunction (βc k) : WeightedH1 μ) - c_lp‖ ^ 2 =
            ∫ x, ((βc k : E → ℝ) x - c) ^ 2 ∂μ := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (valL (ofTestFunction (βc k) : WeightedH1 μ)) c_lp,
          valL_ofTestFunction (βc k), (memLp_const c).coeFn_toLp] with x hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2, Real.norm_eq_abs, sq_abs]
      simp_rw [heq]
      have h0_eq : (0 : ℝ) = ∫ _ : E, (0 : ℝ) ∂μ := (integral_zero E ℝ).symm
      rw [h0_eq]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ c ^ 2)
        (fun k ↦ (((βc k).continuous.sub continuous_const).pow 2).aestronglyMeasurable)
        (integrable_const (c ^ 2)) (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hχ1 : |χ (r k • x) - 1| ≤ 1 :=
          abs_le.mpr ⟨by linarith [χ.nonneg' (r k • x)], by linarith [χ.le_one (x := r k • x)]⟩
        have hsub_eq : (βc k : E → ℝ) x - c = c * (χ (r k • x) - 1) := by
          change c * χ (r k • x) - c = _; ring
        rw [hsub_eq, mul_pow]
        have h2 : (χ (r k • x) - 1) ^ 2 ≤ 1 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hχ1 2
        nlinarith [sq_nonneg c]
      · have h0 : Tendsto (fun k ↦ r k • x) atTop (𝓝 0) := by
          simpa using hr_tend.smul_const x
        have hev : ∀ᶠ k in atTop, ((βc k : E → ℝ) x - c) ^ 2 = 0 := by
          filter_upwards [Metric.tendsto_nhds.mp h0 1 zero_lt_one] with k hk
          rw [dist_zero_right] at hk
          have h1 : χ (r k • x) = 1 := χ.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, dist_zero_right]; exact hk.le)
          change (c * χ (r k • x) - c) ^ 2 = 0
          rw [h1]; ring
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tend.sqrt
  have hc_grad_tend :
      Tendsto (fun k ↦ gradL (ofTestFunction (βc k) : WeightedH1 μ)) atTop (𝓝 0) := by
    have hsq_tend : Tendsto
        (fun k ↦ ‖gradL (ofTestFunction (βc k) : WeightedH1 μ) - 0‖ ^ 2) atTop (𝓝 0) := by
      have hle (k : ℕ) :
          ‖gradL (ofTestFunction (βc k) : WeightedH1 μ) - 0‖ ^ 2 ≤
            (c ^ 2 * Bχ ^ 2) * (r k) ^ 2 := by
        rw [sub_zero, ← Lp.integral_norm_sq_eq_norm_sq]
        have hae : (fun x ↦ ‖gradL (ofTestFunction (βc k) : WeightedH1 μ) x‖ ^ 2) =ᵐ[μ]
            fun x ↦ ‖gradient (βc k : E → ℝ) x‖ ^ 2 :=
          (gradL_ofTestFunction (βc k)).mono fun x hx ↦ by dsimp only; rw [hx]
        rw [integral_congr_ae hae]
        have hgb_cont : Continuous (gradient (βc k : E → ℝ)) :=
          ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
            ).continuous.comp ((βc k).contDiff.continuous_fderiv (by simp))
        have hint : Integrable (fun x ↦ ‖gradient (βc k : E → ℝ) x‖ ^ 2) μ :=
          Integrable.of_bound (hgb_cont.norm.pow 2).aestronglyMeasurable
            ((c ^ 2 * Bχ ^ 2) * (r k) ^ 2) (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _), hβc_grad k x, norm_smul, Real.norm_eq_abs,
                abs_mul, _root_.abs_of_pos (hr_pos k), mul_pow, mul_pow, sq_abs]
              calc c ^ 2 * r k ^ 2 * ‖gradient χ (r k • x)‖ ^ 2
                  ≤ c ^ 2 * r k ^ 2 * Bχ ^ 2 :=
                    mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (norm_nonneg _) (hgradχ _) 2) (by positivity)
                _ = (c ^ 2 * Bχ ^ 2) * r k ^ 2 := by ring)
        calc ∫ x, ‖gradient (βc k : E → ℝ) x‖ ^ 2 ∂μ
            ≤ ∫ _ : E, (c ^ 2 * Bχ ^ 2) * (r k) ^ 2 ∂μ :=
              integral_mono hint (integrable_const _) fun x ↦ by
                rw [hβc_grad k x, norm_smul, Real.norm_eq_abs, abs_mul,
                  _root_.abs_of_pos (hr_pos k), mul_pow, mul_pow, sq_abs]
                calc c ^ 2 * r k ^ 2 * ‖gradient χ (r k • x)‖ ^ 2
                    ≤ c ^ 2 * r k ^ 2 * Bχ ^ 2 :=
                      mul_le_mul_of_nonneg_left
                        (pow_le_pow_left₀ (norm_nonneg _) (hgradχ _) 2) (by positivity)
                  _ = (c ^ 2 * Bχ ^ 2) * r k ^ 2 := by ring
          _ = (c ^ 2 * Bχ ^ 2) * (r k) ^ 2 := by
              rw [integral_const, probReal_univ, one_smul]
      have hr2 : Tendsto (fun k ↦ (c ^ 2 * Bχ ^ 2) * (r k) ^ 2) atTop (𝓝 0) := by
        simpa using (hr_tend.pow 2).const_mul (c ^ 2 * Bχ ^ 2)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr2
        (fun _ ↦ sq_nonneg _) hle
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tend.sqrt
  obtain ⟨cH1, hc_val_eq, hc_grad⟩ :=
    exists_weightedH1_of_tendsto_ofTestFunction βc c_lp 0 hc_val_tend hc_grad_tend
  exact ⟨cH1, hc_val_eq ▸ (memLp_const c).coeFn_toLp, hc_grad⟩

private lemma exists_laxMilgram_of_grad_mean {H F G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (val : H →L[ℝ] F) (grad : H →L[ℝ] G) (mH1 : H →L[ℝ] ℝ)
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖val u‖ ^ 2 + ‖grad u‖ ^ 2)
    {M : ℝ} (hM_pos : 0 < M)
    (hu_sq : ∀ u : H, ‖u‖ ^ 2 ≤ M * (‖grad u‖ ^ 2 + (mH1 u) ^ 2))
    {c1 : H} (hc1_grad : grad c1 = 0) (hc1_mean : mH1 c1 = 1)
    (f₀ : F) (hf₀_c1 : ⟪f₀, val c1⟫_ℝ = 0) :
    ∃ ψ : H, ∀ θ : H, ⟪grad ψ, grad θ⟫_ℝ = ⟪f₀, val θ⟫_ℝ := by
  have hgrad_le_norm (w : H) : ‖grad w‖ ≤ ‖w‖ := by
    have hsq : ‖grad w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [hnorm]; linarith [sq_nonneg ‖val w‖]
    nlinarith [norm_nonneg (grad w), norm_nonneg w]
  let B₀ : H →ₗ[ℝ] H →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪grad u, grad v⟫_ℝ + mH1 u * mH1 v
          map_add' := fun v₁ v₂ ↦ by simp only [map_add, inner_add_right]; ring
          map_smul' := fun c v ↦ by
            simp only [map_smul, real_inner_smul_right, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          inner_add_left]; ring
      map_smul' := fun c u ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          real_inner_smul_left, smul_eq_mul, RingHom.id_apply]; ring }
  obtain ⟨B, hB_apply⟩ : ∃ B : H →L[ℝ] H →L[ℝ] ℝ,
      ∀ u v : H, B u v = ⟪grad u, grad v⟫_ℝ + mH1 u * mH1 v := by
    refine ⟨B₀.mkContinuous₂ (1 + ‖mH1‖ * ‖mH1‖) fun u v ↦ ?_, fun u v ↦ ?_⟩
    · simp only [B₀, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have h1 : |⟪grad u, grad v⟫_ℝ| ≤ ‖u‖ * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hgrad_le_norm u) (hgrad_le_norm v) (norm_nonneg _) (norm_nonneg _))
      have h2 : |mH1 u * mH1 v| ≤ (‖mH1‖ * ‖mH1‖) * (‖u‖ * ‖v‖) := by
        rw [abs_mul]
        calc |mH1 u| * |mH1 v|
            ≤ (‖mH1‖ * ‖u‖) * (‖mH1‖ * ‖v‖) := by
              simpa only [Real.norm_eq_abs] using
                mul_le_mul (mH1.le_opNorm u) (mH1.le_opNorm v) (norm_nonneg _)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = (‖mH1‖ * ‖mH1‖) * (‖u‖ * ‖v‖) := by ring
      calc |⟪grad u, grad v⟫_ℝ + mH1 u * mH1 v|
          ≤ |⟪grad u, grad v⟫_ℝ| + |mH1 u * mH1 v| := abs_add_le _ _
        _ ≤ ‖u‖ * ‖v‖ + (‖mH1‖ * ‖mH1‖) * (‖u‖ * ‖v‖) := add_le_add h1 h2
        _ = (1 + ‖mH1‖ * ‖mH1‖) * ‖u‖ * ‖v‖ := by ring
    · simp only [LinearMap.mkContinuous₂_apply, B₀, LinearMap.coe_mk, AddHom.coe_mk]
  have hB_coercive : IsCoercive B := by
    refine ⟨1 / M, by positivity, fun u ↦ ?_⟩
    have hBuu : B u u = ‖grad u‖ ^ 2 + (mH1 u) ^ 2 := by
      rw [hB_apply, real_inner_self_eq_norm_sq, ← sq]
    rw [hBuu, div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_iff₀ hM_pos,
      ← sq, mul_comm]
    exact hu_sq u
  let ℓ : StrongDual ℝ H := (innerSL ℝ f₀).comp val
  obtain ⟨ψ, hψ_eq⟩ : ∃ ψ : H, ∀ θ : H, B ψ θ = ℓ θ :=
    ⟨IsCoercive.solutionOfFunctional hB_coercive ℓ,
      IsCoercive.apply_solutionOfFunctional_eq hB_coercive ℓ⟩
  have hℓ_apply (θ : H) : ℓ θ = ⟪f₀, val θ⟫_ℝ := by
    simp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have hmψ0 : mH1 ψ = 0 := by
    have h1 := hψ_eq c1
    rw [hB_apply, hc1_grad, inner_zero_right, zero_add, hc1_mean, mul_one,
      hℓ_apply, hf₀_c1] at h1
    exact h1
  refine ⟨ψ, fun θ ↦ ?_⟩
  have hθ := hψ_eq θ
  rwa [hB_apply, hmψ0, zero_mul, add_zero, hℓ_apply] at hθ

/-- **Lax--Milgram weak drift-Laplacian solver on `WeightedH1 μ`**: under
`Measure.PoincareInequality μ C_P`, for every $f_0 \in L^2(\mu)$ with $\int f_0\,d\mu = 0$, there
exists $\psi \in H^1(\mu)$ such that
$$\int \langle \mathrm{gradL}\ \psi, \mathrm{gradL}\ \theta \rangle\,d\mu =
\int f_0 \cdot \mathrm{valL}\ \theta\,d\mu \quad \forall \theta \in H^1(\mu).$$ -/
theorem exists_weak_drift_laplacian_sol {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] [IsFiniteMeasureOnCompacts μ]
    {C_P : ℝ} (hP : Measure.PoincareInequality μ C_P)
    (f₀ : Lp ℝ 2 μ) (hf₀_mean : ∫ x, f₀ x ∂μ = 0) :
    ∃ ψ : WeightedH1 μ, ∀ θ : WeightedH1 μ,
      ∫ x, ⟪gradL ψ x, gradL θ x⟫_ℝ ∂μ = ∫ x, f₀ x * valL θ x ∂μ := by
  let meanL : Lp ℝ 2 μ →L[ℝ] ℝ := Set.setIntegralLp (𝕜 := ℝ) Set.univ (measure_lt_top μ _)
  have hmean_apply (w : Lp ℝ 2 μ) : meanL w = ∫ x, w x ∂μ := by
    dsimp [meanL]; rw [Set.setIntegralLp_apply, setIntegral_univ]
  let mH1 : WeightedH1 μ →L[ℝ] ℝ := meanL.comp valL
  have hmH1_apply (w : WeightedH1 μ) : mH1 w = ∫ x, valL w x ∂μ := by
    change meanL (valL w) = _; exact hmean_apply (valL w)
  let M : ℝ := max C_P 0 + 1
  have hM_pos : 0 < M := by positivity
  have hu_sq (u : WeightedH1 μ) : ‖u‖ ^ 2 ≤ M * (‖gradL u‖ ^ 2 + (mH1 u) ^ 2) := by
    have hpoinc := variance_le_mul_integral_grad_sq hP u
    rw [← hmH1_apply u] at hpoinc
    have hv_int : Integrable (fun x ↦ valL u x ^ 2) μ := by
      simpa using (Lp.memLp (valL u)).integrable_sq
    have hv_mean_int : Integrable (valL u) μ := (Lp.memLp (valL u)).integrable one_le_two
    have hvar_decomp : ∫ x, (valL u x - mH1 u) ^ 2 ∂μ =
        (∫ x, valL u x ^ 2 ∂μ) - (mH1 u) ^ 2 := by
      have hpt : (fun x ↦ (valL u x - mH1 u) ^ 2) =
          fun x ↦ (valL u x ^ 2 - 2 * mH1 u * valL u x) + (mH1 u) ^ 2 :=
        funext fun x ↦ by ring
      have hmul_int : Integrable (fun x ↦ 2 * mH1 u * valL u x) μ :=
        hv_mean_int.const_mul (2 * mH1 u)
      have h1_int : Integrable (fun x ↦ valL u x ^ 2 - 2 * mH1 u * valL u x) μ :=
        hv_int.sub hmul_int
      have hmul_val : ∫ x, 2 * mH1 u * valL u x ∂μ = 2 * mH1 u * mH1 u := by
        rw [integral_const_mul, ← hmH1_apply u]
      rw [hpt, integral_add h1_int (integrable_const _),
        integral_sub hv_int hmul_int, hmul_val, integral_const, probReal_univ, one_smul]
      ring
    have hv_sq : ‖valL u‖ ^ 2 = ∫ x, valL u x ^ 2 ∂μ := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.integral_norm_sq_eq_norm_sq (valL u)).symm
    have hg_sq : ‖gradL u‖ ^ 2 = ∫ x, ‖gradL u x‖ ^ 2 ∂μ :=
      (Lp.integral_norm_sq_eq_norm_sq (gradL u)).symm
    rw [norm_sq_eq, hv_sq, hg_sq]
    have h1 : C_P * ∫ x, ‖gradL u x‖ ^ 2 ∂μ ≤
        max C_P 0 * ∫ x, ‖gradL u x‖ ^ 2 ∂μ :=
      mul_le_mul_of_nonneg_right (le_max_left C_P 0) (integral_nonneg fun _ ↦ sq_nonneg _)
    have h2 : 0 ≤ max C_P 0 * (mH1 u) ^ 2 := mul_nonneg (le_max_right C_P 0) (sq_nonneg _)
    dsimp [M]; linarith
  obtain ⟨c1, hc1_val, hc1_grad⟩ := exists_const_weightedH1 (μ := μ) 1
  have hc1_mean : mH1 c1 = 1 := by
    rw [hmH1_apply, integral_congr_ae hc1_val, integral_const, probReal_univ, one_smul]
  have hf₀_c1 : ⟪f₀, valL c1⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hcongr : ∫ x, ⟪f₀ x, valL c1 x⟫_ℝ ∂μ = ∫ x, f₀ x ∂μ :=
      integral_congr_ae (hc1_val.mono fun x hx ↦ by
        simp only [hx, RCLike.inner_apply, RCLike.conj_to_real, one_mul])
    rw [hcongr, hf₀_mean]
  obtain ⟨ψ, hψ⟩ := exists_laxMilgram_of_grad_mean valL gradL mH1 norm_sq_eq hM_pos hu_sq
    hc1_grad hc1_mean f₀ hf₀_c1
  refine ⟨ψ, fun θ ↦ ?_⟩
  have hθ := hψ θ
  rw [L2.inner_def, L2.inner_def] at hθ
  refine hθ.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring

end WeightedH1

end Papers.arxiv_2405_01441
