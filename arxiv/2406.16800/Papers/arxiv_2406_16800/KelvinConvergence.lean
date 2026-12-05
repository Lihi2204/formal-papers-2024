module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, Elżbieta Ratajczyk, "From
   snapping-out Brownian motions to Walsh’s spider processes on star-like graphs",
   arXiv:2406.16800, https://arxiv.org/abs/2406.16800, DOI: https://doi.org/10.4171/dm/1020.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16800.WalshCosine

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Generator.Uniqueness

/-!
# On-Ray Snapping-Out Cosine Realization and Kelvin Convergence

Formalization of the $C(S_k)$ realizations of the non-sticky snapping-out cosine family and
the $\varepsilon \to 0^+$ Kelvin convergence estimates (`\eqref{coc:3}`–`\eqref{coc:4}`) of
Bobrowski–Ratajczyk (`arXiv:2406.16800`):

1. **$C(S_k)$ non-sticky snapping-out realizations**: `nonStickySnappingOutGeneratorOnRay`,
   `nonStickySnappingOutSemigroup`, and `snappingOutCosineFamilyOnRay`, with uniform bound
   `kelvinBoundConst`, generator identification, and Weierstrass semigroup coincidence.
2. **Kelvin convergence (`\eqref{coc:3}`–`\eqref{coc:4}`)**: uniform convergence on `[0, ∞)` of
   `kelvinIntegralVec` for data vanishing at `0` or constant across `(i, 0)`, and norm
   convergence of `kelvinNegBranch` and `kelvinExtensionOp` to `walshNegBranch` and
   `walshKelvinExtensionOp` on `F0Submodule k`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2406.16800»`:

* `nonStickySnappingOutGeneratorOnRay`, `nonStickySnappingOutSemigroup`,
  `nonStickySnappingOutSemigroup_generator_eq`, `snappingOutCosineFamilyOnRay`,
  `snappingOutCosineFamilyOnRay_apply`, `snappingOutCosineFamilyOnRay_hasUniformBound`,
  `snappingOutCosineFamilyOnRay_scaled_hasUniformBound`,
  `snappingOutCosineFamilyOnRay_generator_eq`,
  `snappingOutCosineFamilyOnRay_weierstrassSemigroup_eq`.
* `tendstoUniformlyOn_kelvinIntegralVec_of_zero`,
  `tendstoUniformlyOn_kelvinIntegralVec_of_mem_F0Submodule`,
  `tendsto_kelvinNegBranch`, `tendsto_kelvinExtensionOp`.

## Source correspondence

`fromsotows.tex` (`arXiv:2406.16800`):
* Section 4.1 & 4.4: `nonStickySnappingOutGeneratorOnRay`, `nonStickySnappingOutSemigroup`,
  `snappingOutCosineFamilyOnRay`, `snappingOutCosineFamilyOnRay_generator_eq`.
* Section 5, `\eqref{coc:3}`–`\eqref{coc:4}`: `tendstoUniformlyOn_kelvinIntegralVec_of_zero`,
  `tendstoUniformlyOn_kelvinIntegralVec_of_mem_F0Submodule`, `tendsto_kelvinNegBranch`,
  `tendsto_kelvinExtensionOp`.

-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology Papers.arxiv_2406_16800
open Filter Finset MeasureTheory Semigroups Set TauCeti TauCeti.Semigroups

namespace Papers.arxiv_2406_16800

/-! ### 1. Non-sticky snapping-out realizations on $C(S_k)$ -/

section OnRayRealization

variable {k : ℕ}

/-- Non-sticky snapping-out generator $A^{\mathrm{s\text{-}o}}_c$ on $C(S_k)$ (`a = 0`,
`b = 1`). -/
def nonStickySnappingOutGeneratorOnRay (k : ℕ) (c : Fin k → ℝ) :
    C(RayUnion k, ℝ) →ₗ.[ℝ] C(RayUnion k, ℝ) :=
  snappingOutGeneratorOnRay k 0 (fun _ ↦ 1) c

/-- Definitional expansion of `nonStickySnappingOutGeneratorOnRay`. -/
theorem nonStickySnappingOutGeneratorOnRay_def (k : ℕ) (c : Fin k → ℝ) :
    nonStickySnappingOutGeneratorOnRay k c = snappingOutGeneratorOnRay k 0 (fun _ ↦ 1) c :=
  rfl

/-- Non-sticky snapping-out Feller contraction semigroup on $C(S_k)$. -/
def nonStickySnappingOutSemigroup (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) :
    ContractionSemigroup C(RayUnion k, ℝ) :=
  snappingOutSemigroup hk (fun _ ↦ le_rfl) (fun _ ↦ one_pos) (fun i ↦ (hc i).le)

/-- Definitional expansion of `nonStickySnappingOutSemigroup`. -/
theorem nonStickySnappingOutSemigroup_def (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) :
    nonStickySnappingOutSemigroup hk hc =
      snappingOutSemigroup hk (fun _ ↦ le_rfl) (fun _ ↦ one_pos) (fun i ↦ (hc i).le) :=
  rfl

/-- Generator identification for `nonStickySnappingOutSemigroup`. -/
theorem nonStickySnappingOutSemigroup_generator_eq (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) :
    (nonStickySnappingOutSemigroup hk hc).toStronglyContinuousSemigroup.generator =
      nonStickySnappingOutGeneratorOnRay k c :=
  snappingOutSemigroup_generator_eq hk (fun _ ↦ le_rfl) (fun _ ↦ one_pos) (fun i ↦ (hc i).le)

/-- Non-sticky snapping-out cosine family on $C(S_k)$ conjugated from
`snappingOutCosineFamily` via `rayContinuousEquivFk k`. -/
def snappingOutCosineFamilyOnRay (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) :
    StronglyContinuousCosineFamily C(RayUnion k, ℝ) :=
  StronglyContinuousCosineFamily.ofKelvin (snappingOutCosineFamily hk hc)
    ((rayContinuousEquivFk k).symm.toContinuousLinearEquiv :
      FkSpace k →L[ℝ] C(RayUnion k, ℝ))
    ((rayContinuousEquivFk k).toContinuousLinearEquiv :
      C(RayUnion k, ℝ) →L[ℝ] FkSpace k)
    (ContinuousLinearMap.ext fun g ↦ by simp)
    (fun s ↦ ContinuousLinearMap.ext fun g ↦ by simp)

/-- Pointwise evaluation of `snappingOutCosineFamilyOnRay`. -/
@[simp, grind =]
theorem snappingOutCosineFamilyOnRay_apply (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (t : ℝ) (f : C(RayUnion k, ℝ)) :
    snappingOutCosineFamilyOnRay hk hc t f =
      (rayContinuousEquivFk k).symm
        (snappingOutCosineFamily hk hc t (rayContinuousEquivFk k f)) :=
  StronglyContinuousCosineFamily.ofKelvin_apply _ _ _ _ _ t f

/-- Uniform operator-norm bound `‖snappingOutCosineFamilyOnRay hk hc t‖ ≤ kelvinBoundConst hk c`.
-/
theorem snappingOutCosineFamilyOnRay_hasUniformBound (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) :
    (snappingOutCosineFamilyOnRay hk hc).HasUniformBound (kelvinBoundConst hk c) := by
  rw [StronglyContinuousCosineFamily.hasUniformBound_iff]
  refine ⟨zero_le_one.trans (one_le_kelvinBoundConst hk hc),
    fun t ↦ ContinuousLinearMap.opNorm_le_bound _
      (zero_le_one.trans (one_le_kelvinBoundConst hk hc)) fun f ↦ ?_⟩
  rw [snappingOutCosineFamilyOnRay_apply, (rayContinuousEquivFk k).symm.norm_map]
  calc ‖snappingOutCosineFamily hk hc t (rayContinuousEquivFk k f)‖
      ≤ kelvinBoundConst hk c * ‖rayContinuousEquivFk k f‖ :=
        (snappingOutCosineFamily_hasUniformBound hk hc).norm_apply_le t _
    _ = kelvinBoundConst hk c * ‖f‖ := by rw [(rayContinuousEquivFk k).norm_map]

/-- Scale-invariant uniform bound on $C(S_k)$ for `ε⁻¹ • c` (`ε > 0`). -/
theorem snappingOutCosineFamilyOnRay_scaled_hasUniformBound (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {ε : ℝ} (hε : 0 < ε) :
    (snappingOutCosineFamilyOnRay hk (c := ε⁻¹ • c)
      (fun i ↦ mul_pos (inv_pos.mpr hε) (hc i))).HasUniformBound (kelvinBoundConst hk c) := by
  rw [← kelvinBoundConst_smul hk c (inv_pos.mpr hε)]
  exact snappingOutCosineFamilyOnRay_hasUniformBound hk (c := ε⁻¹ • c)
    (fun i ↦ mul_pos (inv_pos.mpr hε) (hc i))

/-- Generator identification on $C(S_k)$:
`(snappingOutCosineFamilyOnRay hk hc).generator = nonStickySnappingOutGeneratorOnRay k c`. -/
theorem snappingOutCosineFamilyOnRay_generator_eq (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) :
    (snappingOutCosineFamilyOnRay hk hc).generator =
      nonStickySnappingOutGeneratorOnRay k c := by
  let e := rayContinuousEquivFk k
  let R : FkSpace k →L[ℝ] C(RayUnion k, ℝ) := e.symm.toContinuousLinearEquiv
  let E : C(RayUnion k, ℝ) →L[ℝ] FkSpace k := e.toContinuousLinearEquiv
  have hle : nonStickySnappingOutGeneratorOnRay k c ≤
      (snappingOutCosineFamilyOnRay hk hc).generator := by
    refine ⟨fun f hf ↦ ?_, fun f₁ f₂ h12 ↦ ?_⟩
    · have hf0 : E f ∈ (snappingOutCosineFamily hk hc).domain := by
        rw [← (snappingOutCosineFamily hk hc).generator_domain,
          snappingOutCosineFamily_generator_eq hk hc]
        exact hf
      rw [(snappingOutCosineFamilyOnRay hk hc).generator_domain]
      exact (StronglyContinuousCosineFamily.mem_ofKelvin_domain_of_mem_domain
        (snappingOutCosineFamily hk hc) R E (ContinuousLinearMap.ext fun g ↦ by simp [R, E])
        (fun s ↦ ContinuousLinearMap.ext fun g ↦ by simp [R, E]) hf0).1
    · have hf0 : E f₁.1 ∈ (snappingOutCosineFamily hk hc).domain := by
        rw [← (snappingOutCosineFamily hk hc).generator_domain,
          snappingOutCosineFamily_generator_eq hk hc]
        exact f₁.2
      have hmem := StronglyContinuousCosineFamily.mem_ofKelvin_domain_of_mem_domain
        (snappingOutCosineFamily hk hc) R E (ContinuousLinearMap.ext fun g ↦ by simp [R, E])
        (fun s ↦ ContinuousLinearMap.ext fun g ↦ by simp [R, E]) hf0
      have hf2_eq : f₂ = ⟨f₁.1, by
          rw [(snappingOutCosineFamilyOnRay hk hc).generator_domain]; exact hmem.1⟩ :=
        Subtype.ext h12.symm
      rw [hf2_eq]
      dsimp only [snappingOutCosineFamilyOnRay]
      rw [hmem.2]
      have hgen_eq := snappingOutCosineFamily_generator_eq hk hc
      have hcongr : ∀ (B : FkSpace k →ₗ.[ℝ] FkSpace k)
          (h : (snappingOutCosineFamily hk hc).generator = B)
          (h1' : E f₁.1 ∈ (snappingOutCosineFamily hk hc).generator.domain)
          (h2' : E f₁.1 ∈ B.domain),
          (snappingOutCosineFamily hk hc).generator ⟨E f₁.1, h1'⟩ = B ⟨E f₁.1, h2'⟩ := by
        rintro B rfl h1' h2'; rfl
      change nonStickySnappingOutGeneratorOnRay k c f₁ =
        R ((snappingOutCosineFamily hk hc).generator ⟨E f₁.1, _⟩)
      rw [hcongr (nonStickySnappingOutGenerator k c) hgen_eq _ f₁.2]
      rfl
  have hM := snappingOutCosineFamilyOnRay_hasUniformBound hk hc
  have hb := (snappingOutCosineFamilyOnRay hk hc).weierstrassSemigroup_hasGrowthBound hM
  have hgenW := (snappingOutCosineFamilyOnRay hk hc).weierstrassSemigroup_generator_eq hM
  have hsurj := snappingOutGeneratorOnRay_smul_sub_surjective hk (fun _ ↦ le_rfl)
    (fun _ ↦ one_pos) (fun i ↦ (hc i).le) one_pos
  have heq := ((snappingOutCosineFamilyOnRay hk hc).weierstrassSemigroup hM
    ).generator_eq_of_le_of_surjective hb zero_lt_one (hgenW.symm ▸ hle) hsurj
  exact (hgenW ▸ heq).symm

/-- The Weierstrass semigroup associated with `snappingOutCosineFamilyOnRay hk hc` equals
`nonStickySnappingOutSemigroup hk hc`. -/
theorem snappingOutCosineFamilyOnRay_weierstrassSemigroup_eq (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) :
    (snappingOutCosineFamilyOnRay hk hc).weierstrassSemigroup
        (snappingOutCosineFamilyOnRay_hasUniformBound hk hc) =
      (nonStickySnappingOutSemigroup hk hc).toStronglyContinuousSemigroup :=
  StronglyContinuousSemigroup.eq_of_generator_eq <| by
    rw [(snappingOutCosineFamilyOnRay hk hc).weierstrassSemigroup_generator_eq,
      snappingOutCosineFamilyOnRay_generator_eq hk hc,
      nonStickySnappingOutSemigroup_generator_eq hk hc]

end OnRayRealization

/-! ### 2. Uniform convergence of `kelvinIntegralVec` and `kelvinExtensionOp` -/

section KelvinConvergence

variable {k : ℕ}

private lemma tendsto_ofReal_atTop_self (g : C(ℝ≥0∞, ℝ)) :
    Tendsto (fun x : ℝ ↦ g (ENNReal.ofReal x)) atTop (𝓝 (g ⊤)) :=
  (tendsto_ennreal_atTop_iff_ofReal g (g ⊤)).mp ((continuous_ennreal_iff g).mp g.continuous).2

private lemma uniformContinuousOn_halfLine_ofReal (g : C(ℝ≥0∞, ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → |t - s| < δ →
      |g (ENNReal.ofReal t) - g (ENNReal.ofReal s)| < η := by
  obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp (tendsto_ofReal_atTop_self g) (η / 3) (by positivity)
  set T : ℝ := max 1 T0
  have hT_tail : ∀ x : ℝ, T ≤ x → |g (ENNReal.ofReal x) - g ⊤| < η / 3 := fun x hx ↦ by
    have hlt := hT0 x ((le_max_right 1 T0).trans hx)
    rwa [Real.dist_eq] at hlt
  have huc : UniformContinuousOn (fun x : ℝ ↦ g (ENNReal.ofReal x)) (Icc 0 (T + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (g.continuous.comp ENNReal.continuous_ofReal).continuousOn
  obtain ⟨δ1, hδ1, hδ1_bound⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨min δ1 1, lt_min hδ1 zero_lt_one, fun t s ht hs hdist ↦ ?_⟩
  rcases le_or_gt (max t s) (T + 1) with hle | hgt
  · have hdist' : |t - s| < δ1 := hdist.trans_le (min_le_left δ1 1)
    have hlt := hδ1_bound t ⟨ht, (le_max_left t s).trans hle⟩
      s ⟨hs, (le_max_right t s).trans hle⟩ (by rw [Real.dist_eq]; exact hdist')
    rwa [Real.dist_eq] at hlt
  · have h1 : |t - s| < 1 := hdist.trans_le (min_le_right δ1 1)
    have hts_abs : -(1 : ℝ) < t - s ∧ t - s < 1 := abs_lt.mp h1
    have htT : T ≤ t := by
      rcases le_total t s with hts | hst
      · have hs1 : T + 1 < s := (max_eq_right hts).symm ▸ hgt
        linarith [hts_abs.1]
      · have ht1 : T + 1 < t := (max_eq_left hst).symm ▸ hgt
        linarith
    have hsT : T ≤ s := by
      rcases le_total t s with hts | hst
      · have hs1 : T + 1 < s := (max_eq_right hts).symm ▸ hgt
        linarith
      · have ht1 : T + 1 < t := (max_eq_left hst).symm ▸ hgt
        linarith [hts_abs.2]
    have hgt1 := hT_tail t htT
    have hgs1 := hT_tail s hsT
    calc |g (ENNReal.ofReal t) - g (ENNReal.ofReal s)|
        = |(g (ENNReal.ofReal t) - g ⊤) - (g (ENNReal.ofReal s) - g ⊤)| := by ring_nf
      _ ≤ |g (ENNReal.ofReal t) - g ⊤| + |g (ENNReal.ofReal s) - g ⊤| := abs_sub _ _
      _ < η / 3 + η / 3 := add_lt_add hgt1 hgs1
      _ < η := by linarith

private lemma exists_delta_halfLineVec (hk : 2 ≤ k) (f : FkSpace k) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → |t - s| < δ → ∀ j : Fin k,
      |f j (ENNReal.ofReal t) - f j (ENNReal.ofReal s)| < η := by
  have h1 : ∀ j : Fin k, ∃ δ > 0, ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → |t - s| < δ →
      |f j (ENNReal.ofReal t) - f j (ENNReal.ofReal s)| < η :=
    fun j ↦ uniformContinuousOn_halfLine_ofReal (f j) hη
  choose δ hδ_pos hδ using h1
  let δmin : ℝ := Finset.univ.inf' (@Finset.univ_nonempty (Fin k) _ ⟨⟨0, by omega⟩⟩) δ
  refine ⟨δmin, (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_pos j, fun t s ht hs hts j ↦ ?_⟩
  exact hδ j t s ht hs (hts.trans_le (Finset.inf'_le δ (Finset.mem_univ j)))

private lemma continuous_kelvinIntegrand_sub (c : Fin k → ℝ) (f : FkSpace k) (t : ℝ) :
    Continuous (fun u : ℝ ↦
      (NormedSpace.exp (u • snappingIntensityMatrix c) * snappingIntensityMatrix c) *ᵥ
        (fun j ↦ f j (ENNReal.ofReal (t - u)))) := by
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp
      ((Matrix.continuous_exp_smul (snappingIntensityMatrix c)).matrix_mul continuous_const))).mul
      ((f j).continuous.comp (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)))

private lemma continuous_kelvinIntegrand_const (c : Fin k → ℝ) (v : Fin k → ℝ) :
    Continuous (fun u : ℝ ↦
      (NormedSpace.exp (u • snappingIntensityMatrix c) * snappingIntensityMatrix c) *ᵥ v) := by
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp
      ((Matrix.continuous_exp_smul (snappingIntensityMatrix c)).matrix_mul continuous_const))).mul
      continuous_const

private lemma norm_exp_smul_snapping_mul_mulVec_le (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {u : ℝ} (hu : 0 ≤ u) (v : Fin k → ℝ) :
    ‖(NormedSpace.exp (u • snappingIntensityMatrix c) * snappingIntensityMatrix c) *ᵥ v‖ ≤
      maxPermeability hk c * kelvinM0 hk c *
        Real.exp (-(maxPermeability hk c * snappingSpectralGap hk c) * u) * ‖v‖ := by
  have hM0 : 0 ≤ kelvinM0 hk c :=
    (kelvinRowConst_nonneg hk c ⟨0, by omega⟩).trans (kelvinRowConst_le_kelvinM0 hk c _)
  have hcmax : 0 < maxPermeability hk c := maxPermeability_pos hk hc
  have hB : 0 ≤ maxPermeability hk c * kelvinM0 hk c *
      Real.exp (-(maxPermeability hk c * snappingSpectralGap hk c) * u) * ‖v‖ := by
    positivity
  rw [pi_norm_le_iff_of_nonneg hB]
  intro i
  simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  calc |∑ j : Fin k, (NormedSpace.exp (u • snappingIntensityMatrix c) *
          snappingIntensityMatrix c) i j * v j|
      ≤ ∑ j : Fin k, |(NormedSpace.exp (u • snappingIntensityMatrix c) *
          snappingIntensityMatrix c) i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, |(NormedSpace.exp (u • snappingIntensityMatrix c) *
          snappingIntensityMatrix c) i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j : Fin k, |(NormedSpace.exp (u • snappingIntensityMatrix c) *
          snappingIntensityMatrix c) i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (maxPermeability hk c * kelvinM0 hk c *
          Real.exp (-(maxPermeability hk c * snappingSpectralGap hk c) * u)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (sum_abs_exp_smul_snapping_mul_row_le hk hc hu i)
          (norm_nonneg v)

private lemma integral_scaled_exp_bound {r cMax M₀ ω a b : ℝ} (hr : 0 < r) (hcMax : 0 < cMax)
    (hω : 0 < ω) (_hM0 : 0 ≤ M₀) (_hab : a ≤ b) :
    ∫ u in a..b, (r * cMax) * M₀ * Real.exp (-(r * (cMax * ω)) * u) =
      (M₀ / ω) * (Real.exp (-(r * (cMax * ω)) * a) - Real.exp (-(r * (cMax * ω)) * b)) := by
  set rate := r * (cMax * ω)
  have hd : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ -(M₀ / ω) * Real.exp (-rate * s))
        ((r * cMax) * M₀ * Real.exp (-rate * u)) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -rate * s) (-rate) u := by
      simpa using (hasDerivAt_id u).const_mul (-rate)
    refine (hlin.exp.const_mul (-(M₀ / ω))).congr_deriv ?_
    dsimp only [rate]
    field_simp [hω.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  ring

private lemma norm_exp_smul_snapping_sub_walshProj_le (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {t : ℝ} (ht : 0 ≤ t) (v : Fin k → ℝ) :
    ‖NormedSpace.exp (t • snappingIntensityMatrix c) *ᵥ v -
        walshProjVec (walshWeights c) v‖ ≤
      (Finset.univ.sup' (@Finset.univ_nonempty (Fin k) _ ⟨⟨0, by omega⟩⟩)
        fun i ↦ ∑ j : Fin k, Real.sqrt (c i / c j)) *
        Real.exp (-(maxPermeability hk c * snappingSpectralGap hk c) * t) * ‖v‖ := by
  set rate := maxPermeability hk c * snappingSpectralGap hk c
  set Ksqrt : ℝ := Finset.univ.sup' (@Finset.univ_nonempty (Fin k) _ ⟨⟨0, by omega⟩⟩)
    fun i ↦ ∑ j : Fin k, Real.sqrt (c i / c j)
  have hKsqrt : 0 ≤ Ksqrt :=
    (Finset.sum_nonneg fun j _ ↦ Real.sqrt_nonneg _).trans
      (Finset.le_sup' (f := fun i ↦ ∑ j : Fin k, Real.sqrt (c i / c j))
        (Finset.mem_univ ⟨0, by omega⟩))
  have hB : 0 ≤ Ksqrt * Real.exp (-rate * t) * ‖v‖ := by positivity
  rw [pi_norm_le_iff_of_nonneg hB]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, walshProjVec_apply]
  have hsub : (NormedSpace.exp (t • snappingIntensityMatrix c) *ᵥ v) i -
      ∑ j : Fin k, walshWeights c j * v j =
      ∑ j : Fin k,
        (NormedSpace.exp (t • snappingIntensityMatrix c) i j - walshWeights c j) * v j := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
  rw [hsub]
  calc |∑ j : Fin k,
          (NormedSpace.exp (t • snappingIntensityMatrix c) i j - walshWeights c j) * v j|
      ≤ ∑ j : Fin k,
          |(NormedSpace.exp (t • snappingIntensityMatrix c) i j - walshWeights c j) * v j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, (Real.exp (-rate * t) * Real.sqrt (c i / c j)) * ‖v‖ :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (abs_exp_smul_snapping_sub_walshWeights_le hk hc ht i j)
            (norm_le_pi_norm v j) (abs_nonneg _) (by positivity)
    _ = (∑ j : Fin k, Real.sqrt (c i / c j)) * Real.exp (-rate * t) * ‖v‖ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ Ksqrt * Real.exp (-rate * t) * ‖v‖ := by
        gcongr
        exact Finset.le_sup' (f := fun i ↦ ∑ j : Fin k, Real.sqrt (c i / c j))
          (Finset.mem_univ i)

private lemma norm_walshProjVec_le {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i) (hsum : ∑ j, α j = 1)
    (v : Fin k → ℝ) : ‖walshProjVec α v‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro i
  rw [walshProjVec_apply, Real.norm_eq_abs]
  calc |∑ j : Fin k, α j * v j| ≤ ∑ j : Fin k, |α j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, α j * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hα j)]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (hα j)
    _ = ‖v‖ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- **Section 5 (`\eqref{coc:3}`–`\eqref{coc:4}`)**: for any $f \in \mathfrak{F}_k$ with
$f_i(0) = 0$ for all $i$, `kelvinIntegralVec (ε⁻¹ • c) f t` converges uniformly on $[0, \infty)$ to
$\Pi f(t) - f(t)$ as $\varepsilon \to 0^+$. -/
theorem tendstoUniformlyOn_kelvinIntegralVec_of_zero (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (f : FkSpace k) (hf0 : ∀ i : Fin k, f i 0 = 0) :
    TendstoUniformlyOn
      (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦ kelvinIntegralVec ((ε : ℝ)⁻¹ • c) f t)
      (fun t : ℝ ↦ walshProjVec (walshWeights c) (fun j ↦ f j (ENNReal.ofReal t)) -
        fun j ↦ f j (ENNReal.ofReal t))
      posZeroFilter (Set.Ici 0) := by
  set cMax := maxPermeability hk c
  set ω := snappingSpectralGap hk c
  set M₀ := kelvinM0 hk c
  set rate := cMax * ω
  have hcMax : 0 < cMax := maxPermeability_pos hk hc
  have hω : 0 < ω := snappingSpectralGap_pos hk hc
  have hrate : 0 < rate := mul_pos hcMax hω
  have hM0 : 0 ≤ M₀ :=
    (kelvinRowConst_nonneg hk c ⟨0, by omega⟩).trans (kelvinRowConst_le_kelvinM0 hk c _)
  set Ksqrt : ℝ := Finset.univ.sup' (@Finset.univ_nonempty (Fin k) _ ⟨⟨0, by omega⟩⟩)
    fun i ↦ ∑ j : Fin k, Real.sqrt (c i / c j)
  have hKsqrt : 0 ≤ Ksqrt :=
    (Finset.sum_nonneg fun j _ ↦ Real.sqrt_nonneg _).trans
      (Finset.le_sup' (f := fun i ↦ ∑ j : Fin k, Real.sqrt (c i / c j))
        (Finset.mem_univ ⟨0, by omega⟩))
  have hKsqrt_smul : ∀ {r : ℝ}, 0 < r →
      Finset.univ.sup' (@Finset.univ_nonempty (Fin k) _ ⟨⟨0, by omega⟩⟩)
        (fun i ↦ ∑ j : Fin k, Real.sqrt ((r • c) i / (r • c) j)) = Ksqrt := fun hr ↦ by
    refine Finset.sup'_congr _ rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hr.ne']
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  set C₀ : ℝ := 2 + M₀ / ω + 1
  have hC₀ : 0 < C₀ := by positivity
  set η₁ : ℝ := η / (4 * C₀)
  have hη₁ : 0 < η₁ := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_halfLineVec hk f hη₁
  set δ₁ : ℝ := δ / 2
  have hδ₁ : 0 < δ₁ := half_pos hδ_pos
  set Btail : ℝ := (M₀ / ω + Ksqrt + 1) * (‖f‖ + 1)
  have hBtail : 0 < Btail := by positivity
  have hexp_lim : Tendsto
      (fun ε : Set.Ioi (0 : ℝ) ↦ Btail * Real.exp (-((ε : ℝ)⁻¹ * rate) * δ₁))
      posZeroFilter (𝓝 0) := by
    have hinv : Tendsto (fun ε : Set.Ioi (0 : ℝ) ↦ (ε : ℝ)⁻¹) posZeroFilter atTop :=
      tendsto_posZeroFilter_comp_coe_iff.mpr tendsto_inv_nhdsGT_zero
    have hmul : Tendsto (fun ε : Set.Ioi (0 : ℝ) ↦ -((ε : ℝ)⁻¹ * (rate * δ₁)))
        posZeroFilter atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (hinv.atTop_mul_const (mul_pos hrate hδ₁))
    have hcomp := (Real.tendsto_exp_atBot.comp hmul).const_mul Btail
    rw [mul_zero] at hcomp
    refine hcomp.congr fun ε ↦ ?_
    dsimp only [Function.comp_apply]
    congr 2; ring
  have hev : ∀ᶠ ε : Set.Ioi (0 : ℝ) in posZeroFilter,
      Btail * Real.exp (-((ε : ℝ)⁻¹ * rate) * δ₁) < η / 2 :=
    hexp_lim.eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [hev] with ε hε_exp t ht_mem
  have ht : 0 ≤ t := Set.mem_Ici.mp ht_mem
  have hεpos : 0 < (ε : ℝ) := Set.mem_Ioi.mp ε.2
  set r : ℝ := (ε : ℝ)⁻¹
  have hr : 0 < r := inv_pos.mpr hεpos
  set cε := r • c
  have hcε : ∀ i, 0 < cε i := scaledPermeability_pos hc hεpos
  set v : ℝ → Fin k → ℝ := fun s j ↦ f j (ENNReal.ofReal s)
  have hv_norm : ∀ s : ℝ, ‖v s‖ ≤ ‖f‖ := fun s ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun j ↦
      ((f j).norm_coe_le_norm _).trans (norm_le_pi_norm f j)
  have hv_small : ∀ s : ℝ, 0 ≤ s → s ≤ δ₁ → ‖v s‖ ≤ η₁ := fun s hs hsδ ↦
    (pi_norm_le_iff_of_nonneg hη₁.le).mpr fun j ↦ by
      have hlt := hδ s 0 hs le_rfl (by
        rw [sub_zero, abs_of_nonneg hs]
        exact hsδ.trans_lt (half_lt_self hδ_pos)) j
      simpa [ENNReal.ofReal_zero, hf0 j, sub_zero, Real.norm_eq_abs] using hlt.le
  rw [dist_comm, dist_eq_norm]
  rcases le_or_gt t δ₁ with htδ | htδ
  · have hI : ‖kelvinIntegralVec cε f t‖ ≤ (M₀ / ω) * η₁ := by
      rw [kelvinIntegralVec_eq_sub_var]
      calc ‖∫ u in (0 : ℝ)..t,
            (NormedSpace.exp (u • snappingIntensityMatrix cε) * snappingIntensityMatrix cε) *ᵥ
              v (t - u)‖
          ≤ ∫ u in (0 : ℝ)..t,
              ‖(NormedSpace.exp (u • snappingIntensityMatrix cε) * snappingIntensityMatrix cε) *ᵥ
                v (t - u)‖ := intervalIntegral.norm_integral_le_integral_norm ht
        _ ≤ ∫ u in (0 : ℝ)..t, (r * cMax) * M₀ * Real.exp (-(r * rate) * u) * η₁ := by
            refine intervalIntegral.integral_mono_on ht
              ((continuous_kelvinIntegrand_sub cε f t).norm.intervalIntegrable 0 t)
              (Continuous.intervalIntegrable (by fun_prop) 0 t) fun u hu ↦ ?_
            have h1 := norm_exp_smul_snapping_mul_mulVec_le hk hcε hu.1 (v (t - u))
            rw [maxPermeability_smul hk c hr.le, kelvinM0_smul hk c hr.ne',
              snappingSpectralGap_smul hk c hr] at h1
            have h1' : ‖(NormedSpace.exp (u • snappingIntensityMatrix cε) *
                  snappingIntensityMatrix cε) *ᵥ v (t - u)‖ ≤
                (r * cMax) * M₀ * Real.exp (-(r * rate) * u) * ‖v (t - u)‖ := by
              refine h1.trans_eq ?_
              dsimp only [cMax, M₀, ω, rate]
              rw [show -(r * maxPermeability hk c * snappingSpectralGap hk c) * u =
                -(r * (maxPermeability hk c * snappingSpectralGap hk c)) * u by ring]
            have h2 := hv_small (t - u) (sub_nonneg.mpr hu.2) (by linarith [hu.1, htδ])
            exact h1'.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = (M₀ / ω) * (1 - Real.exp (-(r * rate) * t)) * η₁ := by
            rw [intervalIntegral.integral_mul_const,
              integral_scaled_exp_bound hr hcMax hω hM0 ht, mul_zero, Real.exp_zero]
        _ ≤ (M₀ / ω) * 1 * η₁ := by
            have hexp1 : 0 ≤ 1 - Real.exp (-(r * rate) * t) :=
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
                rw [neg_mul, neg_nonpos]; exact mul_nonneg (mul_nonneg hr.le hrate.le) ht))
            have hle1 : 1 - Real.exp (-(r * rate) * t) ≤ 1 := by
              linarith [Real.exp_pos (-(r * rate) * t)]
            gcongr
        _ = (M₀ / ω) * η₁ := by ring
    have hProj : ‖walshProjVec (walshWeights c) (v t) - v t‖ ≤ 2 * η₁ := by
      calc ‖walshProjVec (walshWeights c) (v t) - v t‖
          ≤ ‖walshProjVec (walshWeights c) (v t)‖ + ‖v t‖ := norm_sub_le _ _
        _ ≤ ‖v t‖ + ‖v t‖ := add_le_add
            (norm_walshProjVec_le (fun i ↦ (walshWeights_pos hc i).le)
              (sum_walshWeights (by omega) hc) (v t)) le_rfl
        _ ≤ 2 * η₁ := by linarith [hv_small t ht htδ]
    have htot : ‖kelvinIntegralVec cε f t - (walshProjVec (walshWeights c) (v t) - v t)‖ ≤
        (2 + M₀ / ω) * η₁ :=
      (norm_sub_le _ _).trans (by linarith)
    calc ‖kelvinIntegralVec cε f t - (walshProjVec (walshWeights c) (v t) - v t)‖
        ≤ (2 + M₀ / ω) * η₁ := htot
      _ < C₀ * η₁ := by gcongr; linarith
      _ = η / 4 := by dsimp only [η₁]; field_simp [hC₀.ne']
      _ < η := by linarith
  · let A : ℝ → Matrix (Fin k) (Fin k) ℝ := fun u ↦
      NormedSpace.exp (u • snappingIntensityMatrix cε) * snappingIntensityMatrix cε
    have hA_diff_eq : (fun u : ℝ ↦ A u *ᵥ (v (t - u) - v t)) =
        fun u : ℝ ↦ A u *ᵥ v (t - u) - A u *ᵥ v t :=
      funext fun u ↦ Matrix.mulVec_sub _ _ _
    have hA_diff_cont : Continuous (fun u : ℝ ↦ A u *ᵥ (v (t - u) - v t)) := by
      rw [hA_diff_eq]
      exact (continuous_kelvinIntegrand_sub cε f t).sub (continuous_kelvinIntegrand_const cε (v t))
    have hJ : (∫ u in (0 : ℝ)..δ₁, A u *ᵥ v t) =
        NormedSpace.exp (δ₁ • snappingIntensityMatrix cε) *ᵥ v t - v t := by
      have hk_const := kelvinIntegralVec_const cε (v t) δ₁
      rw [kelvinIntegralVec_eq_sub_var] at hk_const
      simp only [ContinuousMap.const_apply] at hk_const
      exact hk_const
    have hsplit : kelvinIntegralVec cε f t =
        (∫ u in (0 : ℝ)..δ₁, A u *ᵥ v (t - u)) + (∫ u in δ₁..t, A u *ᵥ v (t - u)) := by
      rw [kelvinIntegralVec_eq_sub_var]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_kelvinIntegrand_sub cε f t).intervalIntegrable 0 δ₁)
        ((continuous_kelvinIntegrand_sub cε f t).intervalIntegrable δ₁ t)).symm
    have hhead_eq : (∫ u in (0 : ℝ)..δ₁, A u *ᵥ v (t - u)) -
        (∫ u in (0 : ℝ)..δ₁, A u *ᵥ v t) = ∫ u in (0 : ℝ)..δ₁, A u *ᵥ (v (t - u) - v t) := by
      rw [← intervalIntegral.integral_sub
        ((continuous_kelvinIntegrand_sub cε f t).intervalIntegrable 0 δ₁)
        ((continuous_kelvinIntegrand_const cε (v t)).intervalIntegrable 0 δ₁)]
      exact intervalIntegral.integral_congr fun u _ ↦ (Matrix.mulVec_sub _ _ _).symm
    have hhead : ‖(∫ u in (0 : ℝ)..δ₁, A u *ᵥ v (t - u)) - (∫ u in (0 : ℝ)..δ₁, A u *ᵥ v t)‖ ≤
        (M₀ / ω) * η₁ := by
      rw [hhead_eq]
      calc ‖∫ u in (0 : ℝ)..δ₁, A u *ᵥ (v (t - u) - v t)‖
          ≤ ∫ u in (0 : ℝ)..δ₁, ‖A u *ᵥ (v (t - u) - v t)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hδ₁.le
        _ ≤ ∫ u in (0 : ℝ)..δ₁, (r * cMax) * M₀ * Real.exp (-(r * rate) * u) * η₁ := by
            refine intervalIntegral.integral_mono_on hδ₁.le
              (hA_diff_cont.norm.intervalIntegrable 0 δ₁)
              (Continuous.intervalIntegrable (by fun_prop) 0 δ₁) fun u hu ↦ ?_
            have h1 := norm_exp_smul_snapping_mul_mulVec_le hk hcε hu.1 (v (t - u) - v t)
            rw [maxPermeability_smul hk c hr.le, kelvinM0_smul hk c hr.ne',
              snappingSpectralGap_smul hk c hr] at h1
            have h1' : ‖A u *ᵥ (v (t - u) - v t)‖ ≤
                (r * cMax) * M₀ * Real.exp (-(r * rate) * u) * ‖v (t - u) - v t‖ := by
              refine h1.trans_eq ?_
              dsimp only [cMax, M₀, ω, rate]
              rw [show -(r * maxPermeability hk c * snappingSpectralGap hk c) * u =
                -(r * (maxPermeability hk c * snappingSpectralGap hk c)) * u by ring]
            have hdiff_v : ‖v (t - u) - v t‖ ≤ η₁ :=
              (pi_norm_le_iff_of_nonneg hη₁.le).mpr fun j ↦ by
                have hlt := hδ (t - u) t (by linarith [hu.2, htδ]) ht (by
                  rw [show t - u - t = -u by ring, abs_neg, abs_of_nonneg hu.1]
                  exact hu.2.trans_lt (half_lt_self hδ_pos)) j
                simpa [Real.norm_eq_abs, v] using hlt.le
            exact h1'.trans (mul_le_mul_of_nonneg_left hdiff_v (by positivity))
        _ = (M₀ / ω) * (1 - Real.exp (-(r * rate) * δ₁)) * η₁ := by
            rw [intervalIntegral.integral_mul_const,
              integral_scaled_exp_bound hr hcMax hω hM0 hδ₁.le, mul_zero, Real.exp_zero]
        _ ≤ (M₀ / ω) * 1 * η₁ := by
            have hexp1 : 0 ≤ 1 - Real.exp (-(r * rate) * δ₁) :=
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
                rw [neg_mul, neg_nonpos]; exact mul_nonneg (mul_nonneg hr.le hrate.le) hδ₁.le))
            have hle1 : 1 - Real.exp (-(r * rate) * δ₁) ≤ 1 := by
              linarith [Real.exp_pos (-(r * rate) * δ₁)]
            gcongr
        _ = (M₀ / ω) * η₁ := by ring
    have htail : ‖∫ u in δ₁..t, A u *ᵥ v (t - u)‖ ≤
        (M₀ / ω) * Real.exp (-(r * rate) * δ₁) * ‖f‖ := by
      calc ‖∫ u in δ₁..t, A u *ᵥ v (t - u)‖
          ≤ ∫ u in δ₁..t, ‖A u *ᵥ v (t - u)‖ :=
            intervalIntegral.norm_integral_le_integral_norm htδ.le
        _ ≤ ∫ u in δ₁..t, (r * cMax) * M₀ * Real.exp (-(r * rate) * u) * ‖f‖ := by
            refine intervalIntegral.integral_mono_on htδ.le
              ((continuous_kelvinIntegrand_sub cε f t).norm.intervalIntegrable δ₁ t)
              (Continuous.intervalIntegrable (by fun_prop) δ₁ t) fun u hu ↦ ?_
            have h1 := norm_exp_smul_snapping_mul_mulVec_le hk hcε (hδ₁.le.trans hu.1) (v (t - u))
            rw [maxPermeability_smul hk c hr.le, kelvinM0_smul hk c hr.ne',
              snappingSpectralGap_smul hk c hr] at h1
            have h1' : ‖A u *ᵥ v (t - u)‖ ≤
                (r * cMax) * M₀ * Real.exp (-(r * rate) * u) * ‖v (t - u)‖ := by
              refine h1.trans_eq ?_
              dsimp only [cMax, M₀, ω, rate]
              rw [show -(r * maxPermeability hk c * snappingSpectralGap hk c) * u =
                -(r * (maxPermeability hk c * snappingSpectralGap hk c)) * u by ring]
            exact h1'.trans (mul_le_mul_of_nonneg_left (hv_norm (t - u)) (by positivity))
        _ = (M₀ / ω) * (Real.exp (-(r * rate) * δ₁) - Real.exp (-(r * rate) * t)) * ‖f‖ := by
            rw [intervalIntegral.integral_mul_const,
              integral_scaled_exp_bound hr hcMax hω hM0 htδ.le]
        _ ≤ (M₀ / ω) * Real.exp (-(r * rate) * δ₁) * ‖f‖ := by
            have hnn : 0 ≤ (M₀ / ω) := div_nonneg hM0 hω.le
            have hexp_le : Real.exp (-(r * rate) * δ₁) - Real.exp (-(r * rate) * t) ≤
                Real.exp (-(r * rate) * δ₁) := by linarith [Real.exp_pos (-(r * rate) * t)]
            gcongr
    have hmix : ‖(∫ u in (0 : ℝ)..δ₁, A u *ᵥ v t) -
        (walshProjVec (walshWeights c) (v t) - v t)‖ ≤
        Ksqrt * Real.exp (-(r * rate) * δ₁) * ‖f‖ := by
      rw [hJ, sub_sub_sub_cancel_right]
      have h1 := norm_exp_smul_snapping_sub_walshProj_le hk hcε hδ₁.le (v t)
      rw [funext (walshWeights_smul c hr.ne'), hKsqrt_smul hr, maxPermeability_smul hk c hr.le,
        snappingSpectralGap_smul hk c hr] at h1
      have h1' : ‖NormedSpace.exp (δ₁ • snappingIntensityMatrix cε) *ᵥ v t -
            walshProjVec (walshWeights c) (v t)‖ ≤
          Ksqrt * Real.exp (-(r * rate) * δ₁) * ‖v t‖ := by
        refine h1.trans_eq ?_
        dsimp only [cMax, ω, rate, Ksqrt]
        rw [show -(r * maxPermeability hk c * snappingSpectralGap hk c) * δ₁ =
          -(r * (maxPermeability hk c * snappingSpectralGap hk c)) * δ₁ by ring]
      exact h1'.trans (mul_le_mul_of_nonneg_left (hv_norm t) (by positivity))
    have hdecomp : kelvinIntegralVec cε f t - (walshProjVec (walshWeights c) (v t) - v t) =
        ((∫ u in (0 : ℝ)..δ₁, A u *ᵥ v (t - u)) - (∫ u in (0 : ℝ)..δ₁, A u *ᵥ v t)) +
          ((∫ u in δ₁..t, A u *ᵥ v (t - u)) +
            ((∫ u in (0 : ℝ)..δ₁, A u *ᵥ v t) - (walshProjVec (walshWeights c) (v t) - v t))) := by
      rw [hsplit]; abel
    have hsum_bound :
        ‖kelvinIntegralVec cε f t - (walshProjVec (walshWeights c) (v t) - v t)‖ ≤
          (M₀ / ω) * η₁ + Btail * Real.exp (-(r * rate) * δ₁) := by
      rw [hdecomp]
      calc ‖((∫ u in (0 : ℝ)..δ₁, A u *ᵥ v (t - u)) - (∫ u in (0 : ℝ)..δ₁, A u *ᵥ v t)) +
            ((∫ u in δ₁..t, A u *ᵥ v (t - u)) +
              ((∫ u in (0 : ℝ)..δ₁, A u *ᵥ v t) - (walshProjVec (walshWeights c) (v t) - v t)))‖
          ≤ ‖(∫ u in (0 : ℝ)..δ₁, A u *ᵥ v (t - u)) - (∫ u in (0 : ℝ)..δ₁, A u *ᵥ v t)‖ +
              (‖∫ u in δ₁..t, A u *ᵥ v (t - u)‖ +
                ‖(∫ u in (0 : ℝ)..δ₁, A u *ᵥ v t) - (walshProjVec (walshWeights c) (v t) - v t)‖) :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ ≤ (M₀ / ω) * η₁ + ((M₀ / ω) * Real.exp (-(r * rate) * δ₁) * ‖f‖ +
              Ksqrt * Real.exp (-(r * rate) * δ₁) * ‖f‖) :=
            add_le_add hhead (add_le_add htail hmix)
        _ ≤ (M₀ / ω) * η₁ + Btail * Real.exp (-(r * rate) * δ₁) := by
            refine add_le_add le_rfl ?_
            calc (M₀ / ω) * Real.exp (-(r * rate) * δ₁) * ‖f‖ +
                  Ksqrt * Real.exp (-(r * rate) * δ₁) * ‖f‖
                = (M₀ / ω + Ksqrt) * ‖f‖ * Real.exp (-(r * rate) * δ₁) := by ring
              _ ≤ (M₀ / ω + Ksqrt + 1) * (‖f‖ + 1) * Real.exp (-(r * rate) * δ₁) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul (by linarith) (by linarith) (norm_nonneg f) (by positivity))
                    (Real.exp_pos _).le
    have hhead_lt : (M₀ / ω) * η₁ < η / 4 := by
      calc (M₀ / ω) * η₁ < C₀ * η₁ := by gcongr; linarith
        _ = η / 4 := by dsimp only [η₁]; field_simp [hC₀.ne']
    linarith

/-- Uniform convergence on `[0, ∞)` of `kelvinIntegralVec (ε⁻¹ • c) f` to
`walshProjVec (walshWeights c) f(t) - f(t)` for every `f ∈ F0Submodule k`. -/
theorem tendstoUniformlyOn_kelvinIntegralVec_of_mem_F0Submodule (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (f : F0Submodule k) :
    TendstoUniformlyOn
      (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
        kelvinIntegralVec ((ε : ℝ)⁻¹ • c) (f : FkSpace k) t)
      (fun t : ℝ ↦ walshProjVec (walshWeights c) (fun j ↦ f.1 j (ENNReal.ofReal t)) -
        fun j ↦ f.1 j (ENNReal.ofReal t))
      posZeroFilter (Set.Ici 0) := by
  let a0 : ℝ := f.1 ⟨0, by omega⟩ 0
  let const_a0 : FkSpace k := fun _ ↦ ContinuousMap.const ℝ≥0∞ a0
  let f₀ : FkSpace k := (f : FkSpace k) - const_a0
  have hf₀ : ∀ i : Fin k, f₀ i 0 = 0 := fun i ↦ by
    simp [f₀, const_a0, a0, f.2 i ⟨0, by omega⟩]
  have hconv := tendstoUniformlyOn_kelvinIntegralVec_of_zero hk hc f₀ hf₀
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  intro η hη
  filter_upwards [hconv η hη] with ε hε t ht
  have hk_const : kelvinIntegralVec ((ε : ℝ)⁻¹ • c) const_a0 t = 0 := by
    rw [kelvinIntegralVec_def]
    simp only [const_a0, ContinuousMap.const_apply]
    have h0 : ∀ s : ℝ,
        (NormedSpace.exp ((t - s) • snappingIntensityMatrix ((ε : ℝ)⁻¹ • c)) *
          snappingIntensityMatrix ((ε : ℝ)⁻¹ • c)) *ᵥ (fun _ : Fin k ↦ a0) = 0 := fun s ↦ by
      rw [← Matrix.mulVec_mulVec,
        (isMarkovGenerator_snappingIntensityMatrix hk
          (scaledPermeability_nonneg hc (Set.mem_Ioi.mp ε.2))).mulVec_const,
        Matrix.mulVec_zero]
    simp_rw [h0, intervalIntegral.integral_zero]
  have h1 : kelvinIntegralVec ((ε : ℝ)⁻¹ • c) (f : FkSpace k) t =
      kelvinIntegralVec ((ε : ℝ)⁻¹ • c) f₀ t := by
    rw [show (f : FkSpace k) = f₀ + const_a0 by simp [f₀], kelvinIntegralVec_add, hk_const,
      add_zero]
  have h2 : walshProjVec (walshWeights c) (fun j ↦ f.1 j (ENNReal.ofReal t)) -
      (fun j ↦ f.1 j (ENNReal.ofReal t)) =
      walshProjVec (walshWeights c) (fun j ↦ f₀ j (ENNReal.ofReal t)) -
        fun j ↦ f₀ j (ENNReal.ofReal t) := by
    ext i
    simp only [Pi.sub_apply, walshProjVec_apply, f₀, ContinuousMap.sub_apply, const_a0,
      ContinuousMap.const_apply]
    have hsum1 : ∑ j : Fin k, walshWeights c j * a0 = a0 := by
      rw [← Finset.sum_mul, sum_walshWeights (by omega) hc, one_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hsum1]; ring
  rw [h1, h2]
  exact hε t ht

/-- Norm convergence of `kelvinNegBranch (ε⁻¹ • c) f` to `walshNegBranch (walshWeights c) f` in
`FkSpace k` whenever `f ∈ F0Submodule k`. -/
theorem tendsto_kelvinNegBranch (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (f : F0Submodule k) :
    Tendsto
      (fun ε : Set.Ioi (0 : ℝ) ↦
        fun i : Fin k ↦
          kelvinNegBranch hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2)) (f : FkSpace k) i)
      posZeroFilter
      (𝓝 (fun i : Fin k ↦ walshNegBranch (walshWeights c) (f : FkSpace k) i)) := by
  have hkint := tendstoUniformlyOn_kelvinIntegralVec_of_mem_F0Submodule hk hc f
  rw [Metric.tendstoUniformlyOn_iff] at hkint
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [hkint (η / 2) (half_pos hη)] with ε hε
  have hεpos : 0 < (ε : ℝ) := Set.mem_Ioi.mp ε.2
  rw [dist_eq_norm, pi_norm_lt_iff hη]
  intro i
  rw [ContinuousMap.norm_lt_iff _ hη]
  intro x
  cases x with
  | top =>
      have htop : (kelvinNegBranch hk (scaledPermeability_pos hc hεpos) (f : FkSpace k) i -
          walshNegBranch (walshWeights c) (f : FkSpace k) i) ⊤ = 0 := by
        simp only [ContinuousMap.sub_apply, kelvinNegBranch_top, walshNegBranch_apply,
          walshProjVec_apply]
        rw [Finset.sum_congr rfl fun j _ ↦ by
          rw [walshWeights_smul c (inv_ne_zero hεpos.ne')]]
        ring
      rw [Pi.sub_apply, htop, norm_zero]
      exact hη
  | coe y =>
      have hsub : (kelvinNegBranch hk (scaledPermeability_pos hc hεpos) (f : FkSpace k) i -
            walshNegBranch (walshWeights c) (f : FkSpace k) i) (y : ℝ≥0∞) =
          2 * (kelvinIntegralVec ((ε : ℝ)⁻¹ • c) (f : FkSpace k) (y : ℝ) i -
            (walshProjVec (walshWeights c) (fun j ↦ f.1 j (ENNReal.ofReal y)) i -
              f.1 i (ENNReal.ofReal y))) := by
        rw [ContinuousMap.sub_apply, ← ENNReal.ofReal_coe_nnreal,
          kelvinNegBranch_ofReal hk (scaledPermeability_pos hc hεpos) (f : FkSpace k) i
            y.coe_nonneg,
          walshNegBranch_apply, walshProjVec_apply]
        ring
      have hdist := hε (y : ℝ) y.coe_nonneg
      rw [dist_comm, dist_eq_norm, pi_norm_lt_iff (half_pos hη)] at hdist
      have hi := hdist i
      rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs] at hi
      rw [Pi.sub_apply, Real.norm_eq_abs, hsub, abs_mul, abs_of_pos two_pos]
      linarith

/-- Norm convergence in `GkSpace k` of the Lord Kelvin extension operator `kelvinExtensionOp`
along `posZeroFilter` to `walshKelvinExtensionOp` on `F0Submodule k`. -/
theorem tendsto_kelvinExtensionOp (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (f : F0Submodule k) :
    Tendsto
      (fun ε : Set.Ioi (0 : ℝ) ↦
        kelvinExtensionOp hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2)) (f : FkSpace k))
      posZeroFilter
      (𝓝 (walshKelvinExtensionOp (fun i ↦ (walshWeights_pos hc i).le)
        (sum_walshWeights (by omega) hc) f)) := by
  have hneg := tendsto_kelvinNegBranch hk hc f
  rw [Metric.tendsto_nhds] at hneg ⊢
  intro η hη
  filter_upwards [hneg η hη] with ε hε
  have hεpos : 0 < (ε : ℝ) := Set.mem_Ioi.mp ε.2
  rw [dist_eq_norm] at hε ⊢
  rw [pi_norm_lt_iff hη] at hε ⊢
  intro i
  rw [ContinuousMap.norm_lt_iff _ hη]
  intro x
  cases x using EReal.rec with
  | bot =>
      have h0 : (kelvinExtensionOp hk (scaledPermeability_pos hc hεpos) (f : FkSpace k) i -
          walshKelvinExtensionOp (fun i ↦ (walshWeights_pos hc i).le)
            (sum_walshWeights (by omega) hc) f i) ⊥ = 0 := by
        simp only [ContinuousMap.sub_apply, kelvinExtensionOp_apply_bot,
          walshKelvinExtensionOp_apply_bot, walshNegBranch_apply, walshProjVec_apply]
        rw [Finset.sum_congr rfl fun j _ ↦ by
          rw [walshWeights_smul c (inv_ne_zero hεpos.ne')]]
        ring
      rw [Pi.sub_apply, h0, norm_zero]
      exact hη
  | top =>
      have h0 : (kelvinExtensionOp hk (scaledPermeability_pos hc hεpos) (f : FkSpace k) i -
          walshKelvinExtensionOp (fun i ↦ (walshWeights_pos hc i).le)
            (sum_walshWeights (by omega) hc) f i) ⊤ = 0 := by
        simp
      rw [Pi.sub_apply, h0, norm_zero]
      exact hη
  | coe y =>
      rcases le_or_gt 0 y with hy | hy
      · have h0 : (kelvinExtensionOp hk (scaledPermeability_pos hc hεpos) (f : FkSpace k) i -
            walshKelvinExtensionOp (fun i ↦ (walshWeights_pos hc i).le)
              (sum_walshWeights (by omega) hc) f i) (y : EReal) = 0 := by
          simp [hy]
        rw [Pi.sub_apply, h0, norm_zero]
        exact hη
      · have hy' : 0 ≤ -y := neg_nonneg.mpr hy.le
        have heq : (kelvinExtensionOp hk (scaledPermeability_pos hc hεpos) (f : FkSpace k) i -
              walshKelvinExtensionOp (fun i ↦ (walshWeights_pos hc i).le)
                (sum_walshWeights (by omega) hc) f i) (y : EReal) =
            (kelvinNegBranch hk (scaledPermeability_pos hc hεpos) (f : FkSpace k) i -
              walshNegBranch (walshWeights c) (f : FkSpace k) i) (ENNReal.ofReal (-y)) := by
          have hyrew : (y : EReal) = ((-(-y) : ℝ) : EReal) := by simp
          rw [ContinuousMap.sub_apply, hyrew,
            kelvinExtensionOp_apply_neg_of_nonneg hk (scaledPermeability_pos hc hεpos)
              (f : FkSpace k) i hy',
            walshKelvinExtensionOp_apply_neg_of_nonneg (fun i ↦ (walshWeights_pos hc i).le)
              (sum_walshWeights (by omega) hc) f i hy']
          rfl
        rw [Pi.sub_apply, heq]
        exact ((kelvinNegBranch hk (scaledPermeability_pos hc hεpos) (f : FkSpace k) i -
          walshNegBranch (walshWeights c) (f : FkSpace k) i).norm_coe_le_norm
            (ENNReal.ofReal (-y))).trans_lt (hε i)

end KelvinConvergence

end Papers.arxiv_2406_16800
