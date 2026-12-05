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

public import Papers.arxiv_2406_16800.KelvinConvergence

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Uniform Cosine Convergence and Non-Convergence Outside the Regularity Space

Formalization of Section 4.1 (Theorem `\label{coo:thm1}`(a)) and Section 5 (Theorem
`\label{coc:thm1}`(a)–(b), the pointwise `kelvinIntegralVec` remark at line 816, and Corollary
`\label{coc:cor1}`) of Bobrowski–Ratajczyk (`arXiv:2406.16800`):

1. **Theorem 5.1(a)–(b) and Theorem 4.1(a)**: uniform convergence on `ℝ` (and compact `[0, t₀]`)
   of the snapping-out cosine families to Walsh's cosine family on $\mathfrak{F}_k^0$ and
   $C(K_{1,k}) \hookrightarrow C(S_k)$, and uniform convergence on `[0, ∞)` of the corresponding
   Weierstrass semigroups.
2. **Remark (line 816) and Corollary 5.2 (`\label{coc:cor1}`)**: uniform convergence of
   `kelvinIntegralVec` on `[t₀, ∞)` (`t₀ > 0`) for general $f \in \mathfrak{F}_k$ with a jump at
   `t = 0` outside $\mathfrak{F}_k^0$, and non-convergence of
   $\mathrm{Cos}_{A^{\mathrm{s\text{-}o}}_{\varepsilon^{-1} c}}(t) f$ for every `t ≠ 0` whenever
   $f \in C(S_k) \setminus C(K_{1,k})$.
3. **Non-vacuity witness**: asymmetric 3-ray realization combining Theorems 5.1(a)–(b) on
   $C(K_{1,3})$ with Corollary 5.2 off $C(K_{1,3})$.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2406.16800»`:

* `tendstoUniformly_snappingOutCosineFamily`, `tendstoUniformly_snappingOutCosineFamilyOnRay`,
  `tendstoUniformlyOn_snappingOutCosineFamily_Icc`,
  `tendstoUniformlyOn_snappingOutCosineFamilyOnRay_Icc`,
  `tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_Ici`,
  `tendstoUniformlyOn_nonStickySnappingOutSemigroup_Ici`.
* `tendstoUniformlyOn_kelvinIntegralVec_of_pos_Ici`, `tendsto_kelvinIntegralVec_of_pos`,
  `kelvinIntegralVec_zero_ne_limit_of_not_mem`, `not_tendsto_snappingOutCosineFamily_of_not_mem`,
  `not_tendsto_snappingOutCosineFamilyOnRay_of_not_mem`,
  `exists_cosineConvergence_witness_fin_three`.

## Source correspondence

`fromsotows.tex` (`arXiv:2406.16800`):
* Section 4.1, Theorem `\label{coo:thm1}`(a) (line 588):
  `tendstoUniformlyOn_snappingOutCosineFamily_Icc`,
  `tendstoUniformlyOn_snappingOutCosineFamilyOnRay_Icc`.
* Section 5, Theorem `\label{coc:thm1}`(a)–(b) (lines 785–786):
  `tendstoUniformly_snappingOutCosineFamily`, `tendstoUniformly_snappingOutCosineFamilyOnRay`,
  `tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_Ici`,
  `tendstoUniformlyOn_nonStickySnappingOutSemigroup_Ici`.
* Section 5, Remark (line 816) and Corollary `\label{coc:cor1}` (lines 819–821):
  `tendstoUniformlyOn_kelvinIntegralVec_of_pos_Ici`, `tendsto_kelvinIntegralVec_of_pos`,
  `kelvinIntegralVec_zero_ne_limit_of_not_mem`, `not_tendsto_snappingOutCosineFamily_of_not_mem`,
  `not_tendsto_snappingOutCosineFamilyOnRay_of_not_mem`.

-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology Papers.arxiv_2406_16800
open Filter Finset MeasureTheory Semigroups Set TauCeti TauCeti.Semigroups

namespace Papers.arxiv_2406_16800

/-! ### 1. Theorem 5.1(a)–(b) and Theorem 4.1(a) -/

section CosineAndSemigroupConvergence

variable {k : ℕ}

/-- **Theorem 5.1(a) (`\label{coc:thm1}`(a)) on $\mathfrak{F}_k^0 \subseteq \mathfrak{F}_k$**:
for every $f \in \mathfrak{F}_k^0$,
$\mathrm{Cos}_{A^{\mathrm{s\text{-}o}}_{\varepsilon^{-1} c}}(t) f \to
\mathrm{Cos}_{A^{\mathrm{sp}}_{0,\alpha(c)}}(t) f$ uniformly in $t \in \mathbb{R}$ as
$\varepsilon \to 0^+$. -/
theorem tendstoUniformly_snappingOutCosineFamily (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (f : F0Submodule k) :
    TendstoUniformly
      (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
        snappingOutCosineFamily hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2)) t
          (f : FkSpace k))
      (fun t : ℝ ↦
        (walshCosineFamily (fun i ↦ (walshWeights_pos hc i).le)
          (sum_walshWeights (by omega) hc) t f : FkSpace k))
      posZeroFilter := by
  have hE := tendsto_kelvinExtensionOp hk hc f
  rw [Metric.tendsto_nhds] at hE
  rw [Metric.tendstoUniformly_iff]
  intro η hη
  filter_upwards [hE η hη] with ε hε t
  have hεpos : 0 < (ε : ℝ) := Set.mem_Ioi.mp ε.2
  rw [dist_comm, dist_eq_norm, snappingOutCosineFamily_apply, walshCosineFamily_apply, ← map_sub,
    ← map_sub]
  have h1 : ‖restrictionOp k (productCosineFamily k t
      (kelvinExtensionOp hk (scaledPermeability_pos hc hεpos) (f : FkSpace k) -
        walshKelvinExtensionOp (fun i ↦ (walshWeights_pos hc i).le)
          (sum_walshWeights (by omega) hc) f))‖ ≤
      ‖kelvinExtensionOp hk (scaledPermeability_pos hc hεpos) (f : FkSpace k) -
        walshKelvinExtensionOp (fun i ↦ (walshWeights_pos hc i).le)
          (sum_walshWeights (by omega) hc) f‖ := by
    calc ‖restrictionOp k (productCosineFamily k t _)‖
        ≤ ‖restrictionOp k‖ * ‖productCosineFamily k t _‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (1 * ‖_‖) := by
          gcongr
          · exact norm_restrictionOp_le k
          · exact (productCosineFamily_hasUniformBound k).norm_apply_le t _
      _ = ‖_‖ := by ring
  rw [dist_eq_norm] at hε
  exact h1.trans_lt hε

private lemma rayContinuousEquivFk_starGraphToRay {k : ℕ} (hk : 1 ≤ k) (f : C(StarGraph k, ℝ)) :
    rayContinuousEquivFk k (starGraphToRayContinuous hk f) =
      (starGraphContinuousEquivF0 hk f : FkSpace k) := by
  ext i x; simp

/-- **Theorem 5.1(a) (`\label{coc:thm1}`(a)) on $C(K_{1,k}) \hookrightarrow C(S_k)$**: for every
$f \in C(K_{1,k})$, $\mathrm{Cos}_{A^{\mathrm{s\text{-}o}}_{\varepsilon^{-1} c}}(t) f \to
\mathrm{Cos}_{A^{\mathrm{sp}}_{0,\alpha(c)}}(t) f$ uniformly in $t \in \mathbb{R}$ as
$\varepsilon \to 0^+$. -/
theorem tendstoUniformly_snappingOutCosineFamilyOnRay (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (f : C(StarGraph k, ℝ)) :
    TendstoUniformly
      (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
        snappingOutCosineFamilyOnRay hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2)) t
          (starGraphToRayContinuous (by omega : 1 ≤ k) f))
      (fun t : ℝ ↦
        starGraphToRayContinuous (by omega : 1 ≤ k)
          (walshStarGraphCosineFamily (by omega : 1 ≤ k) (fun i ↦ (walshWeights_pos hc i).le)
            (sum_walshWeights (by omega) hc) t f))
      posZeroFilter := by
  have hk1 : 1 ≤ k := by omega
  have hFk := tendstoUniformly_snappingOutCosineFamily hk hc (starGraphContinuousEquivF0 hk1 f)
  rw [Metric.tendstoUniformly_iff] at hFk ⊢
  intro η hη
  filter_upwards [hFk η hη] with ε hε t
  have hεpos : 0 < (ε : ℝ) := Set.mem_Ioi.mp ε.2
  have hstep := hε t
  rw [dist_eq_norm] at hstep ⊢
  rw [← (rayContinuousEquivFk k).norm_map, map_sub, snappingOutCosineFamilyOnRay_apply,
    (rayContinuousEquivFk k).apply_symm_apply, rayContinuousEquivFk_starGraphToRay hk1,
    walshStarGraphCosineFamily_apply, (starGraphContinuousEquivF0 hk1).apply_symm_apply]
  simpa only [rayContinuousEquivFk_starGraphToRay hk1] using hstep

/-- **Theorem 4.1(a) (`\label{coo:thm1}`(a)) on $\mathfrak{F}_k^0$**: uniform cosine-family
convergence on compact intervals $[0, t_0]$ ($t_0 > 0$). -/
theorem tendstoUniformlyOn_snappingOutCosineFamily_Icc (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (f : F0Submodule k) (t₀ : ℝ) :
    TendstoUniformlyOn
      (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
        snappingOutCosineFamily hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2)) t
          (f : FkSpace k))
      (fun t : ℝ ↦
        (walshCosineFamily (fun i ↦ (walshWeights_pos hc i).le)
          (sum_walshWeights (by omega) hc) t f : FkSpace k))
      posZeroFilter (Set.Icc 0 t₀) :=
  (tendstoUniformly_snappingOutCosineFamily hk hc f).tendstoUniformlyOn

/-- **Theorem 4.1(a) (`\label{coo:thm1}`(a)) on $C(K_{1,k}) \hookrightarrow C(S_k)$**: uniform
cosine-family convergence on $[0, t_0]$ ($t_0 > 0$). -/
theorem tendstoUniformlyOn_snappingOutCosineFamilyOnRay_Icc (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (f : C(StarGraph k, ℝ)) (t₀ : ℝ) :
    TendstoUniformlyOn
      (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
        snappingOutCosineFamilyOnRay hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2)) t
          (starGraphToRayContinuous (by omega : 1 ≤ k) f))
      (fun t : ℝ ↦
        starGraphToRayContinuous (by omega : 1 ≤ k)
          (walshStarGraphCosineFamily (by omega : 1 ≤ k) (fun i ↦ (walshWeights_pos hc i).le)
            (sum_walshWeights (by omega) hc) t f))
      posZeroFilter (Set.Icc 0 t₀) :=
  (tendstoUniformly_snappingOutCosineFamilyOnRay hk hc f).tendstoUniformlyOn

/-- **Theorem 5.1(b) (`\label{coc:thm1}`(b)) on $\mathfrak{F}_k^0 \subseteq \mathfrak{F}_k$**:
for every $f \in \mathfrak{F}_k^0$,
$e^{t A^{\mathrm{s\text{-}o}}_{\varepsilon^{-1} c}} f \to e^{t A^{\mathrm{sp}}_{0,\alpha(c)}} f$
uniformly for all $t \ge 0$ as $\varepsilon \to 0^+$. -/
theorem tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_Ici (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (f : F0Submodule k) :
    TendstoUniformlyOn
      (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
        (nonStickySnappingOutFkSemigroup hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2))
          ).toStronglyContinuousSemigroup.realOperator t (f : FkSpace k))
      (fun t : ℝ ↦
        ((walshF0Semigroup (by omega : 1 ≤ k) le_rfl (fun i ↦ (walshWeights_pos hc i).le)
          (by simpa using sum_walshWeights (by omega) hc)
          ).toStronglyContinuousSemigroup.realOperator t f : FkSpace k))
      posZeroFilter (Set.Ici 0) := by
  have hk1 : 1 ≤ k := by omega
  have hα : ∀ i, 0 ≤ walshWeights c i := fun i ↦ (walshWeights_pos hc i).le
  have hsum : ∑ i : Fin k, walshWeights c i = 1 := sum_walshWeights (by omega) hc
  have hsum0 : (0 : ℝ) + ∑ i : Fin k, walshWeights c i = 1 := by simpa using hsum
  have hcos := tendstoUniformly_snappingOutCosineFamily hk hc f
  rw [Metric.tendstoUniformly_iff] at hcos
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  filter_upwards [hcos (η / 2) (half_pos hη)] with ε hε t ht
  have hεpos : 0 < (ε : ℝ) := Set.mem_Ioi.mp ε.2
  rw [dist_eq_norm, ← snappingOutCosineFamily_weierstrassSemigroup_eq hk
      (scaledPermeability_pos hc hεpos),
    ← walshCosineFamily_weierstrassSemigroup_eq hk1 hα hsum,
    StronglyContinuousCosineFamily.weierstrassSemigroup_realOperator,
    StronglyContinuousCosineFamily.weierstrassSemigroup_realOperator]
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | htpos
  · simp [hη]
  · rw [StronglyContinuousCosineFamily.weierstrassOp_apply_of_pos _ _ htpos,
      StronglyContinuousCosineFamily.weierstrassOp_apply_of_pos _ _ htpos]
    let valL : F0Submodule k →L[ℝ] FkSpace k := (F0Submodule k).subtypeL
    have : CompleteSpace (F0Submodule k) := (isClosed_F0Submodule k).completeSpace_coe
    have hint0 := (walshCosineFamily hα hsum).integrable_weierstrassKernel_smul
      (walshCosineFamily_hasUniformBound hα hsum) htpos f
    have hintε := (snappingOutCosineFamily hk (scaledPermeability_pos hc hεpos)
      ).integrable_weierstrassKernel_smul
      (snappingOutCosineFamily_hasUniformBound hk _) htpos (f : FkSpace k)
    have hint0_fk : Integrable
        (fun s : ℝ ↦ valL (weierstrassKernel t s • walshCosineFamily hα hsum s f)) :=
      valL.integrable_comp hint0
    have hcomm := (valL.integral_comp_comm hint0).symm
    change ‖valL (∫ s : ℝ, weierstrassKernel t s • walshCosineFamily hα hsum s f) -
        ∫ s : ℝ, weierstrassKernel t s •
          snappingOutCosineFamily hk (scaledPermeability_pos hc hεpos) s (f : FkSpace k)‖ < η
    rw [hcomm, ← integral_sub hint0_fk hintε]
    have hnorm : ‖∫ s : ℝ,
        (valL (weierstrassKernel t s • walshCosineFamily hα hsum s f) -
          weierstrassKernel t s •
            snappingOutCosineFamily hk (scaledPermeability_pos hc hεpos) s (f : FkSpace k))‖ ≤
        η / 2 := by
      calc ‖∫ s : ℝ, _‖
          ≤ ∫ s : ℝ, weierstrassKernel t s * (η / 2) := by
            refine norm_integral_le_of_norm_le
              ((integrable_weierstrassKernel htpos).mul_const (η / 2)) (ae_of_all _ fun s ↦ ?_)
            have hsmul : valL (weierstrassKernel t s • walshCosineFamily hα hsum s f) =
                weierstrassKernel t s • (walshCosineFamily hα hsum s f : FkSpace k) := by
              rw [map_smul]; rfl
            rw [hsmul, ← smul_sub, norm_smul,
              Real.norm_of_nonneg (weierstrassKernel_nonneg htpos s)]
            refine mul_le_mul_of_nonneg_left ?_ (weierstrassKernel_nonneg htpos s)
            exact (show ‖(walshCosineFamily hα hsum s f : FkSpace k) -
              snappingOutCosineFamily hk (scaledPermeability_pos hc hεpos) s (f : FkSpace k)‖ <
                η / 2 by simpa [dist_eq_norm] using hε s).le
        _ = η / 2 := by
            rw [MeasureTheory.integral_mul_const, integral_weierstrassKernel htpos, one_mul]
    linarith

private lemma similarIsometry_realOperator_apply' {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : ContractionSemigroup X) (e : X ≃ₗᵢ[ℝ] Y) (t : ℝ) (x : X) :
    (S.similarIsometry e).toStronglyContinuousSemigroup.realOperator t (e x) =
      e (S.toStronglyContinuousSemigroup.realOperator t x) := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ContractionSemigroup.similarIsometry_apply_apply, e.symm_apply_apply]

/-- **Theorem 5.1(b) (`\label{coc:thm1}`(b)) on $C(K_{1,k}) \hookrightarrow C(S_k)$**:
for every $f \in C(K_{1,k})$,
$e^{t A^{\mathrm{s\text{-}o}}_{\varepsilon^{-1} c}} f \to e^{t A^{\mathrm{sp}}_{0,\alpha(c)}} f$
uniformly for all $t \ge 0$ as $\varepsilon \to 0^+$. -/
theorem tendstoUniformlyOn_nonStickySnappingOutSemigroup_Ici (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (f : C(StarGraph k, ℝ)) :
    TendstoUniformlyOn
      (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
        (nonStickySnappingOutSemigroup hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2))
          ).toStronglyContinuousSemigroup.realOperator t
            (starGraphToRayContinuous (by omega : 1 ≤ k) f))
      (fun t : ℝ ↦
        starGraphToRayContinuous (by omega : 1 ≤ k)
          ((walshSemigroup (by omega : 1 ≤ k) le_rfl (fun i ↦ (walshWeights_pos hc i).le)
              (by simpa using sum_walshWeights (by omega) hc)
            ).toStronglyContinuousSemigroup.realOperator t f))
      posZeroFilter (Set.Ici 0) := by
  have hk1 : 1 ≤ k := by omega
  have hFk := tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_Ici hk hc
    (starGraphContinuousEquivF0 hk1 f)
  rw [Metric.tendstoUniformlyOn_iff] at hFk ⊢
  intro η hη
  filter_upwards [hFk η hη] with ε hε t ht
  have hεpos : 0 < (ε : ℝ) := Set.mem_Ioi.mp ε.2
  have hstep := hε t ht
  have hsim1 : (nonStickySnappingOutFkSemigroup hk (scaledPermeability_pos hc hεpos)
      ).toStronglyContinuousSemigroup.realOperator t
        (rayContinuousEquivFk k (starGraphToRayContinuous hk1 f)) =
      rayContinuousEquivFk k
        ((nonStickySnappingOutSemigroup hk (scaledPermeability_pos hc hεpos)
          ).toStronglyContinuousSemigroup.realOperator t (starGraphToRayContinuous hk1 f)) :=
    similarIsometry_realOperator_apply'
      (nonStickySnappingOutSemigroup hk (scaledPermeability_pos hc hεpos))
      (rayContinuousEquivFk k) t _
  have hsim2 : (walshF0Semigroup hk1 le_rfl (fun i ↦ (walshWeights_pos hc i).le)
      (by simpa using sum_walshWeights (by omega) hc)
      ).toStronglyContinuousSemigroup.realOperator t (starGraphContinuousEquivF0 hk1 f) =
      starGraphContinuousEquivF0 hk1
        ((walshSemigroup hk1 le_rfl (fun i ↦ (walshWeights_pos hc i).le)
          (by simpa using sum_walshWeights (by omega) hc)
          ).toStronglyContinuousSemigroup.realOperator t f) :=
    similarIsometry_realOperator_apply'
      (walshSemigroup hk1 le_rfl (fun i ↦ (walshWeights_pos hc i).le)
        (by simpa using sum_walshWeights (by omega) hc))
      (starGraphContinuousEquivF0 hk1) t f
  rw [← rayContinuousEquivFk_starGraphToRay hk1 f, hsim1, hsim2,
    ← rayContinuousEquivFk_starGraphToRay hk1, dist_eq_norm, ← map_sub,
    (rayContinuousEquivFk k).norm_map, ← dist_eq_norm] at hstep
  exact hstep

end CosineAndSemigroupConvergence

/-! ### 2. Remark (line 816) and Corollary 5.2 (`\label{coc:cor1}`) -/

section NonConvergenceOutsideRegularity

variable {k : ℕ}

private lemma norm_exp_smul_snapping_sub_walshProj_bound (hk : 2 ≤ k) {c : Fin k → ℝ}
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

/-- **Section 5 remark (line 816), uniform away from `0`**: for every $f \in \mathfrak{F}_k$ and
every $t_0 > 0$, `kelvinIntegralVec (ε⁻¹ • c) f t` converges uniformly on `[t₀, ∞)` to
$\Pi f(t) - f(t)$ as $\varepsilon \to 0^+$. -/
theorem tendstoUniformlyOn_kelvinIntegralVec_of_pos_Ici (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (f : FkSpace k) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    TendstoUniformlyOn
      (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦ kelvinIntegralVec ((ε : ℝ)⁻¹ • c) f t)
      (fun t : ℝ ↦ walshProjVec (walshWeights c) (fun j ↦ f j (ENNReal.ofReal t)) -
        fun j ↦ f j (ENNReal.ofReal t))
      posZeroFilter (Set.Ici t₀) := by
  let u : Fin k → ℝ := fun j ↦ f j 0
  let const_u : FkSpace k := fun j ↦ ContinuousMap.const ℝ≥0∞ (u j)
  let f₀ : FkSpace k := f - const_u
  have hf₀ : ∀ i : Fin k, f₀ i 0 = 0 := fun i ↦ by simp [f₀, const_u, u]
  have hzero := (tendstoUniformlyOn_kelvinIntegralVec_of_zero hk hc f₀ hf₀).mono
    (Set.Ici_subset_Ici.mpr ht₀.le)
  set rate := maxPermeability hk c * snappingSpectralGap hk c
  have hrate : 0 < rate := mul_pos (maxPermeability_pos hk hc) (snappingSpectralGap_pos hk hc)
  set Ksqrt : ℝ := Finset.univ.sup' (@Finset.univ_nonempty (Fin k) _ ⟨⟨0, by omega⟩⟩)
    fun i ↦ ∑ j : Fin k, Real.sqrt (c i / c j)
  have hKsqrt : 0 ≤ Ksqrt :=
    (Finset.sum_nonneg fun j _ ↦ Real.sqrt_nonneg _).trans
      (Finset.le_sup' (f := fun i ↦ ∑ j : Fin k, Real.sqrt (c i / c j))
        (Finset.mem_univ ⟨0, by omega⟩))
  have hconst_lim :
      Tendsto (fun ε : Set.Ioi (0 : ℝ) ↦ Ksqrt * Real.exp (-(rate * t₀) * (ε : ℝ)⁻¹) * ‖u‖)
        posZeroFilter (𝓝 0) := by
    have hinv : Tendsto (fun ε : Set.Ioi (0 : ℝ) ↦ (ε : ℝ)⁻¹) posZeroFilter atTop :=
      tendsto_posZeroFilter_comp_coe_iff.mpr tendsto_inv_nhdsGT_zero
    have hmul : Tendsto (fun ε : Set.Ioi (0 : ℝ) ↦ -(rate * t₀) * (ε : ℝ)⁻¹)
        posZeroFilter atBot :=
      hinv.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos hrate ht₀))
    have hcomp := ((Real.tendsto_exp_atBot.comp hmul).const_mul Ksqrt).mul_const ‖u‖
    simpa only [Function.comp_def, zero_mul, mul_zero] using hcomp
  rw [Metric.tendstoUniformlyOn_iff] at hzero ⊢
  intro η hη
  filter_upwards [hzero (η / 2) (half_pos hη),
    hconst_lim.eventually (gt_mem_nhds (half_pos hη))] with ε hε0 hεc t ht
  have ht_pos : 0 ≤ t := ht₀.le.trans (Set.mem_Ici.mp ht)
  have hεpos : 0 < (ε : ℝ) := Set.mem_Ioi.mp ε.2
  have hdecomp : kelvinIntegralVec ((ε : ℝ)⁻¹ • c) f t =
      kelvinIntegralVec ((ε : ℝ)⁻¹ • c) f₀ t +
        kelvinIntegralVec ((ε : ℝ)⁻¹ • c) const_u t := by
    rw [← kelvinIntegralVec_add, sub_add_cancel]
  have hlim_decomp :
      walshProjVec (walshWeights c) (fun j ↦ f j (ENNReal.ofReal t)) -
        (fun j ↦ f j (ENNReal.ofReal t)) =
      (walshProjVec (walshWeights c) (fun j ↦ f₀ j (ENNReal.ofReal t)) -
        fun j ↦ f₀ j (ENNReal.ofReal t)) +
      (walshProjVec (walshWeights c) u - u) := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, walshProjVec_apply, f₀, ContinuousMap.sub_apply,
      const_u, ContinuousMap.const_apply, u, mul_sub, Finset.sum_sub_distrib]
    ring
  have hc_bound :
      ‖kelvinIntegralVec ((ε : ℝ)⁻¹ • c) const_u t -
        (walshProjVec (walshWeights c) u - u)‖ < η / 2 := by
    rw [kelvinIntegralVec_const, sub_sub_sub_cancel_right, snappingIntensityMatrix_smul,
      smul_smul, show t * (ε : ℝ)⁻¹ = (t / (ε : ℝ)) by ring]
    have hexp_le :
        Real.exp (-rate * (t / (ε : ℝ))) ≤ Real.exp (-(rate * t₀) * (ε : ℝ)⁻¹) := by
      refine Real.exp_le_exp.mpr ?_
      have htt : t₀ * (ε : ℝ)⁻¹ ≤ t / (ε : ℝ) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (Set.mem_Ici.mp ht) (inv_nonneg.mpr hεpos.le)
      nlinarith
    have hnorm := norm_exp_smul_snapping_sub_walshProj_bound hk hc
      (div_nonneg ht_pos hεpos.le) u
    have hle :
        Ksqrt * Real.exp (-rate * (t / (ε : ℝ))) * ‖u‖ ≤
          Ksqrt * Real.exp (-(rate * t₀) * (ε : ℝ)⁻¹) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hKsqrt) (norm_nonneg u)
    exact (hnorm.trans hle).trans_lt hεc
  rw [dist_comm, dist_eq_norm, hdecomp, hlim_decomp, add_sub_add_comm]
  have h0_bound : ‖kelvinIntegralVec ((ε : ℝ)⁻¹ • c) f₀ t -
      (walshProjVec (walshWeights c) (fun j ↦ f₀ j (ENNReal.ofReal t)) -
        fun j ↦ f₀ j (ENNReal.ofReal t))‖ < η / 2 := by
    rw [norm_sub_rev]; simpa [dist_eq_norm] using hε0 t ht
  simpa only [add_halves] using (norm_add_le _ _).trans_lt (add_lt_add h0_bound hc_bound)

/-- **Section 5 remark (line 816), pointwise at `t > 0`**: for any $f \in \mathfrak{F}_k$ and any
$t > 0$, `kelvinIntegralVec (ε⁻¹ • c) f t` converges to $\Pi f(t) - f(t)$ as $\varepsilon \to 0^+$.
-/
theorem tendsto_kelvinIntegralVec_of_pos (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (f : FkSpace k) {t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun ε : Set.Ioi (0 : ℝ) ↦ kelvinIntegralVec ((ε : ℝ)⁻¹ • c) f t)
      posZeroFilter
      (𝓝 (walshProjVec (walshWeights c) (fun j ↦ f j (ENNReal.ofReal t)) -
        fun j ↦ f j (ENNReal.ofReal t))) :=
  (tendstoUniformlyOn_kelvinIntegralVec_of_pos_Ici hk hc f ht).tendsto_at
    (Set.mem_Ici.mpr le_rfl)

/-- **Section 5 remark (jump discontinuity at `t = 0`)**: at `t = 0`, `kelvinIntegralVec`
vanishes for all `ε > 0`, whereas `walshProjVec (walshWeights c) f(0) - f(0) ≠ 0` whenever
`f ∉ F0Submodule k`. -/
theorem kelvinIntegralVec_zero_ne_limit_of_not_mem (c : Fin k → ℝ) {f : FkSpace k}
    (hf : f ∉ F0Submodule k) (ε : ℝ) :
    kelvinIntegralVec (ε⁻¹ • c) f 0 ≠
      walshProjVec (walshWeights c) (fun j ↦ f j 0) - fun j ↦ f j 0 := by
  rw [kelvinIntegralVec_zero]
  intro h
  apply hf
  intro i₁ i₂
  have h1 := congrFun h i₁
  have h2 := congrFun h i₂
  simp only [Pi.zero_apply, Pi.sub_apply, walshProjVec_apply] at h1 h2
  linarith

private lemma toEReal_ofReal_eq_coe {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.ofReal x).toEReal = (x : EReal) := by
  change ((x.toNNReal : ℝ) : EReal) = (x : EReal); rw [Real.coe_toNNReal x hx]

private lemma snappingOutCosineFamily_apply_t_eq (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {ε : ℝ} (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t) (f : FkSpace k)
    (i : Fin k) :
    snappingOutCosineFamily hk (scaledPermeability_pos hc hε) t f i (ENNReal.ofReal t) =
      (1 / 2 : ℝ) * (f i (ENNReal.ofReal (2 * t)) + f i 0) := by
  rw [snappingOutCosineFamily_apply, restrictionOp_apply, productCosineFamily_apply,
    toEReal_ofReal_eq_coe ht, basicCosineFamily_apply, translateEReal_coe,
    translateEReal_coe]
  have ht2 : 0 ≤ t + t := by linarith
  have h0 : t + -t = 0 := by ring
  rw [kelvinExtensionOp_apply_nonneg hk (scaledPermeability_pos hc hε) f i ht2, h0,
    kelvinExtensionOp_apply_nonneg hk (scaledPermeability_pos hc hε) f i le_rfl,
    ENNReal.ofReal_zero, show t + t = 2 * t by ring]

private lemma snappingOutCosineFamily_apply_sub_delta (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {ε : ℝ} (hε : 0 < ε) {t δ : ℝ} (hδ0 : 0 < δ) (hδt : δ < t)
    (f : FkSpace k) (i : Fin k) :
    snappingOutCosineFamily hk (scaledPermeability_pos hc hε) t f i (ENNReal.ofReal (t - δ)) =
      (1 / 2 : ℝ) * (f i (ENNReal.ofReal (2 * t - δ)) + f i (ENNReal.ofReal δ)) +
        kelvinIntegralVec (ε⁻¹ • c) f δ i := by
  have hsub_nn : 0 ≤ t - δ := sub_nonneg.mpr hδt.le
  rw [snappingOutCosineFamily_apply, restrictionOp_apply, productCosineFamily_apply,
    toEReal_ofReal_eq_coe hsub_nn, basicCosineFamily_apply, translateEReal_coe,
    translateEReal_coe]
  have hpos_arg : 0 ≤ t - δ + t := by linarith
  have hneg_arg : t - δ + -t = -δ := by ring
  rw [kelvinExtensionOp_apply_nonneg hk (scaledPermeability_pos hc hε) f i hpos_arg, hneg_arg,
    kelvinExtensionOp_apply_neg_of_nonneg hk (scaledPermeability_pos hc hε) f i hδ0.le,
    kelvinNegBranch_ofReal hk (scaledPermeability_pos hc hε) f i hδ0.le,
    show t - δ + t = 2 * t - δ by ring]
  ring

private lemma not_tendsto_snappingOutCosineFamily_of_pos (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {f : FkSpace k} (hf : f ∉ F0Submodule k) {t : ℝ} (ht : 0 < t) :
    ¬ ∃ g : FkSpace k, Tendsto
      (fun ε : Set.Ioi (0 : ℝ) ↦
        snappingOutCosineFamily hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2)) t f)
      posZeroFilter (𝓝 g) := by
  rintro ⟨g, hg⟩
  have : posZeroFilter.NeBot := posZeroFilter_neBot
  have heval : ∀ (x : ℝ≥0∞) (i : Fin k), Tendsto
      (fun ε : Set.Ioi (0 : ℝ) ↦
        snappingOutCosineFamily hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2)) t f i x)
      posZeroFilter (𝓝 (g i x)) := fun x i ↦
    (((continuous_eval_const x).comp (continuous_apply i)).continuousAt.tendsto).comp hg
  have hg_t : ∀ i : Fin k,
      g i (ENNReal.ofReal t) = (1 / 2 : ℝ) * (f i (ENNReal.ofReal (2 * t)) + f i 0) :=
    fun i ↦ tendsto_nhds_unique
      ((heval (ENNReal.ofReal t) i).congr fun ε ↦
        snappingOutCosineFamily_apply_t_eq hk hc (Set.mem_Ioi.mp ε.2) t ht.le f i)
      tendsto_const_nhds
  have hg_sub : ∀ (δ : ℝ), 0 < δ → δ < t → ∀ i : Fin k,
      g i (ENNReal.ofReal (t - δ)) =
        (1 / 2 : ℝ) * (f i (ENNReal.ofReal (2 * t - δ)) - f i (ENNReal.ofReal δ)) +
          walshProjVec (walshWeights c) (fun j ↦ f j (ENNReal.ofReal δ)) i := by
    intro δ hδ0 hδt i
    have hkel := ((continuous_apply i).continuousAt.tendsto).comp
      (tendsto_kelvinIntegralVec_of_pos hk hc f hδ0)
    have hrhs_tend : Tendsto (fun ε : Set.Ioi (0 : ℝ) ↦
        (1 / 2 : ℝ) * (f i (ENNReal.ofReal (2 * t - δ)) + f i (ENNReal.ofReal δ)) +
          kelvinIntegralVec ((ε : ℝ)⁻¹ • c) f δ i)
        posZeroFilter
        (𝓝 ((1 / 2 : ℝ) * (f i (ENNReal.ofReal (2 * t - δ)) - f i (ENNReal.ofReal δ)) +
          walshProjVec (walshWeights c) (fun j ↦ f j (ENNReal.ofReal δ)) i)) := by
      have hconst := (tendsto_const_nhds (x :=
        (1 / 2 : ℝ) * (f i (ENNReal.ofReal (2 * t - δ)) + f i (ENNReal.ofReal δ)))).add hkel
      rw [show (1 / 2 : ℝ) * (f i (ENNReal.ofReal (2 * t - δ)) - f i (ENNReal.ofReal δ)) +
          walshProjVec (walshWeights c) (fun j ↦ f j (ENNReal.ofReal δ)) i =
        (1 / 2 : ℝ) * (f i (ENNReal.ofReal (2 * t - δ)) + f i (ENNReal.ofReal δ)) +
          (walshProjVec (walshWeights c) (fun j ↦ f j (ENNReal.ofReal δ)) -
            fun j ↦ f j (ENNReal.ofReal δ)) i by simp only [Pi.sub_apply]; ring]
      exact hconst
    exact tendsto_nhds_unique
      ((heval (ENNReal.ofReal (t - δ)) i).congr fun ε ↦
        snappingOutCosineFamily_apply_sub_delta hk hc (Set.mem_Ioi.mp ε.2) hδ0 hδt f i)
      hrhs_tend
  have hf_proj : ∀ i : Fin k, f i 0 = walshProjVec (walshWeights c) (fun j ↦ f j 0) i := by
    intro i
    have hlhs : Tendsto (fun δ : ℝ ↦ g i (ENNReal.ofReal (t - δ))) (𝓝[>] (0 : ℝ))
        (𝓝 (g i (ENNReal.ofReal t))) := by
      have hcont : Continuous (fun δ : ℝ ↦ g i (ENNReal.ofReal (t - δ))) :=
        (g i).continuous.comp (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id))
      simpa only [sub_zero] using (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    have hrhs : Tendsto (fun δ : ℝ ↦
        (1 / 2 : ℝ) * (f i (ENNReal.ofReal (2 * t - δ)) - f i (ENNReal.ofReal δ)) +
          walshProjVec (walshWeights c) (fun j ↦ f j (ENNReal.ofReal δ)) i)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((1 / 2 : ℝ) * (f i (ENNReal.ofReal (2 * t)) - f i 0) +
          walshProjVec (walshWeights c) (fun j ↦ f j 0) i)) := by
      have h1 : Continuous (fun δ : ℝ ↦ f i (ENNReal.ofReal (2 * t - δ))) :=
        (f i).continuous.comp (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id))
      have h2 : Continuous (fun δ : ℝ ↦ f i (ENNReal.ofReal δ)) :=
        (f i).continuous.comp ENNReal.continuous_ofReal
      have h3 : Continuous (fun δ : ℝ ↦
          walshProjVec (walshWeights c) (fun j ↦ f j (ENNReal.ofReal δ)) i) :=
        ((continuous_apply i).comp (walshProjVec (walshWeights c)).continuous).comp
          (continuous_pi fun j ↦ (f j).continuous.comp ENNReal.continuous_ofReal)
      have hcomb : Continuous (fun δ : ℝ ↦
          (1 / 2 : ℝ) * (f i (ENNReal.ofReal (2 * t - δ)) - f i (ENNReal.ofReal δ)) +
            walshProjVec (walshWeights c) (fun j ↦ f j (ENNReal.ofReal δ)) i) :=
        ((h1.sub h2).const_mul (1 / 2 : ℝ)).add h3
      simpa only [sub_zero, ENNReal.ofReal_zero] using
        (hcomb.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    have hev_eq : (fun δ : ℝ ↦ g i (ENNReal.ofReal (t - δ))) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun δ : ℝ ↦
          (1 / 2 : ℝ) * (f i (ENNReal.ofReal (2 * t - δ)) - f i (ENNReal.ofReal δ)) +
            walshProjVec (walshWeights c) (fun j ↦ f j (ENNReal.ofReal δ)) i) := by
      filter_upwards [Ioo_mem_nhdsGT ht] with δ hδ
      exact hg_sub δ hδ.1 hδ.2 i
    have heq := tendsto_nhds_unique (hlhs.congr' hev_eq) hrhs
    linarith [hg_t i]
  apply hf
  intro i₁ i₂
  rw [hf_proj i₁, hf_proj i₂]
  simp only [walshProjVec_apply]

/-- **Corollary 5.2 (`\label{coc:cor1}`) on $\mathfrak{F}_k$**: for every
$f \in \mathfrak{F}_k \setminus \mathfrak{F}_k^0$ and every `t ≠ 0`,
`snappingOutCosineFamily hk (scaledPermeability_pos hc ε) t f` has no limit in `FkSpace k` as
`ε → 0⁺`. -/
theorem not_tendsto_snappingOutCosineFamily_of_not_mem (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {f : FkSpace k} (hf : f ∉ F0Submodule k) {t : ℝ} (ht : t ≠ 0) :
    ¬ ∃ g : FkSpace k, Tendsto
      (fun ε : Set.Ioi (0 : ℝ) ↦
        snappingOutCosineFamily hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2)) t f)
      posZeroFilter (𝓝 g) := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rintro ⟨g, hg⟩
    refine not_tendsto_snappingOutCosineFamily_of_pos hk hc hf (neg_pos.mpr hneg) ⟨g, ?_⟩
    refine hg.congr fun ε ↦ ?_
    exact ((snappingOutCosineFamily hk _).map_neg_apply t f).symm
  · exact not_tendsto_snappingOutCosineFamily_of_pos hk hc hf hpos

/-- **Corollary 5.2 (`\label{coc:cor1}`) on $C(S_k)$**: for every
$f \in C(S_k) \setminus C(K_{1,k})$ and every `t ≠ 0`,
`snappingOutCosineFamilyOnRay hk (scaledPermeability_pos hc ε) t f` has no limit in `C(RayUnion k,
ℝ)` as `ε → 0⁺`. -/
theorem not_tendsto_snappingOutCosineFamilyOnRay_of_not_mem (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {f : C(RayUnion k, ℝ)} (hf : f ∉ starGraphSubmodule k) {t : ℝ}
    (ht : t ≠ 0) :
    ¬ ∃ g : C(RayUnion k, ℝ), Tendsto
      (fun ε : Set.Ioi (0 : ℝ) ↦
        snappingOutCosineFamilyOnRay hk (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2)) t f)
      posZeroFilter (𝓝 g) := by
  rintro ⟨g, hg⟩
  have hf_fk : rayContinuousEquivFk k f ∉ F0Submodule k := by
    rwa [rayContinuousEquivFk_mem_F0Submodule_iff]
  refine not_tendsto_snappingOutCosineFamily_of_not_mem hk hc hf_fk ht
    ⟨rayContinuousEquivFk k g, ?_⟩
  have hcomp := ((rayContinuousEquivFk k).continuous.tendsto g).comp hg
  refine hcomp.congr fun ε ↦ ?_
  dsimp only [Function.comp_apply]
  rw [snappingOutCosineFamilyOnRay_apply, (rayContinuousEquivFk k).apply_symm_apply]

end NonConvergenceOutsideRegularity

/-! ### 3. Concrete non-vacuity witness on $k = 3$ rays -/

section Witness

/-- Concrete non-vacuity witness on $k = 3$ rays with asymmetric permeabilities $c = (1, 2, 3)$:
1. For a non-constant regularity datum $f \in C(K_{1,3})$ ($f(i, x) = e^{-x}$), the snapping-out
   cosine families converge uniformly on $\mathbb{R}$ and the semigroups converge uniformly on
   $[0, \infty)$ (Theorems 5.1(a)–(b) and 4.1(a)).
2. For $g_0 \in C(S_3) \setminus C(K_{1,3})$ ($g_0(i, x) = i$), the snapping-out cosine family at
   `t = 1` admits no limit as $\varepsilon \to 0^+$ (Corollary 5.2). -/
theorem exists_cosineConvergence_witness_fin_three :
    ∃ (c : Fin 3 → ℝ) (hc : ∀ i, 0 < c i) (f : C(StarGraph 3, ℝ)) (g₀ : C(RayUnion 3, ℝ)),
      TendstoUniformly
        (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
          snappingOutCosineFamilyOnRay (by omega : 2 ≤ 3)
            (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2)) t
            (starGraphToRayContinuous (by omega : 1 ≤ 3) f))
        (fun t : ℝ ↦
          starGraphToRayContinuous (by omega : 1 ≤ 3)
            (walshStarGraphCosineFamily (by omega : 1 ≤ 3) (fun i ↦ (walshWeights_pos hc i).le)
              (sum_walshWeights (by omega) hc) t f))
        posZeroFilter ∧
      TendstoUniformlyOn
        (fun (ε : Set.Ioi (0 : ℝ)) (t : ℝ) ↦
          (nonStickySnappingOutSemigroup (by omega : 2 ≤ 3)
              (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2))
            ).toStronglyContinuousSemigroup.realOperator t
              (starGraphToRayContinuous (by omega : 1 ≤ 3) f))
        (fun t : ℝ ↦
          starGraphToRayContinuous (by omega : 1 ≤ 3)
            ((walshSemigroup (by omega : 1 ≤ 3) le_rfl (fun i ↦ (walshWeights_pos hc i).le)
                (by simpa using sum_walshWeights (by omega) hc)
              ).toStronglyContinuousSemigroup.realOperator t f))
        posZeroFilter (Set.Ici 0) ∧
      g₀ ∉ starGraphSubmodule 3 ∧
      ¬ ∃ h : C(RayUnion 3, ℝ), Tendsto
        (fun ε : Set.Ioi (0 : ℝ) ↦
          snappingOutCosineFamilyOnRay (by omega : 2 ≤ 3)
            (scaledPermeability_pos hc (Set.mem_Ioi.mp ε.2)) 1 g₀)
        posZeroFilter (𝓝 h) := by
  let c : Fin 3 → ℝ := ![1, 2, 3]
  have hc : ∀ i, 0 < c i := fun i ↦ by fin_cases i <;> norm_num [c]
  let f0 : F0Submodule 3 := ⟨fun _ ↦ expDecayMap 1 one_pos, fun _ _ ↦ rfl⟩
  let f : C(StarGraph 3, ℝ) := (starGraphContinuousEquivF0 (by omega : 1 ≤ 3)).symm f0
  let g₀ : C(RayUnion 3, ℝ) :=
    (rayContinuousEquivFk 3).symm (fun i ↦ ContinuousMap.const ℝ≥0∞ (i : ℝ))
  have hg₀ : g₀ ∉ starGraphSubmodule 3 := fun hmem ↦ by
    have h01 := (mem_starGraphSubmodule_iff g₀).mp hmem 0 1
    simp [g₀] at h01
  exact ⟨c, hc, f, g₀,
    tendstoUniformly_snappingOutCosineFamilyOnRay (by omega) hc f,
    tendstoUniformlyOn_nonStickySnappingOutSemigroup_Ici (by omega) hc f,
    hg₀,
    not_tendsto_snappingOutCosineFamilyOnRay_of_not_mem (by omega) hc hg₀ one_ne_zero⟩

end Witness

end Papers.arxiv_2406_16800
