module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petru Jebelean, "Potential systems with
   singular $\Phi$-Laplacian", arXiv:2406.09090, https://arxiv.org/abs/2406.09090, DOI:
   https://doi.org/10.1142/s0219199725500415. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2406_09090.VariationalFunctional
public import PaperLib.Analysis.Variational.SzulkinSaddlePoint

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Strip Normal Cones, Arzelà–Ascoli Compactness, Szulkin Bridge, and Strip–Steklov Conditions

Normal-cone computation on the closed diagonal strip $\overline{D}_\sigma$
(Appendix `(A.1)`–`(A.2)`), Arzelà–Ascoli precompactness for norm-bounded subsets of
$\mathcal{K}$, Szulkin critical-point and Palais–Smale bridge lemmas connecting `energyFunctional`
to `TauCeti.szulkinAction`, Remark 4.3 on conical hulls and linear boundary conditions, and
Proposition 4.7 on strip–Steklov boundary conditions for Petru Jebelean, *Potential systems with
singular $\phi$-Laplacian*, `arXiv:2406.09090v1` (`main.tex`,
Sections 4 and Appendix). All declarations are proved under standard Lean axioms.

## Main declarations

- **Appendix `(A.1)`–`(A.2)` (`\label{connormal}`)**: `convexNormalCone_closedStrip_of_lt`,
  `convexNormalCone_closedStrip_of_eq`, `mem_convexNormalCone_closedStrip_eq`.
- **Arzelà–Ascoli compactness**: `isCompact_closure_range_of_mem_admissibleSet_bdd`,
  `exists_subseq_tendsto_of_mem_admissibleSet_bdd`.
- **Szulkin critical-point & PS bridge**: `isProper_psiFunctional_add_jFunctional`,
  `convex_epigraph_psiFunctional_add_jFunctional`,
  `lowerSemicontinuous_psiFunctional_add_jFunctional`, `energyFunctional_eq_szulkinAction`,
  `lowerSemicontinuous_energyFunctional`, `isSzulkinCriticalPoint_energy_iff`,
  `isSzulkinCriticalPointAt_energy_iff`, `isSzulkinPalaisSmaleSeqAt_of_isEnergyPSSeq`,
  `isEnergyPSSeq_of_isSzulkinPalaisSmaleSeqAt`, `isEnergyCriticalPoint_of_isMinOn_energyFunctional`.
- **Remark 4.3 (`\label{remark4}`)**: `conicalHull_eq_conicalHull_inter_closedStrip`,
  `remark_4_3_conicalHull_eq`, `linearBCSubspace`, `linearBCSubspace_def`,
  `mem_linearBCSubspace_iff`, `isClosed_linearBCSubspace`, `convex_linearBCSubspace`,
  `zero_mem_linearBCSubspace`, `isBoundaryPotential_indicatorEReal_linearBCSubspace`,
  `remark_4_3_linear_bc_normalCone`, `mem_subdifferential_indicator_linearBCSubspace_iff`.
- **Proposition 4.7 (`\label{condsigma}`, `\label{nconstrip}`, `\label{persteklov}`,
  `\label{neumsteklov}`, `\label{bcondsigma}`) & Difference-Potential Specialization
  (`\label{neumfxy}`, `\label{bcondsigmafxy}`)**: `fst_ofLp_gradient_eq`, `snd_ofLp_gradient_eq`,
  `isBoundaryPotential_add_indicatorEReal_stripSet`,
  `mem_subdifferential_add_indicatorEReal_stripSet_iff`, `IsStripSteklovBC`, `isStripSteklovBC_def`,
  `isStripSteklovBC_iff`, `prop_4_7_condsigma_forced`, `prop_4_7_condsigma`,
  `gradient_comp_sub_endpoint`, `IsDiffStripSteklovBC`, `isDiffStripSteklovBC_def`,
  `isDiffStripSteklovBC_iff`, `IsStripSteklovBC.to_isDiffStripSteklovBC`.

## Source correspondence

- Appendix `(A.1)`–`(A.2)` & `\label{connormal}` (`main.tex` lines 839–846, 1051–1073):
  `convexNormalCone_closedStrip_of_lt`, `convexNormalCone_closedStrip_of_eq`,
  `mem_convexNormalCone_closedStrip_eq`.
- Remark 4.3 `\label{remark4}`, `\label{nconape}` (`main.tex` lines 660–674):
  `conicalHull_eq_conicalHull_inter_closedStrip`, `remark_4_3_conicalHull_eq`, `linearBCSubspace`,
  `remark_4_3_linear_bc_normalCone`, `mem_subdifferential_indicator_linearBCSubspace_iff`.
- Proposition 4.7 `\label{condsigma}`, `\label{nconstrip}`, `\label{partjS}`,
  `\label{persteklov}`, `\label{neumsteklov}`, `\label{bcondsigma}`, `\label{neumfxy}`,
  `\label{bcondsigmafxy}` (`main.tex` lines 769–892):
  `isBoundaryPotential_add_indicatorEReal_stripSet`,
  `mem_subdifferential_add_indicatorEReal_stripSet_iff`, `IsStripSteklovBC`,
  `prop_4_7_condsigma_forced`, `prop_4_7_condsigma`, `gradient_comp_sub_endpoint`,
  `IsDiffStripSteklovBC`, `IsStripSteklovBC.to_isDiffStripSteklovBC`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_09090

open Filter MeasureTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Normal Cone to the Closed Strip $\overline{D}_\sigma$ (Appendix `(A.1)`–`(A.2)`) -/

/-- At an interior point of $\overline{D}_\sigma$ ($\|z_1 - z_2\| < \sigma$), the convex normal
cone is $\{0\}$ (`\label{connormal}`, `main.tex` line 841). -/
theorem convexNormalCone_closedStrip_of_lt {N : ℕ} {σ : ℝ} {z : EndpointSpace N}
    (hz : ‖z.ofLp.1 - z.ofLp.2‖ < σ) :
    VariationalAnalysis.convexNormalCone (closedStrip N σ) z = {0} := by
  have hz_mem : z ∈ closedStrip N σ := hz.le
  ext w
  simp only [VariationalAnalysis.mem_convexNormalCone_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hw⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hz_mem, fun _ _ ↦ by simp⟩⟩
  let r : ℝ := σ - ‖z.ofLp.1 - z.ofLp.2‖
  have hr : 0 < r := sub_pos.mpr hz
  let d : ℝ := ‖w.ofLp.1 - w.ofLp.2‖ + 1
  have hd : 0 < d := by positivity
  let t : ℝ := r / d
  have ht : 0 < t := div_pos hr hd
  have hy_mem : z + t • w ∈ closedStrip N σ := by
    rw [mem_closedStrip_iff]
    have hdiff : (z + t • w).ofLp.1 - (z + t • w).ofLp.2 =
        (z.ofLp.1 - z.ofLp.2) + t • (w.ofLp.1 - w.ofLp.2) := by
      change z.ofLp.1 + t • w.ofLp.1 - (z.ofLp.2 + t • w.ofLp.2) = _
      rw [smul_sub]; abel
    have hmul : t * ‖w.ofLp.1 - w.ofLp.2‖ ≤ r := by
      calc (r / d) * ‖w.ofLp.1 - w.ofLp.2‖ ≤ (r / d) * d :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (div_nonneg hr.le hd.le)
        _ = r := div_mul_cancel₀ _ hd.ne'
    rw [hdiff]
    calc ‖(z.ofLp.1 - z.ofLp.2) + t • (w.ofLp.1 - w.ofLp.2)‖
        ≤ ‖z.ofLp.1 - z.ofLp.2‖ + ‖t • (w.ofLp.1 - w.ofLp.2)‖ := norm_add_le _ _
      _ = ‖z.ofLp.1 - z.ofLp.2‖ + t * ‖w.ofLp.1 - w.ofLp.2‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht.le]
      _ ≤ ‖z.ofLp.1 - z.ofLp.2‖ + r := add_le_add_right hmul _
      _ = σ := by dsimp [r]; ring
  have hineq := hw (z + t • w) hy_mem
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hineq
  exact norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hineq ht) (sq_nonneg _)))

/-- At a boundary point of $\overline{D}_\sigma$ ($\|z_1 - z_2\| = \sigma$, $\sigma > 0$),
$N_{\overline{D}_\sigma}(z) = \{s(z_1 - z_2, z_2 - z_1) : s \ge 0\}$ (Appendix `(A.1)`–`(A.2)`,
`main.tex` lines 1053–1073). -/
theorem convexNormalCone_closedStrip_of_eq {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {z : EndpointSpace N} (hz : ‖z.ofLp.1 - z.ofLp.2‖ = σ) :
    VariationalAnalysis.convexNormalCone (closedStrip N σ) z =
      {w | ∃ s : ℝ, 0 ≤ s ∧
        w = s • endpointPair (z.ofLp.1 - z.ofLp.2) (z.ofLp.2 - z.ofLp.1)} := by
  have hz_mem : z ∈ closedStrip N σ := hz.le
  ext w
  rw [VariationalAnalysis.mem_convexNormalCone_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, hw⟩ ↦ ?_, fun ⟨s, hs, hw⟩ ↦ ⟨hz_mem, fun x hx ↦ ?_⟩⟩
  · let ξ₁ : VecN N := w.ofLp.1
    let ξ₂ : VecN N := w.ofLp.2
    have hsum_zero : ξ₁ + ξ₂ = 0 := by
      have hpair : ∀ y : VecN N, ⟪ξ₁ + ξ₂, y⟫_ℝ ≤ 0 := fun y ↦ by
        have hx_mem : endpointPair (z.ofLp.1 + y) (z.ofLp.2 + y) ∈ closedStrip N σ := by
          rw [mem_closedStrip_iff, fst_ofLp_endpointPair, snd_ofLp_endpointPair]
          simpa [add_sub_add_right_eq_sub] using hz.le
        have h1 := hw _ hx_mem
        change ⟪endpointPair ξ₁ ξ₂,
          endpointPair (z.ofLp.1 + y) (z.ofLp.2 + y) - endpointPair z.ofLp.1 z.ofLp.2⟫_ℝ ≤ 0 at h1
        rw [← endpointPair_sub, add_sub_cancel_left, add_sub_cancel_left, inner_endpointPair] at h1
        rw [inner_add_left]; exact h1
      have hsq := hpair (ξ₁ + ξ₂)
      rw [real_inner_self_eq_norm_sq] at hsq
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    have hξ₂ : ξ₂ = -ξ₁ := eq_neg_of_add_eq_zero_right hsum_zero
    have hA2 : ∀ x ∈ closedStrip N σ,
        ⟪ξ₁, x.ofLp.1 - x.ofLp.2⟫_ℝ ≤ ⟪ξ₁, z.ofLp.1 - z.ofLp.2⟫_ℝ := fun x hx ↦ by
      have h1 := hw x hx
      rw [← endpointPair_eta w, ← endpointPair_eta x, ← endpointPair_eta z, ← endpointPair_sub,
        inner_endpointPair] at h1
      change ⟪ξ₁, x.ofLp.1 - z.ofLp.1⟫_ℝ + ⟪ξ₂, x.ofLp.2 - z.ofLp.2⟫_ℝ ≤ 0 at h1
      rw [hξ₂, inner_neg_left, inner_sub_right, inner_sub_right] at h1
      rw [inner_sub_right, inner_sub_right]; linarith
    by_cases hξ₁ : ξ₁ = 0
    · refine ⟨0, le_rfl, ?_⟩
      rw [zero_smul, ← endpointPair_eta w, show w.ofLp.1 = ξ₁ from rfl,
        show w.ofLp.2 = ξ₂ from rfl, hξ₂, hξ₁, neg_zero, endpointPair_zero]
    · have hnorm_pos : 0 < ‖ξ₁‖ := norm_pos_iff.mpr hξ₁
      have hx₀_mem : endpointPair ((σ / ‖ξ₁‖) • ξ₁) 0 ∈ closedStrip N σ := by
        rw [mem_closedStrip_iff, fst_ofLp_endpointPair, snd_ofLp_endpointPair, sub_zero,
          norm_smul, Real.norm_of_nonneg (div_nonneg hσ.le hnorm_pos.le),
          div_mul_cancel₀ _ hnorm_pos.ne']
      have hcs_ge : σ * ‖ξ₁‖ ≤ ⟪ξ₁, z.ofLp.1 - z.ofLp.2⟫_ℝ := by
        have h1 := hA2 _ hx₀_mem
        rw [fst_ofLp_endpointPair, snd_ofLp_endpointPair, sub_zero, real_inner_smul_right,
          real_inner_self_eq_norm_sq] at h1
        calc σ * ‖ξ₁‖ = σ / ‖ξ₁‖ * ‖ξ₁‖ ^ 2 := by field_simp [hnorm_pos.ne']
          _ ≤ ⟪ξ₁, z.ofLp.1 - z.ofLp.2⟫_ℝ := h1
      let v : VecN N := z.ofLp.1 - z.ofLp.2
      let s : ℝ := ⟪ξ₁, v⟫_ℝ / σ ^ 2
      have hs_nn : 0 ≤ s :=
        div_nonneg ((mul_nonneg hσ.le hnorm_pos.le).trans hcs_ge) (sq_nonneg σ)
      have hsq_le : ‖ξ₁ - s • v‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs_nn, hz]
        have hcs_sq : (σ * ‖ξ₁‖) ^ 2 ≤ ⟪ξ₁, v⟫_ℝ ^ 2 :=
          sq_le_sq' (by linarith [mul_nonneg hσ.le hnorm_pos.le]) hcs_ge
        have hdiv_le : ‖ξ₁‖ ^ 2 ≤ ⟪ξ₁, v⟫_ℝ ^ 2 / σ ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hσ)]; nlinarith [hcs_sq]
        have hid : ‖ξ₁‖ ^ 2 - 2 * (s * ⟪ξ₁, v⟫_ℝ) + (s * σ) ^ 2 =
            ‖ξ₁‖ ^ 2 - ⟪ξ₁, v⟫_ℝ ^ 2 / σ ^ 2 := by
          dsimp [s]; field_simp [hσ.ne']; ring
        linarith
      have hξ₁_eq : ξ₁ = s • v :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))))
      refine ⟨s, hs_nn, ?_⟩
      rw [← endpointPair_eta w, show w.ofLp.1 = ξ₁ from rfl, show w.ofLp.2 = ξ₂ from rfl,
        hξ₂, hξ₁_eq, ← smul_neg, neg_sub, endpointPair_smul]
  · rw [hw, real_inner_smul_left, ← endpointPair_eta (x - z), inner_endpointPair]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
    have hinner : ⟪z.ofLp.1 - z.ofLp.2, x.ofLp.1 - z.ofLp.1⟫_ℝ +
        ⟪z.ofLp.2 - z.ofLp.1, x.ofLp.2 - z.ofLp.2⟫_ℝ =
        ⟪z.ofLp.1 - z.ofLp.2, x.ofLp.1 - x.ofLp.2⟫_ℝ - ‖z.ofLp.1 - z.ofLp.2‖ ^ 2 := by
      rw [← neg_sub z.ofLp.1 z.ofLp.2, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right,
        ← real_inner_self_eq_norm_sq, ← inner_sub_right]
      congr 1; abel
    have hle : ⟪z.ofLp.1 - z.ofLp.2, x.ofLp.1 - x.ofLp.2⟫_ℝ ≤ σ ^ 2 := by
      calc ⟪z.ofLp.1 - z.ofLp.2, x.ofLp.1 - x.ofLp.2⟫_ℝ
          ≤ ‖z.ofLp.1 - z.ofLp.2‖ * ‖x.ofLp.1 - x.ofLp.2‖ := real_inner_le_norm _ _
        _ ≤ σ * σ := by
            rw [hz]; exact mul_le_mul_of_nonneg_left (mem_closedStrip_iff.mp hx) hσ.le
        _ = σ ^ 2 := by ring
    rw [hinner, hz]
    exact mul_nonpos_of_nonneg_of_nonpos hs (by linarith)

/-- Membership form of `convexNormalCone_closedStrip_of_eq` (Appendix `(A.1)`). -/
theorem mem_convexNormalCone_closedStrip_of_eq_iff {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {z w : EndpointSpace N} (hz : ‖z.ofLp.1 - z.ofLp.2‖ = σ) :
    w ∈ VariationalAnalysis.convexNormalCone (closedStrip N σ) z ↔
      ∃ s : ℝ, 0 ≤ s ∧ w = s • endpointPair (z.ofLp.1 - z.ofLp.2) (z.ofLp.2 - z.ofLp.1) := by
  rw [convexNormalCone_closedStrip_of_eq hσ hz, Set.mem_ofPred_eq]

/-- Complete characterization of $N_{\overline{D}_\sigma}(z)$ for $\sigma > 0$ and
$z \in \overline{D}_\sigma$ (`\label{connormal}`, `(A.1)`, `main.tex` lines 840–844, 1054). -/
theorem mem_convexNormalCone_closedStrip_eq {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {z : EndpointSpace N} (hz : z ∈ closedStrip N σ) :
    VariationalAnalysis.convexNormalCone (closedStrip N σ) z =
      if ‖z.ofLp.1 - z.ofLp.2‖ < σ then {0}
      else {w | ∃ s : ℝ, 0 ≤ s ∧
        w = s • endpointPair (z.ofLp.1 - z.ofLp.2) (z.ofLp.2 - z.ofLp.1)} := by
  split_ifs with hlt
  · exact convexNormalCone_closedStrip_of_lt hlt
  · exact convexNormalCone_closedStrip_of_eq hσ
      (le_antisymm (mem_closedStrip_iff.mp hz) (not_lt.mp hlt))

/-! ### 2. Arzelà–Ascoli Compactness for Norm-Bounded Sequences in $\mathcal{K}$ -/

/-- The closure of the range of any uniformly norm-bounded sequence in $\mathcal{K}$ is compact in
$C([0, T]; \mathbb{R}^N)$. -/
theorem isCompact_closure_range_of_mem_admissibleSet_bdd {N : ℕ} {T a : ℝ} (hT : 0 ≤ T)
    {u : ℕ → PathSpace T N} (hu : ∀ n, u n ∈ admissibleSet T a)
    {M : ℝ} (hbdd : ∀ n, ‖u n‖ ≤ M) :
    IsCompact (closure (Set.range u)) := by
  have hequi : Equicontinuous fun n ↦ ⇑(u n) := by
    refine UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.mpr ?_)
    let L : ℝ := max a 1
    have hL_pos : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
    refine fun ε hε ↦ ⟨ε / L, div_pos hε hL_pos, fun s t hst n ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub := norm_sub_le_of_mem_admissibleSet (hu n) t.2 s.2
    rw [extIcc_coe hT, extIcc_coe hT] at hsub
    calc ‖u n s - u n t‖ ≤ a * |(s : ℝ) - (t : ℝ)| := hsub
      _ ≤ L * dist s t := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hst hL_pos
      _ = ε := mul_div_cancel₀ _ hL_pos.ne'
  refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi fun t ↦
    ⟨Metric.closedBall (0 : VecN N) M, isCompact_closedBall _ M, fun n ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (ContinuousMap.norm_coe_le_norm (u n) t).trans (hbdd n)

/-- Every uniformly norm-bounded sequence in $\mathcal{K}$ admits a uniformly convergent
subsequence with limit in $\mathcal{K}$ (compactness of $W^{1, \infty} \hookrightarrow C$ via
Arzelà–Ascoli). -/
theorem exists_subseq_tendsto_of_mem_admissibleSet_bdd {N : ℕ} {T a : ℝ} (hT : 0 ≤ T)
    {u : ℕ → PathSpace T N} (hu : ∀ n, u n ∈ admissibleSet T a)
    {M : ℝ} (hbdd : ∀ n, ‖u n‖ ≤ M) :
    ∃ (v : PathSpace T N) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧ v ∈ admissibleSet T a := by
  obtain ⟨v, _, φ, hφ, htend⟩ :=
    (isCompact_closure_range_of_mem_admissibleSet_bdd hT hu hbdd).tendsto_subseq
      fun n ↦ subset_closure (Set.mem_range_self n)
  exact ⟨v, φ, hφ, htend, (isClosed_admissibleSet T a).mem_of_tendsto htend
    (Filter.Eventually.of_forall fun n ↦ hu (φ n))⟩

/-! ### 3. Szulkin Minimum Principle and Palais–Smale Bridge for $\mathcal{E}$ -/

private lemma jFunctional_ne_bot {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (v : PathSpace T N) : jFunctional hT j v ≠ ⊥ :=
  (TauCeti.isProper_iff.mp (isProper_jFunctional hT hj)).1 v

private lemma psi_add_j_ne_bot {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) (v : PathSpace T N) :
    psiFunctional T a Φ v + jFunctional hT j v ≠ ⊥ :=
  EReal.add_ne_bot_iff.mpr ⟨psiFunctional_ne_bot T a Φ v, jFunctional_ne_bot hT hj v⟩

private lemma ereal_sub_le_add_coe_iff {a b : EReal} (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥)
    (hb_top : b ≠ ⊤) (hb_bot : b ≠ ⊥) (r s : ℝ) :
    a - (r : EReal) ≤ b + (s : EReal) ↔ a.toReal - r ≤ b.toReal + s := by
  conv_lhs => rw [← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_toReal hb_top hb_bot,
    ← EReal.coe_sub, ← EReal.coe_add]
  exact EReal.coe_le_coe_iff

private lemma ereal_add_le_iff {a b : EReal} (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥)
    (hb_top : b ≠ ⊤) (hb_bot : b ≠ ⊥) (r : ℝ) :
    a + (r : EReal) ≤ b ↔ a.toReal + r ≤ b.toReal := by
  conv_lhs => rw [← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_toReal hb_top hb_bot,
    ← EReal.coe_add]
  exact EReal.coe_le_coe_iff

theorem isProper_psiFunctional_add_jFunctional {N : ℕ} {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a)
    (Φ : VecN N → ℝ) {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) :
    TauCeti.IsProper (fun v : PathSpace T N ↦ psiFunctional T a Φ v + jFunctional hT j v) :=
  TauCeti.isProper_iff.mpr ⟨psi_add_j_ne_bot hT a Φ hj, 0, by
    rw [psiFunctional_zero hT ha Φ, jFunctional_zero hT hj.2.2.2.1, zero_add]
    exact EReal.zero_ne_top⟩

theorem convex_epigraph_psiFunctional_add_jFunctional {N : ℕ} {T a : ℝ} (hT : 0 ≤ T)
    {Φ : VecN N → ℝ} (hΦ_cont : ContinuousOn Φ (Metric.closedBall 0 a))
    (hΦ_conv : ConvexOn ℝ (Metric.closedBall 0 a) Φ)
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) :
    Convex ℝ {p : PathSpace T N × ℝ | psiFunctional T a Φ p.1 + jFunctional hT j p.1 ≤ p.2} := by
  rintro ⟨u₁, r₁⟩ hr₁ ⟨u₂, r₂⟩ hr₂ α β hα hβ hαβ
  simp only [Set.mem_ofPred_eq] at hr₁ hr₂ ⊢
  have hu₁_ntop : psiFunctional T a Φ u₁ + jFunctional hT j u₁ ≠ ⊤ :=
    (hr₁.trans_lt (EReal.coe_lt_top r₁)).ne
  have hu₂_ntop : psiFunctional T a Φ u₂ + jFunctional hT j u₂ ≠ ⊤ :=
    (hr₂.trans_lt (EReal.coe_lt_top r₂)).ne
  have hp₁_bot := psiFunctional_ne_bot T a Φ u₁
  have hp₂_bot := psiFunctional_ne_bot T a Φ u₂
  have hj₁_bot := jFunctional_ne_bot hT hj u₁
  have hj₂_bot := jFunctional_ne_bot hT hj u₂
  have hp₁_top : psiFunctional T a Φ u₁ ≠ ⊤ := fun ht ↦
    hu₁_ntop (by rw [ht, EReal.top_add_of_ne_bot hj₁_bot])
  have hp₂_top : psiFunctional T a Φ u₂ ≠ ⊤ := fun ht ↦
    hu₂_ntop (by rw [ht, EReal.top_add_of_ne_bot hj₂_bot])
  have hj₁_top : jFunctional hT j u₁ ≠ ⊤ := fun ht ↦
    hu₁_ntop (by rw [ht, EReal.add_top_of_ne_bot hp₁_bot])
  have hj₂_top : jFunctional hT j u₂ ≠ ⊤ := fun ht ↦
    hu₂_ntop (by rw [ht, EReal.add_top_of_ne_bot hp₂_bot])
  rw [← EReal.coe_toReal hp₁_top hp₁_bot, ← EReal.coe_toReal hj₁_top hj₁_bot,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hr₁
  rw [← EReal.coe_toReal hp₂_top hp₂_bot, ← EReal.coe_toReal hj₂_top hj₂_bot,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hr₂
  have hp_conv := convex_epigraph_psiFunctional hT hΦ_cont hΦ_conv
    (x := (u₁, (psiFunctional T a Φ u₁).toReal)) (y := (u₂, (psiFunctional T a Φ u₂).toReal))
    (by simp [EReal.coe_toReal hp₁_top hp₁_bot]) (by simp [EReal.coe_toReal hp₂_top hp₂_bot])
    hα hβ hαβ
  have hj_conv := convex_epigraph_jFunctional hT hj
    (x := (u₁, (jFunctional hT j u₁).toReal)) (y := (u₂, (jFunctional hT j u₂).toReal))
    (by simp only [Set.mem_ofPred_eq]; exact (EReal.coe_toReal hj₁_top hj₁_bot).symm.le)
    (by simp only [Set.mem_ofPred_eq]; exact (EReal.coe_toReal hj₂_top hj₂_bot).symm.le) hα hβ hαβ
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp_conv hj_conv ⊢
  refine (add_le_add hp_conv hj_conv).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith

theorem lowerSemicontinuous_psiFunctional_add_jFunctional {N : ℕ} {T a : ℝ} (hT : 0 ≤ T)
    {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ)
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) :
    LowerSemicontinuous (fun v : PathSpace T N ↦ psiFunctional T a Φ v + jFunctional hT j v) :=
  (lowerSemicontinuous_psiFunctional hT hΦ).add' (lowerSemicontinuous_jFunctional hT hj) fun v ↦
    EReal.continuousAt_add (Or.inr (jFunctional_ne_bot hT hj v))
      (Or.inl (psiFunctional_ne_bot T a Φ v))

theorem energyFunctional_eq_szulkinAction {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ)
    (Φ : VecN N → ℝ) (j : EndpointSpace N → EReal) (F : ℝ → VecN N → ℝ) (v : PathSpace T N) :
    energyFunctional hT a Φ j F v =
      TauCeti.szulkinAction (potentialFunctional T F)
        (fun w ↦ psiFunctional T a Φ w + jFunctional hT j w) v := by
  rw [energyFunctional_def, TauCeti.szulkinAction_apply, add_comm]

theorem lowerSemicontinuous_energyFunctional {N : ℕ} {T a : ℝ} (hT : 0 ≤ T)
    {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ)
    {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F)
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) :
    LowerSemicontinuous (energyFunctional hT a Φ j F) := by
  have heq : energyFunctional hT a Φ j F = fun v : PathSpace T N ↦
      (potentialFunctional T F v : EReal) + (psiFunctional T a Φ v + jFunctional hT j v) :=
    funext fun v ↦ by rw [energyFunctional_def, add_comm]
  rw [heq]
  exact ((continuous_coe_real_ereal.comp
    (continuous_potentialFunctional hT hF)).lowerSemicontinuous).add'
    (lowerSemicontinuous_psiFunctional_add_jFunctional hT hΦ hj)
    fun _ ↦ EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))

theorem isSzulkinCriticalPoint_energy_iff {N : ℕ} {T a : ℝ} (hT : 0 ≤ T)
    (Φ : VecN N → ℝ) {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F)
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) (u : PathSpace T N) :
    TauCeti.IsSzulkinCriticalPt (potentialFunctional T F)
        (fun v ↦ psiFunctional T a Φ v + jFunctional hT j v) u ↔
      IsEnergyCriticalPoint hT a Φ j F u := by
  let ψ : PathSpace T N → EReal := fun v ↦ psiFunctional T a Φ v + jFunctional hT j v
  have hbot : ∀ v, ψ v ≠ ⊥ := psi_add_j_ne_bot hT a Φ hj
  rw [TauCeti.isSzulkinCriticalPoint_iff_forall_toReal hbot u, isEnergyCriticalPoint_iff]
  refine and_congr_right fun hu_top ↦ forall_congr' fun v ↦ ?_
  have hfd : fderiv ℝ (potentialFunctional T F) u (v - u) =
      potentialFunctionalGradPairing T F u (v - u) := by
    rw [(hasFDerivAt_potentialFunctional hT hF u).fderiv, potentialFunctionalFDeriv_apply]
  refine ⟨fun h (hv : ψ v ≠ ⊤) ↦ ?_, fun h (hv : ψ v ≠ ⊤) ↦ ?_⟩
  · have h' := hfd ▸ h hv
    change ψ u ≤ ψ v + ((potentialFunctionalGradPairing T F u (v - u) : ℝ) : EReal)
    rw [← sub_zero (ψ u)]
    exact (ereal_sub_le_add_coe_iff hu_top (hbot u) hv (hbot v) 0 _).mpr (by linarith)
  · have h' : ψ u - ((0 : ℝ) : EReal) ≤
        ψ v + ((potentialFunctionalGradPairing T F u (v - u) : ℝ) : EReal) :=
      (sub_zero (ψ u)).symm ▸ h hv
    rw [ereal_sub_le_add_coe_iff hu_top (hbot u) hv (hbot v)] at h'
    rw [hfd]; linarith

theorem isSzulkinCriticalPointAt_energy_iff {N : ℕ} {T a : ℝ} (hT : 0 ≤ T)
    (Φ : VecN N → ℝ) {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F)
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) (c : ℝ) (u : PathSpace T N) :
    TauCeti.IsSzulkinCriticalPointAt (potentialFunctional T F)
        (fun v ↦ psiFunctional T a Φ v + jFunctional hT j v) c u ↔
      IsEnergyCriticalPoint hT a Φ j F u ∧ energyFunctional hT a Φ j F u = (c : EReal) := by
  rw [TauCeti.isSzulkinCriticalPointAt_iff, isSzulkinCriticalPoint_energy_iff hT Φ hF hj u,
    energyFunctional_eq_szulkinAction]

theorem isSzulkinPalaisSmaleSeqAt_of_isEnergyPSSeq {N : ℕ} {T a : ℝ} (hT : 0 ≤ T)
    (Φ : VecN N → ℝ) {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F)
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) {u : ℕ → PathSpace T N}
    (hu : IsEnergyPSSeq hT a Φ j F u) :
    ∃ c : ℝ, Tendsto (fun n ↦ energyFunctional hT a Φ j F (u n)) atTop (𝓝 (c : EReal)) ∧
      TauCeti.IsSzulkinPalaisSmaleSeqAt (potentialFunctional T F)
        (fun v ↦ psiFunctional T a Φ v + jFunctional hT j v) c u := by
  let ψ : PathSpace T N → EReal := fun v ↦ psiFunctional T a Φ v + jFunctional hT j v
  have hbot : ∀ v, ψ v ≠ ⊥ := psi_add_j_ne_bot hT a Φ hj
  obtain ⟨hdom, ⟨c, hc⟩, ε, hε_tend, hineq⟩ := isEnergyPSSeq_def hT a Φ j F u ▸ hu
  have hdom' : ∀ n, ψ (u n) ≠ ⊤ := hdom
  refine ⟨c, hc, ?_⟩
  rw [TauCeti.isSzulkinPalaisSmaleSeqAt_iff_exists_pos_tendsto_zero]
  refine ⟨fun n ↦ ⟨hbot (u n), hdom' n⟩, ?_, fun n ↦ max (ε n) 0 + 1 / ((n : ℝ) + 1),
    fun n ↦ add_pos_of_nonneg_of_pos (le_max_right _ _) (by positivity), ?_, fun n v ↦ ?_⟩
  · have hact_eq : (fun n ↦ (TauCeti.szulkinAction (potentialFunctional T F) ψ (u n)).toReal) =
        fun n ↦ potentialFunctional T F (u n) + (ψ (u n)).toReal := funext fun n ↦
      TauCeti.toReal_szulkinAction (hdom' n) (hbot (u n))
    rw [hact_eq]
    exact EReal.tendsto_coe.mp (hc.congr fun n ↦ by
      rw [energyFunctional_eq_szulkinAction]
      exact TauCeti.szulkinAction_eq_coe (φ := potentialFunctional T F) (ψ := ψ)
        (hdom' n) (hbot (u n)))
  · simpa using (hε_tend.max (tendsto_const_nhds (x := (0 : ℝ)))).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  · rcases eq_or_ne (ψ v) ⊤ with hv_top | hv_top
    · rw [TauCeti.szulkinVariation_eq_top_of_right (hbot (u n)) hv_top]; exact le_top
    · rw [TauCeti.coe_le_szulkinVariation_iff (ψ := ψ) (hdom' n) (hbot (u n)) (hbot v),
        (hasFDerivAt_potentialFunctional hT hF (u n)).fderiv, potentialFunctionalFDeriv_apply,
        ereal_add_le_iff (hdom' n) (hbot (u n)) hv_top (hbot v)]
      have hsub : (ψ (u n)).toReal - ε n * ‖v - u n‖ ≤
          (ψ v).toReal + potentialFunctionalGradPairing T F (u n) (v - u n) :=
        (ereal_sub_le_add_coe_iff (hdom' n) (hbot (u n)) hv_top (hbot v) _ _).mp (hineq n v hv_top)
      have hε_le : ε n ≤ max (ε n) 0 + 1 / ((n : ℝ) + 1) :=
        (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
      nlinarith [norm_nonneg (v - u n)]

theorem isEnergyPSSeq_of_isSzulkinPalaisSmaleSeqAt {N : ℕ} {T a : ℝ} (hT : 0 ≤ T)
    (Φ : VecN N → ℝ) {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F)
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) {c : ℝ} {u : ℕ → PathSpace T N}
    (hu : TauCeti.IsSzulkinPalaisSmaleSeqAt (potentialFunctional T F)
      (fun v ↦ psiFunctional T a Φ v + jFunctional hT j v) c u) :
    IsEnergyPSSeq hT a Φ j F u := by
  let ψ : PathSpace T N → EReal := fun v ↦ psiFunctional T a Φ v + jFunctional hT j v
  obtain ⟨hdom, hact, ε, _, _, hε_tend, hvar⟩ := TauCeti.isSzulkinPalaisSmaleSeqAt_iff.mp hu
  rw [isEnergyPSSeq_def]
  refine ⟨fun n ↦ (hdom n).2, ⟨c, ?_⟩, ε, hε_tend, fun n v (hv : ψ v ≠ ⊤) ↦ ?_⟩
  · refine (EReal.tendsto_coe.mpr hact).congr fun n ↦ ?_
    rw [energyFunctional_eq_szulkinAction]
    exact EReal.coe_toReal
      ((TauCeti.szulkinAction_ne_top_iff (φ := potentialFunctional T F) (ψ := ψ) (hdom n).1).mpr
        (hdom n).2)
      (TauCeti.szulkinAction_ne_bot (φ := potentialFunctional T F) (ψ := ψ) (hdom n).1)
  · have hv_bot : ψ v ≠ ⊥ := psi_add_j_ne_bot hT a Φ hj v
    have hv_var := hvar n v
    rw [TauCeti.coe_le_szulkinVariation_iff (ψ := ψ) (hdom n).2 (hdom n).1 hv_bot,
      (hasFDerivAt_potentialFunctional hT hF (u n)).fderiv, potentialFunctionalFDeriv_apply,
      ereal_add_le_iff (hdom n).2 (hdom n).1 hv hv_bot] at hv_var
    change ψ (u n) - ((ε n * ‖v - u n‖ : ℝ) : EReal) ≤
      ψ v + ((potentialFunctionalGradPairing T F (u n) (v - u n) : ℝ) : EReal)
    rw [ereal_sub_le_add_coe_iff (hdom n).2 (hdom n).1 hv hv_bot]
    linarith

/-- Any global minimizer of $\mathcal{E}$ on $C([0, T]; \mathbb{R}^N)$ is a Szulkin critical
point of $\mathcal{E}$ (`[Sz, Proposition 1.1]`, `main.tex` lines 637, 701). -/
theorem isEnergyCriticalPoint_of_isMinOn_energyFunctional {N : ℕ} {T a : ℝ} (hT : 0 ≤ T)
    {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ)
    {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F)
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) {u : PathSpace T N}
    (hmin : IsMinOn (energyFunctional hT a Φ j F) Set.univ u) :
    IsEnergyCriticalPoint hT a Φ j F u := by
  let ψ : PathSpace T N → EReal := fun v ↦ psiFunctional T a Φ v + jFunctional hT j v
  have hzero : energyFunctional hT a Φ j F 0 = 0 := by
    rw [energyFunctional_def, psiFunctional_zero hT hΦ.1.le Φ, jFunctional_zero hT hj.2.2.2.1,
      potentialFunctional_zero hT hF.2.2.2]; simp
  have hu_le0 : energyFunctional hT a Φ j F u ≤ 0 := (hmin (Set.mem_univ 0)).trans_eq hzero
  have hu_ntop : ψ u ≠ ⊤ := fun hu_top ↦ by
    have htop : energyFunctional hT a Φ j F u = ⊤ := by
      rw [energyFunctional_def]; change ψ u + (potentialFunctional T F u : EReal) = ⊤
      rw [hu_top, EReal.top_add_coe]
    rw [htop] at hu_le0; exact (not_lt_of_ge hu_le0) (EReal.coe_lt_top 0)
  rw [← isSzulkinCriticalPoint_energy_iff hT Φ hF hj u]
  exact VariationalAnalysis.isSzulkinCriticalPoint_of_isMinOn
    (contDiff_one_potentialFunctional hT hF)
    (isProper_psiFunctional_add_jFunctional hT hΦ.1.le Φ hj)
    (convex_epigraph_psiFunctional_add_jFunctional hT hΦ.2.2.2.2.1 hΦ.2.2.2.2.2.1.convexOn hj)
    hu_ntop fun v ↦ by
      rw [← energyFunctional_eq_szulkinAction, ← energyFunctional_eq_szulkinAction]
      exact hmin (Set.mem_univ v)

/-! ### 4. Remark 4.3: Conical Hulls and Linear Boundary Conditions -/

/-- General geometric identity: if $D \subseteq \mathbb{R}^N \times \mathbb{R}^N$ is convex,
$0 \in D$, and $\sigma > 0$, then $\mathrm{cone}\, D = \mathrm{cone}\,(D \cap \overline{D}_\sigma)$.
-/
theorem conicalHull_eq_conicalHull_inter_closedStrip {N : ℕ} {D : Set (EndpointSpace N)}
    (hD_conv : Convex ℝ D) (h0 : (0 : EndpointSpace N) ∈ D) {σ : ℝ} (hσ : 0 < σ) :
    conicalHull D = conicalHull (D ∩ closedStrip N σ) := by
  refine Subset.antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · obtain ⟨α, hα, z, hzD, rfl⟩ := mem_conicalHull_iff.mp hw
    by_cases hz_strip : z ∈ closedStrip N σ
    · exact mem_conicalHull_iff.mpr ⟨α, hα, z, ⟨hzD, hz_strip⟩, rfl⟩
    · rw [mem_closedStrip_iff, not_le] at hz_strip
      let r : ℝ := ‖z.ofLp.1 - z.ofLp.2‖
      have hr : 0 < r := hσ.trans hz_strip
      let t : ℝ := σ / r
      have ht_pos : 0 < t := div_pos hσ hr
      have hz'_D : t • z ∈ D := by
        simpa using hD_conv h0 hzD (sub_nonneg.mpr ((div_le_one hr).mpr hz_strip.le))
          ht_pos.le (sub_add_cancel 1 t)
      have hz'_strip : t • z ∈ closedStrip N σ := by
        rw [mem_closedStrip_iff]
        change ‖t • z.ofLp.1 - t • z.ofLp.2‖ ≤ σ
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ σ hr.ne']
      refine mem_conicalHull_iff.mpr ⟨α / t, div_nonneg hα ht_pos.le, t • z, ⟨hz'_D, hz'_strip⟩, ?_⟩
      rw [smul_smul, div_mul_cancel₀ _ ht_pos.ne']
  · obtain ⟨α, hα, z, hz, rfl⟩ := mem_conicalHull_iff.mp hw
    exact mem_conicalHull_iff.mpr ⟨α, hα, z, hz.1, rfl⟩

/-- **Remark 4.3 (i)** (`\label{remark4}`, `main.tex` lines 660–662): under $(H_j)$ with $T > 0$
and $a > 0$, $\mathrm{cone}\, D(j) = \mathrm{cone}\,(D(j) \cap \overline{D}_{Ta})$. -/
theorem remark_4_3_conicalHull_eq {N : ℕ} {T a : ℝ} (hT : 0 < T) (ha : 0 < a)
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) :
    conicalHull {z : EndpointSpace N | j z ≠ ⊤} =
      conicalHull ({z : EndpointSpace N | j z ≠ ⊤} ∩ closedStrip N (T * a)) :=
  conicalHull_eq_conicalHull_inter_closedStrip (TauCeti.convex_setOf_ne_top hj.2.1)
    (by simp [hj.2.2.2.1]) (mul_pos hT ha)

/-- Linear boundary subspace $Y = \{(x, y) \in \mathbb{R}^N \times \mathbb{R}^N :
\alpha x = \beta y\}$ (`main.tex` line 665). -/
def linearBCSubspace (N : ℕ) (α β : ℝ) : Submodule ℝ (EndpointSpace N) where
  carrier := {z | α • z.ofLp.1 = β • z.ofLp.2}
  add_mem' {u v} hu hv := by
    change α • (u.ofLp.1 + v.ofLp.1) = β • (u.ofLp.2 + v.ofLp.2)
    rw [smul_add, smul_add, hu, hv]
  zero_mem' := by change α • (0 : VecN N) = β • (0 : VecN N); simp
  smul_mem' c {u} hu := by
    change α • (c • u.ofLp.1) = β • (c • u.ofLp.2)
    rw [smul_comm α c, smul_comm β c, hu]

theorem linearBCSubspace_def (N : ℕ) (α β : ℝ) :
    (linearBCSubspace N α β : Set (EndpointSpace N)) = {z | α • z.ofLp.1 = β • z.ofLp.2} := by
  unfold linearBCSubspace; rfl

@[simp, grind =] theorem mem_linearBCSubspace_iff {N : ℕ} {α β : ℝ} {z : EndpointSpace N} :
    z ∈ linearBCSubspace N α β ↔ α • z.ofLp.1 = β • z.ofLp.2 := by
  unfold linearBCSubspace; exact Iff.rfl

theorem isClosed_linearBCSubspace (N : ℕ) (α β : ℝ) :
    IsClosed (linearBCSubspace N α β : Set (EndpointSpace N)) :=
  isClosed_eq ((WithLp.continuous_fst 2 (VecN N) (VecN N)).const_smul α)
    ((WithLp.continuous_snd 2 (VecN N) (VecN N)).const_smul β)

theorem convex_linearBCSubspace (N : ℕ) (α β : ℝ) :
    Convex ℝ (linearBCSubspace N α β : Set (EndpointSpace N)) :=
  (linearBCSubspace N α β).convex

theorem zero_mem_linearBCSubspace (N : ℕ) (α β : ℝ) :
    (0 : EndpointSpace N) ∈ (linearBCSubspace N α β : Set (EndpointSpace N)) :=
  (linearBCSubspace N α β).zero_mem

theorem isBoundaryPotential_indicatorEReal_linearBCSubspace (N : ℕ) (α β : ℝ) :
    IsBoundaryPotential
      (MonotoneOperator.indicatorEReal (linearBCSubspace N α β : Set (EndpointSpace N))) :=
  isBoundaryPotential_indicatorEReal (isClosed_linearBCSubspace N α β)
    (convex_linearBCSubspace N α β) (zero_mem_linearBCSubspace N α β)

/-- **Remark 4.3 (ii)** (`\label{remark4}`, `main.tex` lines 665–668): for
$Y = \{(x, y) : \alpha x = \beta y\}$ with $|\alpha| + |\beta| > 0$,
$N_Y(z) = Y^\perp = \{(x, y) : \beta x = -\alpha y\}$. -/
theorem remark_4_3_linear_bc_normalCone {N : ℕ} {α β : ℝ} (hαβ : 0 < |α| + |β|)
    {z : EndpointSpace N} (hz : z ∈ linearBCSubspace N α β) :
    VariationalAnalysis.convexNormalCone (linearBCSubspace N α β : Set (EndpointSpace N)) z =
      {w : EndpointSpace N | β • w.ofLp.1 = -(α • w.ofLp.2)} := by
  ext w
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, hw⟩ ↦ ?_, fun hw ↦ ⟨hz, fun y hy ↦ ?_⟩⟩
  · have horth : ∀ t : VecN N, ⟪β • w.ofLp.1 + α • w.ofLp.2, t⟫_ℝ ≤ 0 := fun t ↦ by
      have hy_mem : z + endpointPair (β • t) (α • t) ∈ linearBCSubspace N α β := by
        rw [mem_linearBCSubspace_iff]
        change α • (z.ofLp.1 + β • t) = β • (z.ofLp.2 + α • t)
        rw [smul_add, smul_add, mem_linearBCSubspace_iff.mp hz, smul_comm α β]
      have h1 := hw _ hy_mem
      rw [add_sub_cancel_left, ← endpointPair_eta w, inner_endpointPair, real_inner_smul_right,
        real_inner_smul_right, ← real_inner_smul_left, ← real_inner_smul_left,
        ← inner_add_left] at h1
      exact h1
    have hsq := horth (β • w.ofLp.1 + α • w.ofLp.2)
    rw [real_inner_self_eq_norm_sq] at hsq
    exact eq_neg_of_add_eq_zero_left
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  · rw [← endpointPair_eta w, ← endpointPair_eta y, ← endpointPair_eta z, ← endpointPair_sub,
      inner_endpointPair]
    have hy_sub : α • (y.ofLp.1 - z.ofLp.1) = β • (y.ofLp.2 - z.ofLp.2) := by
      rw [smul_sub, smul_sub, mem_linearBCSubspace_iff.mp hy, mem_linearBCSubspace_iff.mp hz]
    have hne : α ≠ 0 ∨ β ≠ 0 := by
      by_contra h; push Not at h; rw [h.1, h.2, abs_zero, add_zero] at hαβ; exact lt_irrefl 0 hαβ
    have hzero : ⟪w.ofLp.1, y.ofLp.1 - z.ofLp.1⟫_ℝ + ⟪w.ofLp.2, y.ofLp.2 - z.ofLp.2⟫_ℝ = 0 := by
      rcases hne with hα | hβ
      · refine mul_left_cancel₀ hα ?_
        rw [mul_zero, mul_add, ← real_inner_smul_right, hy_sub, real_inner_smul_right,
          ← real_inner_smul_left, hw, inner_neg_left, real_inner_smul_left, neg_add_cancel]
      · refine mul_left_cancel₀ hβ ?_
        rw [mul_zero, mul_add, ← real_inner_smul_left, hw, inner_neg_left,
          real_inner_smul_left, ← real_inner_smul_right, hy_sub, real_inner_smul_right,
          neg_add_cancel]
    exact hzero.le

/-- Subdifferential realization of `\label{nconape}` (`main.tex` line 670):
$(\xi_0, -\xi_T) \in \partial I_Y(u_0, u_T) \iff
\alpha u_0 = \beta u_T \land \beta \xi_0 = \alpha \xi_T$. -/
theorem mem_subdifferential_indicator_linearBCSubspace_iff {N : ℕ} {α β : ℝ}
    (hαβ : 0 < |α| + |β|) (u₀ uT ξ₀ ξT : VecN N) :
    endpointPair ξ₀ (-ξT) ∈ TauCeti.subdifferential (innerₗ (EndpointSpace N))
      (MonotoneOperator.indicatorEReal (linearBCSubspace N α β : Set (EndpointSpace N)))
      (endpointPair u₀ uT) ↔ α • u₀ = β • uT ∧ β • ξ₀ = α • ξT := by
  rw [MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone]
  refine ⟨fun h ↦ ?_, fun ⟨hu, hξ⟩ ↦ ?_⟩
  · have hu : endpointPair u₀ uT ∈ linearBCSubspace N α β := h.1
    rw [remark_4_3_linear_bc_normalCone hαβ hu] at h
    simp only [Set.mem_ofPred_eq, fst_ofLp_endpointPair, snd_ofLp_endpointPair, smul_neg,
      neg_neg] at h
    exact ⟨by simpa using hu, h⟩
  · have hu' : endpointPair u₀ uT ∈ linearBCSubspace N α β := by simpa using hu
    rw [remark_4_3_linear_bc_normalCone hαβ hu']
    simp only [Set.mem_ofPred_eq, fst_ofLp_endpointPair, snd_ofLp_endpointPair, smul_neg, neg_neg]
    exact hξ

/-! ### 5. Strip–Steklov Boundary Conditions (Proposition 4.7) -/

private lemma partial_gradient_endpointPair_eq {N : ℕ} {g : EndpointSpace N → ℝ}
    (hg : Differentiable ℝ g) (L : VecN N →L[ℝ] EndpointSpace N) (z₀ : EndpointSpace N)
    (u g₀ : VecN N) (hinner : ∀ v : VecN N, ⟪gradient g (z₀ + L u), L v⟫_ℝ = ⟪g₀, v⟫_ℝ) :
    g₀ = gradient (fun u' ↦ g (z₀ + L u')) u := by
  have hcomp := (hasGradientAt_iff_hasFDerivAt.mp (hg (z₀ + L u)).hasGradientAt).comp u
    (L.hasFDerivAt.const_add z₀)
  have hgrad : HasGradientAt (fun u' ↦ g (z₀ + L u')) g₀ u := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, hinner v]
  exact hgrad.gradient.symm

/-- First coordinate component of `gradient g (endpointPair x y)` equals the partial gradient
$\nabla_x g(x, y)$. -/
theorem fst_ofLp_gradient_eq {N : ℕ} {g : EndpointSpace N → ℝ} (hg : Differentiable ℝ g)
    (x y : VecN N) :
    (gradient g (endpointPair x y)).ofLp.1 = gradient (fun x' ↦ g (endpointPair x' y)) x := by
  let L₁ : VecN N →L[ℝ] EndpointSpace N :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (VecN N) (VecN N)).symm :
      (VecN N × VecN N) →L[ℝ] EndpointSpace N).comp (ContinuousLinearMap.inl ℝ (VecN N) (VecN N))
  have hline : ∀ x' : VecN N, endpointPair 0 y + L₁ x' = endpointPair x' y := fun x' ↦ by
    change endpointPair 0 y + endpointPair x' 0 = endpointPair x' y
    rw [← endpointPair_add, zero_add, add_zero]
  simpa only [hline] using partial_gradient_endpointPair_eq hg L₁ (endpointPair 0 y) x
    (gradient g (endpointPair x y)).ofLp.1 fun v ↦ by
      rw [hline, ← endpointPair_eta (gradient g (endpointPair x y))]
      change ⟪endpointPair _ _, endpointPair v 0⟫_ℝ = _
      rw [inner_endpointPair, fst_ofLp_endpointPair, inner_zero_right, add_zero]

/-- Second coordinate component of `gradient g (endpointPair x y)` equals the partial gradient
$\nabla_y g(x, y)$. -/
theorem snd_ofLp_gradient_eq {N : ℕ} {g : EndpointSpace N → ℝ} (hg : Differentiable ℝ g)
    (x y : VecN N) :
    (gradient g (endpointPair x y)).ofLp.2 = gradient (fun y' ↦ g (endpointPair x y')) y := by
  let L₂ : VecN N →L[ℝ] EndpointSpace N :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (VecN N) (VecN N)).symm :
      (VecN N × VecN N) →L[ℝ] EndpointSpace N).comp (ContinuousLinearMap.inr ℝ (VecN N) (VecN N))
  have hline : ∀ y' : VecN N, endpointPair x 0 + L₂ y' = endpointPair x y' := fun y' ↦ by
    change endpointPair x 0 + endpointPair 0 y' = endpointPair x y'
    rw [← endpointPair_add, add_zero, zero_add]
  simpa only [hline] using partial_gradient_endpointPair_eq hg L₂ (endpointPair x 0) y
    (gradient g (endpointPair x y)).ofLp.2 fun v ↦ by
      rw [hline, ← endpointPair_eta (gradient g (endpointPair x y))]
      change ⟪endpointPair _ _, endpointPair 0 v⟫_ℝ = _
      rw [inner_endpointPair, snd_ofLp_endpointPair, inner_zero_right, zero_add]

/-- The boundary potential $j = g + I_{S_\sigma}$ (`\label{partjS}`, `main.tex` line 789)
satisfies $(H_j)$ for every $\sigma \in [0, \infty]$. -/
theorem isBoundaryPotential_add_indicatorEReal_stripSet {N : ℕ} {g : EndpointSpace N → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_zero : g 0 = 0) (hgrad_zero : gradient g 0 = 0) (σ : ℝ≥0∞) :
    IsBoundaryPotential
      (fun z ↦ (g z : EReal) + MonotoneOperator.indicatorEReal (stripSet N σ) z) :=
  isBoundaryPotential_add_indicatorEReal hg_conv hg_diff hg_zero hgrad_zero
    (isClosed_stripSet N σ) (convex_stripSet N σ) (zero_mem_stripSet N σ)

/-- Normal-cone realization `\label{nconstrip}` (`main.tex` lines 779–790) of the boundary
subdifferential condition for $j = g + I_{S_\sigma}$. -/
theorem mem_subdifferential_add_indicatorEReal_stripSet_iff {N : ℕ} {g : EndpointSpace N → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (σ : ℝ≥0∞)
    (u₀ uT ξ₀ ξT : VecN N) :
    endpointPair ξ₀ (-ξT) ∈ TauCeti.subdifferential (innerₗ (EndpointSpace N))
      (fun w ↦ (g w : EReal) + MonotoneOperator.indicatorEReal (stripSet N σ) w)
      (endpointPair u₀ uT) ↔
      endpointPair u₀ uT ∈ stripSet N σ ∧
        endpointPair (ξ₀ - (gradient g (endpointPair u₀ uT)).ofLp.1)
          (-ξT - (gradient g (endpointPair u₀ uT)).ofLp.2) ∈
            VariationalAnalysis.convexNormalCone (stripSet N σ) (endpointPair u₀ uT) := by
  rw [mem_subdifferential_add_indicatorEReal_iff hg_conv hg_diff (convex_stripSet N σ)]
  have hsub : endpointPair ξ₀ (-ξT) - gradient g (endpointPair u₀ uT) =
      endpointPair (ξ₀ - (gradient g (endpointPair u₀ uT)).ofLp.1)
        (-ξT - (gradient g (endpointPair u₀ uT)).ofLp.2) := by
    conv_lhs => rw [← endpointPair_eta (gradient g (endpointPair u₀ uT))]
    rw [endpointPair_sub]
  rw [hsub]

/-- Strip–Steklov boundary conditions `\label{persteklov}`, `\label{neumsteklov}`, and
`\label{bcondsigma}` (`main.tex` lines 798–822) for a path $u \in C^1([0, T]; \mathbb{R}^N)$ with
parameters $T > 0$, $a > 0$, $\sigma \in [0, \infty]$, homeomorphism $\phi$, and convex $C^1$
boundary potential $g$. -/
def IsStripSteklovBC {N : ℕ} {T : ℝ} (hT : 0 < T) (a : ℝ) (ϕ : VecN N → VecN N)
    (g : EndpointSpace N → ℝ) (σ : ℝ≥0∞) (u : PathSpace T N) : Prop :=
  (σ = 0 →
    endLeft hT.le u = endRight hT.le u ∧
      ϕ (pathDeriv T u 0) - (gradient g (endpointTrace hT.le u)).ofLp.1 =
        ϕ (pathDeriv T u T) + (gradient g (endpointTrace hT.le u)).ofLp.2) ∧
  (ENNReal.ofReal (T * a) ≤ σ →
    ϕ (pathDeriv T u 0) = (gradient g (endpointTrace hT.le u)).ofLp.1 ∧
      ϕ (pathDeriv T u T) = -(gradient g (endpointTrace hT.le u)).ofLp.2) ∧
  (0 < σ → σ < ENNReal.ofReal (T * a) →
    (‖endLeft hT.le u - endRight hT.le u‖ < σ.toReal ∧
      ϕ (pathDeriv T u 0) = (gradient g (endpointTrace hT.le u)).ofLp.1 ∧
      ϕ (pathDeriv T u T) = -(gradient g (endpointTrace hT.le u)).ofLp.2) ∨
    (‖endLeft hT.le u - endRight hT.le u‖ = σ.toReal ∧
      ∃ s : ℝ, 0 ≤ s ∧
        ϕ (pathDeriv T u 0) - (gradient g (endpointTrace hT.le u)).ofLp.1 =
          s • (endLeft hT.le u - endRight hT.le u) ∧
        ϕ (pathDeriv T u T) + (gradient g (endpointTrace hT.le u)).ofLp.2 =
          s • (endLeft hT.le u - endRight hT.le u)))

theorem isStripSteklovBC_def {N : ℕ} {T : ℝ} (hT : 0 < T) (a : ℝ) (ϕ : VecN N → VecN N)
    (g : EndpointSpace N → ℝ) (σ : ℝ≥0∞) (u : PathSpace T N) :
    IsStripSteklovBC hT a ϕ g σ u =
      ((σ = 0 →
        endLeft hT.le u = endRight hT.le u ∧
          ϕ (pathDeriv T u 0) - (gradient g (endpointTrace hT.le u)).ofLp.1 =
            ϕ (pathDeriv T u T) + (gradient g (endpointTrace hT.le u)).ofLp.2) ∧
      (ENNReal.ofReal (T * a) ≤ σ →
        ϕ (pathDeriv T u 0) = (gradient g (endpointTrace hT.le u)).ofLp.1 ∧
          ϕ (pathDeriv T u T) = -(gradient g (endpointTrace hT.le u)).ofLp.2) ∧
      (0 < σ → σ < ENNReal.ofReal (T * a) →
        (‖endLeft hT.le u - endRight hT.le u‖ < σ.toReal ∧
          ϕ (pathDeriv T u 0) = (gradient g (endpointTrace hT.le u)).ofLp.1 ∧
          ϕ (pathDeriv T u T) = -(gradient g (endpointTrace hT.le u)).ofLp.2) ∨
        (‖endLeft hT.le u - endRight hT.le u‖ = σ.toReal ∧
          ∃ s : ℝ, 0 ≤ s ∧
            ϕ (pathDeriv T u 0) - (gradient g (endpointTrace hT.le u)).ofLp.1 =
              s • (endLeft hT.le u - endRight hT.le u) ∧
            ϕ (pathDeriv T u T) + (gradient g (endpointTrace hT.le u)).ofLp.2 =
              s • (endLeft hT.le u - endRight hT.le u)))) := by
  unfold IsStripSteklovBC; rfl

@[simp, grind =] theorem isStripSteklovBC_iff {N : ℕ} {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ϕ : VecN N → VecN N) (g : EndpointSpace N → ℝ) (σ : ℝ≥0∞) (u : PathSpace T N) :
    IsStripSteklovBC hT a ϕ g σ u ↔
      (σ = 0 →
        endLeft hT.le u = endRight hT.le u ∧
          ϕ (pathDeriv T u 0) - (gradient g (endpointTrace hT.le u)).ofLp.1 =
            ϕ (pathDeriv T u T) + (gradient g (endpointTrace hT.le u)).ofLp.2) ∧
      (ENNReal.ofReal (T * a) ≤ σ →
        ϕ (pathDeriv T u 0) = (gradient g (endpointTrace hT.le u)).ofLp.1 ∧
          ϕ (pathDeriv T u T) = -(gradient g (endpointTrace hT.le u)).ofLp.2) ∧
      (0 < σ → σ < ENNReal.ofReal (T * a) →
        (‖endLeft hT.le u - endRight hT.le u‖ < σ.toReal ∧
          ϕ (pathDeriv T u 0) = (gradient g (endpointTrace hT.le u)).ofLp.1 ∧
          ϕ (pathDeriv T u T) = -(gradient g (endpointTrace hT.le u)).ofLp.2) ∨
        (‖endLeft hT.le u - endRight hT.le u‖ = σ.toReal ∧
          ∃ s : ℝ, 0 ≤ s ∧
            ϕ (pathDeriv T u 0) - (gradient g (endpointTrace hT.le u)).ofLp.1 =
              s • (endLeft hT.le u - endRight hT.le u) ∧
            ϕ (pathDeriv T u T) + (gradient g (endpointTrace hT.le u)).ofLp.2 =
              s • (endLeft hT.le u - endRight hT.le u))) :=
  (isStripSteklovBC_def hT a ϕ g σ u).to_iff

private lemma stripSteklov_bc_of_mem_subdifferential {N : ℕ} {T a : ℝ} (hT : 0 < T)
    {ϕ : VecN N → VecN N} {g : EndpointSpace N → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_diff : Differentiable ℝ g) {σ : ℝ≥0∞} {u : PathSpace T N}
    (hu_c1 : IsC1Path T u) (hu_bd : ∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u t‖ < a)
    (hu_bc : endpointPair (ϕ (pathDeriv T u 0)) (-ϕ (pathDeriv T u T)) ∈
      TauCeti.subdifferential (innerₗ (EndpointSpace N))
        (fun z ↦ (g z : EReal) + MonotoneOperator.indicatorEReal (stripSet N σ) z)
        (endpointTrace hT.le u)) :
    IsStripSteklovBC hT a ϕ g σ u := by
  have ha_pos : 0 < a := (norm_nonneg (pathDeriv T u 0)).trans_lt
    (hu_bd 0 (Set.left_mem_Icc.mpr hT.le))
  have hTa_pos : 0 < T * a := mul_pos hT ha_pos
  have hdiff_lt : ‖endLeft hT.le u - endRight hT.le u‖ < T * a := by
    rw [norm_sub_rev]; exact norm_endRight_sub_endLeft_lt hT hu_c1 hu_bd
  rw [endpointTrace_def, mem_subdifferential_add_indicatorEReal_stripSet_iff hg_conv hg_diff σ,
    ← endpointTrace_def] at hu_bc
  obtain ⟨hu_strip, hu_nc⟩ := hu_bc
  rw [isStripSteklovBC_iff]
  refine ⟨fun hσ0 ↦ ?_, fun hσ_ge ↦ ?_, fun hσ_pos hσ_lt ↦ ?_⟩
  · subst hσ0
    rw [stripSet_zero, ← MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone,
      endpointTrace_def] at hu_nc
    have hneg_eq : (-ϕ (pathDeriv T u T) -
        (gradient g (endpointPair (endLeft hT.le u) (endRight hT.le u))).ofLp.2) =
        -(ϕ (pathDeriv T u T) +
          (gradient g (endpointPair (endLeft hT.le u) (endRight hT.le u))).ofLp.2) := by abel
    rw [hneg_eq, mem_subdifferential_indicator_diagSubspace_iff] at hu_nc
    rwa [← endpointTrace_def] at hu_nc
  · have hzero : endpointPair (ϕ (pathDeriv T u 0) - (gradient g (endpointTrace hT.le u)).ofLp.1)
        (-ϕ (pathDeriv T u T) - (gradient g (endpointTrace hT.le u)).ofLp.2) = 0 := by
      rcases eq_or_ne σ ⊤ with rfl | hσ_ntop
      · rw [stripSet_top, VariationalAnalysis.convexNormalCone_univ, Set.mem_singleton_iff] at hu_nc
        exact hu_nc
      · have hσ_pos : 0 < σ.toReal :=
          ENNReal.toReal_pos (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hTa_pos) hσ_ge).ne' hσ_ntop
        have hTa_le : T * a ≤ σ.toReal := by
          rw [← ENNReal.ofReal_le_ofReal_iff hσ_pos.le, ENNReal.ofReal_toReal hσ_ntop]; exact hσ_ge
        have hS_eq : stripSet N σ = closedStrip N σ.toReal := by
          nth_rw 1 [← ENNReal.ofReal_toReal hσ_ntop]; exact stripSet_ofReal N hσ_pos
        have hlt_s : ‖(endpointTrace hT.le u).ofLp.1 - (endpointTrace hT.le u).ofLp.2‖ <
            σ.toReal := by
          rw [fst_ofLp_endpointTrace, snd_ofLp_endpointTrace]; exact hdiff_lt.trans_le hTa_le
        rw [hS_eq, convexNormalCone_closedStrip_of_lt hlt_s, Set.mem_singleton_iff] at hu_nc
        exact hu_nc
    rw [← endpointPair_zero, endpointPair_inj] at hzero
    exact ⟨sub_eq_zero.mp hzero.1, neg_eq_iff_eq_neg.mp (sub_eq_zero.mp hzero.2)⟩
  · have hσ_ntop : σ ≠ ⊤ := (hσ_lt.trans ENNReal.ofReal_lt_top).ne
    have hσ_r_pos : 0 < σ.toReal := ENNReal.toReal_pos hσ_pos.ne' hσ_ntop
    have hS_eq : stripSet N σ = closedStrip N σ.toReal := by
      nth_rw 1 [← ENNReal.ofReal_toReal hσ_ntop]; exact stripSet_ofReal N hσ_r_pos
    rw [hS_eq, mem_closedStrip_iff, fst_ofLp_endpointTrace, snd_ofLp_endpointTrace] at hu_strip
    rcases lt_or_eq_of_le hu_strip with hlt | heq
    · left
      have hlt' : ‖(endpointTrace hT.le u).ofLp.1 - (endpointTrace hT.le u).ofLp.2‖ <
          σ.toReal := by simpa [endpointTrace_def] using hlt
      rw [hS_eq, convexNormalCone_closedStrip_of_lt hlt', Set.mem_singleton_iff,
        ← endpointPair_zero, endpointPair_inj] at hu_nc
      exact ⟨hlt, sub_eq_zero.mp hu_nc.1, neg_eq_iff_eq_neg.mp (sub_eq_zero.mp hu_nc.2)⟩
    · right
      have heq' : ‖(endpointTrace hT.le u).ofLp.1 - (endpointTrace hT.le u).ofLp.2‖ =
          σ.toReal := by simpa [endpointTrace_def] using heq
      rw [hS_eq, mem_convexNormalCone_closedStrip_of_eq_iff hσ_r_pos heq'] at hu_nc
      obtain ⟨s, hs, hpair⟩ := hu_nc
      rw [fst_ofLp_endpointTrace, snd_ofLp_endpointTrace, ← endpointPair_smul,
        endpointPair_inj] at hpair
      refine ⟨heq, s, hs, hpair.1, ?_⟩
      have h2 := congrArg Neg.neg hpair.2
      rw [neg_sub, ← smul_neg, neg_sub] at h2
      convert h2 using 1; abel

/-- **Proposition 4.7** (Forced case, `\label{condsigma}`, `\label{persteklov}`,
`\label{neumsteklov}`, `\label{bcondsigma}`, `main.tex` lines 793–861): characterization of the
strip–Steklov boundary conditions for solutions of the forced system (4.12) subject to (4.15) with
$j = g + I_{S_\sigma}$. -/
theorem prop_4_7_condsigma_forced {N : ℕ} {T a : ℝ} (hT : 0 < T)
    {ϕ : VecN N → VecN N} {F : ℝ → VecN N → ℝ} {h : PathSpace T N}
    {g : EndpointSpace N → ℝ} (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    {σ : ℝ≥0∞} {u : PathSpace T N}
    (hu : IsForcedProblemSolution T a ϕ F h
      (fun z ↦ (g z : EReal) + MonotoneOperator.indicatorEReal (stripSet N σ) z) u) :
    IsStripSteklovBC hT a ϕ g σ u := by
  rw [isForcedProblemSolution_def] at hu
  obtain ⟨_, hu_c1, hu_bd, _, _, _, hu_bc⟩ := hu
  exact stripSteklov_bc_of_mem_subdifferential hT hg_conv hg_diff hu_c1 hu_bd hu_bc

/-- **Proposition 4.7** (Homogeneous case, `\label{condsigma}`, `\label{persteklov}`,
`\label{neumsteklov}`, `\label{bcondsigma}`, `main.tex` lines 793–861): characterization of the
strip–Steklov boundary conditions for solutions of system (1.1) subject to (4.15) with
$j = g + I_{S_\sigma}$. -/
theorem prop_4_7_condsigma {N : ℕ} {T a : ℝ} (hT : 0 < T)
    {ϕ : VecN N → VecN N} {F : ℝ → VecN N → ℝ}
    {g : EndpointSpace N → ℝ} (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    {σ : ℝ≥0∞} {u : PathSpace T N}
    (hu : IsProblemSolution T a ϕ F
      (fun z ↦ (g z : EReal) + MonotoneOperator.indicatorEReal (stripSet N σ) z) u) :
    IsStripSteklovBC hT a ϕ g σ u := by
  obtain ⟨hu_c1, hu_bd, _, _, _, hu_bc⟩ := (isProblemSolution_iff_of_pos hT).mp hu
  exact stripSteklov_bc_of_mem_subdifferential hT hg_conv hg_diff hu_c1 hu_bd hu_bc

/-- Explicit gradient formula (`main.tex` line 867) for $g(x, y) = f(x - y)$ on
$\mathbb{R}^N \times \mathbb{R}^N$:
$\nabla g(x, y) = (\nabla f(x - y), -\nabla f(x - y))$. -/
theorem gradient_comp_sub_endpoint {N : ℕ} {f : VecN N → ℝ} (hf_diff : Differentiable ℝ f)
    (z : EndpointSpace N) :
    gradient (fun w : EndpointSpace N ↦ f (w.ofLp.1 - w.ofLp.2)) z =
      endpointPair (gradient f (z.ofLp.1 - z.ofLp.2)) (-gradient f (z.ofLp.1 - z.ofLp.2)) := by
  let diffL : EndpointSpace N →L[ℝ] VecN N :=
    (WithLp.fstL 2 ℝ (VecN N) (VecN N)) - (WithLp.sndL 2 ℝ (VecN N) (VecN N))
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (hasGradientAt_iff_hasFDerivAt.mp
    (hf_diff (diffL z)).hasGradientAt).comp z diffL.hasFDerivAt
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  change (InnerProductSpace.toDual ℝ (VecN N) (gradient f (z.ofLp.1 - z.ofLp.2)))
      (w.ofLp.1 - w.ofLp.2) =
    (InnerProductSpace.toDual ℝ (EndpointSpace N)
      (endpointPair (gradient f (z.ofLp.1 - z.ofLp.2)) (-gradient f (z.ofLp.1 - z.ofLp.2)))) w
  simp only [InnerProductSpace.toDual_apply_apply]
  conv_rhs => rw [← endpointPair_eta w]
  rw [inner_endpointPair, inner_sub_right, inner_neg_left, sub_eq_add_neg]

/-- Explicit difference-potential strip–Steklov boundary conditions (1.5) (`\label{peri}`),
(4.16) (`\label{neumfxy}`), and (4.17) (`\label{bcondsigmafxy}`, `main.tex` lines 872–892) for
$g(x, y) = f(x - y)$ with gradient map `df`:
- if $\sigma = 0$: periodic condition $u(0) = u(T)$ and $\phi(u'(0)) = \phi(u'(T))$;
- if $\sigma \ge T a$: $\phi(u'(0)) = \mathrm{df}(u(0) - u(T)) = \phi(u'(T))$ (4.16);
- if $0 < \sigma < T a$: either $\|u(0) - u(T)\| < \sigma$ and (4.16) holds, or
  $\|u(0) - u(T)\| = \sigma$ and there exists $s \ge 0$ such that
  $\phi(u'(0)) = \mathrm{df}(u(0) - u(T)) + s(u(0) - u(T)) = \phi(u'(T))$ (4.17). -/
def IsDiffStripSteklovBC {N : ℕ} {T : ℝ} (hT : 0 < T) (a : ℝ) (ϕ : VecN N → VecN N)
    (df : VecN N → VecN N) (σ : ℝ≥0∞) (u : PathSpace T N) : Prop :=
  (σ = 0 → endLeft hT.le u = endRight hT.le u ∧ ϕ (pathDeriv T u 0) = ϕ (pathDeriv T u T)) ∧
  (ENNReal.ofReal (T * a) ≤ σ →
    ϕ (pathDeriv T u 0) = df (endLeft hT.le u - endRight hT.le u) ∧
      df (endLeft hT.le u - endRight hT.le u) = ϕ (pathDeriv T u T)) ∧
  (0 < σ → σ < ENNReal.ofReal (T * a) →
    (‖endLeft hT.le u - endRight hT.le u‖ < σ.toReal ∧
      ϕ (pathDeriv T u 0) = df (endLeft hT.le u - endRight hT.le u) ∧
      df (endLeft hT.le u - endRight hT.le u) = ϕ (pathDeriv T u T)) ∨
    (‖endLeft hT.le u - endRight hT.le u‖ = σ.toReal ∧
      ∃ s : ℝ, 0 ≤ s ∧
        ϕ (pathDeriv T u 0) = df (endLeft hT.le u - endRight hT.le u) +
          s • (endLeft hT.le u - endRight hT.le u) ∧
        df (endLeft hT.le u - endRight hT.le u) +
          s • (endLeft hT.le u - endRight hT.le u) = ϕ (pathDeriv T u T)))

theorem isDiffStripSteklovBC_def {N : ℕ} {T : ℝ} (hT : 0 < T) (a : ℝ) (ϕ : VecN N → VecN N)
    (df : VecN N → VecN N) (σ : ℝ≥0∞) (u : PathSpace T N) :
    IsDiffStripSteklovBC hT a ϕ df σ u =
      ((σ = 0 → endLeft hT.le u = endRight hT.le u ∧ ϕ (pathDeriv T u 0) = ϕ (pathDeriv T u T)) ∧
      (ENNReal.ofReal (T * a) ≤ σ →
        ϕ (pathDeriv T u 0) = df (endLeft hT.le u - endRight hT.le u) ∧
          df (endLeft hT.le u - endRight hT.le u) = ϕ (pathDeriv T u T)) ∧
      (0 < σ → σ < ENNReal.ofReal (T * a) →
        (‖endLeft hT.le u - endRight hT.le u‖ < σ.toReal ∧
          ϕ (pathDeriv T u 0) = df (endLeft hT.le u - endRight hT.le u) ∧
          df (endLeft hT.le u - endRight hT.le u) = ϕ (pathDeriv T u T)) ∨
        (‖endLeft hT.le u - endRight hT.le u‖ = σ.toReal ∧
          ∃ s : ℝ, 0 ≤ s ∧
            ϕ (pathDeriv T u 0) = df (endLeft hT.le u - endRight hT.le u) +
              s • (endLeft hT.le u - endRight hT.le u) ∧
            df (endLeft hT.le u - endRight hT.le u) +
              s • (endLeft hT.le u - endRight hT.le u) = ϕ (pathDeriv T u T)))) := by
  unfold IsDiffStripSteklovBC; rfl

@[simp, grind =] theorem isDiffStripSteklovBC_iff {N : ℕ} {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ϕ : VecN N → VecN N) (df : VecN N → VecN N) (σ : ℝ≥0∞) (u : PathSpace T N) :
    IsDiffStripSteklovBC hT a ϕ df σ u ↔
      (σ = 0 → endLeft hT.le u = endRight hT.le u ∧ ϕ (pathDeriv T u 0) = ϕ (pathDeriv T u T)) ∧
      (ENNReal.ofReal (T * a) ≤ σ →
        ϕ (pathDeriv T u 0) = df (endLeft hT.le u - endRight hT.le u) ∧
          df (endLeft hT.le u - endRight hT.le u) = ϕ (pathDeriv T u T)) ∧
      (0 < σ → σ < ENNReal.ofReal (T * a) →
        (‖endLeft hT.le u - endRight hT.le u‖ < σ.toReal ∧
          ϕ (pathDeriv T u 0) = df (endLeft hT.le u - endRight hT.le u) ∧
          df (endLeft hT.le u - endRight hT.le u) = ϕ (pathDeriv T u T)) ∨
        (‖endLeft hT.le u - endRight hT.le u‖ = σ.toReal ∧
          ∃ s : ℝ, 0 ≤ s ∧
            ϕ (pathDeriv T u 0) = df (endLeft hT.le u - endRight hT.le u) +
              s • (endLeft hT.le u - endRight hT.le u) ∧
            df (endLeft hT.le u - endRight hT.le u) +
              s • (endLeft hT.le u - endRight hT.le u) = ϕ (pathDeriv T u T))) :=
  (isDiffStripSteklovBC_def hT a ϕ df σ u).to_iff

/-- Reduction of `IsStripSteklovBC` to `IsDiffStripSteklovBC` when $g(x, y) = f(x - y)$ has
$\nabla f = \mathrm{df}$ and $\mathrm{df}(0) = 0$ (`main.tex` lines 867–892). -/
theorem IsStripSteklovBC.to_isDiffStripSteklovBC {N : ℕ} {T a : ℝ} (hT : 0 < T)
    {ϕ : VecN N → VecN N} {f : VecN N → ℝ} (hf_diff : Differentiable ℝ f)
    {df : VecN N → VecN N} (hdf : ∀ x, gradient f x = df x) (hdf0 : df 0 = 0)
    {σ : ℝ≥0∞} {u : PathSpace T N}
    (hbc : IsStripSteklovBC hT a ϕ (fun z ↦ f (z.ofLp.1 - z.ofLp.2)) σ u) :
    IsDiffStripSteklovBC hT a ϕ df σ u := by
  have hg1 : (gradient (fun z : EndpointSpace N ↦ f (z.ofLp.1 - z.ofLp.2))
      (endpointTrace hT.le u)).ofLp.1 = df (endLeft hT.le u - endRight hT.le u) := by
    rw [gradient_comp_sub_endpoint hf_diff, fst_ofLp_endpointPair,
      fst_ofLp_endpointTrace, snd_ofLp_endpointTrace, hdf]
  have hg2 : (gradient (fun z : EndpointSpace N ↦ f (z.ofLp.1 - z.ofLp.2))
      (endpointTrace hT.le u)).ofLp.2 = -df (endLeft hT.le u - endRight hT.le u) := by
    rw [gradient_comp_sub_endpoint hf_diff, snd_ofLp_endpointPair,
      fst_ofLp_endpointTrace, snd_ofLp_endpointTrace, hdf]
  obtain ⟨h0, hge, hmid⟩ := (isStripSteklovBC_iff hT a ϕ _ σ u).mp hbc
  refine ⟨fun hσ0 ↦ ?_, fun hσ_ge ↦ ?_, fun hσ_pos hσ_lt ↦ ?_⟩
  · obtain ⟨heq, hfl⟩ := h0 hσ0
    rw [hg1, hg2, heq, sub_self, hdf0, sub_zero, neg_zero, add_zero] at hfl
    exact ⟨heq, hfl⟩
  · obtain ⟨h1, h2⟩ := hge hσ_ge
    rw [hg1] at h1; rw [hg2, neg_neg] at h2
    exact ⟨h1, h2.symm⟩
  · rcases hmid hσ_pos hσ_lt with ⟨hlt, h1, h2⟩ | ⟨heq, s, hs, h1, h2⟩
    · rw [hg1] at h1; rw [hg2, neg_neg] at h2
      exact Or.inl ⟨hlt, h1, h2.symm⟩
    · rw [hg1] at h1; rw [hg2, ← sub_eq_add_neg] at h2
      exact Or.inr ⟨heq, s, hs, by rw [← h1]; abel, by rw [← h2]; abel⟩

end Papers.arxiv_2406_09090
