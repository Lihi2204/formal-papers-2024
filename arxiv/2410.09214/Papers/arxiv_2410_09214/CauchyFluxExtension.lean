module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.CauchyFluxDisintegration
public import Papers.arxiv_2410_09214.CollarIntersection
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Extension of Cauchy Fluxes to General Open Sets and Exterior Complements

This module formalizes the remainder of Section 7.1 (exhaustion domains
`\eqref{eq:tilde_omega_delta}`, Lemma 7.6 `\label{lem:flux_extension}`, and Remark 7.7
`\label{rem:flux_complement}`) of Gui-Qiang G. Chen, Christopher Irving, and Monica Torres,
*Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes*
(`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations & source correspondence

- **Exhaustion domains** (`\label{eq:tilde_omega_delta}`, lines 2770–2779): `exhaustionDomain`,
  `isCompactlyContained_exhaustionDomain`, `isCompactlyContained_exhaustionDomain_of_lt`,
  `biUnion_exhaustionDomain_pos`, `exists_pos_isCompactlyContained_exhaustionDomain`,
  `ae_tendstoWeakStarOn_ball_inv`, `ae_exhaustionDomain_mem_strongAdaptedOpenClass`,
  `exists_strictAnti_exhaustionDomain_seq`.
- **Lemma 7.6** (`\label{lem:flux_extension}`, `\label{eq:flux_extension}`, lines 2780–2863):
  `cauchyFluxMeasure_inter_exhaustionDomain_restrict_eq`, `extendedCauchyFluxMeasure`,
  `cauchyFluxMeasure_inter_exhaustionDomain_apply_eq`, `existsUnique_extendedCauchyFluxMeasure`,
  `collarWeakStarLimit_inter_exhaustionDomain_le`, `abs_cauchyFlux_inter_exhaustionDomain_le`,
  `extendedCauchyFluxMeasure_apply_of_subset_exhaustionDomain`,
  `extendedCauchyFluxMeasure_restrict_exhaustionDomain`, `variation_extendedCauchyFluxMeasure_le`,
  `abs_extendedCauchyFluxMeasure_apply_le`, `extendedCauchyFluxMeasure_eq_cauchyFluxMeasure`.
- **Remark 7.7** (`\label{rem:flux_complement}`, `\label{eq:flux_complement}`, lines 2865–2890):
  `mem_globalAdaptedOpenClass_compl_closure_iff`, `complementCauchyFluxMeasure`,
  `exhaustionDomain_sdiff_closure_mem_adaptedOpenClass`, `complementCauchyFluxMeasure_eq_restrict`,
  `cauchyFluxMeasure_exhaustionDomain_sdiff_closure_restrict_eq`,
  `variation_complementCauchyFluxMeasure_le`, `abs_complementCauchyFluxMeasure_apply_le`,
  `complementCauchyFluxMeasure_eq_extendedCauchyFluxMeasure`.
-/

public section

namespace Papers.arxiv_2410_09214

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal NNReal Topology MeasureTheory

local notation "Euc" => EuclideanSpace ℝ

/-! ### 1. Exhaustion domains $\widetilde{\Omega}^\delta = B_{1/\delta}(0) \cap \Omega^\delta$ -/

section ExhaustionDomains

variable {n : ℕ}

/-- Bounded exhaustion domain $\widetilde{\Omega}^\delta = B_{1/\delta}(0) \cap \Omega^\delta$
approximating an open set $\Omega \subseteq \mathbb{R}^n$ (`\eqref{eq:tilde_omega_delta}`). -/
noncomputable def exhaustionDomain (Ω : Set (Euc (Fin n))) (δ : ℝ) : Set (Euc (Fin n)) :=
  Metric.ball 0 δ⁻¹ ∩ parallelSet Ω δ

theorem exhaustionDomain_def (Ω : Set (Euc (Fin n))) (δ : ℝ) :
    exhaustionDomain Ω δ = Metric.ball 0 δ⁻¹ ∩ parallelSet Ω δ := (rfl)

@[simp, grind =] theorem mem_exhaustionDomain {Ω : Set (Euc (Fin n))} {δ : ℝ} {x : Euc (Fin n)} :
    x ∈ exhaustionDomain Ω δ ↔ x ∈ Metric.ball 0 δ⁻¹ ∧ x ∈ parallelSet Ω δ := Iff.rfl

/-- For every open set `Ω` and `δ : ℝ`, `exhaustionDomain Ω δ` is open. -/
theorem isOpen_exhaustionDomain {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) (δ : ℝ) :
    IsOpen (exhaustionDomain Ω δ) := Metric.isOpen_ball.inter (isOpen_parallelSet hΩ δ)

/-- For every `Ω` and `δ : ℝ`, `exhaustionDomain Ω δ` is bounded. -/
theorem isBounded_exhaustionDomain (Ω : Set (Euc (Fin n))) (δ : ℝ) :
    Bornology.IsBounded (exhaustionDomain Ω δ) :=
  Metric.isBounded_ball.subset Set.inter_subset_left

/-- For `0 ≤ δ`, `exhaustionDomain Ω δ ⊆ Ω`. -/
theorem exhaustionDomain_subset_self (Ω : Set (Euc (Fin n))) {δ : ℝ} (hδ : 0 ≤ δ) :
    exhaustionDomain Ω δ ⊆ Ω := Set.inter_subset_right.trans (parallelSet_subset_self Ω hδ)

/-- For an open set `Ω` and `0 < δ`, `exhaustionDomain Ω δ ⋐ Ω`. -/
theorem isCompactlyContained_exhaustionDomain {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {δ : ℝ} (hδ : 0 < δ) : IsCompactlyContained (exhaustionDomain Ω δ) Ω :=
  isCompactlyContained_iff_isBounded_and_closure_subset.mpr ⟨isBounded_exhaustionDomain Ω δ,
    (closure_mono Set.inter_subset_right).trans (closure_parallelSet_subset hΩ hδ)⟩

/-- Antitonicity of `exhaustionDomain Ω δ` for `0 < δ₁ ≤ δ₂`. -/
theorem exhaustionDomain_antitoneOn (Ω : Set (Euc (Fin n))) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) : exhaustionDomain Ω δ₂ ⊆ exhaustionDomain Ω δ₁ :=
  Set.inter_subset_inter (Metric.ball_subset_ball (inv_anti₀ hδ₁ hle)) (parallelSet_antitone Ω hle)

/-- Strict compact containment `exhaustionDomain Ω δ₂ ⋐ exhaustionDomain Ω δ₁` (`0 < δ₁ < δ₂`). -/
theorem isCompactlyContained_exhaustionDomain_of_lt {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hlt : δ₁ < δ₂) :
    IsCompactlyContained (exhaustionDomain Ω δ₂) (exhaustionDomain Ω δ₁) := by
  refine isCompactlyContained_iff_isBounded_and_closure_subset.mpr
    ⟨isBounded_exhaustionDomain Ω δ₂, (closure_inter_subset_inter_closure _ _).trans ?_⟩
  refine Set.inter_subset_inter (closure_ball_subset_closedBall.trans
    (Metric.closedBall_subset_ball (inv_strictAnti₀ hδ₁ hlt))) ?_
  rw [show δ₂ = δ₁ + (δ₂ - δ₁) by ring, ← parallelSet_parallelSet hΩ hδ₁ (sub_pos.mpr hlt)]
  exact closure_parallelSet_subset (isOpen_parallelSet hΩ δ₁) (sub_pos.mpr hlt)

/-- Exhaustion identity $\bigcup_{\delta > 0} \widetilde{\Omega}^\delta = \Omega$ for open `Ω`. -/
theorem biUnion_exhaustionDomain_pos {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) :
    (⋃ δ > (0 : ℝ), exhaustionDomain Ω δ) = Ω := by
  refine Subset.antisymm
    (Set.iUnion₂_subset fun δ (hδ : 0 < δ) ↦ exhaustionDomain_subset_self Ω hδ.le) fun x hx ↦ ?_
  obtain ⟨r, hr_pos, hxr⟩ := Set.mem_iUnion₂.mp (biUnion_parallelSet_pos hΩ ▸ hx)
  let δ : ℝ := min r (‖x‖ + 1)⁻¹
  have hδ_pos : 0 < δ := lt_min hr_pos (inv_pos.mpr (by positivity))
  refine Set.mem_iUnion₂.mpr ⟨δ, hδ_pos, ⟨?_, parallelSet_antitone Ω (min_le_left _ _) hxr⟩⟩
  rw [mem_ball_zero_iff]; linarith [(inv_inv (‖x‖ + 1)) ▸ inv_anti₀ hδ_pos (min_le_right _ _)]

/-- Every `V ⋐ Ω` in open `Ω` satisfies `V ⋐ exhaustionDomain Ω δ` for small `δ > 0`. -/
theorem exists_pos_isCompactlyContained_exhaustionDomain {Ω V : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    (hVΩ : IsCompactlyContained V Ω) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → IsCompactlyContained V (exhaustionDomain Ω δ) := by
  have hcov : closure V ⊆ ⋃ m : ℕ, exhaustionDomain Ω (1 / ((m : ℝ) + 1)) := fun x hx ↦ by
    obtain ⟨r, hr_pos, hxr⟩ := Set.mem_iUnion₂.mp
      (biUnion_exhaustionDomain_pos hΩ ▸ hVΩ.closure_subset hx)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr_pos
    exact Set.mem_iUnion.mpr ⟨m, exhaustionDomain_antitoneOn Ω (by positivity) hm.le hxr⟩
  have hsub {a b : ℕ} (hab : a ≤ b) :
      exhaustionDomain Ω (1 / ((a : ℝ) + 1)) ⊆ exhaustionDomain Ω (1 / ((b : ℝ) + 1)) :=
    exhaustionDomain_antitoneOn Ω (by positivity)
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1))
  obtain ⟨m, hm⟩ := hVΩ.isCompact_closure.elim_directed_cover _
    (fun _ ↦ isOpen_exhaustionDomain hΩ _) hcov
    fun i j ↦ ⟨max i j, hsub (le_max_left i j), hsub (le_max_right i j)⟩
  exact ⟨1 / ((m : ℝ) + 1), by positivity, fun δ hδ hle ↦ isCompactlyContained_iff.mpr
    ⟨hVΩ.isCompact_closure, hm.trans (exhaustionDomain_antitoneOn Ω hδ hle)⟩⟩

/-- `parallelSet (Metric.ball 0 M) (M - R) = Metric.ball 0 R` for `0 < R < M`. -/
theorem parallelSet_ball_zero_eq {R M : ℝ} (hR : 0 < R) (hRM : R < M) :
    parallelSet (Metric.ball (0 : Euc (Fin n)) M) (M - R) = Metric.ball 0 R := by
  have hM : 0 < M := hR.trans hRM
  have hsub : 0 < M - R := sub_pos.mpr hRM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hball (r : ℝ) (hr : 0 < r) : Metric.ball (0 : Euc (Fin 0)) r = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ by rw [Subsingleton.elim x 0]; exact Metric.mem_ball_self hr
    rw [hball M hM, hball R hR, parallelSet_univ]
  · have : Nontrivial (Euc (Fin n)) :=
      ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by simpa using congrArg norm h⟩
    ext x
    simp only [parallelSet_of_pos _ hsub, frontier_ball (0 : Euc (Fin n)) hM.ne', mem_ofPred_eq,
      mem_ball_zero_iff]
    refine ⟨fun ⟨hxM, hgt⟩ ↦ ?_, fun hxR ↦ ⟨hxR.trans hRM, ?_⟩⟩
    · let u : Euc (Fin n) := if x = 0 then EuclideanSpace.single ⟨0, hn⟩ 1 else ‖x‖⁻¹ • x
      have hu : ‖u‖ = 1 := by by_cases hx0 : x = 0 <;> simp [u, hx0, norm_smul]
      have hy_sph : M • u ∈ Metric.sphere (0 : Euc (Fin n)) M := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hM.le, hu, mul_one]
      have hdist : dist x (M • u) = M - ‖x‖ := by
        by_cases hx0 : x = 0
        · simp [hx0, dist_zero_left, norm_smul, Real.norm_of_nonneg hM.le, hu]
        · conv_lhs => rw [show x = ‖x‖ • u by simp only [u, hx0, ↓reduceIte, smul_smul,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]]
          rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith),
            neg_sub, hu, mul_one]
      linarith [(ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hxM)).mp (hgt.trans_le
        ((Metric.infEDist_le_edist_of_mem hy_sph).trans_eq (by rw [edist_dist, hdist])))]
    · refine ((ENNReal.ofReal_lt_ofReal_iff (show 0 < M - ‖x‖ by linarith)).mpr
        (show M - R < M - ‖x‖ by linarith)).trans_le (le_iInf₂ fun y hy ↦ ?_)
      rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
      rw [dist_comm, dist_eq_norm]; have htri := norm_sub_norm_le y x
      rwa [mem_sphere_zero_iff_norm.mp hy] at htri

private lemma volume_preimage_sub_inv_zero {N : Set ℝ} (hN : volume N = 0) {M : ℝ} (hM : 0 < M) :
    volume {δ : ℝ | M⁻¹ < δ ∧ M - δ⁻¹ ∈ N} = 0 := by
  let g : ℝ → ℝ := fun t ↦ (M - t)⁻¹
  let S : ℕ → Set ℝ := fun k ↦ N ∩ Set.Ioo 0 (M - 1 / ((k : ℝ) + 1))
  have hcov : {δ : ℝ | M⁻¹ < δ ∧ M - δ⁻¹ ∈ N} ⊆ ⋃ k : ℕ, g '' S k := fun δ ⟨hδM, hmem⟩ ↦ by
    have hδ_pos : 0 < δ := (inv_pos.mpr hM).trans hδM
    have hinv_lt : δ⁻¹ < M := (inv_lt_comm₀ hM hδ_pos).mp hδM
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (inv_pos.mpr hδ_pos)
    exact Set.mem_iUnion.mpr ⟨k, M - δ⁻¹, ⟨hmem, sub_pos.mpr hinv_lt, by linarith⟩, by
      dsimp [g]; rw [sub_sub_cancel, inv_inv]⟩
  refine measure_mono_null hcov (measure_iUnion_null fun k ↦ ?_)
  let c : ℝ := 1 / ((k : ℝ) + 1)
  have hc_pos : 0 < c := by positivity
  have hlip : LipschitzOnWith (Real.toNNReal (c⁻¹ ^ 2)) g (S k) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
      have hMs : c < M - s := by dsimp [c]; linarith [hs.2.2]
      have hMt : c < M - t := by dsimp [c]; linarith [ht.2.2]
      have hMs0 := hc_pos.trans hMs; have hMt0 := hc_pos.trans hMt
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]; dsimp only [g]
      rw [inv_sub_inv hMs0.ne' hMt0.ne', show M - t - (M - s) = s - t by ring, abs_div,
        abs_of_pos (mul_pos hMs0 hMt0), div_eq_mul_inv, mul_comm |s - t|]
      exact mul_le_mul_of_nonneg_right ((sq c⁻¹).trans (mul_inv c c).symm ▸
        inv_anti₀ (mul_pos hc_pos hc_pos) (mul_le_mul hMs.le hMt.le hc_pos.le hMs0.le))
        (abs_nonneg _)
  have hSk0 : (μH[1] : Measure ℝ) (S k) = 0 :=
    hausdorffMeasure_real ▸ measure_mono_null Set.inter_subset_left hN
  rw [← hausdorffMeasure_real]
  exact nonpos_iff_eq_zero.mp
    ((hlip.hausdorffMeasure_image_le zero_le_one).trans_eq (by rw [hSk0, mul_zero]))

/-- For open `Ω ⊆ ℝ^n` and finite `μ` concentrated on `Ω`, for Lebesgue-a.e. `δ > 0`,
`Metric.ball 0 δ⁻¹ ∈ globalStrongAdaptedOpenClass Ω μ` with continuous collar weak-* limits. -/
theorem ae_tendstoWeakStarOn_ball_inv {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω) :
    ∀ᵐ δ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Metric.ball 0 δ⁻¹ ∈ globalStrongAdaptedOpenClass Ω μ ∧
      ∃ ν : Measure (Euc (Fin n)), IsFiniteMeasure ν ∧
        IsMeasureConcentratedOn ν (Ω ∩ frontier (Metric.ball 0 δ⁻¹)) ∧
        TendstoWeakStarOn Set.univ (𝓝[>] 0) (collarScaledMeasure Ω μ (Metric.ball 0 δ⁻¹)) ν ∧
        TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (Metric.ball 0 δ⁻¹)) ν := by
  let P (δ : ℝ) : Prop := Metric.ball 0 δ⁻¹ ∈ globalStrongAdaptedOpenClass Ω μ ∧
    ∃ ν, IsFiniteMeasure ν ∧ IsMeasureConcentratedOn ν (Ω ∩ frontier (Metric.ball 0 δ⁻¹)) ∧
      TendstoWeakStarOn Set.univ (𝓝[>] 0) (collarScaledMeasure Ω μ (Metric.ball 0 δ⁻¹)) ν ∧
      TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (Metric.ball 0 δ⁻¹)) ν
  have hper_M (m : ℕ) : ∀ᵐ δ ∂(volume : Measure ℝ), ((m : ℝ) + 1)⁻¹ < δ → P δ := by
    let M : ℝ := (m : ℝ) + 1; have hM_pos : 0 < M := by positivity
    obtain ⟨μAc, hfin, hae⟩ := exists_ae_collarWeakStarLimit_parallelSet hΩ hμΩ
      (Metric.isOpen_ball (x := (0 : Euc (Fin n))) (ε := M))
    let Q (t : ℝ) : Prop :=
      IsMeasureConcentratedOn (μAc t) (Ω ∩ frontier (parallelSet (Metric.ball 0 M) t)) ∧
      TendstoWeakStarOn Set.univ (𝓝[>] 0)
        (collarScaledMeasure Ω μ (parallelSet (Metric.ball 0 M) t)) (μAc t) ∧
      TendstoWeakStarOn Ω (𝓝[>] 0)
        (collarScaledMeasure Ω μ (parallelSet (Metric.ball 0 M) t)) (μAc t) ∧
      parallelSet (Metric.ball 0 M) t ∈ globalStrongAdaptedOpenClass Ω μ
    have hN0' : volume {t : ℝ | 0 < t ∧ ¬ Q t} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioi).mp hae))
      exact fun _ ⟨ht, hQ⟩ h ↦ hQ ⟨(h ht).1, (h ht).2.1, (h ht).2.2.1, (h ht).2.2.2.2.1⟩
    filter_upwards [compl_mem_ae_iff.mpr (volume_preimage_sub_inv_zero hN0' hM_pos)] with δ hnot hδM
    have hδ_pos : 0 < δ := (inv_pos.mpr hM_pos).trans hδM
    have hinv_lt : δ⁻¹ < M := (inv_lt_comm₀ hM_pos hδ_pos).mp hδM
    have hgood : Q (M - δ⁻¹) := by_contra fun hbad ↦ hnot ⟨hδM, sub_pos.mpr hinv_lt, hbad⟩
    dsimp only [Q] at hgood; rw [parallelSet_ball_zero_eq (inv_pos.mpr hδ_pos) hinv_lt] at hgood
    exact ⟨hgood.2.2.2, μAc (M - δ⁻¹), hfin _, hgood.1, hgood.2.1, hgood.2.2.1⟩
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr hper_M] with δ hδ (hδ_pos : 0 < δ)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos; exact hδ m (by simpa [one_div] using hm)

/-- Almost-everywhere strong adaptedness and factor collar limits for `exhaustionDomain Ω δ`. -/
theorem ae_exhaustionDomain_mem_strongAdaptedOpenClass {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω) :
    ∀ᵐ δ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      exhaustionDomain Ω δ ∈ strongAdaptedOpenClass Ω μ ∧
      parallelSet Ω δ ∈ globalStrongAdaptedOpenClass Ω μ ∧
      Metric.ball 0 δ⁻¹ ∈ globalStrongAdaptedOpenClass Ω μ ∧
      (∃ ν₁, IsFiniteMeasure ν₁ ∧
        TendstoWeakStarOn Set.univ (𝓝[>] 0) (collarScaledMeasure Ω μ (parallelSet Ω δ)) ν₁ ∧
        TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (parallelSet Ω δ)) ν₁) ∧
      ∃ ν₂, IsFiniteMeasure ν₂ ∧
        TendstoWeakStarOn Set.univ (𝓝[>] 0) (collarScaledMeasure Ω μ (Metric.ball 0 δ⁻¹)) ν₂ ∧
        TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (Metric.ball 0 δ⁻¹)) ν₂ := by
  obtain ⟨μAc, hfin, hae_par⟩ := exists_ae_collarWeakStarLimit_parallelSet hΩ hμΩ hΩ
  filter_upwards [hae_par, ae_tendstoWeakStarOn_ball_inv hΩ hμΩ,
    self_mem_ae_restrict measurableSet_Ioi] with δ hp ⟨hb, ν₂, hf₂, _, hu₂, hΩ₂⟩ (hδ : 0 < δ)
    using ⟨mem_strongAdaptedOpenClass_iff_global.mpr ⟨isCompactlyContained_exhaustionDomain hΩ hδ,
      inter_mem_globalStrongAdaptedOpenClass hb hp.2.2.2.2.1⟩,
      hp.2.2.2.2.1, hb, ⟨μAc δ, hfin δ, hp.2.1, hp.2.2.1⟩, ⟨ν₂, hf₂, hu₂, hΩ₂⟩⟩

private lemma exists_mem_Ioo_of_ae_Ioi {P : ℝ → Prop}
    (hae : ∀ᵐ δ ∂(volume.restrict (Set.Ioi (0 : ℝ))), P δ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) : ∃ δ ∈ Set.Ioo a b, P δ := by
  by_contra! hnone
  refine (Real.volume_Ioo ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    (measure_mono_null ?_ (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioi).mp hae)))
  exact fun δ hδ himp ↦ hnone δ hδ (himp (ha.trans_lt hδ.1))

private lemma exists_dyadic_exhaustion_seq_of_ae {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {P : ℝ → Prop} (hae : ∀ᵐ δ ∂(volume.restrict (Set.Ioi (0 : ℝ))), P δ) :
    ∃ δ : ℕ → ℝ, StrictAnti δ ∧ (∀ k, 0 < δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      (⋃ k, exhaustionDomain Ω (δ k)) = Ω ∧ ∀ k, P (δ k) := by
  choose δ hδ_Ioo hδ_P using fun k : ℕ ↦ exists_mem_Ioo_of_ae_Ioi hae
    (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1))
    (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self k))
  have hpos : ∀ k, 0 < δ k := fun k ↦
    (by positivity : (0 : ℝ) < (1 / 2) ^ (k + 1)).trans (hδ_Ioo k).1
  have hanti : StrictAnti δ := fun i j hij ↦
    (hδ_Ioo j).2.trans_le ((pow_right_anti₀ (by norm_num) (by norm_num) hij).trans (hδ_Ioo i).1.le)
  have hlim : Tendsto δ atTop (𝓝 0) := squeeze_zero (fun k ↦ (hpos k).le)
    (fun k ↦ (hδ_Ioo k).2.le) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  refine ⟨δ, hanti, hpos, hlim, Subset.antisymm
    (Set.iUnion_subset fun k ↦ exhaustionDomain_subset_self Ω (hpos k).le) fun x hx ↦ ?_, hδ_P⟩
  obtain ⟨r, hr_pos, hxr⟩ := Set.mem_iUnion₂.mp (biUnion_exhaustionDomain_pos hΩ ▸ hx)
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hlim).2 r hr_pos).exists
  exact Set.mem_iUnion.mpr ⟨k, exhaustionDomain_antitoneOn Ω (hpos k) hk.le hxr⟩

/-- Existence of a strictly decreasing sequence `δ : ℕ → ℝ` tending to `0` from above along which
`exhaustionDomain Ω (δ k) ∈ strongAdaptedOpenClass Ω μ`, its factors admit continuous collar
weak-* limits, and `⋃ k, exhaustionDomain Ω (δ k) = Ω`. -/
theorem exists_strictAnti_exhaustionDomain_seq {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω) :
    ∃ δ : ℕ → ℝ, StrictAnti δ ∧ (∀ k, 0 < δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      (⋃ k, exhaustionDomain Ω (δ k)) = Ω ∧
      ∀ k, exhaustionDomain Ω (δ k) ∈ strongAdaptedOpenClass Ω μ ∧
        (∃ ν₁, TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (parallelSet Ω (δ k))) ν₁) ∧
        ∃ ν₂,
          TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (Metric.ball 0 (δ k)⁻¹)) ν₂ := by
  refine exists_dyadic_exhaustion_seq_of_ae (P := fun r ↦
    exhaustionDomain Ω r ∈ strongAdaptedOpenClass Ω μ ∧
      (∃ ν₁, TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (parallelSet Ω r)) ν₁) ∧
      ∃ ν₂, TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (Metric.ball 0 r⁻¹)) ν₂) hΩ ?_
  filter_upwards [ae_exhaustionDomain_mem_strongAdaptedOpenClass hΩ hμΩ] with
    _ ⟨h1, _, _, ⟨ν₁, _, _, hν₁⟩, ⟨ν₂, _, _, hν₂⟩⟩ using ⟨h1, ⟨ν₁, hν₁⟩, ⟨ν₂, hν₂⟩⟩

end ExhaustionDomains

/-! ### 2. Lemma 7.6: extension of Cauchy fluxes to general open sets -/

section ExtendedCauchyFlux

variable {n : ℕ}

/-- Inside any open set `A`, `A ∩ frontier (U ∩ A) = A ∩ frontier U` for open `U`. -/
theorem open_inter_frontier_inter_eq {U A : Set (Euc (Fin n))} (hU : IsOpen U) (hA : IsOpen A) :
    A ∩ frontier (U ∩ A) = A ∩ frontier U := by
  ext x; rw [Set.mem_inter_iff, Set.mem_inter_iff, (hU.inter hA).frontier_eq, hU.frontier_eq]
  exact ⟨fun ⟨hxA, hxcl, hxn⟩ ↦ ⟨hxA, closure_mono Set.inter_subset_left hxcl,
      fun hxU ↦ hxn ⟨hxU, hxA⟩⟩,
    fun ⟨hxA, hxcl, hxn⟩ ↦ ⟨hxA, Set.inter_comm U A ▸ hA.inter_closure ⟨hxA, hxcl⟩,
      fun hxUA ↦ hxn hxUA.1⟩⟩

private lemma subset_inter_frontier_inter_eq {U A S : Set (Euc (Fin n))} (hU : IsOpen U)
    (hA : IsOpen A) (hSA : S ⊆ A) : S ∩ frontier (U ∩ A) = S ∩ frontier U := by
  rw [← Set.inter_eq_self_of_subset_left hSA, Set.inter_assoc, open_inter_frontier_inter_eq hU hA,
    ← Set.inter_assoc, Set.inter_eq_self_of_subset_left hSA]

/-- Open `U` with collar weak-* limit on `Ω` intersected with strongly adapted
`exhaustionDomain Ω δ` belongs to `strongAdaptedOpenClass Ω μ`. -/
theorem inter_exhaustionDomain_mem_strongAdaptedOpenClass {Ω U : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ ν : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hU : IsOpen U)
    (htend : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ U) ν)
    {δ : ℝ} (hδ : 0 < δ) (hE : exhaustionDomain Ω δ ∈ strongAdaptedOpenClass Ω μ) :
    U ∩ exhaustionDomain Ω δ ∈ strongAdaptedOpenClass Ω μ := by
  have hEW := isCompactlyContained_exhaustionDomain_of_lt hΩ (half_pos hδ) (half_lt_self hδ)
  have hU_W := mem_globalStrongAdaptedOpenClass_of_tendstoWeakStarOn hΩ
    (isCompactlyContained_exhaustionDomain hΩ (half_pos hδ)) hU htend
  have hE_W : exhaustionDomain Ω δ ∈ globalStrongAdaptedOpenClass (exhaustionDomain Ω (δ / 2)) μ :=
    mem_globalStrongAdaptedOpenClass.mpr ⟨isOpen_exhaustionDomain hΩ δ,
      (collarLimSup_restrict_eq_self μ hEW.subset).trans_lt (mem_strongAdaptedOpenClass.mp hE).2.2⟩
  rw [mem_strongAdaptedOpenClass]
  refine ⟨hU.inter (isOpen_exhaustionDomain hΩ δ),
    (isCompactlyContained_exhaustionDomain hΩ hδ).mono_left Set.inter_subset_right, ?_⟩
  simpa [collarLimSup_restrict_eq_self μ (Set.inter_subset_right.trans hEW.subset)] using
    (mem_globalStrongAdaptedOpenClass.mp (inter_mem_globalStrongAdaptedOpenClass hU_W hE_W)).2

/-- Corollary of `inter_exhaustionDomain_mem_strongAdaptedOpenClass` for `adaptedOpenClass Ω μ`. -/
theorem inter_exhaustionDomain_mem_adaptedOpenClass {Ω U : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ ν : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hU : IsOpen U)
    (htend : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ U) ν)
    {δ : ℝ} (hδ : 0 < δ) (hE : exhaustionDomain Ω δ ∈ strongAdaptedOpenClass Ω μ) :
    U ∩ exhaustionDomain Ω δ ∈ adaptedOpenClass Ω μ :=
  strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ
    (inter_exhaustionDomain_mem_strongAdaptedOpenClass hΩ hU htend hδ hE)

/-- **Lemma 7.6(a) (restriction consistency across exhaustion domains)**. -/
theorem cauchyFluxMeasure_inter_exhaustionDomain_restrict_eq {Ω U : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ ν : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : IsOpen U)
    (htend : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ U) ν)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂)
    (hE₁ : exhaustionDomain Ω δ₁ ∈ strongAdaptedOpenClass Ω μ)
    (hE₂ : exhaustionDomain Ω δ₂ ∈ strongAdaptedOpenClass Ω μ) :
    (cauchyFluxMeasure Ω ℱ (U ∩ exhaustionDomain Ω δ₁)).restrict (exhaustionDomain Ω δ₂) =
      (cauchyFluxMeasure Ω ℱ (U ∩ exhaustionDomain Ω δ₂)).restrict (exhaustionDomain Ω δ₂) := by
  let _ := hℱ.isFiniteMeasure_mu; have hΩ := hℱ.isOpen_domain
  have hsub := exhaustionDomain_antitoneOn Ω hδ₁ hle
  refine cauchyFluxMeasure_restrict_open_eq hℱ
    (inter_exhaustionDomain_mem_adaptedOpenClass hΩ hU htend hδ₁ hE₁)
    (inter_exhaustionDomain_mem_adaptedOpenClass hΩ hU htend (hδ₁.trans_le hle) hE₂)
    (isOpen_exhaustionDomain hΩ δ₂) (exhaustionDomain_subset_self Ω (hδ₁.trans_le hle).le) ?_
  ext x; simp only [Set.mem_inter_iff]
  exact ⟨fun ⟨hx2, hxU, _⟩ ↦ ⟨hx2, hxU, hx2⟩, fun ⟨hx2, hxU, _⟩ ↦ ⟨hx2, hxU, hsub hx2⟩⟩

/-- **Lemma 7.6(a) (pointwise Borel evaluation consistency)**. -/
theorem cauchyFluxMeasure_inter_exhaustionDomain_apply_eq {Ω U S : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ ν : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : IsOpen U)
    (htend : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ U) ν)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂)
    (hE₁ : exhaustionDomain Ω δ₁ ∈ strongAdaptedOpenClass Ω μ)
    (hE₂ : exhaustionDomain Ω δ₂ ∈ strongAdaptedOpenClass Ω μ)
    (hS : MeasurableSet S) (hSU : S ⊆ exhaustionDomain Ω δ₂ ∩ frontier U) :
    cauchyFluxMeasure Ω ℱ (U ∩ exhaustionDomain Ω δ₁) S =
      cauchyFluxMeasure Ω ℱ (U ∩ exhaustionDomain Ω δ₂) S ∧
    cauchyFluxMeasure Ω ℱ (U ∩ exhaustionDomain Ω δ₂) S = ℱ (U ∩ exhaustionDomain Ω δ₂) S := by
  let _ := hℱ.isFiniteMeasure_mu; have hΩ := hℱ.isOpen_domain
  have hE₂m := (isOpen_exhaustionDomain hΩ δ₂).measurableSet
  have hS_E₂ := hSU.trans Set.inter_subset_left
  have hrest := congrArg (fun m : SignedMeasure (Euc (Fin n)) ↦ m S)
    (cauchyFluxMeasure_inter_exhaustionDomain_restrict_eq hℱ hU htend hδ₁ hle hE₁ hE₂)
  rw [VectorMeasure.restrict_eq_self _ hE₂m hS hS_E₂,
    VectorMeasure.restrict_eq_self _ hE₂m hS hS_E₂] at hrest
  exact ⟨hrest, cauchyFluxMeasure_apply hℱ
    (inter_exhaustionDomain_mem_adaptedOpenClass hΩ hU htend (hδ₁.trans_le hle) hE₂) hS
    ((hSU.trans (open_inter_frontier_inter_eq hU (isOpen_exhaustionDomain hΩ δ₂)).symm.subset).trans
      Set.inter_subset_right)⟩

private lemma measure_eq_inter_of_isMeasureConcentratedOn {ν : Measure (Euc (Fin n))}
    {F : Set (Euc (Fin n))} (hν : IsMeasureConcentratedOn ν F) (S : Set (Euc (Fin n))) :
    ν S = ν (S ∩ F) := by
  have hsub : S ⊆ S ∩ F ∪ Fᶜ := fun x hx ↦
    (Classical.em (x ∈ F)).elim (fun hxF ↦ Or.inl ⟨hx, hxF⟩) Or.inr
  exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq
    (by rw [isMeasureConcentratedOn_iff.mp hν, add_zero]))) (measure_mono Set.inter_subset_left)

private lemma signedMeasure_apply_eq_inter_of_isConcentratedOn {τ : SignedMeasure (Euc (Fin n))}
    {F : Set (Euc (Fin n))} (hF : MeasurableSet F) (hτ : IsConcentratedOn τ F)
    {B : Set (Euc (Fin n))} (hB : MeasurableSet B) : τ B = τ (B ∩ F) := by
  have h0 : τ (B \ F) = 0 :=
    (VectorMeasure.variation_apply_eq_zero hF.compl).mp (isConcentratedOn_iff.mp hτ) (B \ F)
      (fun _ hx ↦ hx.2) (hB.diff hF)
  conv_lhs => rw [← Set.inter_union_sdiff B F]
  rw [τ.of_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right) (hB.inter hF)
    (hB.diff hF), h0, add_zero]

/-- **Collar weak-* limit measure bound on $U \cap \widetilde{\Omega}^\delta$**
(`main.tex` lines 2830–2833). -/
theorem collarWeakStarLimit_inter_exhaustionDomain_le {Ω U : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ ν ν₁ ν₂ νUδ : Measure (Euc (Fin n))} [IsLocallyFiniteMeasure μ] (hU : IsOpen U)
    {δ : ℝ} (hνUδ : IsCollarWeakStarLimit Ω μ (U ∩ exhaustionDomain Ω δ) νUδ)
    (hν : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ U) ν)
    (hν₁ : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (parallelSet Ω δ)) ν₁)
    (hν₂ : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (Metric.ball 0 δ⁻¹)) ν₂) :
    νUδ ≤ ν.restrict (closure (exhaustionDomain Ω δ)) +
      (ν₁ + ν₂).restrict (closure (exhaustionDomain Ω δ) ∩ closure U) ∧
    ∀ S, S ⊆ exhaustionDomain Ω δ → νUδ S ≤ ν S := by
  let W : Fin 3 → Set (Euc (Fin n)) := ![U, parallelSet Ω δ, Metric.ball 0 δ⁻¹]
  let νs : Fin 3 → Measure (Euc (Fin n)) := ![ν, ν₁, ν₂]
  have hW_open : ∀ i, IsOpen (W i) := fun i ↦ by
    fin_cases i <;> simp [W, hU, isOpen_parallelSet hΩ δ, Metric.isOpen_ball]
  have hW_inter : (⋂ i, W i) = U ∩ exhaustionDomain Ω δ := by
    ext x; simp only [Set.mem_iInter, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.forall_iff, and_true, W, exhaustionDomain_def,
      Set.mem_inter_iff]; tauto
  have hνs : ∀ i, TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (W i)) (νs i) := fun i ↦ by
    fin_cases i <;> simp [W, νs, hν, hν₁, hν₂]
  let F : Set (Euc (Fin n)) := closure (U ∩ exhaustionDomain Ω δ)
  have hF_conc : IsMeasureConcentratedOn νUδ F :=
    (hνUδ.isMeasureConcentratedOn_inter_frontier hΩ (hU.inter (isOpen_exhaustionDomain hΩ δ))).mono
      (Set.inter_subset_right.trans frontier_subset_closure)
  have hF_E : F ⊆ closure (exhaustionDomain Ω δ) := closure_mono Set.inter_subset_right
  have hF_U : F ⊆ closure U := closure_mono Set.inter_subset_left
  refine ⟨Measure.le_intro fun S hS _ ↦ ?_, fun S hSE ↦ ?_⟩
  · rw [measure_eq_inter_of_isMeasureConcentratedOn hF_conc S]
    have hsum := collarWeakStarLimit_iInter_le_sum_of_nhdsWithin hΩ hW_open (hW_inter ▸ hνUδ)
      hνs (S ∩ F)
    rw [Fin.sum_univ_three] at hsum; refine hsum.trans ?_
    simp only [add_apply, Measure.restrict_apply hS, add_assoc]
    exact add_le_add (measure_mono fun _ hx ↦ ⟨hx.1.1.1, hF_E hx.1.1.2⟩)
      (add_le_add (measure_mono fun _ hx ↦ ⟨hx.1.1.1, hF_E hx.1.1.2, hF_U hx.1.1.2⟩)
        (measure_mono fun _ hx ↦ ⟨hx.1.1.1, hF_E hx.1.1.2, hF_U hx.1.1.2⟩))
  · have hsum := collarWeakStarLimit_iInter_le_sum_of_nhdsWithin hΩ hW_open (hW_inter ▸ hνUδ) hνs S
    rw [Fin.sum_univ_three,
      show S ∩ frontier (W 1) ∩ ⋂ (j : Fin 3) (_ : j ≠ 1), closure (W j) = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦
          ((isOpen_parallelSet hΩ δ).frontier_eq ▸ hx.1.2).2 (hSE hx.1.1).2,
      show S ∩ frontier (W 2) ∩ ⋂ (j : Fin 3) (_ : j ≠ 2), closure (W j) = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦
          ((Metric.isOpen_ball (x := (0 : Euc (Fin n))) (ε := δ⁻¹)).frontier_eq ▸ hx.1.2).2
            (hSE hx.1.1).1,
      measure_empty, measure_empty, add_zero, add_zero] at hsum
    exact hsum.trans (by
      dsimp [νs]; exact measure_mono (Set.inter_subset_left.trans Set.inter_subset_left))

/-- **Uniform upper bound on local Cauchy fluxes (`main.tex` lines 2835–2838)**. -/
theorem abs_cauchyFlux_inter_exhaustionDomain_le {Ω U S : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ ν : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : IsOpen U)
    (htend : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ U) ν)
    {δ : ℝ} (hδ : 0 < δ) (hE : exhaustionDomain Ω δ ∈ strongAdaptedOpenClass Ω μ)
    (hS : MeasurableSet S) (hSU : S ⊆ exhaustionDomain Ω δ ∩ frontier U) :
    |ℱ (U ∩ exhaustionDomain Ω δ) S| ≤ (ν S).toReal := by
  let _ := hℱ.isFiniteMeasure_mu; let _ := htend.isFiniteMeasure; have hΩ := hℱ.isOpen_domain
  obtain ⟨r, ⟨hr_pos, hr_lt⟩, hr_str, _, _, ⟨ν₁, _, _, hν₁⟩, ⟨ν₂, _, _, hν₂⟩⟩ :=
    exists_mem_Ioo_of_ae_Ioi
      (ae_exhaustionDomain_mem_strongAdaptedOpenClass hΩ hℱ.isMeasureConcentratedOn_mu) le_rfl hδ
  have hUr_ad := inter_exhaustionDomain_mem_adaptedOpenClass hΩ hU htend hr_pos hr_str
  have hSr_E :=
    (hSU.trans Set.inter_subset_left).trans (exhaustionDomain_antitoneOn Ω hr_pos hr_lt.le)
  have hSr_fr : S ⊆ frontier (U ∩ exhaustionDomain Ω r) := fun x hx ↦
    ((subset_inter_frontier_inter_eq hU (isOpen_exhaustionDomain hΩ r) hSr_E).symm ▸
      ⟨hx, (hSU hx).2⟩ : x ∈ S ∩ _).2
  obtain ⟨h1, h2⟩ := cauchyFluxMeasure_inter_exhaustionDomain_apply_eq hℱ hU htend
    hr_pos hr_lt.le hr_str hE hS hSU
  obtain ⟨νUr, hνUr⟩ := exists_isCollarWeakStarLimit (mem_adaptedOpenClass_iff_global.mp hUr_ad).2
  rw [← h2, ← h1, cauchyFluxMeasure_apply hℱ hUr_ad hS hSr_fr, ← measureReal_def]
  exact (hℱ.abs_le_collarWeakStarLimit hUr_ad hνUr hS hSr_fr).trans
    (ENNReal.toReal_mono (measure_ne_top ν S)
      ((collarWeakStarLimit_inter_exhaustionDomain_le hΩ hU hνUr htend hν₁ hν₂).2 S hSr_E))

private lemma hasSum_measureReal_iUnion {ι : Type*} [Countable ι] {ν : Measure (Euc (Fin n))}
    [IsFiniteMeasure ν] {g : ι → Set (Euc (Fin n))} (hg_meas : ∀ i, MeasurableSet (g i))
    (hg_disj : Pairwise (Disjoint on g)) : HasSum (fun i ↦ ν.real (g i)) (ν.real (⋃ i, g i)) := by
  have hne : (∑' i, ν (g i)) ≠ ⊤ := by
    rw [← measure_iUnion hg_disj hg_meas]; exact measure_ne_top _ _
  refine (ENNReal.summable_toReal hne).hasSum_iff.mpr ?_
  simp only [measureReal_def, ← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top ν _),
    measure_iUnion hg_disj hg_meas]

private lemma signedMeasure_eq_of_ae_exhaustionDomain_eq {Ω U : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} {τ₁ τ₂ : SignedMeasure (Euc (Fin n))}
    (hτ₁ : IsConcentratedOn τ₁ (Ω ∩ frontier U)) (hτ₂ : IsConcentratedOn τ₂ (Ω ∩ frontier U))
    (hae₁ : ∀ᵐ δ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ S, MeasurableSet S → S ⊆ exhaustionDomain Ω δ ∩ frontier U →
        τ₁ S = ℱ (U ∩ exhaustionDomain Ω δ) S)
    (hae₂ : ∀ᵐ δ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ S, MeasurableSet S → S ⊆ exhaustionDomain Ω δ ∩ frontier U →
        τ₂ S = ℱ (U ∩ exhaustionDomain Ω δ) S) : τ₁ = τ₂ := by
  obtain ⟨δ, _, _, _, hE_union, hδ_eq⟩ := exists_dyadic_exhaustion_seq_of_ae hΩ (hae₁.and hae₂)
  let E : ℕ → Set (Euc (Fin n)) := fun k ↦ exhaustionDomain Ω (δ k)
  have hEm : ∀ k, MeasurableSet (E k) := fun k ↦ (isOpen_exhaustionDomain hΩ (δ k)).measurableSet
  let D : ℕ → Set (Euc (Fin n)) := disjointed E
  have hFm := hΩ.measurableSet.inter (isClosed_frontier (s := U)).measurableSet
  ext B hB
  rw [signedMeasure_apply_eq_inter_of_isConcentratedOn hFm hτ₁ hB,
    signedMeasure_apply_eq_inter_of_isConcentratedOn hFm hτ₂ hB]
  let piece : ℕ → Set (Euc (Fin n)) := fun k ↦ B ∩ D k ∩ frontier U
  have hp_meas : ∀ k, MeasurableSet (piece k) := fun k ↦
    (hB.inter (MeasurableSet.disjointed hEm k)).inter isClosed_frontier.measurableSet
  have hp_disj : Pairwise (Disjoint on piece) := (disjoint_disjointed E).mono fun _ _ hij ↦
    hij.mono (Set.inter_subset_left.trans Set.inter_subset_right)
      (Set.inter_subset_left.trans Set.inter_subset_right)
  have hp_union : (⋃ k, piece k) = B ∩ (Ω ∩ frontier U) := by
    simp only [piece, D, E, ← Set.iUnion_inter, ← Set.inter_iUnion, iUnion_disjointed, hE_union,
      Set.inter_assoc]
  rw [← hp_union, τ₁.of_disjoint_iUnion hp_meas hp_disj, τ₂.of_disjoint_iUnion hp_meas hp_disj]
  refine tsum_congr fun k ↦ ?_
  have hp_sub : piece k ⊆ E k ∩ frontier U := fun _ ⟨⟨_, hDk⟩, hfr⟩ ↦
    ⟨disjointed_subset E k hDk, hfr⟩
  rw [(hδ_eq k).1 (piece k) (hp_meas k) hp_sub, (hδ_eq k).2 (piece k) (hp_meas k) hp_sub]

/-- **Lemma 7.6 (existence and uniqueness of the extended Cauchy flux measure)**. -/
theorem existsUnique_extendedCauchyFluxMeasure {Ω U : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ ν : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : IsOpen U)
    (htend : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ U) ν) :
    ∃! τ : SignedMeasure (Euc (Fin n)),
      IsConcentratedOn τ (Ω ∩ frontier U) ∧
      (∀ δ > 0, exhaustionDomain Ω δ ∈ strongAdaptedOpenClass Ω μ →
        ∀ S, MeasurableSet S → S ⊆ exhaustionDomain Ω δ ∩ frontier U →
          τ S = ℱ (U ∩ exhaustionDomain Ω δ) S) ∧
      τ.variation ≤ ν := by
  let _ := hℱ.isFiniteMeasure_mu; let _ := htend.isFiniteMeasure; have hΩ := hℱ.isOpen_domain
  obtain ⟨δ, hanti, hpos, hlim, hE_union, hgood⟩ :=
    exists_strictAnti_exhaustionDomain_seq hΩ hℱ.isMeasureConcentratedOn_mu
  let E : ℕ → Set (Euc (Fin n)) := fun k ↦ exhaustionDomain Ω (δ k)
  have hE_mono : Monotone E := fun i j hij ↦
    (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ subset_rfl)
      fun hlt ↦ exhaustionDomain_antitoneOn Ω (hpos j) (hanti hlt).le
  have hEm : ∀ k, MeasurableSet (E k) := fun k ↦ (isOpen_exhaustionDomain hΩ (δ k)).measurableSet
  let D : ℕ → Set (Euc (Fin n)) := disjointed E
  have hD_meas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed hEm
  let τk : ℕ → SignedMeasure (Euc (Fin n)) := fun k ↦
    (cauchyFluxMeasure Ω ℱ (U ∩ E k)).restrict (D k)
  have hτk_eq : ∀ k {B : Set (Euc (Fin n))}, MeasurableSet B →
      τk k B = ℱ (U ∩ E k) (B ∩ D k ∩ frontier U) := fun k {B} hB ↦ by
    rw [VectorMeasure.restrict_apply _ (hD_meas k) hB,
      cauchyFluxMeasure_apply_eq_inter_frontier hℱ
        (inter_exhaustionDomain_mem_adaptedOpenClass hΩ hU htend (hpos k) (hgood k).1)
        (hB.inter (hD_meas k)),
      subset_inter_frontier_inter_eq hU (isOpen_exhaustionDomain hΩ (δ k))
        (Set.inter_subset_right.trans (disjointed_subset E k))]
  have hτk_le : ∀ k {B : Set (Euc (Fin n))}, MeasurableSet B →
      |τk k B| ≤ ν.real (B ∩ D k ∩ frontier U) := fun k {B} hB ↦ by
    rw [hτk_eq k hB, measureReal_def]
    exact abs_cauchyFlux_inter_exhaustionDomain_le hℱ hU htend (hpos k) (hgood k).1
      ((hB.inter (hD_meas k)).inter isClosed_frontier.measurableSet)
      fun _ ⟨⟨_, hxD⟩, hxfr⟩ ↦ ⟨disjointed_subset E k hxD, hxfr⟩
  have hsum_ν : ∀ {B : Set (Euc (Fin n))}, MeasurableSet B →
      HasSum (fun k ↦ ν.real (B ∩ D k ∩ frontier U)) (ν.real (B ∩ (Ω ∩ frontier U))) :=
    fun {B} hB ↦ by
      have hunion : (⋃ k, B ∩ D k ∩ frontier U) = B ∩ (Ω ∩ frontier U) := by
        simp only [D, E, ← Set.iUnion_inter, ← Set.inter_iUnion, iUnion_disjointed, hE_union,
          Set.inter_assoc]
      exact hunion ▸ hasSum_measureReal_iUnion
        (fun k ↦ (hB.inter (hD_meas k)).inter isClosed_frontier.measurableSet)
        ((disjoint_disjointed E).mono fun _ _ hij ↦
          hij.mono (Set.inter_subset_left.trans Set.inter_subset_right)
            (Set.inter_subset_left.trans Set.inter_subset_right))
  have hsum_τ : ∀ {B : Set (Euc (Fin n))}, MeasurableSet B → Summable fun k ↦ τk k B :=
    fun {B} hB ↦ Summable.of_norm_bounded (hsum_ν hB).summable fun k ↦ by
      rw [Real.norm_eq_abs]; exact hτk_le k hB
  classical
  let m : Set (Euc (Fin n)) → ℝ := fun B ↦ if MeasurableSet B then ∑' k, τk k B else 0
  have hm_le : ∀ {B : Set (Euc (Fin n))}, MeasurableSet B →
      |m B| ≤ ν.real (B ∩ (Ω ∩ frontier U)) := fun {B} hB ↦ by
    simp only [m, hB, ↓reduceIte, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm (hsum_τ hB).norm).trans
      ((Summable.tsum_le_tsum (fun k ↦ by rw [Real.norm_eq_abs]; exact hτk_le k hB)
        (hsum_τ hB).norm (hsum_ν hB).summable).trans_eq (hsum_ν hB).tsum_eq)
  have hm_union : ∀ (f : ℕ → Set (Euc (Fin n))), (∀ i, MeasurableSet (f i)) →
      Pairwise (Disjoint on f) → HasSum (fun i ↦ m (f i)) (m (⋃ i, f i)) := fun f hf hd ↦ by
    have hb_sum := (hasSum_measureReal_iUnion (ν := ν)
      (g := fun p : ℕ × ℕ ↦ f p.1 ∩ D p.2 ∩ frontier U)
      (fun p ↦ ((hf p.1).inter (hD_meas p.2)).inter isClosed_frontier.measurableSet)
      fun p q hpq ↦ (ne_or_eq p.1 q.1).elim
        (fun h1 ↦ (hd h1).mono (Set.inter_subset_left.trans Set.inter_subset_left)
          (Set.inter_subset_left.trans Set.inter_subset_left))
        fun h1 ↦ (disjoint_disjointed E fun h2 ↦ hpq (Prod.ext h1 h2)).mono
          (Set.inter_subset_left.trans Set.inter_subset_right)
          (Set.inter_subset_left.trans Set.inter_subset_right)).summable
    have ha_unc : Summable (Function.uncurry fun i k ↦ τk k (f i)) :=
      Summable.of_norm_bounded hb_sum fun p ↦ by
        simpa [Function.uncurry] using hτk_le p.2 (hf p.1)
    have hfi_sum : Summable fun i ↦ m (f i) :=
      Summable.of_norm_bounded (hasSum_measureReal_iUnion (ν := ν) hf hd).summable fun i ↦ by
        rw [Real.norm_eq_abs]
        exact (hm_le (hf i)).trans (ENNReal.toReal_mono (measure_ne_top ν _)
          (measure_mono Set.inter_subset_left))
    rw [hfi_sum.hasSum_iff]; simp only [m, hf _, MeasurableSet.iUnion hf, ↓reduceIte]
    exact ha_unc.tsum_comm.symm.trans (tsum_congr fun k ↦ ((τk k).m_iUnion hf hd).tsum_eq)
  let τ : SignedMeasure (Euc (Fin n)) :=
    { measureOf' := m, empty' := by simp [m],
      not_measurable' := fun B hB ↦ by simp [m, hB], m_iUnion' := hm_union }
  have hτ_var_rest : τ.variation ≤ ν.restrict (Ω ∩ frontier U) :=
    VectorMeasure.variation_le_of_forall_eNorm_le fun B hB ↦ by
      change ‖m B‖ₑ ≤ _; rw [Real.eNorm_eq_ofReal_abs, Measure.restrict_apply hB]
      exact (ENNReal.ofReal_le_ofReal (hm_le hB)).trans_eq
        (ENNReal.ofReal_toReal (measure_ne_top ν _))
  have hFm := hΩ.measurableSet.inter (isClosed_frontier (s := U)).measurableSet
  have hτ_conc : IsConcentratedOn τ (Ω ∩ frontier U) :=
    isConcentratedOn_iff.mpr <| nonpos_iff_eq_zero.mp <| (hτ_var_rest (Ω ∩ frontier U)ᶜ).trans_eq
      (by rw [Measure.restrict_apply hFm.compl, Set.compl_inter_self, measure_empty])
  have hτ_apply : ∀ r > 0, exhaustionDomain Ω r ∈ strongAdaptedOpenClass Ω μ →
      ∀ S, MeasurableSet S → S ⊆ exhaustionDomain Ω r ∩ frontier U →
        τ S = ℱ (U ∩ exhaustionDomain Ω r) S := fun r hr hr_str S hS hSr ↦ by
    obtain ⟨N, hN⟩ := ((tendsto_order.mp hlim).2 r hr).exists
    have hS_EN := (hSr.trans Set.inter_subset_left).trans
      (exhaustionDomain_antitoneOn Ω (hpos N) hN.le)
    have hpartN : (⋃ j ∈ Finset.range (N + 1), D j) = E N := by
      rw [biUnion_range_succ_disjointed, hE_mono.partialSups_eq]
    have hzero_gt : ∀ k, N + 1 ≤ k → τk k S = 0 := fun k hk ↦ by
      have hdisj_EN : Disjoint (E N) (D k) := hpartN ▸ Set.disjoint_iUnion₂_left.mpr fun j hj ↦
        disjoint_disjointed E (lt_of_lt_of_le (Finset.mem_range.mp hj) hk).ne
      rw [VectorMeasure.restrict_apply _ (hD_meas k) hS,
        show S ∩ D k = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hxS, hxD⟩ ↦
          Set.disjoint_left.mp hdisj_EN (hS_EN hxS) hxD, VectorMeasure.empty]
    change m S = _; simp only [m, hS, ↓reduceIte]
    rw [tsum_eq_sum fun k hk ↦ hzero_gt k (not_lt.mp fun hlt ↦ hk (Finset.mem_range.mpr hlt))]
    have hterm : ∀ k ∈ Finset.range (N + 1),
        τk k S = cauchyFluxMeasure Ω ℱ (U ∩ E N) (S ∩ D k) := fun k hk ↦ by
      have hδ_le : δ N ≤ δ k :=
        (eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).elim
          (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hanti hlt).le
      obtain ⟨h1, h2⟩ := cauchyFluxMeasure_inter_exhaustionDomain_apply_eq hℱ hU htend
        (hpos N) hδ_le (hgood N).1 (hgood k).1
        ((hS.inter (hD_meas k)).inter isClosed_frontier.measurableSet)
        fun _ ⟨⟨_, hxD⟩, hfr⟩ ↦ ⟨disjointed_subset E k hxD, hfr⟩
      rw [hτk_eq k hS, ← h2, ← h1,
        signedMeasure_apply_eq_inter_of_isConcentratedOn isClosed_frontier.measurableSet
          (isConcentratedOn_cauchyFluxMeasure Ω ℱ (U ∩ E N)) (hS.inter (hD_meas k)),
        subset_inter_frontier_inter_eq hU (isOpen_exhaustionDomain hΩ (δ N))
          (Set.inter_subset_left.trans hS_EN)]
    have hSD_eq : (⋃ k ∈ Finset.range (N + 1), S ∩ D k) = S := by
      rw [← Set.inter_iUnion₂, hpartN, Set.inter_eq_left.mpr hS_EN]
    rw [Finset.sum_congr rfl hterm, ← (cauchyFluxMeasure Ω ℱ (U ∩ E N)).of_biUnion_finset
      (fun i _ j _ hij ↦ (disjoint_disjointed E hij).mono Set.inter_subset_right
        Set.inter_subset_right) (fun i _ ↦ hS.inter (hD_meas i)), hSD_eq]
    obtain ⟨h1, h2⟩ := cauchyFluxMeasure_inter_exhaustionDomain_apply_eq hℱ hU htend
      (hpos N) hN.le (hgood N).1 hr_str hS hSr
    exact h1.trans h2
  refine ⟨τ, ⟨hτ_conc, hτ_apply, hτ_var_rest.trans Measure.restrict_le_self⟩,
    fun τ' ⟨hτ'_conc, hτ'_apply, _⟩ ↦ ?_⟩
  have hae_str := ae_exhaustionDomain_mem_strongAdaptedOpenClass hΩ hℱ.isMeasureConcentratedOn_mu
  refine signedMeasure_eq_of_ae_exhaustionDomain_eq (ℱ := ℱ) hΩ hτ'_conc hτ_conc ?_ ?_
  · filter_upwards [hae_str, self_mem_ae_restrict measurableSet_Ioi] with r hr (hr_pos : 0 < r)
    exact hτ'_apply r hr_pos hr.1
  · filter_upwards [hae_str, self_mem_ae_restrict measurableSet_Ioi] with r hr (hr_pos : 0 < r)
    exact hτ_apply r hr_pos hr.1

/-- Extended Cauchy flux signed Borel measure $\mathcal{F}_U$ on $\Omega \cap \partial U$
associated to an open set $U \subseteq \mathbb{R}^n$ (`\label{eq:flux_extension}`, Lemma 7.6),
totalized to `0` outside its domain. -/
noncomputable def extendedCauchyFluxMeasure (Ω : Set (Euc (Fin n)))
    (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) (U : Set (Euc (Fin n))) :
    SignedMeasure (Euc (Fin n)) := by
  classical
  exact if h : (IsOpen Ω ∧ IsOpen U ∧
      ∃ τ : SignedMeasure (Euc (Fin n)), IsConcentratedOn τ (Ω ∩ frontier U) ∧
        ∀ᵐ δ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
          ∀ S, MeasurableSet S → S ⊆ exhaustionDomain Ω δ ∩ frontier U →
            τ S = ℱ (U ∩ exhaustionDomain Ω δ) S)
    then h.2.2.choose else 0

theorem extendedCauchyFluxMeasure_def (Ω : Set (Euc (Fin n)))
    (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) (U : Set (Euc (Fin n))) :
    extendedCauchyFluxMeasure Ω ℱ U = (by
      classical
      exact if h : (IsOpen Ω ∧ IsOpen U ∧
          ∃ τ : SignedMeasure (Euc (Fin n)), IsConcentratedOn τ (Ω ∩ frontier U) ∧
            ∀ᵐ δ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
              ∀ S, MeasurableSet S → S ⊆ exhaustionDomain Ω δ ∩ frontier U →
                τ S = ℱ (U ∩ exhaustionDomain Ω δ) S)
        then h.2.2.choose else 0) := (rfl)

/-- `extendedCauchyFluxMeasure Ω ℱ U` is always concentrated on `Ω ∩ frontier U`. -/
@[simp] theorem isConcentratedOn_extendedCauchyFluxMeasure (Ω : Set (Euc (Fin n)))
    (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) (U : Set (Euc (Fin n))) :
    IsConcentratedOn (extendedCauchyFluxMeasure Ω ℱ U) (Ω ∩ frontier U) := by
  classical
  rw [extendedCauchyFluxMeasure_def]; split_ifs with h
  · exact h.2.2.choose_spec.1
  · exact isConcentratedOn_zero _

private lemma extendedCauchyFluxMeasure_eq_unique {Ω U : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ ν : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : IsOpen U)
    (htend : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ U) ν) :
    extendedCauchyFluxMeasure Ω ℱ U =
      (existsUnique_extendedCauchyFluxMeasure hℱ hU htend).choose := by
  classical
  let _ := hℱ.isFiniteMeasure_mu; have hΩ := hℱ.isOpen_domain
  obtain ⟨hτ_conc, hτ_apply, _⟩ :=
    (existsUnique_extendedCauchyFluxMeasure hℱ hU htend).choose_spec.1
  have hae_τ : ∀ᵐ δ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ S, MeasurableSet S → S ⊆ exhaustionDomain Ω δ ∩ frontier U →
        (existsUnique_extendedCauchyFluxMeasure hℱ hU htend).choose S =
          ℱ (U ∩ exhaustionDomain Ω δ) S := by
    filter_upwards [ae_exhaustionDomain_mem_strongAdaptedOpenClass hΩ hℱ.isMeasureConcentratedOn_mu,
      self_mem_ae_restrict measurableSet_Ioi] with δ hδ (hδ_pos : 0 < δ)
    exact hτ_apply δ hδ_pos hδ.1
  rw [extendedCauchyFluxMeasure_def]; split_ifs with h
  · exact signedMeasure_eq_of_ae_exhaustionDomain_eq hΩ h.2.2.choose_spec.1 hτ_conc
      h.2.2.choose_spec.2 hae_τ
  · exact False.elim (h ⟨hΩ, hU, _, hτ_conc, hae_τ⟩)

/-- **Evaluation of `extendedCauchyFluxMeasure` (`\eqref{eq:flux_extension}`)**. -/
theorem extendedCauchyFluxMeasure_apply_of_subset_exhaustionDomain {Ω U S : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ ν : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : IsOpen U)
    (htend : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ U) ν)
    {δ : ℝ} (hδ : 0 < δ) (hE : exhaustionDomain Ω δ ∈ strongAdaptedOpenClass Ω μ)
    (hS : MeasurableSet S) (hSU : S ⊆ exhaustionDomain Ω δ ∩ frontier U) :
    extendedCauchyFluxMeasure Ω ℱ U S = ℱ (U ∩ exhaustionDomain Ω δ) S := by
  rw [extendedCauchyFluxMeasure_eq_unique hℱ hU htend]
  exact (existsUnique_extendedCauchyFluxMeasure hℱ hU htend).choose_spec.1.2.1 δ hδ hE S hS hSU

/-- **Restriction identity for `extendedCauchyFluxMeasure`**. -/
theorem extendedCauchyFluxMeasure_restrict_exhaustionDomain {Ω U : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ ν : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : IsOpen U)
    (htend : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ U) ν)
    {δ : ℝ} (hδ : 0 < δ) (hE : exhaustionDomain Ω δ ∈ strongAdaptedOpenClass Ω μ) :
    (extendedCauchyFluxMeasure Ω ℱ U).restrict (exhaustionDomain Ω δ) =
      (cauchyFluxMeasure Ω ℱ (U ∩ exhaustionDomain Ω δ)).restrict (exhaustionDomain Ω δ) := by
  let _ := hℱ.isFiniteMeasure_mu; have hΩ := hℱ.isOpen_domain
  have hEm := (isOpen_exhaustionDomain hΩ δ).measurableSet
  have hFm := hΩ.measurableSet.inter (isClosed_frontier (s := U)).measurableSet
  ext B hB
  rw [VectorMeasure.restrict_apply _ hEm hB, VectorMeasure.restrict_apply _ hEm hB,
    signedMeasure_apply_eq_inter_of_isConcentratedOn hFm
      (isConcentratedOn_extendedCauchyFluxMeasure Ω ℱ U) (hB.inter hEm)]
  have hinter_eq : (B ∩ exhaustionDomain Ω δ) ∩ (Ω ∩ frontier U) =
      B ∩ exhaustionDomain Ω δ ∩ frontier U := by
    ext x; simp only [Set.mem_inter_iff]
    exact ⟨fun ⟨⟨hxB, hxE⟩, _, hfr⟩ ↦ ⟨⟨hxB, hxE⟩, hfr⟩,
      fun ⟨⟨hxB, hxE⟩, hfr⟩ ↦ ⟨⟨hxB, hxE⟩, exhaustionDomain_subset_self Ω hδ.le hxE, hfr⟩⟩
  rw [hinter_eq, extendedCauchyFluxMeasure_apply_of_subset_exhaustionDomain hℱ hU htend hδ hE
    ((hB.inter hEm).inter isClosed_frontier.measurableSet) (fun _ hx ↦ ⟨hx.1.2, hx.2⟩),
    cauchyFluxMeasure_apply_eq_inter_frontier hℱ
      (inter_exhaustionDomain_mem_adaptedOpenClass hΩ hU htend hδ hE) (hB.inter hEm),
    subset_inter_frontier_inter_eq hU (isOpen_exhaustionDomain hΩ δ) Set.inter_subset_right]

/-- **Total-variation bound for `extendedCauchyFluxMeasure`** (`\eqref{eq:extension_eta_bound}`). -/
theorem variation_extendedCauchyFluxMeasure_le {Ω U : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ ν : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : IsOpen U)
    (htend : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ U) ν) :
    (extendedCauchyFluxMeasure Ω ℱ U).variation ≤ ν := by
  rw [extendedCauchyFluxMeasure_eq_unique hℱ hU htend]
  exact (existsUnique_extendedCauchyFluxMeasure hℱ hU htend).choose_spec.1.2.2

/-- **Borel evaluation bound for `extendedCauchyFluxMeasure`**
(`\eqref{eq:extension_eta_bound}`). -/
theorem abs_extendedCauchyFluxMeasure_apply_le {Ω U S : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ ν : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : IsOpen U)
    (htend : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ U) ν) :
    |extendedCauchyFluxMeasure Ω ℱ U S| ≤ (ν S).toReal := by
  let _ := htend.isFiniteMeasure
  have htr := ENNReal.toReal_mono (measure_ne_top ν S)
    (((extendedCauchyFluxMeasure Ω ℱ U).eNorm_measure_le_variation S).trans
      (variation_extendedCauchyFluxMeasure_le hℱ hU htend S))
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at htr

/-- **Consistency of `extendedCauchyFluxMeasure` with `cauchyFluxMeasure`** when `U ⋐ Ω`. -/
theorem extendedCauchyFluxMeasure_eq_cauchyFluxMeasure {Ω U : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ ν : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U Ω)
    (htend : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ U) ν) :
    extendedCauchyFluxMeasure Ω ℱ U = cauchyFluxMeasure Ω ℱ U := by
  let _ := hℱ.isFiniteMeasure_mu; have hΩ := hℱ.isOpen_domain
  obtain ⟨δ₀, hδ₀, hsub₀⟩ := exists_pos_isCompactlyContained_exhaustionDomain hΩ hUΩ
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hE_str, -⟩ := exists_mem_Ioo_of_ae_Ioi
    (ae_exhaustionDomain_mem_strongAdaptedOpenClass hΩ hℱ.isMeasureConcentratedOn_mu) le_rfl hδ₀
  have hUE := hsub₀ δ hδ_pos hδ_lt.le
  have hU_ad := strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ
    (mem_strongAdaptedOpenClass_of_tendstoWeakStarOn hΩ hU hUΩ htend)
  have hfr_E := frontier_subset_closure.trans hUE.closure_subset
  have hΩ_fr := Set.inter_eq_self_of_subset_right (frontier_subset_closure.trans hUΩ.closure_subset)
  ext B hB
  rw [signedMeasure_apply_eq_inter_of_isConcentratedOn isClosed_frontier.measurableSet
    (hΩ_fr ▸ isConcentratedOn_extendedCauchyFluxMeasure Ω ℱ U) hB,
    cauchyFluxMeasure_apply_eq_inter_frontier hℱ hU_ad hB,
    extendedCauchyFluxMeasure_apply_of_subset_exhaustionDomain hℱ hU htend hδ_pos hE_str
      (hB.inter isClosed_frontier.measurableSet) (fun _ ⟨_, hfr⟩ ↦ ⟨hfr_E hfr, hfr⟩),
    Set.inter_eq_self_of_subset_left hUE.subset]

end ExtendedCauchyFlux

/-! ### 3. Remark 7.7: Cauchy flux on complements $(\overline{V})^{\mathrm{c}}$ -/

section ComplementCauchyFlux

variable {n : ℕ}

/-- Exterior-collar characterization of `(closure V)ᶜ ∈ globalAdaptedOpenClass Ω μ`. -/
theorem mem_globalAdaptedOpenClass_compl_closure_iff (Ω V : Set (Euc (Fin n)))
    (μ : Measure (Euc (Fin n))) :
    (closure V)ᶜ ∈ globalAdaptedOpenClass Ω μ ↔ Filter.liminf
      (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ * (μ.restrict Ω) (parallelSet V (-ε) \ closure V))
      (𝓝[>] 0) < ⊤ := by
  rw [mem_globalAdaptedOpenClass, and_iff_right isClosed_closure.isOpen_compl,
    collarLimInf_compl_closure_eq]

/-- `(closure V)ᶜ ∈ globalAdaptedOpenClass Ω μ` and strongly adapted `exhaustionDomain Ω δ` imply
`exhaustionDomain Ω δ \ closure V ∈ adaptedOpenClass Ω μ`. -/
theorem exhaustionDomain_sdiff_closure_mem_adaptedOpenClass {Ω V : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {δ : ℝ} (hVc : (closure V)ᶜ ∈ globalAdaptedOpenClass Ω μ)
    (hE : exhaustionDomain Ω δ ∈ strongAdaptedOpenClass Ω μ) :
    exhaustionDomain Ω δ \ closure V ∈ adaptedOpenClass Ω μ := by
  rw [Set.sdiff_eq, Set.inter_comm, mem_adaptedOpenClass_iff_global]
  obtain ⟨hEΩ, hE_gl⟩ := mem_strongAdaptedOpenClass_iff_global.mp hE
  exact ⟨hEΩ.mono_left Set.inter_subset_right, inter_mem_globalAdaptedOpenClass hVc hE_gl⟩

private lemma open_frontier_sdiff_closure_eq {V E : Set (Euc (Fin n))} (hE : IsOpen E)
    (hVE : closure V ⊆ E) : E ∩ frontier (E \ closure V) = frontier (closure V) := by
  rw [Set.sdiff_eq, Set.inter_comm E (closure V)ᶜ,
    open_inter_frontier_inter_eq isClosed_closure.isOpen_compl hE, frontier_compl]
  exact Set.inter_eq_self_of_subset_right
    (frontier_subset_closure.trans (isClosed_closure.closure_eq.trans_subset hVE))

private lemma restrict_sdiff_closure_concentrated_and_eq {Ω V : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} {δ : ℝ}
    (hVE : IsCompactlyContained V (exhaustionDomain Ω δ)) :
    let τ := cauchyFluxMeasure Ω ℱ (exhaustionDomain Ω δ \ closure V)
    IsConcentratedOn (τ.restrict (exhaustionDomain Ω δ)) (frontier (closure V)) ∧
    τ.restrict (exhaustionDomain Ω δ) = τ.restrict (frontier V) := by
  intro τ; let E := exhaustionDomain Ω δ
  have hE_open : IsOpen E := isOpen_exhaustionDomain hΩ δ
  have hEm : MeasurableSet E := hE_open.measurableSet
  have hFcm : MeasurableSet (frontier (closure V)) := isClosed_frontier.measurableSet
  have hconc_Fc : IsConcentratedOn (τ.restrict E) (frontier (closure V)) := by
    rw [isConcentratedOn_iff]
    refine (VectorMeasure.variation_apply_eq_zero hFcm.compl).mpr fun B hB_sub hBm ↦ ?_
    rw [VectorMeasure.restrict_apply _ hEm hBm]
    exact (VectorMeasure.variation_apply_eq_zero isClosed_frontier.measurableSet.compl).mp
      (isConcentratedOn_iff.mp (isConcentratedOn_cauchyFluxMeasure Ω ℱ (E \ closure V)))
      (B ∩ E) (fun _ ⟨hxB, hxE⟩ hxfr ↦ hB_sub hxB
        (open_frontier_sdiff_closure_eq hE_open hVE.closure_subset ▸ ⟨hxE, hxfr⟩)) (hBm.inter hEm)
  refine ⟨hconc_Fc, VectorMeasure.ext fun B hB ↦ ?_⟩
  have hFvm : MeasurableSet (frontier V) := isClosed_frontier.measurableSet
  rw [signedMeasure_apply_eq_inter_of_isConcentratedOn hFvm
    (isConcentratedOn_iff.mpr (measure_mono_null (Set.compl_subset_compl.mpr
      frontier_closure_subset) (isConcentratedOn_iff.mp hconc_Fc))) hB,
    VectorMeasure.restrict_apply _ hEm (hB.inter hFvm), VectorMeasure.restrict_apply _ hFvm hB,
    Set.inter_eq_self_of_subset_left
      (Set.inter_subset_right.trans (frontier_subset_closure.trans hVE.closure_subset))]

/-- **Independence of `δ > 0` in Remark 7.7 (`\eqref{eq:flux_complement}`)**. -/
theorem cauchyFluxMeasure_exhaustionDomain_sdiff_closure_restrict_eq {Ω V : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ)
    (hVc : (closure V)ᶜ ∈ globalAdaptedOpenClass Ω μ) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
    (hVE₁ : IsCompactlyContained V (exhaustionDomain Ω δ₁))
    (hVE₂ : IsCompactlyContained V (exhaustionDomain Ω δ₂))
    (hE₁ : exhaustionDomain Ω δ₁ ∈ strongAdaptedOpenClass Ω μ)
    (hE₂ : exhaustionDomain Ω δ₂ ∈ strongAdaptedOpenClass Ω μ) :
    (cauchyFluxMeasure Ω ℱ (exhaustionDomain Ω δ₁ \ closure V)).restrict (exhaustionDomain Ω δ₁) =
      (cauchyFluxMeasure Ω ℱ (exhaustionDomain Ω δ₂ \ closure V)).restrict
        (exhaustionDomain Ω δ₂) ∧
    (cauchyFluxMeasure Ω ℱ (exhaustionDomain Ω δ₁ \ closure V)).restrict (frontier V) =
      (cauchyFluxMeasure Ω ℱ (exhaustionDomain Ω δ₂ \ closure V)).restrict (frontier V) := by
  have hΩ := hℱ.isOpen_domain
  let A := exhaustionDomain Ω δ₁ ∩ exhaustionDomain Ω δ₂
  have hAm := ((isOpen_exhaustionDomain hΩ δ₁).inter (isOpen_exhaustionDomain hΩ δ₂)).measurableSet
  have hrest_A := cauchyFluxMeasure_restrict_open_eq hℱ
    (exhaustionDomain_sdiff_closure_mem_adaptedOpenClass hVc hE₁)
    (exhaustionDomain_sdiff_closure_mem_adaptedOpenClass hVc hE₂)
    ((isOpen_exhaustionDomain hΩ δ₁).inter (isOpen_exhaustionDomain hΩ δ₂))
    (Set.inter_subset_left.trans (exhaustionDomain_subset_self Ω hδ₁.le)) (by
      ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto)
  have hFv_A :=
    frontier_subset_closure.trans (Set.subset_inter hVE₁.closure_subset hVE₂.closure_subset)
  have hFv_eq : (cauchyFluxMeasure Ω ℱ (exhaustionDomain Ω δ₁ \ closure V)).restrict (frontier V) =
      (cauchyFluxMeasure Ω ℱ (exhaustionDomain Ω δ₂ \ closure V)).restrict (frontier V) := by
    ext B hB
    have hBFv := hB.inter (isClosed_frontier (s := V)).measurableSet
    have hsub : B ∩ frontier V ⊆ A := Set.inter_subset_right.trans hFv_A
    have heval := congrArg (fun m : SignedMeasure (Euc (Fin n)) ↦ m (B ∩ frontier V)) hrest_A
    rwa [VectorMeasure.restrict_eq_self _ hAm hBFv hsub,
      VectorMeasure.restrict_eq_self _ hAm hBFv hsub,
      ← VectorMeasure.restrict_apply _ isClosed_frontier.measurableSet hB,
      ← VectorMeasure.restrict_apply _ isClosed_frontier.measurableSet hB] at heval
  rw [(restrict_sdiff_closure_concentrated_and_eq hΩ hVE₁).2,
    (restrict_sdiff_closure_concentrated_and_eq hΩ hVE₂).2]
  exact ⟨hFv_eq, hFv_eq⟩

/-- Exterior Cauchy flux measure $\mathcal{F}_{(\overline{V})^{\mathrm{c}}} =
\mathcal{F}_{\widetilde{\Omega}^\delta \setminus \overline{V}} \mathbin{\llcorner}
\widetilde{\Omega}^\delta$ concentrated on $\partial V$ (`\eqref{eq:flux_complement}`, Remark 7.7),
totalized to `0` outside its domain. -/
noncomputable def complementCauchyFluxMeasure (Ω : Set (Euc (Fin n)))
    (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) (V : Set (Euc (Fin n))) :
    SignedMeasure (Euc (Fin n)) := by
  classical
  exact if h : (IsOpen Ω ∧ IsCompactlyContained V Ω ∧
      ∃ τ : SignedMeasure (Euc (Fin n)), ∀ᵐ δ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        IsCompactlyContained V (exhaustionDomain Ω δ) →
          τ = (cauchyFluxMeasure Ω ℱ (exhaustionDomain Ω δ \ closure V)).restrict
            (exhaustionDomain Ω δ))
    then h.2.2.choose else 0

theorem complementCauchyFluxMeasure_def (Ω : Set (Euc (Fin n)))
    (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) (V : Set (Euc (Fin n))) :
    complementCauchyFluxMeasure Ω ℱ V = (by
      classical
      exact if h : (IsOpen Ω ∧ IsCompactlyContained V Ω ∧
          ∃ τ : SignedMeasure (Euc (Fin n)), ∀ᵐ δ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
            IsCompactlyContained V (exhaustionDomain Ω δ) →
              τ = (cauchyFluxMeasure Ω ℱ (exhaustionDomain Ω δ \ closure V)).restrict
                (exhaustionDomain Ω δ))
        then h.2.2.choose else 0) := (rfl)

/-- `complementCauchyFluxMeasure Ω ℱ V` is always concentrated on `frontier (closure V)`. -/
theorem isConcentratedOn_complementCauchyFluxMeasure_frontier_closure (Ω : Set (Euc (Fin n)))
    (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) (V : Set (Euc (Fin n))) :
    IsConcentratedOn (complementCauchyFluxMeasure Ω ℱ V) (frontier (closure V)) := by
  classical
  rw [complementCauchyFluxMeasure_def]; split_ifs with h
  · obtain ⟨δ₀, hδ₀, hsub₀⟩ := exists_pos_isCompactlyContained_exhaustionDomain h.1 h.2.1
    obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hτ_eq⟩ := exists_mem_Ioo_of_ae_Ioi h.2.2.choose_spec le_rfl hδ₀
    have hVE := hsub₀ δ hδ_pos hδ_lt.le
    rw [hτ_eq hVE]; exact (restrict_sdiff_closure_concentrated_and_eq h.1 hVE).1
  · exact isConcentratedOn_zero _

/-- `complementCauchyFluxMeasure Ω ℱ V` is always concentrated on `frontier V`. -/
@[simp] theorem isConcentratedOn_complementCauchyFluxMeasure (Ω : Set (Euc (Fin n)))
    (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) (V : Set (Euc (Fin n))) :
    IsConcentratedOn (complementCauchyFluxMeasure Ω ℱ V) (frontier V) :=
  isConcentratedOn_iff.mpr (measure_mono_null (Set.compl_subset_compl.mpr frontier_closure_subset)
    (isConcentratedOn_iff.mp
      (isConcentratedOn_complementCauchyFluxMeasure_frontier_closure Ω ℱ V)))

/-- **Characterization of `complementCauchyFluxMeasure` (`\eqref{eq:flux_complement}`)**. -/
theorem complementCauchyFluxMeasure_eq_restrict {Ω V : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ)
    (hVΩ : IsCompactlyContained V Ω) (hVc : (closure V)ᶜ ∈ globalAdaptedOpenClass Ω μ)
    {δ : ℝ} (hδ : 0 < δ) (hVE : IsCompactlyContained V (exhaustionDomain Ω δ))
    (hE : exhaustionDomain Ω δ ∈ strongAdaptedOpenClass Ω μ) :
    complementCauchyFluxMeasure Ω ℱ V =
      (cauchyFluxMeasure Ω ℱ (exhaustionDomain Ω δ \ closure V)).restrict
        (exhaustionDomain Ω δ) ∧
    complementCauchyFluxMeasure Ω ℱ V =
      (cauchyFluxMeasure Ω ℱ (exhaustionDomain Ω δ \ closure V)).restrict (frontier V) := by
  classical
  let _ := hℱ.isFiniteMeasure_mu; have hΩ := hℱ.isOpen_domain
  let τ₀ := (cauchyFluxMeasure Ω ℱ (exhaustionDomain Ω δ \ closure V)).restrict
    (exhaustionDomain Ω δ)
  have hae_τ₀ : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      IsCompactlyContained V (exhaustionDomain Ω r) →
        τ₀ = (cauchyFluxMeasure Ω ℱ (exhaustionDomain Ω r \ closure V)).restrict
          (exhaustionDomain Ω r) := by
    filter_upwards [ae_exhaustionDomain_mem_strongAdaptedOpenClass hΩ hℱ.isMeasureConcentratedOn_mu]
      with r hr hVEr using (cauchyFluxMeasure_exhaustionDomain_sdiff_closure_restrict_eq hℱ hVc hδ
        hVE hVEr hE hr.1).1
  have heq : complementCauchyFluxMeasure Ω ℱ V = τ₀ := by
    rw [complementCauchyFluxMeasure_def]; split_ifs with h
    · obtain ⟨r₀, hr₀, hsub₀⟩ := exists_pos_isCompactlyContained_exhaustionDomain hΩ hVΩ
      obtain ⟨r, ⟨hr_pos, hr_lt⟩, h1, h2⟩ :=
        exists_mem_Ioo_of_ae_Ioi (h.2.2.choose_spec.and hae_τ₀) le_rfl hr₀
      exact (h1 (hsub₀ r hr_pos hr_lt.le)).trans (h2 (hsub₀ r hr_pos hr_lt.le)).symm
    · exact False.elim (h ⟨hΩ, hVΩ, τ₀, hae_τ₀⟩)
  exact ⟨heq, heq.trans (restrict_sdiff_closure_concentrated_and_eq hΩ hVE).2⟩

private lemma open_inter_closure_eq_of_inter_eq {O X Y : Set (Euc (Fin n))} (hO : IsOpen O)
    (heq : O ∩ X = O ∩ Y) : O ∩ closure X = O ∩ closure Y :=
  have h {A B : Set (Euc (Fin n))} (hab : O ∩ A = O ∩ B) : O ∩ closure A ⊆ O ∩ closure B :=
    fun _ ⟨hxO, hxcl⟩ ↦ ⟨hxO,
      closure_mono Set.inter_subset_right (hab ▸ hO.inter_closure ⟨hxO, hxcl⟩)⟩
  Subset.antisymm (h heq) (h heq.symm)

private lemma exterior_sdiff_collar_partition {V E : Set (Euc (Fin n))} (hE : IsOpen E)
    {r₀ s : ℝ} (hr₀ : 0 < r₀) (hs_pos : 0 < s) (hs_lt : s < r₀ / 2)
    (hthick : Metric.thickening (2 * r₀) (closure V) ⊆ E) :
    let W := E \ closure V; let Uc := (closure V)ᶜ
    let A' := Metric.thickening (3 * r₀ / 2) (closure V)
    A' ∩ (W \ closure (parallelSet W s)) = A' ∩ (Uc \ closure (parallelSet Uc s)) ∧
    W \ closure (parallelSet W s) ⊆
      (A' ∩ (Uc \ closure (parallelSet Uc s))) ∪ (E \ closure (parallelSet E s)) := by
  intro W Uc A'
  have hW_eq : W = Uc ∩ E := by dsimp only [W, Uc]; rw [Set.sdiff_eq, Set.inter_comm]
  have hA'_E : A' ⊆ E := (Metric.thickening_mono (by linarith) (closure V)).trans hthick
  have hA'_parE : A' ⊆ parallelSet E s := fun x hx ↦ by
    rw [parallelSet_of_pos E hs_pos]
    obtain ⟨p, hp, hxp⟩ := Metric.mem_thickening_iff.mp hx
    refine ⟨hA'_E hx, ((ENNReal.ofReal_lt_ofReal_iff (half_pos hr₀)).mpr hs_lt).trans_le
      (le_iInf₂ fun z hz ↦ ?_)⟩
    have hzp : 2 * r₀ ≤ dist z p := by
      by_contra! hlt
      exact (hE.frontier_eq ▸ hz).2 (hthick (Metric.mem_thickening_iff.mpr ⟨p, hp, hlt⟩))
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (by linarith [dist_triangle z x p, dist_comm x z])
  have hA'_cl := open_inter_closure_eq_of_inter_eq Metric.isOpen_thickening (by
    rw [hW_eq, parallelSet_inter isClosed_closure.isOpen_compl hE hs_pos]
    ext x; simp only [Set.mem_inter_iff]
    exact ⟨fun ⟨hxA, hxUc, _⟩ ↦ ⟨hxA, hxUc⟩, fun ⟨hxA, hxUc⟩ ↦ ⟨hxA, hxUc, hA'_parE hxA⟩⟩ :
      A' ∩ parallelSet W s = A' ∩ parallelSet Uc s)
  have hpart1 : A' ∩ (W \ closure (parallelSet W s)) = A' ∩ (Uc \ closure (parallelSet Uc s)) := by
    ext x; constructor <;> rintro ⟨hxA, hx1, hx2⟩
    · exact ⟨hxA, hx1.2, fun hcl ↦ hx2 ((hA'_cl.symm ▸ ⟨hxA, hcl⟩ : x ∈ A' ∩ _)).2⟩
    · exact ⟨hxA, ⟨hA'_E hxA, hx1⟩, fun hcl ↦ hx2 ((hA'_cl ▸ ⟨hxA, hcl⟩ : x ∈ A' ∩ _)).2⟩
  refine ⟨hpart1, fun x hx ↦ ?_⟩
  by_cases hxA' : x ∈ A'
  · exact Or.inl ((hpart1 ▸ ⟨hxA', hx⟩ : x ∈ A' ∩ _))
  · refine Or.inr ⟨hx.1.1, fun hclE ↦ hx.2 ?_⟩
    let B : Set (Euc (Fin n)) := Metric.ball x (r₀ / 2)
    have hB_parUc : B ⊆ parallelSet Uc s := fun y hy ↦ by
      have hy_dist : ∀ p ∈ closure V, r₀ ≤ dist y p := fun p hp ↦ by
        have hxp : 3 * r₀ / 2 ≤ dist x p := by
          by_contra! hlt; exact hxA' (Metric.mem_thickening_iff.mpr ⟨p, hp, hlt⟩)
        linarith [Metric.mem_ball.mp hy, dist_triangle x y p, dist_comm y x]
      have hyUc : y ∈ Uc := fun hyp ↦ by linarith [hy_dist y hyp, dist_self y]
      rw [parallelSet_of_pos Uc hs_pos]
      refine ⟨hyUc, ((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr (by linarith)).trans_le ?_⟩
      rw [infEDist_frontier_compl_closure hyUc, ← Metric.infEDist_closure]
      exact le_iInf₂ fun p hp ↦ by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hy_dist p hp)
    have hB_par : B ∩ parallelSet W s = B ∩ parallelSet E s := by
      rw [hW_eq, parallelSet_inter isClosed_closure.isOpen_compl hE hs_pos]
      ext y; simp only [Set.mem_inter_iff]
      exact ⟨fun ⟨hyB, _, hyE⟩ ↦ ⟨hyB, hyE⟩, fun ⟨hyB, hyE⟩ ↦ ⟨hyB, hB_parUc hyB, hyE⟩⟩
    exact ((open_inter_closure_eq_of_inter_eq Metric.isOpen_ball hB_par).symm ▸
      ⟨Metric.mem_ball_self (half_pos hr₀), hclE⟩ : x ∈ B ∩ _).2

/-- **Total-variation bound for `complementCauchyFluxMeasure` (Remark 7.7)**. -/
theorem variation_complementCauchyFluxMeasure_le {Ω V : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ ν : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ)
    (hVΩ : IsCompactlyContained V Ω) (hVc : (closure V)ᶜ ∈ globalAdaptedOpenClass Ω μ)
    (hν : IsCollarWeakStarLimit Ω μ (closure V)ᶜ ν) :
    (complementCauchyFluxMeasure Ω ℱ V).variation ≤ ν := by
  let _ := hℱ.isFiniteMeasure_mu; let _ := hν.isFiniteMeasure; have hΩ := hℱ.isOpen_domain
  obtain ⟨ε, hε_pos, hε_lim, hweak⟩ := isCollarWeakStarLimit_iff.mp hν
  obtain ⟨δ₀, hδ₀, hsub₀⟩ := exists_pos_isCompactlyContained_exhaustionDomain hΩ hVΩ
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hE_str, -⟩ := exists_mem_Ioo_of_ae_Ioi
    (ae_exhaustionDomain_mem_strongAdaptedOpenClass hΩ hℱ.isMeasureConcentratedOn_mu) le_rfl hδ₀
  let E := exhaustionDomain Ω δ; have hVE := hsub₀ δ hδ_pos hδ_lt.le
  have hE_open := isOpen_exhaustionDomain hΩ δ
  obtain ⟨η, hη_pos, hη_sub⟩ := hVΩ.isCompact_closure.exists_thickening_subset_open
    hE_open hVE.closure_subset
  let r₀ : ℝ := η / 2; have hr₀_pos : 0 < r₀ := half_pos hη_pos
  have hthick : Metric.thickening (2 * r₀) (closure V) ⊆ E := by
    simpa [r₀, mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hη_sub
  let A' := Metric.thickening (3 * r₀ / 2) (closure V)
  have hA'_cc_Ω : IsCompactlyContained A' Ω :=
    (isCompactlyContained_iff_isBounded_and_closure_subset.mpr
      ⟨(isBounded_exhaustionDomain Ω δ).subset
        ((Metric.thickening_mono (by linarith) (closure V)).trans hthick),
      (Metric.closure_thickening_subset_cthickening (3 * r₀ / 2) (closure V)).trans
        ((Metric.cthickening_subset_thickening' (by positivity) (by linarith) (closure V)).trans
          hthick)⟩).mono_right (exhaustionDomain_subset_self Ω hδ_pos.le)
  let Uc := (closure V)ᶜ; let W := E \ closure V
  have hW_ad := exhaustionDomain_sdiff_closure_mem_adaptedOpenClass hVc hE_str
  have hW_open : IsOpen W := hE_open.sdiff isClosed_closure
  obtain ⟨χ, hχ1, hχc, hχsupp, hχr⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hA'_cc_Ω.isCompact_closure hΩ
      hA'_cc_Ω.closure_subset
  let c₁ : ℝ := |∫ x, χ x ∂ν| + 1
  have hc₁_ev := (tendsto_order.mp (hweak.tendsto_integral χ.continuous hχc hχsupp)).2 c₁
    (by dsimp [c₁]; linarith [le_abs_self (∫ x, χ x ∂ν)])
  have hE_ls := (mem_globalStrongAdaptedOpenClass.mp
    (mem_strongAdaptedOpenClass_iff_global.mp hE_str).2).2
  have hE_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, collarScaledMeasure Ω μ E s Set.univ ≤
      collarLimSup (μ.restrict Ω) E + 1 := by
    have hlt : Filter.limsup
        (fun s : ℝ ↦ ENNReal.ofReal s⁻¹ * (μ.restrict Ω) (E \ closure (parallelSet E s)))
        (𝓝[>] 0) < collarLimSup (μ.restrict Ω) E + 1 := by
      rw [← collarLimSup_eq_limsup_sdiff_closure_parallelSet]
      exact ENNReal.lt_add_right hE_ls.ne one_ne_zero
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)] with s hs
      using (collarScaledMeasure_univ Ω μ hE_open s).trans_le hs.le
  have hε_nhds : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim (Eventually.of_forall hε_pos)
  let M₀ : ℝ≥0∞ := ENNReal.ofReal c₁ + (collarLimSup (μ.restrict Ω) E + 1)
  have hM₀_lt : M₀ < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, ENNReal.add_lt_top.mpr ⟨hE_ls, ENNReal.one_lt_top⟩⟩
  have hev_k : ∀ᶠ k in atTop, collarScaledMeasure Ω μ W (ε k) Set.univ ≤ M₀ := by
    filter_upwards [(tendsto_order.mp hε_lim).2 (r₀ / 2) (half_pos hr₀_pos), hc₁_ev,
      hε_nhds.eventually hE_ev] with k hk_lt hk_c₁ hk_E
    have hpart := (exterior_sdiff_collar_partition hE_open hr₀_pos (hε_pos k) hk_lt hthick).2
    let CUc := Uc \ closure (parallelSet Uc (ε k))
    have hKA_m : MeasurableSet (closure A' ∩ CUc) := isClosed_closure.measurableSet.inter
      (isClosed_closure.isOpen_compl.sdiff isClosed_closure).measurableSet
    let mUc := collarScaledMeasure Ω μ Uc (ε k)
    have hmUc_fin : IsFiniteMeasure mUc := ⟨by
      dsimp only [mUc]; rw [collarScaledMeasure_def, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have hreal_A' : mUc.real (closure A' ∩ CUc) ≤ c₁ := by
      classical
      rw [← integral_indicator_one hKA_m]
      refine (integral_mono ((integrable_const (1 : ℝ)).indicator hKA_m)
        (χ.continuous.integrable_of_hasCompactSupport hχc) fun x ↦ ?_).trans hk_c₁.le
      exact if hx : x ∈ closure A' ∩ CUc then by simp [hx, hχ1 hx.1] else by simp [hx, (hχr x).1]
    have hterm1 : ENNReal.ofReal (ε k)⁻¹ * (μ.restrict Ω) (A' ∩ CUc) ≤ ENNReal.ofReal c₁ := by
      have heq_mUc : ENNReal.ofReal (ε k)⁻¹ * (μ.restrict Ω) (closure A' ∩ CUc) =
          mUc (closure A' ∩ CUc) := by
        dsimp only [mUc]
        rw [collarScaledMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hKA_m,
          Measure.restrict_apply hKA_m, show (closure A' ∩ CUc) ∩ (Ω ∩ CUc) =
            (closure A' ∩ CUc) ∩ Ω by ext x; simp only [Set.mem_inter_iff]; tauto]
      exact (mul_le_mul_right (measure_mono (Set.inter_subset_inter_left CUc subset_closure))
        _).trans (heq_mUc.trans_le ((ENNReal.ofReal_toReal (measure_ne_top mUc _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal hreal_A')))
    rw [collarScaledMeasure_univ Ω μ hE_open] at hk_E
    rw [collarScaledMeasure_univ Ω μ hW_open]
    exact ((mul_le_mul_right ((measure_mono hpart).trans (measure_union_le _ _)) _).trans_eq
      (mul_add _ _ _)).trans (add_le_add hterm1 hk_E)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_k
  let M : ℝ≥0∞ := M₀ + ∑ k ∈ Finset.range K₀, collarScaledMeasure Ω μ W (ε k) Set.univ
  have hM_lt : M < ⊤ := ENNReal.add_lt_top.mpr ⟨hM₀_lt, ENNReal.sum_lt_top.mpr fun k _ ↦ by
    rw [collarScaledMeasure_def, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hbdd : ∀ k, collarScaledMeasure Ω μ W (ε k) Set.univ ≤ M := fun k ↦
    if hk : K₀ ≤ k then (hK₀ k hk).trans le_self_add
    else (Finset.single_le_sum (f := fun j ↦ collarScaledMeasure Ω μ W (ε j) Set.univ)
      (fun _ _ ↦ _root_.zero_le) (Finset.mem_range.mpr (not_le.mp hk))).trans le_add_self
  obtain ⟨φ, νW, hφ_mono, _, _, hW_weak⟩ :=
    exists_subseq_tendstoWeakStarOn Ω (fun k ↦ collarScaledMeasure Ω μ W (ε k)) hM_lt hbdd
  have hνW_col := isCollarWeakStarLimit_iff.mpr ⟨fun k ↦ ε (φ k), fun k ↦ hε_pos (φ k),
    hε_lim.comp hφ_mono.tendsto_atTop, hW_weak⟩
  let _ := hW_weak.isFiniteMeasure
  have hνW_A' : νW.restrict A' ≤ ν.restrict A' := by
    refine measure_le_restrict_of_forall_nonneg_integral_le Metric.isOpen_thickening
      (isMeasureConcentratedOn_restrict_self νW Metric.isOpen_thickening.measurableSet)
      fun ψ hψ hψc hψs _ ↦ ?_
    have hψ_compl : ∀ x ∉ A', ψ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψs hm)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hψ_compl]
    have hψ_Ω : tsupport ψ ⊆ Ω := hψs.trans hA'_cc_Ω.subset
    have heq_ev : ∀ᶠ k in atTop, ∫ x, ψ x ∂(collarScaledMeasure Ω μ W (ε (φ k))) =
        ∫ x, ψ x ∂(collarScaledMeasure Ω μ Uc (ε (φ k))) := by
      filter_upwards [(tendsto_order.mp (hε_lim.comp hφ_mono.tendsto_atTop)).2
        (r₀ / 2) (half_pos hr₀_pos)] with k hk_lt
      have hp1 := (exterior_sdiff_collar_partition hE_open hr₀_pos (hε_pos (φ k)) hk_lt hthick).1
      rw [collarScaledMeasure_def, collarScaledMeasure_def, integral_smul_measure,
        integral_smul_measure]; congr 1
      have h1 (S : Set (Euc (Fin n))) : ∫ x in Ω ∩ S, ψ x ∂μ = ∫ x in A' ∩ (Ω ∩ S), ψ x ∂μ := by
        rw [← Measure.restrict_restrict Metric.isOpen_thickening.measurableSet,
          setIntegral_eq_integral_of_forall_compl_eq_zero hψ_compl]
      rw [h1, h1 (Uc \ _)]; congr 2
      ext x; constructor <;> rintro ⟨hxA', _, hxC⟩
      · exact ⟨hxA', hA'_cc_Ω.subset hxA', ((hp1 ▸ ⟨hxA', hxC⟩ : x ∈ A' ∩ _)).2⟩
      · exact ⟨hxA', hA'_cc_Ω.subset hxA', ((hp1.symm ▸ ⟨hxA', hxC⟩ : x ∈ A' ∩ _)).2⟩
    exact (tendsto_nhds_unique (hW_weak.tendsto_integral hψ hψc hψ_Ω)
      (((hweak.comp_tendsto hφ_mono.tendsto_atTop).tendsto_integral hψ hψc hψ_Ω).congr'
        (heq_ev.mono fun _ hk ↦ hk.symm))).le
  have hFv_A' : frontier V ⊆ A' :=
    frontier_subset_closure.trans (Metric.self_subset_thickening (by positivity) (closure V))
  refine VectorMeasure.variation_le_of_forall_eNorm_le fun B hB ↦ ?_
  rw [(complementCauchyFluxMeasure_eq_restrict hℱ hVΩ hVc hδ_pos hVE hE_str).2,
    VectorMeasure.restrict_apply _ isClosed_frontier.measurableSet hB]
  exact (((VectorMeasure.eNorm_measure_le_variation _ _).trans
    (variation_cauchyFluxMeasure_le hℱ hW_ad hνW_col _)).trans_eq
      (Measure.restrict_eq_self νW (Set.inter_subset_right.trans hFv_A')).symm).trans
        ((hνW_A' _).trans ((Measure.restrict_le_self _).trans (measure_mono Set.inter_subset_left)))

/-- **Borel evaluation bound for `complementCauchyFluxMeasure` (`main.tex` line 2887)**. -/
theorem abs_complementCauchyFluxMeasure_apply_le {Ω V S : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ ν : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ)
    (hVΩ : IsCompactlyContained V Ω) (hVc : (closure V)ᶜ ∈ globalAdaptedOpenClass Ω μ)
    (hν : IsCollarWeakStarLimit Ω μ (closure V)ᶜ ν) :
    |complementCauchyFluxMeasure Ω ℱ V S| ≤ (ν S).toReal := by
  let _ := hν.isFiniteMeasure
  have htr := ENNReal.toReal_mono (measure_ne_top ν S)
    (((complementCauchyFluxMeasure Ω ℱ V).eNorm_measure_le_variation S).trans
      (variation_complementCauchyFluxMeasure_le hℱ hVΩ hVc hν S))
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at htr

/-- **Consistency of `complementCauchyFluxMeasure` with `extendedCauchyFluxMeasure`**. -/
theorem complementCauchyFluxMeasure_eq_extendedCauchyFluxMeasure {Ω V : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ ν : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ)
    (hVΩ : IsCompactlyContained V Ω)
    (htend : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (closure V)ᶜ) ν) :
    complementCauchyFluxMeasure Ω ℱ V = extendedCauchyFluxMeasure Ω ℱ (closure V)ᶜ := by
  let _ := hℱ.isFiniteMeasure_mu; have hΩ := hℱ.isOpen_domain
  obtain ⟨δ₀, hδ₀, hsub₀⟩ := exists_pos_isCompactlyContained_exhaustionDomain hΩ hVΩ
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hE_str, -⟩ := exists_mem_Ioo_of_ae_Ioi
    (ae_exhaustionDomain_mem_strongAdaptedOpenClass hΩ hℱ.isMeasureConcentratedOn_mu) le_rfl hδ₀
  have hVE := hsub₀ δ hδ_pos hδ_lt.le
  have hVc : (closure V)ᶜ ∈ globalAdaptedOpenClass Ω μ := by
    obtain ⟨η, hη_pos, hη_sub⟩ := hVΩ.isCompact_closure.exists_thickening_subset_open
      (isOpen_exhaustionDomain hΩ δ) hVE.closure_subset
    have hEΩ := isCompactlyContained_exhaustionDomain hΩ hδ_pos
    have hgl_ad := globalStrongAdaptedOpenClass_subset_globalAdaptedOpenClass _ _
      (mem_globalStrongAdaptedOpenClass_of_tendstoWeakStarOn hΩ hEΩ
        isClosed_closure.isOpen_compl htend)
    rw [mem_globalAdaptedOpenClass_compl_closure_iff]
    rw [mem_globalAdaptedOpenClass, collarLimInf_compl_closure_eq] at hgl_ad
    refine (Filter.liminf_congr ?_).trans_lt hgl_ad.2
    filter_upwards [Ioo_mem_nhdsGT hη_pos] with ε ⟨hε_pos, hε_lt⟩
    have hsub_E : parallelSet V (-ε) \ closure V ⊆ exhaustionDomain Ω δ := by
      rw [parallelSet_of_neg V (neg_lt_zero.mpr hε_pos), neg_neg]
      exact Set.sdiff_subset.trans ((Metric.thickening_subset_of_subset ε subset_closure).trans
        ((Metric.thickening_mono hε_lt.le (closure V)).trans hη_sub))
    have hopen : IsOpen (parallelSet V (-ε)) := by
      rw [parallelSet_of_neg V (neg_lt_zero.mpr hε_pos)]; exact Metric.isOpen_thickening
    have hm : MeasurableSet (parallelSet V (-ε) \ closure V) :=
      (hopen.sdiff isClosed_closure).measurableSet
    rw [Measure.restrict_apply hm, Measure.restrict_apply hm,
      Set.inter_eq_left.mpr (hsub_E.trans hEΩ.subset), Set.inter_eq_left.mpr hsub_E]
  rw [(complementCauchyFluxMeasure_eq_restrict hℱ hVΩ hVc hδ_pos hVE hE_str).1,
    ← (show (closure V)ᶜ ∩ exhaustionDomain Ω δ = exhaustionDomain Ω δ \ closure V by
      rw [Set.sdiff_eq, Set.inter_comm]),
    ← extendedCauchyFluxMeasure_restrict_exhaustionDomain hℱ isClosed_closure.isOpen_compl
      htend hδ_pos hE_str]
  have hEm := (isOpen_exhaustionDomain hΩ δ).measurableSet
  have hFm := hΩ.measurableSet.inter (isClosed_frontier (s := (closure V)ᶜ)).measurableSet
  have hfr_E : Ω ∩ frontier (closure V)ᶜ ⊆ exhaustionDomain Ω δ :=
    frontier_compl (closure V) ▸ Set.inter_subset_right.trans (frontier_subset_closure.trans
      (isClosed_closure.closure_eq.trans_subset hVE.closure_subset))
  ext B hB
  rw [VectorMeasure.restrict_apply _ hEm hB,
    signedMeasure_apply_eq_inter_of_isConcentratedOn hFm
      (isConcentratedOn_extendedCauchyFluxMeasure Ω ℱ (closure V)ᶜ) hB,
    signedMeasure_apply_eq_inter_of_isConcentratedOn hFm
      (isConcentratedOn_extendedCauchyFluxMeasure Ω ℱ (closure V)ᶜ) (hB.inter hEm)]
  congr 1; ext x; simp only [Set.mem_inter_iff]
  exact ⟨fun ⟨⟨hxB, _⟩, hxF⟩ ↦ ⟨hxB, hxF⟩, fun ⟨hxB, hxF⟩ ↦ ⟨⟨hxB, hfr_E hxF⟩, hxF⟩⟩

end ComplementCauchyFlux

end Papers.arxiv_2410_09214
