module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \\ the Gauss-Green Formula\\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.ExtendedCauchyFlux
import Mathlib.Analysis.Real.Cardinality
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness

/-!
# Extended Local Recovery and Unique Extension of Cauchy Fluxes

This module completes Section 10.2 by proving Theorem 10.7 (`\label{eq:extended_globalrecovery}`,
`\label{eq:extended_localrecovery}`, `main.tex` lines 4664–4728) of Gui-Qiang G. Chen, Christopher
Irving, and Monica Torres, *Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy
Fluxes* (`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations & source correspondence

- **Exhaustion of general open $U \subseteq \Omega$ by $\mathcal{V}_\Omega$ (`main.tex`
  lines 4694–4696)**: `exists_goodCubeUnion_exhaustion_of_subset`.
- **Equation (10.13) (`main.tex` lines 4697–4713)**:
  `ae_parallelSet_extendedCauchyFlux_tendsto_exhaustion`.
- **Theorem 10.7 (`\label{eq:extended_globalrecovery}`, `\label{eq:extended_localrecovery}`,
  `main.tex` lines 4664–4728)**: `extendedDomainCauchyFluxMeasure_eq_extendedNormalTraceMeasure`,
  `local_recovery_extendedCauchyFlux`,
  `existsUnique_representing_divMeasureField_of_isExtendedCauchyFlux`,
  `existsUnique_extension_isCauchyFlux_to_isExtendedCauchyFlux`.

## Formalization notes

See `Papers/arxiv-2410.09214/ExtendedCauchyFlux.lean` for the 2D counterexample on literal
$A \subseteq \Omega$ localization in Definition 10.6.
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory MeasureTheory.Measure Metric Set
  TopologicalSpace
open scoped CompactlySupported ContDiff ENNReal MeasureTheory NNReal RealInnerProductSpace Topology

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### Theorem 10.7: Extended Local Recovery and Unique Extension (`main.tex` lines 4664–4728) -/

section ExtendedLocalRecovery

variable {n : ℕ}

private lemma interior_closure_goodCubeUnion_ext {Ω V : Set (Euc (Fin n))} {x₀ : Euc (Fin n)}
    (hV : V ∈ goodCubeUnionCollection (goodCubeCollection Ω x₀)) :
    interior (closure V) = V := by
  obtain ⟨k, Q, hQ, hV_eq⟩ := mem_goodCubeUnionCollection.mp hV
  obtain ⟨_, refined, -, -, -, hcov⟩ := exists_elementary_goodCube_refinement x₀ hQ
  let a : ((Fin n → ℚ) × (Fin n → ℚ)) → Fin n → ℝ := fun p i ↦ x₀.ofLp i + (p.1 i : ℝ)
  let b : ((Fin n → ℚ) × (Fin n → ℚ)) → Fin n → ℝ := fun p i ↦ x₀.ofLp i + (p.2 i : ℝ)
  have hV_ref : V = interior (⋃ p ∈ refined, closure (openCube (a p) (b p))) := by
    rw [hV_eq, ← hcov]
  have hclosed : IsClosed (⋃ p ∈ refined, closure (openCube (a p) (b p))) :=
    isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
  have hcl_eq : closure V = ⋃ p ∈ refined, closure (openCube (a p) (b p)) := by
    refine Subset.antisymm (hV_ref ▸ closure_minimal interior_subset hclosed)
      (iUnion₂_subset fun p hp ↦ ?_)
    rw [hV_ref]
    exact closure_mono (interior_maximal (subset_closure.trans
      (subset_biUnion_of_mem (u := fun q ↦ closure (openCube (a q) (b q))) hp))
      (isOpen_openCube _ _))
  rw [hcl_eq, ← hV_ref]

/-- Exhaustion of an arbitrary (possibly unbounded) open subset $U \subseteq \Omega$ by regular open
good-cube unions $V_k \in \mathcal{V}_\Omega$ (`main.tex` lines 4694–4696). -/
theorem exists_goodCubeUnion_exhaustion_of_subset {Ω U : Set (Euc (Fin n))} (x₀ : Euc (Fin n))
    (hU : IsOpen U) (hUΩ : U ⊆ Ω) :
    ∃ V : ℕ → Set (Euc (Fin n)),
      (∀ k, V k ∈ goodCubeUnionCollection (goodCubeCollection Ω x₀)) ∧
      (∀ k, IsOpen (V k) ∧ interior (closure (V k)) = V k) ∧
      (∀ k, closure (exhaustionDomain U (((2 : ℝ) ^ k)⁻¹)) ⊆ V k ∧
        closure (V k) ⊆ exhaustionDomain U (((2 : ℝ) ^ (k + 1))⁻¹)) ∧
      (∀ k, closure (V k) ⊆ V (k + 1)) ∧
      (⋃ k, V k) = U ∧ (⋃ k, closure (V k)) = U := by
  classical
  have hex_k (k : ℕ) : ∃ V : Set (Euc (Fin n)),
      V ∈ goodCubeUnionCollection (goodCubeCollection Ω x₀) ∧
      closure (exhaustionDomain U (((2 : ℝ) ^ k)⁻¹)) ⊆ V ∧
      closure V ⊆ exhaustionDomain U (((2 : ℝ) ^ (k + 1))⁻¹) := by
    let r₁ : ℝ := ((2 : ℝ) ^ k)⁻¹
    let r₂ : ℝ := ((2 : ℝ) ^ (k + 1))⁻¹
    have hr₂ : 0 < r₂ := by positivity
    have hlt : r₂ < r₁ := inv_strictAnti₀ (by positivity)
      (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self k))
    have hr₁ : 0 < r₁ := hr₂.trans hlt
    let K := closure (exhaustionDomain U r₁)
    let W := exhaustionDomain U r₂
    have hK_cpt : IsCompact K := (isCompactlyContained_exhaustionDomain hU hr₁).isCompact_closure
    have hKW : K ⊆ W := (isCompactlyContained_exhaustionDomain_of_lt hU hr₂ hlt).closure_subset
    have hW_open : IsOpen W := isOpen_exhaustionDomain hU r₂
    have hWΩ : IsCompactlyContained W Ω :=
      (isCompactlyContained_exhaustionDomain hU hr₂).mono_right hUΩ
    let fam : Set (Set (Euc (Fin n))) := {Q ∈ goodCubeCollection Ω x₀ | closure Q ⊆ W}
    have hW_eq : W = ⋃ Q ∈ fam, Q := (open_eq_biUnion_goodCubeCollection x₀ hW_open hWΩ).1
    have hopen_fam : ∀ Q ∈ fam, IsOpen Q := by
      rintro Q ⟨hQ_mem, -⟩
      obtain ⟨_, _, _, _, rfl⟩ := mem_goodCubeCollection.mp hQ_mem
      exact isOpen_openCube _ _
    have hK_cov_all : K ⊆ ⋃ Q : fam, Q.1 := fun x hx ↦ by
      obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp (hW_eq ▸ hKW hx)
      exact mem_iUnion.mpr ⟨⟨Q, hQ⟩, hxQ⟩
    obtain ⟨t, hK_cov⟩ := hK_cpt.elim_finite_subcover (fun Q : fam ↦ Q.1)
      (fun Q ↦ hopen_fam Q.1 Q.2) hK_cov_all
    let e := t.equivFin
    let Q_fn : Fin t.card → Set (Euc (Fin n)) := fun r ↦ ((e.symm r).1 : fam).1
    have hQ_mem (r : Fin t.card) : Q_fn r ∈ goodCubeCollection Ω x₀ := ((e.symm r).1 : fam).2.1
    have hQ_cl (r : Fin t.card) : closure (Q_fn r) ⊆ W := ((e.symm r).1 : fam).2.2
    let V := interior (⋃ r : Fin t.card, closure (Q_fn r))
    have hV_mem : V ∈ goodCubeUnionCollection (goodCubeCollection Ω x₀) :=
      mem_goodCubeUnionCollection.mpr ⟨t.card, Q_fn, hQ_mem, rfl⟩
    have hunion_eq : (⋃ Q ∈ t, (Q : fam).1) = ⋃ r : Fin t.card, Q_fn r := by
      ext x; simp only [mem_iUnion, Q_fn]
      exact ⟨fun ⟨Q, hQt, hxQ⟩ ↦ ⟨e ⟨Q, hQt⟩, by simpa using hxQ⟩,
        fun ⟨r, hxr⟩ ↦ ⟨(e.symm r).1, (e.symm r).2, hxr⟩⟩
    have hKV : K ⊆ V := hK_cov.trans <| hunion_eq.trans_subset <|
      interior_maximal (iUnion_mono fun _ ↦ subset_closure)
        (isOpen_iUnion fun r ↦ hopen_fam (Q_fn r) ((e.symm r).1 : fam).2)
    have hcl_closed : IsClosed (⋃ r : Fin t.card, closure (Q_fn r)) :=
      isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
    have hclV_sub : closure V ⊆ W :=
      (closure_minimal interior_subset hcl_closed).trans (iUnion_subset hQ_cl)
    exact ⟨V, hV_mem, hKV, hclV_sub⟩
  choose V hV_mem hV_sand using hex_k
  have hV_sub_U (k : ℕ) : closure (V k) ⊆ U :=
    (hV_sand k).2.trans (exhaustionDomain_subset_self U (by positivity))
  have hunion_V : (⋃ k, V k) = U := by
    refine Subset.antisymm (iUnion_subset fun k ↦ subset_closure.trans (hV_sub_U k)) fun x hx ↦ ?_
    obtain ⟨r, hr_pos, hxr⟩ := mem_iUnion₂.mp (biUnion_exhaustionDomain_pos hU ▸ hx)
    have htend : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
      simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)
    obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).2 r hr_pos).exists
    exact mem_iUnion.mpr ⟨k,
      (hV_sand k).1 (subset_closure (exhaustionDomain_antitoneOn U (by positivity) hk.le hxr))⟩
  refine ⟨V, hV_mem,
    fun k ↦ ⟨by obtain ⟨_, _, _, hVk⟩ := mem_goodCubeUnionCollection.mp (hV_mem k); rw [hVk]; exact
      isOpen_interior, interior_closure_goodCubeUnion_ext (hV_mem k)⟩, hV_sand,
    fun k ↦ ((hV_sand k).2.trans subset_closure).trans (hV_sand (k + 1)).1,
    hunion_V, Subset.antisymm (iUnion_subset hV_sub_U)
      (hunion_V ▸ iUnion_mono fun _ ↦ subset_closure)⟩

private lemma exists_collarWeakStarLimit_univ_bdd_avoiding {U : Set (Euc (Fin n))}
    {μ₀ : Measure (Euc (Fin n))} [IsFiniteMeasure μ₀] (hU : U ∈ globalAdaptedOpenClass univ μ₀)
    {C : Set ℝ} (hC : C.Countable) :
    ∃ (ν : Measure (Euc (Fin n))) (ε : ℕ → ℝ) (M₀ : ℝ≥0∞),
      M₀ < ⊤ ∧
      (∀ k, 0 < ε k ∧ ε k ∉ C ∧ μ₀ (frontier (parallelSet U (ε k))) = 0 ∧
        collarScaledMeasure univ μ₀ U (ε k) univ ≤ M₀) ∧
      Tendsto ε atTop (𝓝 0) ∧
      TendstoWeakStarOn univ atTop (fun k ↦ collarScaledMeasure univ μ₀ U (ε k)) ν := by
  obtain ⟨hU_open, hL⟩ := mem_globalAdaptedOpenClass.mp hU
  let L : ℝ≥0∞ := collarLimInf (μ₀.restrict univ) U
  let bad : Set ℝ := C ∪ {r : ℝ | 0 < r ∧ μ₀ (frontier (parallelSet U r)) ≠ 0}
  have hbad_count : bad.Countable :=
    hC.union (countable_measure_frontier_parallelSet_ne_zero μ₀ hU_open)
  let M₀ : ℝ≥0∞ := ENNReal.ofReal 2 * (L + 1)
  have hM₀_top : M₀ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hL, ENNReal.one_lt_top⟩)
  have hex_step (m : ℕ) : ∃ r : ℝ, 0 < r ∧ r < 1 / ((m : ℝ) + 1) ∧ r ∉ bad ∧
      collarScaledMeasure univ μ₀ U r univ ≤ M₀ := by
    have hlt : Filter.liminf (fun s : ℝ ↦
        ENNReal.ofReal s⁻¹ *
          (μ₀.restrict univ) {x ∈ U | Metric.infEDist x (frontier U) < ENNReal.ofReal s})
        (𝓝[>] 0) < L + 1 := by
      rw [← collarLimInf_def]
      exact ENNReal.lt_add_right hL.ne one_ne_zero
    have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s < 1 / ((m : ℝ) + 1) :=
      eventually_nhdsWithin_iff.mpr (Filter.eventually_of_mem
        (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
        fun s hs hs0 ↦ ⟨hs0, by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (mem_Ioi.mp hs0)] at hs
          exact hs⟩)
    obtain ⟨s, hs_lt, hs_pos, hs_ub⟩ := (hfreq.and_eventually hev).exists
    have hunc : ¬ (Ioo (s / 2) s).Countable := by
      rw [Cardinal.Real.Ioo_countable_iff, not_le]; exact half_lt_self hs_pos
    obtain ⟨r, hrI, hr_not_bad⟩ : ∃ r ∈ Ioo (s / 2) s, r ∉ bad := by
      by_contra! hsub; exact hunc (hbad_count.mono hsub)
    have hr_pos : 0 < r := (half_pos hs_pos).trans hrI.1
    refine ⟨r, hr_pos, hrI.2.trans hs_ub, hr_not_bad, ?_⟩
    rw [collarScaledMeasure_univ univ μ₀ hU_open r]
    have hsub_col : U \ closure (parallelSet U r) ⊆
        {x ∈ U | Metric.infEDist x (frontier U) < ENNReal.ofReal s} := fun x ⟨hxU, hxnotcl⟩ ↦
      ⟨hxU, (not_lt.mp fun hgt ↦ hxnotcl (subset_closure <| by
        rw [parallelSet_of_pos U hr_pos]; exact ⟨hxU, hgt⟩)).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr hrI.2)⟩
    have hinv : r⁻¹ ≤ 2 * s⁻¹ :=
      (inv_anti₀ (half_pos hs_pos) hrI.1.le).trans_eq (by ring)
    calc ENNReal.ofReal r⁻¹ * (μ₀.restrict univ) (U \ closure (parallelSet U r))
        ≤ ENNReal.ofReal (2 * s⁻¹) *
            (μ₀.restrict univ) {x ∈ U | Metric.infEDist x (frontier U) < ENNReal.ofReal s} :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hinv) (measure_mono hsub_col)
      _ = ENNReal.ofReal 2 * (ENNReal.ofReal s⁻¹ *
            (μ₀.restrict univ) {x ∈ U | Metric.infEDist x (frontier U) < ENNReal.ofReal s}) := by
          rw [ENNReal.ofReal_mul zero_le_two, mul_assoc]
      _ ≤ M₀ := mul_le_mul_right hs_lt.le _
  choose r hr_pos hr_ub hr_not_bad hr_mass using hex_step
  obtain ⟨φ, ν, hφ_mono, _, _, hweak⟩ :=
    exists_subseq_tendstoWeakStarOn univ (fun m ↦ collarScaledMeasure univ μ₀ U (r m)) hM₀_top
      hr_mass
  have hr_lim : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ (hr_pos m).le) (fun m ↦ (hr_ub m).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨ν, fun k ↦ r (φ k), M₀, hM₀_top, fun k ↦ ?_, hr_lim.comp hφ_mono.tendsto_atTop, hweak⟩
  have hnb := hr_not_bad (φ k)
  exact ⟨hr_pos (φ k), fun hc ↦ hnb (Or.inl hc),
    by_contra fun hne ↦ hnb (Or.inr ⟨hr_pos (φ k), hne⟩), hr_mass (φ k)⟩

private lemma exists_bdd_collarScaledMeasure_univ_of_globalStrongAdapted {W : Set (Euc (Fin n))}
    {μ₀ : Measure (Euc (Fin n))} [IsFiniteMeasure μ₀]
    (hW : W ∈ globalStrongAdaptedOpenClass univ μ₀) {s : ℕ → ℝ} (hs_pos : ∀ m, 0 < s m)
    (hs_lim : Tendsto s atTop (𝓝 0)) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ m, collarScaledMeasure univ μ₀ W (s m) univ ≤ M := by
  obtain ⟨hW_open, hls⟩ := mem_globalStrongAdaptedOpenClass.mp hW
  have hlt : Filter.limsup
      (fun r : ℝ ↦ ENNReal.ofReal r⁻¹ * (μ₀.restrict univ) (W \ closure (parallelSet W r)))
      (𝓝[>] 0) < collarLimSup (μ₀.restrict univ) W + 1 := by
    rw [← collarLimSup_eq_limsup_sdiff_closure_parallelSet]
    exact ENNReal.lt_add_right hls.ne one_ne_zero
  have hev_r : ∀ᶠ r : ℝ in 𝓝[>] 0,
      collarScaledMeasure univ μ₀ W r univ ≤ collarLimSup (μ₀.restrict univ) W + 1 := by
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)] with r hr
    exact (collarScaledMeasure_univ univ μ₀ hW_open r).trans_le hr.le
  have hs_nhds : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
      (Eventually.of_forall fun m ↦ mem_Ioi.mpr (hs_pos m))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hs_nhds.eventually hev_r)
  let M : ℝ≥0∞ := (collarLimSup (μ₀.restrict univ) W + 1) +
    ∑ m ∈ Finset.range K₀, collarScaledMeasure univ μ₀ W (s m) univ
  have hM_lt : M < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨hls, ENNReal.one_lt_top⟩,
      ENNReal.sum_lt_top.mpr fun m _ ↦ by
        rw [collarScaledMeasure_def, smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  refine ⟨M, hM_lt, fun m ↦ ?_⟩
  by_cases hm : K₀ ≤ m
  · exact (hK₀ m hm).trans le_self_add
  · exact (Finset.single_le_sum (f := fun j ↦ collarScaledMeasure univ μ₀ W (s j) univ)
      (fun _ _ ↦ bot_le) (Finset.mem_range.mpr (not_le.mp hm))).trans le_add_self

private lemma exists_ae_collarWeakStarLimit_univ_parallelSet_with_lintegral_le
    {Q : Set (Euc (Fin n))} (μ₀ : Measure (Euc (Fin n))) [IsFiniteMeasure μ₀] (hQ : IsOpen Q) :
    ∃ μAc : ℝ → Measure (Euc (Fin n)), (∀ t, IsFiniteMeasure (μAc t)) ∧
      (∀ B, MeasurableSet B → Measurable (fun t ↦ μAc t B) ∧
        ∫⁻ t in Ioi (0 : ℝ), μAc t B ∂volume ≤ μ₀ (Q ∩ B)) ∧
      ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        TendstoWeakStarOn univ (𝓝[>] 0) (collarScaledMeasure univ μ₀ (parallelSet Q t)) (μAc t) ∧
        parallelSet Q t ∈ globalStrongAdaptedOpenClass univ μ₀ := by
  by_cases htriv : Q = ∅ ∨ Q = univ
  · refine ⟨fun _ ↦ 0, fun _ ↦ inferInstance, fun B _ ↦ ⟨measurable_const, by simp⟩, ?_⟩
    filter_upwards [(exists_ae_collarWeakStarLimit_parallelSet isOpen_univ
      (isMeasureConcentratedOn_univ μ₀) hQ).choose_spec.2] with t ht
    have hcz : collarScaledMeasure univ μ₀ (parallelSet Q t) = 0 := by
      ext B; rcases htriv with rfl | rfl <;> simp [collarScaledMeasure_def]
    have hw0 : TendstoWeakStarOn univ (𝓝[>] 0) (0 : ℝ → Measure (Euc (Fin n))) 0 :=
      tendstoWeakStarOn_iff.mpr ⟨isMeasureConcentratedOn_zero _, inferInstance,
        fun _ _ _ _ ↦ by simp⟩
    exact ⟨hcz ▸ hw0, ht.2.2.2.2.1⟩
  · push Not at htriv; obtain ⟨hQ_ne, hQ_univ⟩ := htriv
    obtain ⟨τSing, μAc, μSing, _, _, hτ_sing, _, _, hfin, hmeas, hconc, _, hset, hint⟩ :=
      exists_nonneg_levelSetDisintegration_decomp hQ hQ_ne hQ_univ (μ₀.restrict Q)
        (isMeasureConcentratedOn_restrict_self μ₀ hQ.measurableSet)
    refine ⟨μAc, fun t ↦ (hfin t).1, fun B hB ↦ ⟨(hmeas B hB).1, ?_⟩, ?_⟩
    · have hle : ∫⁻ t in Ioi (0 : ℝ), μAc t B ∂volume ≤ (μ₀.restrict Q) B :=
        le_self_add.trans_eq (hset B hB).symm
      rwa [Measure.restrict_apply hB, inter_comm] at hle
    · filter_upwards [ae_tendstoWeakStarOn_parallelSet_of_disintegration isOpen_univ
        (isMeasureConcentratedOn_univ μ₀) hQ hQ_ne hQ_univ hτ_sing hfin hmeas hconc hset hint]
        with t ht
      exact ⟨ht.2.2.1, ht.2.2.2.2.2.2.2.2.1⟩

private lemma frontier_annular_inter_partition_ext {P U V : Set (Euc (Fin n))}
    (hP : IsOpen P) (hU : IsOpen U) (hV : IsOpen V) (hV_reg : interior (closure V) = V)
    (hclVU : closure V ⊆ U) :
    let W := U \ closure V
    let A := P ∩ W
    (P ∩ frontier U ⊆ frontier A) ∧
    (P ∩ frontier V ⊆ frontier A) ∧
    (frontier P ∩ W ⊆ frontier A) ∧
    frontier A = (P ∩ frontier U) ∪ (P ∩ frontier V) ∪ (frontier P ∩ W) ∪
      (frontier A ∩ frontier P ∩ frontier W) ∧
    Disjoint (P ∩ frontier U) (P ∩ frontier V) ∧
    Disjoint ((P ∩ frontier U) ∪ (P ∩ frontier V)) (frontier P ∩ W) ∧
    Disjoint ((P ∩ frontier U) ∪ (P ∩ frontier V) ∪ (frontier P ∩ W))
      (frontier A ∩ frontier P ∩ frontier W) ∧
    frontier W ⊆ frontier U ∪ frontier V := by
  intro W A
  have hW_open : IsOpen W := hU.sdiff isClosed_closure
  have hA_open : IsOpen A := hP.inter hW_open
  have hcl_open_inter {O X : Set (Euc (Fin n))} (hO : IsOpen O) :
      O ∩ closure X ⊆ closure (O ∩ X) := fun x ⟨hxO, hxX⟩ ↦
    mem_closure_iff.mpr fun N hN hxN ↦
      let ⟨z, hzNO, hzX⟩ := mem_closure_iff.mp hxX (N ∩ O) (hN.inter hO) ⟨hxN, hxO⟩
      ⟨z, hzNO.1, hzNO.2, hzX⟩
  have hsub1 : P ∩ frontier U ⊆ frontier A := fun x ⟨hxP, hxfrU⟩ ↦ by
    have hxU_cl : x ∈ closure U := (hU.frontier_eq ▸ hxfrU).1
    have hxnU : x ∉ U := (hU.frontier_eq ▸ hxfrU).2
    have hxnV : x ∈ (closure V)ᶜ := fun hxV ↦ hxnU (hclVU hxV)
    have h1 := hcl_open_inter (hP.inter isClosed_closure.isOpen_compl) ⟨⟨hxP, hxnV⟩, hxU_cl⟩
    rw [show (P ∩ (closure V)ᶜ) ∩ U = A by ext y; simp [A, W]; tauto] at h1
    rw [hA_open.frontier_eq]; exact ⟨h1, fun hxA ↦ hxnU hxA.2.1⟩
  have hsub2 : P ∩ frontier V ⊆ frontier A := fun x ⟨hxP, hxfrV⟩ ↦ by
    have hxV_cl : x ∈ closure V := (hV.frontier_eq ▸ hxfrV).1
    have hxnV : x ∉ V := (hV.frontier_eq ▸ hxfrV).2
    have hx_clVc : x ∈ closure ((closure V)ᶜ) := by rw [closure_compl, hV_reg]; exact hxnV
    have h1 := hcl_open_inter (hP.inter hU) ⟨⟨hxP, hclVU hxV_cl⟩, hx_clVc⟩
    rw [show (P ∩ U) ∩ (closure V)ᶜ = A by ext y; simp [A, W, Set.sdiff_eq]; tauto] at h1
    rw [hA_open.frontier_eq]; exact ⟨h1, fun hxA ↦ hxA.2.2 hxV_cl⟩
  have hsub3 : frontier P ∩ W ⊆ frontier A := fun x ⟨hxfrP, hxW⟩ ↦ by
    have h1 := hcl_open_inter hW_open ⟨hxW, (hP.frontier_eq ▸ hxfrP).1⟩
    rw [inter_comm] at h1
    rw [hA_open.frontier_eq]; exact ⟨h1, fun hxA ↦ (hP.frontier_eq ▸ hxfrP).2 hxA.1⟩
  have hfrW_sub : frontier W ⊆ frontier U ∪ frontier V := fun x hxfrW ↦ by
    obtain ⟨hxW_cl, hxnW⟩ := hW_open.frontier_eq ▸ hxfrW
    have hxU_cl : x ∈ closure U := closure_mono sdiff_subset hxW_cl
    have hxVc_cl : x ∈ closure ((closure V)ᶜ) :=
      closure_mono (show W ⊆ (closure V)ᶜ from fun _ hy ↦ hy.2) hxW_cl
    rw [closure_compl, hV_reg] at hxVc_cl
    by_cases hxU : x ∈ U
    · right; rw [hV.frontier_eq]; exact ⟨by_contra fun hnc ↦ hxnW ⟨hxU, hnc⟩, hxVc_cl⟩
    · left; rw [hU.frontier_eq]; exact ⟨hxU_cl, hxU⟩
  have hpart : frontier A = (P ∩ frontier U) ∪ (P ∩ frontier V) ∪ (frontier P ∩ W) ∪
      (frontier A ∩ frontier P ∩ frontier W) := by
    refine Subset.antisymm (fun x hxfrA ↦ ?_)
      (union_subset (union_subset (union_subset hsub1 hsub2) hsub3)
        (inter_subset_left.trans inter_subset_left))
    obtain ⟨hxA_cl, hxnA⟩ := hA_open.frontier_eq ▸ hxfrA
    have hxP_cl : x ∈ closure P := closure_mono inter_subset_left hxA_cl
    have hxW_cl : x ∈ closure W := closure_mono inter_subset_right hxA_cl
    by_cases hxP : x ∈ P
    · have hxnW : x ∉ W := fun hxW ↦ hxnA ⟨hxP, hxW⟩
      have hxfrW : x ∈ frontier W := by rw [hW_open.frontier_eq]; exact ⟨hxW_cl, hxnW⟩
      exact (hfrW_sub hxfrW).elim (fun h1 ↦ Or.inl (Or.inl (Or.inl ⟨hxP, h1⟩)))
        (fun h2 ↦ Or.inl (Or.inl (Or.inr ⟨hxP, h2⟩)))
    · have hxfrP : x ∈ frontier P := by rw [hP.frontier_eq]; exact ⟨hxP_cl, hxP⟩
      by_cases hxW : x ∈ W
      · exact Or.inl (Or.inr ⟨hxfrP, hxW⟩)
      · exact Or.inr ⟨⟨hxfrA, hxfrP⟩, by rw [hW_open.frontier_eq]; exact ⟨hxW_cl, hxW⟩⟩
  exact ⟨hsub1, hsub2, hsub3, hpart,
    disjoint_left.mpr fun x ⟨_, hxU⟩ ⟨_, hxV⟩ ↦
      (hU.frontier_eq ▸ hxU).2 (hclVU (frontier_subset_closure hxV)),
    disjoint_left.mpr fun x hx ⟨hxfrP, _⟩ ↦
      (hP.frontier_eq ▸ hxfrP).2 (hx.elim (fun h ↦ h.1) (fun h ↦ h.1)),
    disjoint_left.mpr fun x hx ⟨⟨_, hxfrP⟩, hxfrW⟩ ↦ by
      rcases hx with (h1 | h2) | h3
      · exact (hP.frontier_eq ▸ hxfrP).2 h1.1
      · exact (hP.frontier_eq ▸ hxfrP).2 h2.1
      · exact (hW_open.frontier_eq ▸ hxfrW).2 h3.2,
    hfrW_sub⟩

/-- **Equation (10.13) in the proof of Theorem 10.7 (`main.tex` lines 4697–4713)**: for any
extended Cauchy flux $\mathcal{F}$, $U \in \overline{\mathcal{O}}_\mu$, arbitrary open $Q \subseteq
\mathbb{R}^n$ (not necessarily contained in $\Omega$), and regular open exhaustion $(V_k)$ of $U$
with $V_k \Subset \Omega$, for $\mathcal{L}^1$-a.e. $\varepsilon > 0$ one has $Q^\varepsilon \cap U
\in \overline{\mathcal{O}}_\mu$ and $\mathcal{F}_{V_k}(Q^\varepsilon \cap \partial V_k) \to
\mathcal{F}_U(Q^\varepsilon \cap \partial U)$. -/
theorem ae_parallelSet_extendedCauchyFlux_tendsto_exhaustion {Ω U Q : Set (Euc (Fin n))}
    {σ : SignM n} {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsExtendedCauchyFlux Ω σ μ ℱ) (hU : U ∈ extendedAdaptedOpenClass Ω μ) (hQ : IsOpen Q)
    {V : ℕ → Set (Euc (Fin n))} (hV_open : ∀ k, IsOpen (V k) ∧ interior (closure (V k)) = V k)
    (hV_sub : ∀ k, closure (V k) ⊆ U) (hV_mono : ∀ k, closure (V k) ⊆ V (k + 1))
    (hV_union : (⋃ k, closure (V k)) = U)
    (hV_str : ∀ k, V k ∈ strongAdaptedOpenClass Ω μ ∧
      (closure (V k))ᶜ ∈ globalStrongAdaptedOpenClass Ω μ ∧ μ (frontier (V k)) = 0)
    (hV_neg : ∀ k, cauchyFluxMeasure Ω ℱ (V k) = -complementCauchyFluxMeasure Ω ℱ (V k)) :
    ∀ᵐ ε : ℝ ∂(volume.restrict (Ioi 0)),
      parallelSet Q ε ∩ U ∈ extendedAdaptedOpenClass Ω μ ∧
      Tendsto (fun k ↦ ℱ (V k) (parallelSet Q ε ∩ frontier (V k))) atTop
        (𝓝 (ℱ U (parallelSet Q ε ∩ frontier U))) := by
  let _ := hℱ.isFiniteMeasure_mu
  have hΩ := hℱ.isOpen_domain
  have hℱ_cf := hℱ.isCauchyFlux
  have hμ_res_eq : μ.restrict Ω = μ :=
    (isMeasureConcentratedOn_iff_restrict_eq_self hΩ.measurableSet).mp hℱ.isMeasureConcentratedOn_mu
  obtain ⟨hU_open, hUΩ, _⟩ := mem_extendedAdaptedOpenClass.mp hU
  let μ₀ : Measure (Euc (Fin n)) := μ.restrict (Ω \ frontier U)
  have hμ₀_le : μ₀ ≤ μ := Measure.restrict_le_self
  have _ : IsFiniteMeasure μ₀ := isFiniteMeasure_of_le μ hμ₀_le
  have hU_gl₀ : U ∈ globalAdaptedOpenClass univ μ₀ :=
    (mem_extendedAdaptedOpenClass_iff_global_univ.mp (extendedAdaptedOpenClass_antitone Ω hμ₀_le
      hU)).2
  have hVc_gl_univ (k : ℕ) : (closure (V k))ᶜ ∈ globalStrongAdaptedOpenClass univ μ := by
    have h1 := (hV_str k).2.1
    rw [mem_globalStrongAdaptedOpenClass] at h1 ⊢
    rwa [hμ_res_eq, ← Measure.restrict_univ (μ := μ)] at h1
  have hVc_gl₀ (k : ℕ) : (closure (V k))ᶜ ∈ globalStrongAdaptedOpenClass univ μ₀ :=
    globalStrongAdaptedOpenClass_antitone univ hμ₀_le (hVc_gl_univ k)
  let C_bad : Set ℝ := ⋃ k : ℕ,
    {r : ℝ | 0 < r ∧ μ₀ (frontier (parallelSet (closure (V k))ᶜ r)) ≠ 0}
  have hC_count : C_bad.Countable := countable_iUnion fun k ↦
    countable_measure_frontier_parallelSet_ne_zero μ₀ isClosed_closure.isOpen_compl
  obtain ⟨νU, δ₀, M₀, hM₀_lt, hδ₀_props, hδ₀_lim, hδ₀_weakU⟩ :=
    exists_collarWeakStarLimit_univ_bdd_avoiding hU_gl₀ hC_count
  let _ := hδ₀_weakU.isFiniteMeasure
  have hex_Vc (k : ℕ) : ∃ (φ : ℕ → ℕ) (νVc : Measure (Euc (Fin n))),
      StrictMono φ ∧ TendstoWeakStarOn univ atTop
        (fun m ↦ collarScaledMeasure univ μ₀ (closure (V k))ᶜ (δ₀ (φ m))) νVc := by
    obtain ⟨M_k, hMk_lt, hMk_bdd⟩ := exists_bdd_collarScaledMeasure_univ_of_globalStrongAdapted
      (hVc_gl₀ k) (fun j ↦ (hδ₀_props j).1) hδ₀_lim
    obtain ⟨φ, νVc, hφ, _, _, hweak⟩ := exists_subseq_tendstoWeakStarOn univ
      (fun j ↦ collarScaledMeasure univ μ₀ (closure (V k))ᶜ (δ₀ j)) hMk_lt hMk_bdd
    exact ⟨φ, νVc, hφ, hweak⟩
  choose φ_k νVc hφ_mono hweak_Vc using hex_Vc
  have _ (k : ℕ) : IsFiniteMeasure (νVc k) := (hweak_Vc k).isFiniteMeasure
  let E_count : Set ℝ := {ε : ℝ | 0 < ε ∧ νU (frontier (parallelSet Q ε)) ≠ 0} ∪
    ⋃ k : ℕ, {ε : ℝ | 0 < ε ∧ νVc k (frontier (parallelSet Q ε)) ≠ 0}
  have hE_count : E_count.Countable :=
    (countable_measure_frontier_parallelSet_ne_zero νU hQ).union
      (countable_iUnion fun k ↦ countable_measure_frontier_parallelSet_ne_zero (νVc k) hQ)
  obtain ⟨μ₀Ac, _, hμ₀Ac_lint, hae_Q₀⟩ :=
    exists_ae_collarWeakStarLimit_univ_parallelSet_with_lintegral_le μ₀ hQ
  let F_all : Set (Euc (Fin n)) := frontier U ∪ ⋃ k : ℕ, frontier (V k)
  have hFall_m : MeasurableSet F_all :=
    isClosed_frontier.measurableSet.union
      (MeasurableSet.iUnion fun _ ↦ isClosed_frontier.measurableSet)
  have hμ₀_Fall : μ₀ F_all = 0 := by
    have h0_U : μ₀ (frontier U) = 0 := by
      rw [Measure.restrict_apply isClosed_frontier.measurableSet]
      have hemp : frontier U ∩ (Ω \ frontier U) = ∅ := by ext x; simp
      simp [hemp]
    have h0_Vk (k : ℕ) : μ₀ (frontier (V k)) = 0 :=
      nonpos_iff_eq_zero.mp ((hμ₀_le (frontier (V k))).trans_eq (hV_str k).2.2)
    exact measure_union_null h0_U (measure_iUnion_null h0_Vk)
  have hae_Fall : ∀ᵐ ε ∂(volume.restrict (Ioi (0 : ℝ))), μ₀Ac ε F_all = 0 :=
    (lintegral_eq_zero_iff (hμ₀Ac_lint F_all hFall_m).1).mp <|
      nonpos_iff_eq_zero.mp <| ((hμ₀Ac_lint F_all hFall_m).2).trans
        ((measure_mono inter_subset_right).trans_eq hμ₀_Fall)
  filter_upwards [(exists_ae_collarWeakStarLimit_parallelSet isOpen_univ
    (isMeasureConcentratedOn_univ μ) hQ).choose_spec.2, hae_Q₀, hae_Fall,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (hE_count.measure_zero volume)),
    self_mem_ae_restrict measurableSet_Ioi] with ε hQ_μ ⟨hQ_weak₀, hQ_gl₀⟩ hFall_ε hnotE
      (hε_pos : 0 < ε)
  let P := parallelSet Q ε
  have hP_open : IsOpen P := isOpen_parallelSet hQ ε
  have hP_gl_Ω : P ∈ globalStrongAdaptedOpenClass Ω μ := by
    have h1 : P ∈ globalStrongAdaptedOpenClass univ μ := hQ_μ.2.2.2.2.1
    rw [mem_globalStrongAdaptedOpenClass] at h1 ⊢
    rwa [Measure.restrict_univ, ← hμ_res_eq] at h1
  have hPU_ext : P ∩ U ∈ extendedAdaptedOpenClass Ω μ := by
    rw [inter_comm]; exact inter_mem_extendedAdaptedOpenClass hU hP_gl_Ω
  refine ⟨hPU_ext, ?_⟩
  have hνU_frP : νU (frontier P) = 0 := by_contra fun hne ↦ hnotE (Or.inl ⟨hε_pos, hne⟩)
  have hνVc_frP (k : ℕ) : νVc k (frontier P) = 0 :=
    by_contra fun hne ↦ hnotE (Or.inr (mem_iUnion.mpr ⟨k, hε_pos, hne⟩))
  let W : ℕ → Set (Euc (Fin n)) := fun k ↦ U \ closure (V k)
  let A : ℕ → Set (Euc (Fin n)) := fun k ↦ P ∩ W k
  have hW_ext (k : ℕ) : W k ∈ extendedAdaptedOpenClass Ω μ :=
    inter_mem_extendedAdaptedOpenClass hU (hV_str k).2.1
  have hA_ext (k : ℕ) : A k ∈ extendedAdaptedOpenClass Ω μ := by
    rw [show A k = W k ∩ P from inter_comm P (W k)]
    exact inter_mem_extendedAdaptedOpenClass (hW_ext k) hP_gl_Ω
  have hB_vanish (k : ℕ) :
      ℱ (A k) (frontier (A k) ∩ frontier P ∩ frontier (W k)) = 0 := by
    let B_k := frontier (A k) ∩ frontier P ∩ frontier (W k)
    have hBk_m : MeasurableSet B_k :=
      (isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet).inter
        isClosed_frontier.measurableSet
    let r_m : ℕ → ℝ := fun m ↦ δ₀ (φ_k k m)
    have hr_pos (m : ℕ) : 0 < r_m m := (hδ₀_props (φ_k k m)).1
    have hr_lim : Tendsto r_m atTop (𝓝 0) := hδ₀_lim.comp (hφ_mono k).tendsto_atTop
    have hr_weakU : TendstoWeakStarOn univ atTop
        (fun m ↦ collarScaledMeasure univ μ₀ U (r_m m)) νU :=
      hδ₀_weakU.comp_tendsto (hφ_mono k).tendsto_atTop
    have hr_weakP : TendstoWeakStarOn univ atTop
        (fun m ↦ collarScaledMeasure univ μ₀ P (r_m m)) (μ₀Ac ε) := hQ_weak₀.comp_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim
        (Eventually.of_forall fun m ↦ mem_Ioi.mpr (hr_pos m)))
    have hM₀_bdd (m : ℕ) : collarScaledMeasure univ μ₀ U (r_m m) univ ≤ M₀ :=
      (hδ₀_props (φ_k k m)).2.2.2
    obtain ⟨M₁, hM₁_lt, hM₁_bdd⟩ := exists_bdd_collarScaledMeasure_univ_of_globalStrongAdapted
      (hVc_gl₀ k) hr_pos hr_lim
    obtain ⟨M₂, hM₂_lt, hM₂_bdd⟩ := exists_bdd_collarScaledMeasure_univ_of_globalStrongAdapted
      hQ_gl₀ (fun m ↦ mul_pos two_pos (hr_pos m)) (by simpa using hr_lim.const_mul (2 : ℝ))
    let U_tri : Fin 3 → Set (Euc (Fin n)) := ![U, (closure (V k))ᶜ, P]
    have hU_tri_open (i : Fin 3) : IsOpen (U_tri i) := by
      fin_cases i
      · exact hU_open
      · exact isClosed_closure.isOpen_compl
      · exact hP_open
    have hA_eq_biInter : A k = ⋂ i ∈ (Finset.univ : Finset (Fin 3)), U_tri i := by
      ext x
      simp only [A, W, Set.mem_sdiff, mem_inter_iff, mem_iInter, Finset.mem_univ, forall_true_left]
      exact ⟨fun ⟨hxP, hxU, hxnV⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 2, h 0, h 1⟩⟩
    have hA_bdd (m : ℕ) : collarScaledMeasure univ μ₀ (A k) (r_m m) univ ≤
        M₀ + M₁ + ENNReal.ofReal 2 * M₂ := by
      have hrm : 0 < r_m m := hr_pos m
      have hsub_inter : A k \ closure (parallelSet (A k) (r_m m)) ⊆
          (U \ closure (parallelSet U (r_m m))) ∪ frontier (parallelSet U (r_m m)) ∪
          (((closure (V k))ᶜ \ closure (parallelSet (closure (V k))ᶜ (r_m m))) ∪
            frontier (parallelSet (closure (V k))ᶜ (r_m m))) ∪
          (P \ closure (parallelSet P (2 * r_m m))) := by
        intro x ⟨hxA, hxncl⟩
        have hlt_inf : Metric.infEDist x (frontier (A k)) ≤ ENNReal.ofReal (r_m m) := by
          by_contra! hgt
          exact hxncl (subset_closure (by rw [parallelSet_of_pos (A k) hrm]; exact ⟨hxA, hgt⟩))
        rw [infEDist_frontier_eq_infEDist_compl (hP_open.inter (hU_open.sdiff isClosed_closure))
            hxA] at hlt_inf
        have hcomp_eq : (A k)ᶜ = Uᶜ ∪ closure (V k) ∪ Pᶜ := by
          ext y; simp [A, W, Set.sdiff_eq]; tauto
        rw [hcomp_eq, Metric.infEDist_union, Metric.infEDist_union, min_le_iff, min_le_iff]
          at hlt_inf
        rcases hlt_inf with (hdU | hdV) | hdP
        · rw [← infEDist_frontier_eq_infEDist_compl hU_open hxA.2.1] at hdU
          by_cases hxcl : x ∈ closure (parallelSet U (r_m m))
          · exact Or.inl (Or.inl (Or.inr ⟨hxcl, fun hxi ↦ by
              rw [(isOpen_parallelSet hU_open _).interior_eq, parallelSet_of_pos U hrm] at hxi
              exact not_lt_of_ge hdU hxi.2⟩))
          · exact Or.inl (Or.inl (Or.inl ⟨hxA.2.1, hxcl⟩))
        · have hxVc : x ∈ (closure (V k))ᶜ := hxA.2.2
          rw [← compl_compl (closure (V k)),
            ← infEDist_frontier_eq_infEDist_compl isClosed_closure.isOpen_compl hxVc] at hdV
          by_cases hxcl : x ∈ closure (parallelSet (closure (V k))ᶜ (r_m m))
          · exact Or.inl (Or.inr (Or.inr ⟨hxcl, fun hxi ↦ by
              rw [(isOpen_parallelSet isClosed_closure.isOpen_compl _).interior_eq,
                parallelSet_of_pos _ hrm] at hxi
              exact not_lt_of_ge hdV hxi.2⟩))
          · exact Or.inl (Or.inr (Or.inl ⟨hxVc, hxcl⟩))
        · right
          rw [← infEDist_frontier_eq_infEDist_compl hP_open hxA.1] at hdP
          exact setOf_infEDist_lt_subset_sdiff_closure_parallelSet P (mul_pos two_pos hrm)
            ⟨hxA.1, hdP.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos two_pos hrm)).mpr
              (by linarith))⟩
      have hnull_frU : (μ₀.restrict univ) (frontier (parallelSet U (r_m m))) = 0 := by
        rw [Measure.restrict_univ]; exact (hδ₀_props (φ_k k m)).2.2.1
      have hnull_frVc :
          (μ₀.restrict univ) (frontier (parallelSet (closure (V k))ᶜ (r_m m))) = 0 := by
        rw [Measure.restrict_univ]
        by_contra hne
        exact (hδ₀_props (φ_k k m)).2.1 (mem_iUnion.mpr ⟨k, hrm, hne⟩)
      rw [collarScaledMeasure_univ univ μ₀ (hP_open.inter (hU_open.sdiff isClosed_closure))]
      have hmeas_le : (μ₀.restrict univ) (A k \ closure (parallelSet (A k) (r_m m))) ≤
          (μ₀.restrict univ) (U \ closure (parallelSet U (r_m m))) +
          (μ₀.restrict univ) ((closure (V k))ᶜ \ closure (parallelSet (closure (V k))ᶜ (r_m m))) +
          (μ₀.restrict univ) (P \ closure (parallelSet P (2 * r_m m))) := by
        refine (measure_mono hsub_inter).trans ((measure_union_le _ _).trans
          (add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) le_rfl))
        · exact (measure_union_le _ _).trans_eq (by rw [hnull_frU, add_zero])
        · exact (measure_union_le _ _).trans_eq (by rw [hnull_frVc, add_zero])
      calc ENNReal.ofReal (r_m m)⁻¹ * (μ₀.restrict univ) (A k \ closure (parallelSet (A k) (r_m m)))
          ≤ ENNReal.ofReal (r_m m)⁻¹ * (μ₀.restrict univ) (U \ closure (parallelSet U (r_m m))) +
            ENNReal.ofReal (r_m m)⁻¹ *
              (μ₀.restrict univ)
                ((closure (V k))ᶜ \ closure (parallelSet (closure (V k))ᶜ (r_m m))) +
            ENNReal.ofReal 2 * (ENNReal.ofReal (2 * r_m m)⁻¹ *
              (μ₀.restrict univ) (P \ closure (parallelSet P (2 * r_m m)))) := by
            have h2 : ENNReal.ofReal (r_m m)⁻¹ =
                ENNReal.ofReal 2 * ENNReal.ofReal (2 * r_m m)⁻¹ := by
              rw [← ENNReal.ofReal_mul zero_le_two, mul_inv,
                ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
            refine (mul_le_mul_right hmeas_le _).trans_eq ?_
            rw [mul_add, mul_add]; congr 1; rw [h2, mul_assoc]
        _ ≤ M₀ + M₁ + ENNReal.ofReal 2 * M₂ := by
            rw [← collarScaledMeasure_univ univ μ₀ hU_open,
              ← collarScaledMeasure_univ univ μ₀ isClosed_closure.isOpen_compl,
              ← collarScaledMeasure_univ univ μ₀ hP_open]
            exact add_le_add (add_le_add (hM₀_bdd m) (hM₁_bdd m))
              (mul_le_mul_right (hM₂_bdd m) _)
    have hM_sum_lt : M₀ + M₁ + ENNReal.ofReal 2 * M₂ < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hM₀_lt, hM₁_lt⟩,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM₂_lt⟩
    obtain ⟨ψ, νA, hψ_mono, _, _, hweak_A⟩ := exists_subseq_tendstoWeakStarOn univ
      (fun m ↦ collarScaledMeasure univ μ₀ (A k) (r_m m)) hM_sum_lt hA_bdd
    let _ := hweak_A.isFiniteMeasure
    let ν_tri : Fin 3 → Measure (Euc (Fin n)) := ![νU, νVc k, μ₀Ac ε]
    have hle_sum := collarWeakStarLimit_biInter_le_sum isOpen_univ
      (s := (Finset.univ : Finset (Fin 3))) Finset.univ_nonempty
      (fun i _ ↦ hU_tri_open i) ν_tri (ε := fun l ↦ r_m (ψ l))
      (fun l ↦ hr_pos (ψ l)) (hr_lim.comp hψ_mono.tendsto_atTop)
      (hA_eq_biInter ▸ hweak_A)
      (fun i _ ↦ by
        fin_cases i
        · exact hr_weakU.comp_tendsto hψ_mono.tendsto_atTop
        · exact (hweak_Vc k).comp_tendsto hψ_mono.tendsto_atTop
        · exact hr_weakP.comp_tendsto hψ_mono.tendsto_atTop)
      (fun i _ ↦ by
        fin_cases i
        · exact Or.inl fun l ↦ by rw [univ_inter]; exact (hδ₀_props (φ_k k (ψ l))).2.2.1
        · exact Or.inl fun l ↦ by
            rw [univ_inter]; by_contra hne
            exact (hδ₀_props (φ_k k (ψ l))).2.1 (mem_iUnion.mpr ⟨k, hr_pos (ψ l), hne⟩)
        · exact Or.inr hQ_weak₀)
      B_k
    have hsum_zero : ∑ i : Fin 3,
        ν_tri i (B_k ∩ frontier (U_tri i) ∩ ⋂ j ∈ Finset.univ.erase i, closure (U_tri j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      fin_cases i
      · exact measure_mono_null
          ((inter_subset_left.trans inter_subset_left).trans
            (inter_subset_left.trans inter_subset_right)) hνU_frP
      · exact measure_mono_null
          ((inter_subset_left.trans inter_subset_left).trans
            (inter_subset_left.trans inter_subset_right)) (hνVc_frP k)
      · have hfrW_sub := (frontier_annular_inter_partition_ext hP_open hU_open (hV_open k).1
          (hV_open k).2 (hV_sub k)).2.2.2.2.2.2.2
        have hsub_Fall : B_k ⊆ F_all := fun x ⟨_, hxW⟩ ↦
          (hfrW_sub hxW).imp id fun hVk ↦ mem_iUnion.mpr ⟨k, hVk⟩
        exact measure_mono_null ((inter_subset_left.trans inter_subset_left).trans hsub_Fall)
          hFall_ε
    have hνA_Bk : νA B_k = 0 := nonpos_iff_eq_zero.mp (hle_sum.trans_eq hsum_zero)
    have hνA_col_μ : IsCollarWeakStarLimit univ μ (A k) νA := by
      refine isCollarWeakStarLimit_iff.mpr ⟨fun l ↦ r_m (ψ l), fun l ↦ hr_pos (ψ l),
        hr_lim.comp hψ_mono.tendsto_atTop, ?_⟩
      have heq_col (l : ℕ) :
          collarScaledMeasure univ μ (A k) (r_m (ψ l)) =
            collarScaledMeasure univ μ₀ (A k) (r_m (ψ l)) := by
        rw [collarScaledMeasure_def, collarScaledMeasure_def]; congr 1
        have hmA : MeasurableSet (univ ∩ (A k \ closure (parallelSet (A k) (r_m (ψ l))))) :=
          (isOpen_univ.inter ((hP_open.inter (hU_open.sdiff isClosed_closure)).sdiff
            isClosed_closure)).measurableSet
        ext B hB
        rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
          Measure.restrict_apply (hB.inter hmA)]
        congr 1; ext x; simp only [mem_inter_iff, Set.mem_sdiff]
        exact ⟨fun ⟨hxB, hx1, hxAk, hxncl⟩ ↦ ⟨⟨hxB, hx1, hxAk, hxncl⟩, hUΩ hxAk.2.1,
            fun hfr ↦ (hU_open.frontier_eq ▸ hfr).2 hxAk.2.1⟩,
          fun ⟨h, _⟩ ↦ h⟩
      simpa only [heq_col] using hweak_A
    have habs := hℱ.abs_le_collarWeakStarLimit (hA_ext k) hνA_col_μ hBk_m
      (inter_subset_left.trans inter_subset_left)
    rw [Measure.real_def, hνA_Bk, ENNReal.toReal_zero] at habs
    exact abs_nonpos_iff.mp habs
  have hsplit_k (k : ℕ) : σ (A k) =
      ℱ U (P ∩ frontier U) - ℱ (V k) (P ∩ frontier (V k)) +
        extendedDomainCauchyFluxMeasure Ω ℱ (P ∩ U) (frontier P ∩ W k) := by
    obtain ⟨hsub1, hsub2, hsub3, hpart, hd12, hd12_3, hd123_4, -⟩ :=
      frontier_annular_inter_partition_ext hP_open hU_open (hV_open k).1 (hV_open k).2 (hV_sub k)
    have hm1 : MeasurableSet (P ∩ frontier U) :=
      hP_open.measurableSet.inter isClosed_frontier.measurableSet
    have hm2 : MeasurableSet (P ∩ frontier (V k)) :=
      hP_open.measurableSet.inter isClosed_frontier.measurableSet
    have hm3 : MeasurableSet (frontier P ∩ W k) :=
      isClosed_frontier.measurableSet.inter (hU_open.sdiff isClosed_closure).measurableSet
    have hm4 : MeasurableSet (frontier (A k) ∩ frontier P ∩ frontier (W k)) :=
      (isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet).inter
        isClosed_frontier.measurableSet
    have hbal := hℱ.balance (U := A k) (hP_open.inter (hU_open.sdiff isClosed_closure))
      (inter_subset_right.trans (sdiff_subset.trans hUΩ))
    rw [hpart,
      hℱ.additive (hA_ext k) ((hm1.union hm2).union hm3) hm4
        (union_subset (union_subset hsub1 hsub2) hsub3)
        (inter_subset_left.trans inter_subset_left) hd123_4,
      hℱ.additive (hA_ext k) (hm1.union hm2) hm3 (union_subset hsub1 hsub2) hsub3 hd12_3,
      hℱ.additive (hA_ext k) hm1 hm2 hsub1 hsub2 hd12, hB_vanish k, add_zero] at hbal
    have hI1 : ℱ (A k) (P ∩ frontier U) = ℱ U (P ∩ frontier U) := by
      let O₁ := P ∩ (closure (V k))ᶜ
      have hloc := hℱ.localize (A := O₁) (hA_ext k) hU (hP_open.inter isClosed_closure.isOpen_compl)
        (by ext x; dsimp only [O₁]; simp [A, W, Set.sdiff_eq]; tauto)
      have hL : O₁ ∩ frontier (A k) = P ∩ frontier U := by
        refine Subset.antisymm (fun x ⟨⟨hxP, hxnV⟩, hxfr⟩ ↦ ?_)
          (fun x ⟨hxP, hxU⟩ ↦ ⟨⟨hxP, fun hxV ↦ (hU_open.frontier_eq ▸ hxU).2 (hV_sub k hxV)⟩,
            hsub1 ⟨hxP, hxU⟩⟩)
        rw [hpart] at hxfr
        rcases hxfr with ((h1 | h2) | h3) | h4
        · exact h1
        · exact False.elim (hxnV (frontier_subset_closure h2.2))
        · exact False.elim ((hP_open.frontier_eq ▸ h3.1).2 hxP)
        · exact False.elim ((hP_open.frontier_eq ▸ h4.1.2).2 hxP)
      have hR : O₁ ∩ frontier U = P ∩ frontier U := by
        ext x; simp only [O₁, mem_inter_iff, mem_compl_iff]
        exact ⟨fun ⟨⟨hxP, _⟩, hxU⟩ ↦ ⟨hxP, hxU⟩,
          fun ⟨hxP, hxU⟩ ↦ ⟨⟨hxP, fun hxV ↦ (hU_open.frontier_eq ▸ hxU).2 (hV_sub k hxV)⟩, hxU⟩⟩
      rwa [hL, hR] at hloc
    have hI2 : ℱ (A k) (P ∩ frontier (V k)) = -ℱ (V k) (P ∩ frontier (V k)) := by
      let O₂ := P ∩ U
      have hloc := hℱ.localize (A := O₂) (hA_ext k) (hW_ext k) (hP_open.inter hU_open)
        (by ext x; dsimp only [O₂]; simp [A, W, Set.sdiff_eq]; tauto)
      have hL : O₂ ∩ frontier (A k) = P ∩ frontier (V k) := by
        refine Subset.antisymm (fun x ⟨⟨hxP, hxU⟩, hxfr⟩ ↦ ?_)
          (fun x ⟨hxP, hxV⟩ ↦ ⟨⟨hxP, hV_sub k (frontier_subset_closure hxV)⟩, hsub2 ⟨hxP, hxV⟩⟩)
        rw [hpart] at hxfr
        rcases hxfr with ((h1 | h2) | h3) | h4
        · exact False.elim ((hU_open.frontier_eq ▸ h1.2).2 hxU)
        · exact h2
        · exact False.elim ((hP_open.frontier_eq ▸ h3.1).2 hxP)
        · exact False.elim ((hP_open.frontier_eq ▸ h4.1.2).2 hxP)
      have hR : O₂ ∩ frontier (W k) = P ∩ frontier (V k) := by
        refine Subset.antisymm (fun x ⟨⟨hxP, hxU⟩, hxfrW⟩ ↦ ?_) (fun x ⟨hxP, hxfrV⟩ ↦ ?_)
        · rcases (frontier_annular_inter_partition_ext hP_open hU_open (hV_open k).1
            (hV_open k).2 (hV_sub k)).2.2.2.2.2.2.2 hxfrW with h1 | h2
          · exact False.elim ((hU_open.frontier_eq ▸ h1).2 hxU)
          · exact ⟨hxP, h2⟩
        · refine ⟨⟨hxP, hV_sub k (frontier_subset_closure hxfrV)⟩, ?_⟩
          have hxV_cl : x ∈ closure (V k) := ((hV_open k).1.frontier_eq ▸ hxfrV).1
          have hxnV : x ∉ V k := ((hV_open k).1.frontier_eq ▸ hxfrV).2
          rw [(hU_open.sdiff isClosed_closure).frontier_eq]
          refine ⟨?_, fun hxW ↦ hxW.2 hxV_cl⟩
          have hx_clVc : x ∈ closure ((closure (V k))ᶜ) := by
            rw [closure_compl, (hV_open k).2]; exact hxnV
          exact mem_closure_iff.mpr fun N hN hxN ↦
            let ⟨z, hzNU, hzVc⟩ := mem_closure_iff.mp hx_clVc (N ∩ U) (hN.inter hU_open)
              ⟨hxN, hV_sub k hxV_cl⟩
            ⟨z, hzNU.1, hzNU.2, hzVc⟩
      rw [hL, hR] at hloc
      have hVk_cc : IsCompactlyContained (V k) Ω := (mem_strongAdaptedOpenClass.mp (hV_str k).1).2.1
      obtain ⟨δ_ex₀, hδ_ex₀, hsub_ex₀⟩ := exists_pos_isCompactlyContained_exhaustionDomain hΩ hVk_cc
      obtain ⟨δ_ex, ⟨hδ_ex_pos, hδ_ex_lt⟩, hE_ex_str, -⟩ := exists_mem_Ioo_of_ae_Ioi
        (ae_exhaustionDomain_mem_strongAdaptedOpenClass hΩ hℱ.isMeasureConcentratedOn_mu)
        le_rfl hδ_ex₀
      have hVk_E : IsCompactlyContained (V k) (exhaustionDomain Ω δ_ex) :=
        hsub_ex₀ δ_ex hδ_ex_pos hδ_ex_lt.le
      let W_ex := exhaustionDomain Ω δ_ex \ closure (V k)
      have hW_ex_ad : W_ex ∈ adaptedOpenClass Ω μ := by
        rw [show W_ex = (closure (V k))ᶜ ∩ exhaustionDomain Ω δ_ex by
            ext y; simp [W_ex, Set.sdiff_eq]; tauto, mem_adaptedOpenClass_iff_global]
        exact ⟨(isCompactlyContained_exhaustionDomain hΩ hδ_ex_pos).mono_left inter_subset_right,
          inter_mem_globalAdaptedOpenClass
            (globalStrongAdaptedOpenClass_subset_globalAdaptedOpenClass Ω μ (hV_str k).2.1)
            (mem_strongAdaptedOpenClass_iff_global.mp hE_ex_str).2⟩
      let O_UE := U ∩ exhaustionDomain Ω δ_ex
      have hO_UE : IsOpen O_UE := hU_open.inter (isOpen_exhaustionDomain hΩ δ_ex)
      have hres_UE : (extendedDomainCauchyFluxMeasure Ω ℱ (W k)).restrict O_UE =
          (extendedDomainCauchyFluxMeasure Ω ℱ W_ex).restrict O_UE :=
        extendedDomainCauchyFluxMeasure_restrict_open_eq hℱ (hW_ext k)
          (adaptedOpenClass_subset_extendedAdaptedOpenClass Ω μ hW_ex_ad) hO_UE
          (by ext y; simp [O_UE, W, W_ex, Set.sdiff_eq]; tauto)
      have hcomp_eq := (complementCauchyFluxMeasure_eq_restrict hℱ_cf hVk_cc
        (globalStrongAdaptedOpenClass_subset_globalAdaptedOpenClass Ω μ (hV_str k).2.1)
        hδ_ex_pos hVk_E hE_ex_str).2
      have hS2_sub_UE : P ∩ frontier (V k) ⊆ O_UE := fun y ⟨_, hyfr⟩ ↦
        ⟨hV_sub k (frontier_subset_closure hyfr),
          hVk_E.closure_subset (frontier_subset_closure hyfr)⟩
      have hS2_sub_W : P ∩ frontier (V k) ⊆ frontier (W k) := by rw [← hR]; exact inter_subset_right
      have heval_W : ℱ (W k) (P ∩ frontier (V k)) =
          complementCauchyFluxMeasure Ω ℱ (V k) (P ∩ frontier (V k)) := by
        rw [← extendedDomainCauchyFluxMeasure_apply hℱ (hW_ext k) hm2 hS2_sub_W,
          ← VectorMeasure.restrict_eq_self _ hO_UE.measurableSet hm2 hS2_sub_UE, hres_UE,
          VectorMeasure.restrict_eq_self _ hO_UE.measurableSet hm2 hS2_sub_UE,
          extendedDomainCauchyFluxMeasure_eq_cauchyFluxMeasure, hcomp_eq,
          VectorMeasure.restrict_eq_self _ isClosed_frontier.measurableSet hm2 inter_subset_right]
      have hVk_ad : V k ∈ adaptedOpenClass Ω μ :=
        strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ (hV_str k).1
      rw [hloc, heval_W, ← neg_inj, neg_neg, ← Pi.neg_apply, ← FunLike.coe_neg, ← hV_neg k,
        cauchyFluxMeasure_apply hℱ_cf hVk_ad hm2 inter_subset_right]
    have hI3 : ℱ (A k) (frontier P ∩ W k) =
        extendedDomainCauchyFluxMeasure Ω ℱ (P ∩ U) (frontier P ∩ W k) := by
      have hW_open : IsOpen (W k) := hU_open.sdiff isClosed_closure
      have hloc := hℱ.localize (hA_ext k) hPU_ext hW_open
        (by ext x; simp only [A, W, mem_inter_iff, Set.mem_sdiff]; tauto)
      have hL : W k ∩ frontier (A k) = frontier P ∩ W k := by
        refine Subset.antisymm (fun x ⟨hxW, hxfr⟩ ↦ ?_)
          (fun x ⟨hxfrP, hxW⟩ ↦ ⟨hxW, hsub3 ⟨hxfrP, hxW⟩⟩)
        rw [hpart] at hxfr
        rcases hxfr with ((h1 | h2) | h3) | h4
        · exact False.elim ((hU_open.frontier_eq ▸ h1.2).2 hxW.1)
        · exact False.elim (hxW.2 (frontier_subset_closure h2.2))
        · exact h3
        · exact False.elim ((hW_open.frontier_eq ▸ h4.2).2 hxW)
      have hR : W k ∩ frontier (P ∩ U) = frontier P ∩ W k := by
        refine Subset.antisymm (fun x ⟨hxW, hxfr⟩ ↦ ?_) (fun x ⟨hxfrP, hxW⟩ ↦ ⟨hxW, ?_⟩)
        · obtain ⟨hxcl, hxnPU⟩ := (hP_open.inter hU_open).frontier_eq ▸ hxfr
          have hxnP : x ∉ P := fun hxP ↦ hxnPU ⟨hxP, hxW.1⟩
          exact ⟨by rw [hP_open.frontier_eq]; exact ⟨closure_mono inter_subset_left hxcl, hxnP⟩,
            hxW⟩
        · obtain ⟨hxclP, hxnP⟩ := hP_open.frontier_eq ▸ hxfrP
          rw [(hP_open.inter hU_open).frontier_eq]
          refine ⟨mem_closure_iff.mpr fun N hN hxN ↦ ?_, fun hxPU ↦ hxnP hxPU.1⟩
          obtain ⟨z, hzNU, hzP⟩ := mem_closure_iff.mp hxclP (N ∩ U) (hN.inter hU_open) ⟨hxN, hxW.1⟩
          exact ⟨z, hzNU.1, hzP, hzNU.2⟩
      have hsub_PU : frontier P ∩ W k ⊆ frontier (P ∩ U) := by rw [← hR]; exact inter_subset_right
      rw [hL, hR] at hloc
      rw [hloc, extendedDomainCauchyFluxMeasure_apply hℱ hPU_ext hm3 hsub_PU]
    rw [hI1, hI2, hI3] at hbal
    linarith
  have hclV_mono : Monotone fun k ↦ closure (V k) := fun i j hij ↦ by
    induction hij with
    | refl => exact subset_rfl
    | step _ ih => exact ih.trans ((hV_mono _).trans subset_closure)
  have hW_anti : Antitone W := fun i j hij ↦ sdiff_subset_sdiff subset_rfl (hclV_mono hij)
  have hW_inter : (⋂ k, W k) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have hxU : x ∈ U := (mem_iInter.mp hx 0).1
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hV_union ▸ hxU)
    exact (mem_iInter.mp hx k).2 hxk
  have htend_zero (τ : SignM n) {E : ℕ → Set (Euc (Fin n))} (hEm : ∀ k, MeasurableSet (E k))
      (hEa : Antitone E) (hEi : (⋂ k, E k) = ∅) : Tendsto (fun k ↦ τ (E k)) atTop (𝓝 0) := by
    have hv : Tendsto (fun k ↦ (τ.variation (E k)).toReal) atTop (𝓝 0) := by
      have ht := tendsto_measure_iInter_atTop (fun k ↦ (hEm k).nullMeasurableSet) hEa
        ⟨0, measure_ne_top τ.variation (E 0)⟩
      rw [hEi, measure_empty] at ht
      exact ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hv
    rw [sub_zero, Real.norm_eq_abs]
    have htr := ENNReal.toReal_mono (measure_ne_top τ.variation (E k))
      (τ.eNorm_measure_le_variation (E k))
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at htr
  have htend_σ : Tendsto (fun k ↦ σ (A k)) atTop (𝓝 0) :=
    htend_zero σ (fun k ↦ (hP_open.inter (hU_open.sdiff isClosed_closure)).measurableSet)
      (fun i j hij ↦ inter_subset_inter_right P (hW_anti hij))
      (by rw [← inter_iInter, hW_inter, inter_empty])
  have htend_I3 : Tendsto (fun k ↦
      extendedDomainCauchyFluxMeasure Ω ℱ (P ∩ U) (frontier P ∩ W k)) atTop (𝓝 0) :=
    htend_zero (extendedDomainCauchyFluxMeasure Ω ℱ (P ∩ U))
      (fun k ↦ isClosed_frontier.measurableSet.inter (hU_open.sdiff isClosed_closure).measurableSet)
      (fun i j hij ↦ inter_subset_inter_right (frontier P) (hW_anti hij))
      (by rw [← inter_iInter, hW_inter, inter_empty])
  have heq_fn : (fun k ↦ ℱ (V k) (P ∩ frontier (V k))) = fun k ↦
      ℱ U (P ∩ frontier U) + extendedDomainCauchyFluxMeasure Ω ℱ (P ∩ U) (frontier P ∩ W k) -
        σ (A k) :=
    funext fun k ↦ by linarith [hsplit_k k]
  rw [heq_fn]
  simpa using (tendsto_const_nhds.add htend_I3).sub htend_σ

/-- **Extended local recovery (measure form of Eq. 10.11, `\label{eq:extended_localrecovery}`)**:
for any extended Cauchy flux $\mathcal{F}$ and $U \in \overline{\mathcal{O}}_\mu$, the frontier
measure $\mathcal{F}_U$ is the extended normal-trace measure $(\mathbf{F} \cdot \nu)_{\partial U}$
of $\mathbf{F} = \mathrm{constructedFluxField}\,\Omega\,\sigma\,\mu\,\mathcal{F}$. -/
theorem extendedDomainCauchyFluxMeasure_eq_extendedNormalTraceMeasure {Ω U : Set (Euc (Fin n))}
    {σ : SignM n} {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsExtendedCauchyFlux Ω σ μ ℱ) (hU : U ∈ extendedAdaptedOpenClass Ω μ) :
    HasExtendedNormalTraceMeasure ⟨Ω, hℱ.isOpen_domain⟩ (constructedFluxField Ω σ μ ℱ) U
      (extendedDomainCauchyFluxMeasure Ω ℱ U) := by
  let _ := hℱ.isFiniteMeasure_mu
  have hΩ := hℱ.isOpen_domain
  have hℱ_cf := hℱ.isCauchyFlux
  let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hΩ⟩
  let F := constructedFluxField Ω σ μ ℱ
  have hF : IsExtendedDivMeasure Ω F := isExtendedDivMeasure_constructedFluxField hℱ_cf
  let ℱ_F := extendedNormalTraceCauchyFlux Ω₀ F
  have hℱ_F : IsExtendedCauchyFlux Ω σ (domScale n • μ) ℱ_F := by
    have h1 := isExtendedCauchyFlux_extendedNormalTraceCauchyFlux Ω₀ hF
      (isMeasureConcentratedOn_domScale_smul n hℱ.isMeasureConcentratedOn_mu)
      (variation_constructedFluxField_le_domScale hℱ_cf)
    change IsExtendedCauchyFlux Ω (-divMeasure Ω (constructedFluxField Ω σ μ ℱ))
      (domScale n • μ) ℱ_F at h1
    rwa [neg_divMeasure_constructedFluxField hℱ_cf] at h1
  have hU_ext' : U ∈ extendedAdaptedOpenClass Ω (domScale n • μ) := by
    rwa [extendedAdaptedOpenClass_smul Ω (domScale_ne_zero n) (domScale_ne_top n) μ]
  obtain ⟨ν_U, hν_U, -⟩ :=
    existsUnique_hasExtendedNormalTraceMeasure_of_mem_extendedAdaptedOpenClass Ω₀ hF
      (variation_constructedFluxField_le_domScale hℱ_cf) hU_ext'
  have hℱF_eq_νU : extendedDomainCauchyFluxMeasure Ω ℱ_F U = ν_U :=
    extendedDomainCauchyFluxMeasure_extendedNormalTraceCauchyFlux Ω₀ hF
      (isMeasureConcentratedOn_domScale_smul n hℱ.isMeasureConcentratedOn_mu)
      (variation_constructedFluxField_le_domScale hℱ_cf) hU_ext' hν_U
  suffices hmeas_eq : extendedDomainCauchyFluxMeasure Ω ℱ U =
      extendedDomainCauchyFluxMeasure Ω ℱ_F U by
    rwa [hmeas_eq, hℱF_eq_νU]
  obtain ⟨hU_open, hUΩ, _⟩ := mem_extendedAdaptedOpenClass.mp hU
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hfr_emp : frontier U = ∅ := by
      by_cases hne : U.Nonempty
      · obtain ⟨x, hx⟩ := hne
        have huniv : U = univ := eq_univ_of_forall fun y ↦ by rw [Subsingleton.elim y x]; exact hx
        simp [huniv]
      · rw [not_nonempty_iff_eq_empty.mp hne]; simp
    have hzero (τ : SignM 0) (hτ : IsConcentratedOn τ (frontier U)) : τ = 0 := by
      ext B hB
      exact (VectorMeasure.variation_apply_eq_zero MeasurableSet.empty.compl).mp
        (hfr_emp ▸ isConcentratedOn_iff.mp hτ) B (by simp) hB
    rw [hzero _ (isConcentratedOn_extendedDomainCauchyFluxMeasure Ω ℱ U),
      hzero _ (isConcentratedOn_extendedDomainCauchyFluxMeasure Ω ℱ_F U)]
  · obtain ⟨x₀, hx₀⟩ := exists_isGoodCubeShift hℱ_cf
    obtain ⟨V, hV_mem, hV_open, _, hV_mono, _, hV_union⟩ :=
      exists_goodCubeUnion_exhaustion_of_subset x₀ hU_open hUΩ
    have hV_sub (k : ℕ) : closure (V k) ⊆ U :=
      (hV_mono k).trans (subset_closure.trans (hV_union ▸ subset_iUnion (fun j ↦ closure (V j)) _))
    have hV_rec (k : ℕ) := goodCubeUnion_recovery hℱ_cf hx₀ (hV_mem k)
    have hV_str_μ (k : ℕ) : V k ∈ strongAdaptedOpenClass Ω μ ∧
        (closure (V k))ᶜ ∈ globalStrongAdaptedOpenClass Ω μ ∧ μ (frontier (V k)) = 0 :=
      ⟨(hV_rec k).1, (hV_rec k).2.1, (hV_rec k).2.2.2.1⟩
    have hV_str_μ' (k : ℕ) : V k ∈ strongAdaptedOpenClass Ω (domScale n • μ) ∧
        (closure (V k))ᶜ ∈ globalStrongAdaptedOpenClass Ω (domScale n • μ) ∧
        (domScale n • μ) (frontier (V k)) = 0 := by
      rw [strongAdaptedOpenClass_smul Ω (domScale_ne_zero n) (domScale_ne_top n) μ,
        globalStrongAdaptedOpenClass_smul Ω (domScale_ne_zero n) (domScale_ne_top n) μ,
        smul_apply, smul_eq_mul, (hV_rec k).2.2.2.1, mul_zero]
      exact ⟨(hV_rec k).1, (hV_rec k).2.1, rfl⟩
    have hV_neg_ℱ (k : ℕ) :
        cauchyFluxMeasure Ω ℱ (V k) = -complementCauchyFluxMeasure Ω ℱ (V k) := by
      obtain ⟨νk, hνk, -⟩ := (hV_rec k).2.2.2.2.1
      have hc := (hV_rec k).2.2.2.2.2 νk hνk
      exact hc.1.trans hc.2.1
    have hℱF_eq_nt (W : Set (Euc (Fin n))) (hW : IsOpen W) (hWΩ : IsCompactlyContained W Ω) :
        cauchyFluxMeasure Ω ℱ_F W = cauchyFluxMeasure Ω (normalTraceCauchyFlux Ω₀ F) W := by
      have hpt : ∀ S, ℱ_F W S = normalTraceCauchyFlux Ω₀ F W S :=
        extendedNormalTraceCauchyFlux_eq_normalTraceCauchyFlux_of_isCompactlyContained Ω₀ hF hW hWΩ
      classical
      rw [cauchyFluxMeasure_def, cauchyFluxMeasure_def]
      simp_rw [hpt]
    have hcomp_eq_nt (k : ℕ) :
        complementCauchyFluxMeasure Ω ℱ_F (V k) = exteriorNormalTraceMeasure Ω₀ F (V k) := by
      have hVk_cc : IsCompactlyContained (V k) Ω := (hV_rec k).2.2.1
      obtain ⟨δ_ex₀, hδ_ex₀, hsub_ex₀⟩ := exists_pos_isCompactlyContained_exhaustionDomain hΩ hVk_cc
      obtain ⟨δ_ex, ⟨hδ_ex_pos, hδ_ex_lt⟩, hE_ex_str, -⟩ := exists_mem_Ioo_of_ae_Ioi
        (ae_exhaustionDomain_mem_strongAdaptedOpenClass hΩ
          (isMeasureConcentratedOn_domScale_smul n hℱ.isMeasureConcentratedOn_mu)) le_rfl hδ_ex₀
      have hVk_E := hsub_ex₀ δ_ex hδ_ex_pos hδ_ex_lt.le
      have hVc_gl' : (closure (V k))ᶜ ∈ globalAdaptedOpenClass Ω (domScale n • μ) :=
        globalStrongAdaptedOpenClass_subset_globalAdaptedOpenClass Ω (domScale n • μ)
          (hV_str_μ' k).2.1
      have h1 := (complementCauchyFluxMeasure_eq_restrict hℱ_F.isCauchyFlux hVk_cc hVc_gl'
        hδ_ex_pos hVk_E hE_ex_str).2
      have h2 := (complementCauchyFluxMeasure_eq_restrict
        (isCauchyFlux_normalTrace_constructedFluxField hℱ_cf) hVk_cc hVc_gl' hδ_ex_pos hVk_E
        hE_ex_str).2
      change complementCauchyFluxMeasure (Ω₀ : Set _) (normalTraceCauchyFlux Ω₀ F) (V k) = _ at h2
      rw [h1, exteriorNormalTraceMeasure_def, h2,
        hℱF_eq_nt _ ((isOpen_exhaustionDomain hΩ δ_ex).sdiff isClosed_closure)
          ((isCompactlyContained_exhaustionDomain hΩ hδ_ex_pos).mono_left sdiff_subset)]
    have hV_neg_F (k : ℕ) :
        cauchyFluxMeasure Ω ℱ_F (V k) = -complementCauchyFluxMeasure Ω ℱ_F (V k) := by
      obtain ⟨νk, hνk, -⟩ := (hV_rec k).2.2.2.2.1
      have hc := (hV_rec k).2.2.2.2.2 νk hνk
      have hVk_ad' : V k ∈ adaptedOpenClass Ω (domScale n • μ) := by
        rw [adaptedOpenClass_smul Ω (domScale_ne_zero n) (domScale_ne_top n) μ]
        exact strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ (hV_rec k).1
      have hnt_Vk : cauchyFluxMeasure Ω (normalTraceCauchyFlux Ω₀ F) (V k) = νk :=
        cauchyFluxMeasure_normalTraceCauchyFlux Ω₀ hF
          (isMeasureConcentratedOn_domScale_smul n hℱ.isMeasureConcentratedOn_mu)
          (variation_constructedFluxField_le_domScale hℱ_cf) hVk_ad' hνk
      rw [hℱF_eq_nt (V k) (hV_open k).1 (hV_rec k).2.2.1, hnt_Vk, hcomp_eq_nt k]
      exact hc.2.1.trans hc.2.2.1
    have hV_eq_flux (k : ℕ) : cauchyFluxMeasure Ω ℱ (V k) = cauchyFluxMeasure Ω ℱ_F (V k) := by
      obtain ⟨νk, hνk, -⟩ := (hV_rec k).2.2.2.2.1
      have hc := (hV_rec k).2.2.2.2.2 νk hνk
      have hVk_ad' : V k ∈ adaptedOpenClass Ω (domScale n • μ) := by
        rw [adaptedOpenClass_smul Ω (domScale_ne_zero n) (domScale_ne_top n) μ]
        exact strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ (hV_rec k).1
      rw [hℱF_eq_nt (V k) (hV_open k).1 (hV_rec k).2.2.1]
      exact hc.1.trans (cauchyFluxMeasure_normalTraceCauchyFlux Ω₀ hF
        (isMeasureConcentratedOn_domScale_smul n hℱ.isMeasureConcentratedOn_mu)
        (variation_constructedFluxField_le_domScale hℱ_cf) hVk_ad' hνk).symm
    let P_rat : Set ((Fin n → ℚ) × (Fin n → ℚ)) := {p | ∀ i, p.1 i < p.2 i}
    have hPrat_count : P_rat.Countable := to_countable P_rat
    have hae_cube (p : (Fin n → ℚ) × (Fin n → ℚ)) (_hp : p ∈ P_rat) :
        ∀ᵐ ε : ℝ ∂(volume.restrict (Ioi 0)),
          extendedDomainCauchyFluxMeasure Ω ℱ U
              (openCube (fun i ↦ (p.1 i : ℝ) + ε) (fun i ↦ (p.2 i : ℝ) - ε)) =
            extendedDomainCauchyFluxMeasure Ω ℱ_F U
              (openCube (fun i ↦ (p.1 i : ℝ) + ε) (fun i ↦ (p.2 i : ℝ) - ε)) := by
      let Qp := openCube (fun i ↦ (p.1 i : ℝ)) (fun i ↦ (p.2 i : ℝ))
      have hae1 := ae_parallelSet_extendedCauchyFlux_tendsto_exhaustion (Q := Qp) hℱ hU
        (isOpen_openCube _ _) hV_open hV_sub hV_mono hV_union hV_str_μ hV_neg_ℱ
      have hae2 := ae_parallelSet_extendedCauchyFlux_tendsto_exhaustion (Q := Qp) hℱ_F hU_ext'
        (isOpen_openCube _ _) hV_open hV_sub hV_mono hV_union hV_str_μ' hV_neg_F
      filter_upwards [hae1, hae2, self_mem_ae_restrict measurableSet_Ioi] with ε h1 h2
        (hε_pos : 0 < ε)
      have heq_seq (k : ℕ) :
          ℱ (V k) (parallelSet Qp ε ∩ frontier (V k)) =
            ℱ_F (V k) (parallelSet Qp ε ∩ frontier (V k)) := by
        have hVk_ad := strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ (hV_rec k).1
        have hVk_ad' : V k ∈ adaptedOpenClass Ω (domScale n • μ) := by
          rwa [adaptedOpenClass_smul Ω (domScale_ne_zero n) (domScale_ne_top n) μ]
        have hm_par : MeasurableSet (parallelSet Qp ε) :=
          (isOpen_parallelSet (isOpen_openCube _ _) ε).measurableSet
        rw [← cauchyFluxMeasure_apply_eq_inter_frontier hℱ_cf hVk_ad hm_par,
          ← cauchyFluxMeasure_apply_eq_inter_frontier hℱ_F.isCauchyFlux hVk_ad' hm_par,
          hV_eq_flux k]
      have hlim_eq := tendsto_nhds_unique h1.2 (h2.2.congr fun k ↦ (heq_seq k).symm)
      have hm_sh : MeasurableSet (openCube (fun i ↦ (p.1 i : ℝ) + ε) (fun i ↦ (p.2 i : ℝ) - ε)) :=
        measurableSet_openCube _ _
      rw [extendedDomainCauchyFluxMeasure_apply_eq_inter_frontier hℱ hU hm_sh,
        extendedDomainCauchyFluxMeasure_apply_eq_inter_frontier hℱ_F hU_ext' hm_sh,
        ← parallelSet_openCube_eq hn _ _ hε_pos, hlim_eq]
    obtain ⟨ε, ⟨hε_pos, _⟩, hε_all⟩ := exists_mem_Ioo_of_ae_Ioi
      ((ae_ball_iff hPrat_count).mpr hae_cube) le_rfl one_pos
    let Qsh := fun p : (Fin n → ℚ) × (Fin n → ℚ) ↦
      openCube (fun i ↦ (p.1 i : ℝ) + ε) (fun i ↦ (p.2 i : ℝ) - ε)
    let 𝒜 : Set (Set (Euc (Fin n))) := {A | ∃ p ∈ P_rat, A = Qsh p}
    have h𝒜_meas : ∀ A ∈ 𝒜, MeasurableSet A := by
      rintro A ⟨p, _, rfl⟩; exact measurableSet_openCube _ _
    have hpi : IsPiSystem 𝒜 := by
      rintro A ⟨p, _, rfl⟩ B ⟨q, _, rfl⟩ hne
      let r : (Fin n → ℚ) × (Fin n → ℚ) :=
        (fun i ↦ max (p.1 i) (q.1 i), fun i ↦ min (p.2 i) (q.2 i))
      have hinter_sh : Qsh p ∩ Qsh q = Qsh r := by
        dsimp [Qsh, r]; rw [openCube_inter_openCube]
        congr 1 <;> ext i <;> simp [max_add_add_right, min_sub_sub_right]
      rw [hinter_sh] at hne ⊢
      obtain ⟨z, hz⟩ := hne; rw [mem_openCube] at hz
      have hr_lt : ∀ i : Fin n, r.1 i < r.2 i := fun i ↦ by
        exact_mod_cast (by linarith [(hz i).1, (hz i).2] : (r.1 i : ℝ) < (r.2 i : ℝ))
      exact ⟨r, hr_lt, rfl⟩
    have hcov_pt {W : Set (Euc (Fin n))} (hW : IsOpen W) {x : Euc (Fin n)} (hxW : x ∈ W) :
        ∃ p ∈ P_rat, x ∈ Qsh p ∧ Qsh p ⊆ W := by
      obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.mp hW x hxW
      let δ : ℝ := r₁ / (Real.sqrt n + 1)
      have hδ_pos : 0 < δ := div_pos hr₁_pos (by positivity)
      have hy_ex (i : Fin n) : ∃ y : ℚ, |x.ofLp i - (y : ℝ)| < δ / 4 := by
        obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn
          (show x.ofLp i - δ / 4 < x.ofLp i + δ / 4 by linarith)
        exact ⟨y, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      choose y hy_dist using hy_ex
      obtain ⟨q_r, hqr_gt, hqr_lt⟩ := exists_rat_btwn
        (show ε + δ / 4 < ε + δ / 2 by linarith)
      let q₁ : Fin n → ℚ := fun i ↦ y i - q_r
      let q₂ : Fin n → ℚ := fun i ↦ y i + q_r
      have hq_lt : ∀ i : Fin n, q₁ i < q₂ i := fun i ↦ by
        dsimp [q₁, q₂]; exact_mod_cast (by push_cast; linarith : ((y i - q_r : ℚ) : ℝ) < y i + q_r)
      refine ⟨(q₁, q₂), hq_lt, ?_, fun z hz ↦ hr₁_ball (mem_ball.mpr ?_)⟩
      · refine mem_openCube.mpr fun i ↦ ?_
        dsimp [Qsh, q₁, q₂]; push_cast
        have hyi := abs_lt.mp (hy_dist i); exact ⟨by linarith, by linarith⟩
      · rw [mem_openCube] at hz
        have hcoord (i : Fin n) : |z.ofLp i - x.ofLp i| ≤ 3 * δ / 4 := by
          have hzi := hz i; dsimp [Qsh, q₁, q₂] at hzi; push_cast at hzi
          have hyi := abs_lt.mp (hy_dist i)
          rw [abs_le]; exact ⟨by linarith [hzi.1], by linarith [hzi.2]⟩
        rw [dist_eq_norm, PiLp.norm_eq_of_L2]
        have hsum : ∑ i : Fin n, ‖(z - x).ofLp i‖ ^ 2 ≤ (n : ℝ) * (3 * δ / 4) ^ 2 := by
          calc ∑ i : Fin n, ‖(z - x).ofLp i‖ ^ 2
              ≤ ∑ _ : Fin n, (3 * δ / 4) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                rw [PiLp.sub_apply, Real.norm_eq_abs]
                exact sq_le_sq' (by linarith [abs_nonneg (z.ofLp i - x.ofLp i), hcoord i])
                  (hcoord i)
            _ = (n : ℝ) * (3 * δ / 4) ^ 2 := by simp
        have hnorm_le : Real.sqrt (∑ i : Fin n, ‖(z - x).ofLp i‖ ^ 2) ≤
            Real.sqrt n * (3 * δ / 4) := by
          calc Real.sqrt (∑ i : Fin n, ‖(z - x).ofLp i‖ ^ 2)
              ≤ Real.sqrt ((n : ℝ) * (3 * δ / 4) ^ 2) := Real.sqrt_le_sqrt hsum
            _ = Real.sqrt n * (3 * δ / 4) := by
                rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)]
        have hmul : δ * (Real.sqrt n + 1) = r₁ := div_mul_cancel₀ r₁ (by positivity)
        nlinarith [Real.sqrt_nonneg n]
    have hgen : MeasurableSpace.generateFrom 𝒜 =
        (inferInstance : MeasurableSpace (Euc (Fin n))) := by
      refine le_antisymm (MeasurableSpace.generateFrom_le h𝒜_meas) ?_
      rw [BorelSpace.measurable_eq (α := Euc (Fin n))]
      refine MeasurableSpace.generateFrom_le fun W hW ↦ ?_
      let subP := {p ∈ P_rat | Qsh p ⊆ W}
      have hsubP_c : subP.Countable := hPrat_count.mono fun _ hp ↦ hp.1
      have hW_eq : W = ⋃ p ∈ subP, Qsh p := Subset.antisymm
        (fun x hxW ↦ by
          obtain ⟨p, hp, hxp, hpW⟩ := hcov_pt hW hxW
          exact mem_biUnion ⟨hp, hpW⟩ hxp)
        (iUnion₂_subset fun _ hp ↦ hp.2)
      rw [hW_eq]
      exact MeasurableSet.biUnion hsubP_c fun p hp ↦
        MeasurableSpace.measurableSet_generateFrom ⟨p, hp.1, rfl⟩
    have hexh : ∃ B : ℕ → Set (Euc (Fin n)), (∀ k, B k ∈ 𝒜) ∧ (⋃ k, B k) = univ := by
      let B : ℕ → Set (Euc (Fin n)) := fun k ↦
        Qsh (fun _ ↦ -(k + ⌈ε⌉₊ + 1 : ℚ), fun _ ↦ (k + ⌈ε⌉₊ + 1 : ℚ))
      refine ⟨B, fun k ↦ ⟨_, fun _ ↦ ?_, rfl⟩, eq_univ_of_forall fun x ↦ ?_⟩
      · have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg k
        have he0 : (0 : ℚ) ≤ ⌈ε⌉₊ := Nat.cast_nonneg ⌈ε⌉₊
        linarith
      · obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
        refine mem_iUnion.mpr ⟨k, ?_⟩
        dsimp only [B, Qsh]
        refine mem_openCube.mpr fun i ↦ ?_
        have hxi : |x.ofLp i| < (k : ℝ) := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i).trans_lt hk
        have hceil : ε ≤ (⌈ε⌉₊ : ℝ) := Nat.le_ceil ε
        have habs := abs_lt.mp hxi
        push_cast
        exact ⟨by linarith, by linarith⟩
    exact signedMeasure_eq_of_eq_on_piSystem_exhausting hpi hgen hexh
      fun A hA ↦ by rcases hA with ⟨p, hp, rfl⟩; exact hε_all p hp

/-- **Local recovery on $U \in \overline{\mathcal{O}}_\mu$ (`\label{eq:extended_localrecovery}`,
Theorem 10.7, `main.tex` lines 4674–4677)**: $\mathcal{F}_U(S) = (\mathbf{F} \cdot
\nu)_{\partial U}(S)$ for every $U \in \overline{\mathcal{O}}_\mu$ and Borel $S \subseteq
\partial U$. -/
theorem local_recovery_extendedCauchyFlux {Ω U : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsExtendedCauchyFlux Ω σ μ ℱ) (hU : U ∈ extendedAdaptedOpenClass Ω μ) :
    let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hℱ.isOpen_domain⟩
    let F := constructedFluxField Ω σ μ ℱ
    (∃! ν : SignM n, HasExtendedNormalTraceMeasure Ω₀ F U ν) ∧
      (∀ ν : SignM n, HasExtendedNormalTraceMeasure Ω₀ F U ν →
        extendedDomainCauchyFluxMeasure Ω ℱ U = ν ∧
        ∀ S, MeasurableSet S → S ⊆ frontier U → ℱ U S = ν S) ∧
      ∀ S, MeasurableSet S → S ⊆ frontier U →
        ℱ U S = extendedNormalTraceCauchyFlux Ω₀ F U S := by
  have hτ := extendedDomainCauchyFluxMeasure_eq_extendedNormalTraceMeasure hℱ hU
  refine ⟨⟨extendedDomainCauchyFluxMeasure Ω ℱ U, hτ, fun ν hν ↦ hν.unique hτ⟩,
    fun ν hν ↦ ?_, fun S hS hSU ↦ ?_⟩
  · have heq := hτ.unique hν
    exact ⟨heq, fun S hS hSU ↦ by
      rw [← extendedDomainCauchyFluxMeasure_apply hℱ hU hS hSU, heq]⟩
  · rw [← extendedDomainCauchyFluxMeasure_apply hℱ hU hS hSU,
      extendedNormalTraceCauchyFlux_eq_of_hasExtendedNormalTraceMeasure ⟨Ω, hℱ.isOpen_domain⟩ hτ]

/-- **Theorem 10.7 (equivalence & global/local recovery, `\label{eq:extended_globalrecovery}`,
`\label{eq:extended_localrecovery}`, `main.tex` lines 4664–4680)**: every extended Cauchy flux
$\mathcal{F}$ in $\Omega$ is represented by a unique $\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}
(\Omega)$ satisfying both global recovery (10.10) on all open $U \subseteq \Omega$ and local
recovery (10.11) on all $U \in \overline{\mathcal{O}}_\mu$; conversely, every $\mathbf{G} \in
\mathcal{DM}^{\mathrm{ext}}(\Omega)$ defines an extended Cauchy flux by (10.10)–(10.11). -/
theorem existsUnique_representing_divMeasureField_of_isExtendedCauchyFlux {Ω : Set (Euc (Fin n))}
    {σ : SignM n} {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsExtendedCauchyFlux Ω σ μ ℱ) :
    let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hℱ.isOpen_domain⟩
    let F := constructedFluxField Ω σ μ ℱ
    (∃! G : VecM n, IsExtendedDivMeasure Ω G ∧ -divMeasure Ω G = σ ∧
      (∀ U, IsOpen U → U ⊆ Ω →
        ℱ U (frontier U) = normalTraceW1Infty Ω₀ G U (w1pTopOne Ω₀)) ∧
      ∀ U ∈ extendedAdaptedOpenClass Ω μ, ∀ ν : SignM n, HasExtendedNormalTraceMeasure Ω₀ G U ν →
        ∀ S, MeasurableSet S → S ⊆ frontier U → ℱ U S = ν S) ∧
    (IsExtendedDivMeasure Ω F ∧ F.variation ≤ n • μ ∧ -divMeasure Ω F = σ ∧
      (∀ U, IsOpen U → U ⊆ Ω →
        ℱ U (frontier U) = normalTraceW1Infty Ω₀ F U (w1pTopOne Ω₀)) ∧
      ∀ U ∈ extendedAdaptedOpenClass Ω μ,
        (∃! ν : SignM n, HasExtendedNormalTraceMeasure Ω₀ F U ν) ∧
        ∀ ν : SignM n, HasExtendedNormalTraceMeasure Ω₀ F U ν →
          extendedDomainCauchyFluxMeasure Ω ℱ U = ν ∧
          ∀ S, MeasurableSet S → S ⊆ frontier U → ℱ U S = ν S) ∧
    ∀ (Ω' : Opens (Euc (Fin n))) (G : VecM n),
      IsExtendedDivMeasure (Ω' : Set (Euc (Fin n))) G →
      IsExtendedCauchyFlux (Ω' : Set (Euc (Fin n))) (-divMeasure (Ω' : Set (Euc (Fin n))) G)
        G.variation (extendedNormalTraceCauchyFlux Ω' G) := by
  dsimp only
  let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hℱ.isOpen_domain⟩
  have hℱ_cf := hℱ.isCauchyFlux
  let F := constructedFluxField Ω σ μ ℱ
  have hF_dm := isExtendedDivMeasure_constructedFluxField hℱ_cf
  have hF_div := neg_divMeasure_constructedFluxField hℱ_cf
  have hF_var := variation_constructedFluxField_le hℱ_cf
  have hF_glob : ∀ U, IsOpen U → U ⊆ Ω →
      ℱ U (frontier U) = normalTraceW1Infty Ω₀ F U (w1pTopOne Ω₀) := fun U hU hUΩ ↦ by
    rw [hℱ.balance hU hUΩ, normalTraceW1Infty_w1pTopOne Ω₀ hF_dm U]
    change σ U = -(divMeasure Ω (constructedFluxField Ω σ μ ℱ) U)
    rw [← _root_.neg_apply, hF_div]
  refine ⟨⟨F, ⟨hF_dm, hF_div, hF_glob, fun U hU ν hν S hS hSU ↦
      ((local_recovery_extendedCauchyFlux hℱ hU).2.1 ν hν).2 S hS hSU⟩,
    fun G ⟨hG_dm, _, _, hG_loc⟩ ↦ eq_constructedFluxField_of_forall_hasNormalTraceMeasure hℱ_cf
      hG_dm fun U hU ν hν S hS hSU ↦ hG_loc U
        (adaptedOpenClass_subset_extendedAdaptedOpenClass Ω μ hU) ν
        ((hasExtendedNormalTraceMeasure_iff_hasNormalTraceMeasure Ω₀ hG_dm
          (mem_adaptedOpenClass.mp hU).1 (mem_adaptedOpenClass.mp hU).2.1).mpr hν) S hS hSU⟩,
    ⟨hF_dm, hF_var, hF_div, hF_glob, fun U hU ↦
      ⟨(local_recovery_extendedCauchyFlux hℱ hU).1,
        (local_recovery_extendedCauchyFlux hℱ hU).2.1⟩⟩,
    fun Ω' G hG ↦ isExtendedCauchyFlux_extendedNormalTraceCauchyFlux Ω' hG
      (isConcentratedOn_iff_isMeasureConcentratedOn_variation.mp hG.isConcentratedOn) le_rfl⟩

/-- **Theorem 10.7 (unique extension of Cauchy fluxes, `main.tex` lines 4680–4681, 4725–4728)**:
every Cauchy flux $\mathcal{F}_0$ in $\Omega$ (Definition 6.4) extends via its representing field
$\mathbf{F} = \mathrm{constructedFluxField}\,\Omega\,\sigma\,\mu\,\mathcal{F}_0$ to an extended
Cauchy flux $\widetilde{\mathcal{F}} = \mathrm{extendedNormalTraceCauchyFlux}\,\Omega\,\mathbf{F}$
with dominating measure $\mathrm{domScale}\,n \cdot \mu$ (so
$\overline{\mathcal{O}}_{\mathrm{domScale}\,n \cdot \mu} =
\overline{\mathcal{O}}_\mu$), and any extended Cauchy flux $\mathcal{F}'$ agreeing with
$\mathcal{F}_0$ on open $U \Subset \Omega$ and on $\mathcal{O}_\mu \cap \mathcal{O}_{\mu'}$
necessarily shares the same representing field $\mathbf{F}$ and agrees with
$\widetilde{\mathcal{F}}$ globally on all open $U \subseteq \Omega$ and locally on all
$U \in \overline{\mathcal{O}}_{\mu'}$. -/
theorem existsUnique_extension_isCauchyFlux_to_isExtendedCauchyFlux {Ω : Set (Euc (Fin n))}
    {σ : SignM n} {μ : Measure (Euc (Fin n))} {ℱ₀ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ₀ : IsCauchyFlux Ω σ μ ℱ₀) :
    let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hℱ₀.isOpen_domain⟩
    let F := constructedFluxField Ω σ μ ℱ₀
    let ℱ_ext := extendedNormalTraceCauchyFlux Ω₀ F
    let _ := hℱ₀.isFiniteMeasure_mu
    IsExtendedCauchyFlux Ω σ (domScale n • μ) ℱ_ext ∧
    extendedAdaptedOpenClass Ω (domScale n • μ) = extendedAdaptedOpenClass Ω μ ∧
    (∀ U, IsOpen U → IsCompactlyContained U Ω → ℱ_ext U (frontier U) = ℱ₀ U (frontier U)) ∧
    (∀ U ∈ adaptedOpenClass Ω μ, ∀ S, MeasurableSet S → S ⊆ frontier U → ℱ_ext U S = ℱ₀ U S) ∧
    ∀ {σ' : SignM n} {μ' : Measure (Euc (Fin n))}
      {ℱ' : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ},
      IsExtendedCauchyFlux Ω σ' μ' ℱ' →
      (∀ U ∈ adaptedOpenClass Ω μ ∩ adaptedOpenClass Ω μ', ∀ S, MeasurableSet S → S ⊆ frontier U →
        ℱ' U S = ℱ₀ U S) →
      constructedFluxField Ω σ' μ' ℱ' = F ∧
      (∀ U, IsOpen U → U ⊆ Ω → ℱ' U (frontier U) = ℱ_ext U (frontier U)) ∧
      ∀ U ∈ extendedAdaptedOpenClass Ω μ', ∀ S, MeasurableSet S → S ⊆ frontier U →
        ℱ' U S = ℱ_ext U S := by
  let _ := hℱ₀.isFiniteMeasure_mu
  have hΩ := hℱ₀.isOpen_domain
  let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hΩ⟩
  let F := constructedFluxField Ω σ μ ℱ₀
  have hF_dm := isExtendedDivMeasure_constructedFluxField hℱ₀
  have hF_div := neg_divMeasure_constructedFluxField hℱ₀
  let ℱ_ext := extendedNormalTraceCauchyFlux Ω₀ F
  have hℱ_ext : IsExtendedCauchyFlux Ω σ (domScale n • μ) ℱ_ext := by
    have h1 := isExtendedCauchyFlux_extendedNormalTraceCauchyFlux Ω₀ hF_dm
      (isMeasureConcentratedOn_domScale_smul n hℱ₀.isMeasureConcentratedOn_mu)
      (variation_constructedFluxField_le_domScale hℱ₀)
    change IsExtendedCauchyFlux Ω (-divMeasure Ω (constructedFluxField Ω σ μ ℱ₀))
      (domScale n • μ) ℱ_ext at h1
    rwa [hF_div] at h1
  refine ⟨hℱ_ext, extendedAdaptedOpenClass_smul Ω (domScale_ne_zero n) (domScale_ne_top n) μ,
    fun U hU hUΩ ↦ ?_, fun U hU S hS hSU ↦ ?_, fun {σ' μ' ℱ'} hℱ' hagree ↦ ?_⟩
  · exact (hℱ_ext.balance hU hUΩ.subset).trans (hℱ₀.balance hU hUΩ).symm
  · exact (extendedNormalTraceCauchyFlux_eq_normalTraceCauchyFlux_of_isCompactlyContained Ω₀ hF_dm
      (mem_adaptedOpenClass.mp hU).1 (mem_adaptedOpenClass.mp hU).2.1 S).trans
      ((local_recovery_constructedFluxField hℱ₀ hU).2.2 S hS hSU).symm
  · let _ := hℱ'.isFiniteMeasure_mu
    have hℱ'_cf := hℱ'.isCauchyFlux
    let μ_sum : Measure (Euc (Fin n)) := μ + μ'
    have hμ_le : μ ≤ μ_sum := fun s ↦ by simp [μ_sum]
    have hμ'_le : μ' ≤ μ_sum := fun s ↦ by simp [μ_sum]
    have hℱ₀_sum : IsCauchyFlux Ω σ μ_sum ℱ₀ := by
      refine isCauchyFlux_iff.mpr ⟨hΩ, hℱ₀.isConcentratedOn_sigma,
        by rw [isMeasureConcentratedOn_iff, add_apply,
            isMeasureConcentratedOn_iff.mp hℱ₀.isMeasureConcentratedOn_mu,
            isMeasureConcentratedOn_iff.mp hℱ'.isMeasureConcentratedOn_mu, add_zero],
        inferInstance, fun U hU hUΩ ↦ hℱ₀.balance hU hUΩ,
        fun U hU S T hS hT hSU hTU hST ↦
          hℱ₀.additive (adaptedOpenClass_antitone Ω hμ_le hU) hS hT hSU hTU hST,
        fun U hU V hV A hA hAΩ heq ↦ hℱ₀.localize (adaptedOpenClass_antitone Ω hμ_le hU)
          (adaptedOpenClass_antitone Ω hμ_le hV) hA hAΩ heq,
        fun U hU ν_s hν_s S hS hSU ↦ ?_⟩
      obtain ⟨ε, hε_pos, hε_lim, hweak_s⟩ := isCollarWeakStarLimit_iff.mp hν_s
      let _ := hweak_s.isFiniteMeasure
      obtain ⟨M₀, hM₀_lt, hM₀_bdd⟩ : ∃ M₀ : ℝ≥0∞, M₀ < ⊤ ∧
          ∀ k, collarScaledMeasure Ω μ U (ε k) univ ≤ M₀ := by
        have hUΩ := (mem_adaptedOpenClass.mp hU).2.1
        obtain ⟨χ, hχ1, hχc, hχsupp, hχr⟩ :=
          exists_continuousMap_one_of_isCompact_subset_isOpen hUΩ.isCompact_closure hΩ
            hUΩ.closure_subset
        let c₁ : ℝ := |∫ x, χ x ∂ν_s| + 1
        obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp <|
          (tendsto_order.mp (hweak_s.tendsto_integral χ.continuous hχc hχsupp)).2 c₁
            (by dsimp [c₁]; linarith [le_abs_self (∫ x, χ x ∂ν_s)])
        let M : ℝ≥0∞ := ENNReal.ofReal c₁ +
          ∑ m ∈ Finset.range K₀, collarScaledMeasure Ω μ_sum U (ε m) univ
        have hfin_m (m : ℕ) : IsFiniteMeasure (collarScaledMeasure Ω μ_sum U (ε m)) := ⟨by
          rw [collarScaledMeasure_def, smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
        refine ⟨M, ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
          ENNReal.sum_lt_top.mpr fun m _ ↦ measure_lt_top _ _⟩, fun m ↦ ?_⟩
        have hle_col : collarScaledMeasure Ω μ U (ε m) univ ≤
            collarScaledMeasure Ω μ_sum U (ε m) univ := by
          rw [collarScaledMeasure_def, collarScaledMeasure_def, smul_apply, smul_apply,
            smul_eq_mul, smul_eq_mul]
          exact mul_le_mul_right (Measure.restrict_mono subset_rfl hμ_le _) _
        refine hle_col.trans ?_
        by_cases hm : K₀ ≤ m
        · let mU := collarScaledMeasure Ω μ_sum U (ε m)
          let _ := hfin_m m
          have hsupp_cl : mU (closure U)ᶜ = 0 := by
            dsimp [mU]; rw [collarScaledMeasure_def, smul_apply, smul_eq_mul,
              Measure.restrict_apply isClosed_closure.measurableSet.compl]
            have hemp : (closure U)ᶜ ∩ (Ω ∩ (U \ closure (parallelSet U (ε m)))) = ∅ :=
              eq_empty_iff_forall_notMem.mpr fun _ ⟨hnc, _, hxU, _⟩ ↦ hnc (subset_closure hxU)
            simp [hemp]
          have hreal_le : mU.real univ ≤ c₁ := by
            have h1 : mU.real univ = mU.real (closure U) := by
              rw [← union_compl_self (closure U),
                measureReal_union disjoint_compl_right isClosed_closure.measurableSet.compl,
                Measure.real_def mU (closure U)ᶜ, hsupp_cl, ENNReal.toReal_zero, add_zero]
            rw [h1, ← integral_indicator_one isClosed_closure.measurableSet]
            refine (integral_mono ((integrable_const (1 : ℝ)).indicator
              isClosed_closure.measurableSet)
              (χ.continuous.integrable_of_hasCompactSupport hχc) fun x ↦ ?_).trans (hK₀ m hm).le
            by_cases hx : x ∈ closure U
            · rw [indicator_of_mem hx]; exact le_of_eq (hχ1 hx).symm
            · rw [indicator_of_notMem hx]; exact (hχr x).1
          exact ((ENNReal.ofReal_toReal (measure_ne_top mU univ)).symm.trans_le
            (ENNReal.ofReal_le_ofReal hreal_le)).trans le_self_add
        · exact (Finset.single_le_sum (f := fun j ↦ collarScaledMeasure Ω μ_sum U (ε j) univ)
            (fun _ _ ↦ bot_le) (Finset.mem_range.mpr (not_le.mp hm))).trans le_add_self
      obtain ⟨φ, ν_μ, hφ_mono, _, _, hweak_μ⟩ := exists_subseq_tendstoWeakStarOn Ω
        (fun k ↦ collarScaledMeasure Ω μ U (ε k)) hM₀_lt hM₀_bdd
      let _ := hweak_μ.isFiniteMeasure
      have hν_le : ν_μ ≤ ν_s :=
        (measure_le_restrict_of_forall_nonneg_integral_le hΩ hweak_μ.isMeasureConcentratedOn
          fun f hfc hfk hfs hf0 ↦ le_of_tendsto_of_tendsto
            (hweak_μ.tendsto_integral hfc hfk hfs)
            ((hweak_s.tendsto_integral hfc hfk hfs).comp hφ_mono.tendsto_atTop)
            (Eventually.of_forall fun k ↦ by
              have hle_m : collarScaledMeasure Ω μ U (ε (φ k)) ≤
                  collarScaledMeasure Ω μ_sum U (ε (φ k)) := fun s ↦ by
                rw [collarScaledMeasure_def, collarScaledMeasure_def, smul_apply, smul_apply,
                  smul_eq_mul, smul_eq_mul]
                exact mul_le_mul_right (Measure.restrict_mono subset_rfl hμ_le s) _
              have _ : IsFiniteMeasure (collarScaledMeasure Ω μ_sum U (ε (φ k))) := ⟨by
                rw [collarScaledMeasure_def, smul_apply, smul_eq_mul]
                exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
              exact integral_mono_measure hle_m (ae_of_all _ hf0)
                (hfc.integrable_of_hasCompactSupport hfk))).trans Measure.restrict_le_self
      exact (hℱ₀.abs_le_collarWeakStarLimit (adaptedOpenClass_antitone Ω hμ_le hU)
        (isCollarWeakStarLimit_iff.mpr
          ⟨fun k ↦ ε (φ k), fun k ↦ hε_pos (φ k), hε_lim.comp hφ_mono.tendsto_atTop, hweak_μ⟩)
        hS hSU).trans (ENNReal.toReal_mono (measure_ne_top ν_s S) (hν_le S))
    have hF'_dm := isExtendedDivMeasure_constructedFluxField hℱ'_cf
    have hF_eq_sum : constructedFluxField Ω σ μ ℱ₀ = constructedFluxField Ω σ μ_sum ℱ₀ :=
      eq_constructedFluxField_of_forall_hasNormalTraceMeasure hℱ₀_sum hF_dm
        fun U hU_sum ν hν S hS hSU ↦
          ((local_recovery_constructedFluxField hℱ₀
            (adaptedOpenClass_antitone Ω hμ_le hU_sum)).2.1 ν hν).2 S hS hSU
    have hF'_eq_F : constructedFluxField Ω σ' μ' ℱ' = constructedFluxField Ω σ μ ℱ₀ :=
      (eq_constructedFluxField_of_forall_hasNormalTraceMeasure hℱ₀_sum hF'_dm
        fun U hU_sum ν hν S hS hSU ↦ by
          have hU_μ := adaptedOpenClass_antitone Ω hμ_le hU_sum
          have hU_μ' := adaptedOpenClass_antitone Ω hμ'_le hU_sum
          rw [← hagree U ⟨hU_μ, hU_μ'⟩ S hS hSU]
          exact ((local_recovery_constructedFluxField hℱ'_cf hU_μ').2.1 ν hν).2 S hS hSU).trans
        hF_eq_sum.symm
    refine ⟨hF'_eq_F, fun U hU hUΩ ↦ ?_, fun U hU S hS hSU ↦ ?_⟩
    · exact (((existsUnique_representing_divMeasureField_of_isExtendedCauchyFlux
        hℱ').2.1.2.2.2.1 U hU hUΩ).trans (by rw [hF'_eq_F])).trans
        (extendedNormalTraceCauchyFlux_frontier_eq_normalTraceW1Infty Ω₀ hF_dm hU hUΩ).symm
    · obtain ⟨ν, hν, -⟩ := (local_recovery_extendedCauchyFlux hℱ' hU).1
      have h1 := ((local_recovery_extendedCauchyFlux hℱ' hU).2.1 ν hν).2 S hS hSU
      rw [hF'_eq_F] at hν
      exact h1.trans (extendedNormalTraceCauchyFlux_eq_of_hasExtendedNormalTraceMeasure Ω₀ hν).symm

end ExtendedLocalRecovery

end Papers.arxiv_2410_09214
