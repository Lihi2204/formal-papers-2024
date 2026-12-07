module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niclas Göring, Florian Hess, Manuel
   Brenner, Zahra Monfared, Daniel Durstewitz, "Out-of-Domain Generalization in Dynamical
   Systems Reconstruction", arXiv:2402.18377 (v2), https://arxiv.org/abs/2402.18377v2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18377.Basics

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Multistability Sensitivity of OODG Generalization Errors (Theorem 3.3)

Formalizes Theorem 3.3 (, Appendix ) of
Göring, Hess, Brenner, Monfared, and Durstewitz (*Out-of-Domain Generalization in Dynamical
Systems Reconstruction*, `arXiv:2402.18377v2`).

## Main declarations

- Integral MVT: `exists_setIntegral_eq_mul_volume_of_isCompact_isConnected`,
  `exists_setIntegral_eq_mul_volume_closure`.
- Basin closure & density: `IsMultistableDecomposition.closure_basin_subset`,
  `.closure_basin_sdiff_subset`, `.volume_closure_basin`, `.volume_real_closure_basin`,
  `.statisticalError_closure_basin`, `measure_inter_pos_of_isOpen`,
  `measure_inter_pos_of_subset_closure_interior`, `IsAttractor.basin_dens_of_isOpen`,
  `IsAttractor.basin_dens_of_subset_closure_interior`.
- Occupation-measure support: `mem_image_flow_Icc_of_occupationMeasure_eq`.
- Theorem 3.3 statistical error: `statisticalError_missingAttractor_case1`,
  `statisticalError_missingAttractor_case1_le_test`, `statisticalError_missingAttractors_multi`,
  `statisticalError_missingAttractors_multi_le_test`, `statisticalError_spuriousAttractor_case2`.
- Theorem 3.3 topological error: `epsDist_le_hausdorffDist_missingAttractor_case1`,
  `epsDist_le_hausdorffDist_spuriousAttractor_case2`,
  `topologicalError_missingAttractor_case1_le`,
  `topologicalError_missingAttractor_case1_le_of_sep`,
  `topologicalError_missingAttractor_case1_eq`, `topologicalError_missingAttractors_multi_le`,
  `topologicalError_spuriousAttractor_case2_le`,
  `topologicalError_spuriousAttractor_case2_le_of_sep`,
  `topologicalError_spuriousAttractor_case2_eq`.

## Formalization Notes

In , the transit time $T'$ into a target basin neighborhood $U$ may
exceed the horizon $T$ at individual points, and excluding initial conditions in
$\bigcup_{y \in S} D^n_{\varepsilon_{d_H}}(y)$ does not bound
$d_H(\omega(x, \Phi_R), \omega(x, \Phi))$ when $S \neq \emptyset$. Here statistical positivity
is proved globally via support propagation from $A_k$ (or $A_{\mathrm{new}}$/$B_{\mathrm{new}}$),
and topological error bounds hold under $d_H \ge \varepsilon_{d_H}$ and attractor separation.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_18377

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section IntegralMeanValue

private lemma exists_setIntegral_eq_mul_volume_of_subset_isCompact {U K : Set E}
    (hU_meas : MeasurableSet U) (hU_vol : 0 < volume.real U) (hUK : U ⊆ K)
    (hK_cpt : IsCompact K) (hK_conn : IsConnected K) {f : E → ℝ} (hf : ContinuousOn f K) :
    ∃ x' ∈ K, ∫ x in U, f x = f x' * volume.real U := by
  have hU_lt : volume U < ⊤ := (measure_mono hUK).trans_lt hK_cpt.measure_lt_top
  obtain ⟨xMin, hxMin_mem, hxMin⟩ := hK_cpt.exists_isMinOn hK_conn.nonempty hf
  obtain ⟨xMax, hxMax_mem, hxMax⟩ := hK_cpt.exists_isMaxOn hK_conn.nonempty hf
  have hf_int : IntegrableOn f U volume := (hf.integrableOn_compact hK_cpt).mono_set hUK
  have hmin : f xMin * volume.real U ≤ ∫ x in U, f x := by
    simpa [smul_eq_mul, mul_comm] using setIntegral_mono_on (integrableOn_const hU_lt.ne)
      hf_int hU_meas fun x hx ↦ hxMin (hUK hx)
  have hmax : ∫ x in U, f x ≤ f xMax * volume.real U := by
    simpa [smul_eq_mul, mul_comm] using setIntegral_mono_on hf_int
      (integrableOn_const hU_lt.ne) hU_meas fun x hx ↦ hxMax (hUK hx)
  have hsub := (hK_conn.image f hf).isPreconnected.Icc_subset
    ⟨xMin, hxMin_mem, rfl⟩ ⟨xMax, hxMax_mem, rfl⟩
  obtain ⟨x', hx'_mem, hx'_eq⟩ :=
    hsub ⟨(le_div_iff₀ hU_vol).mpr hmin, (div_le_iff₀ hU_vol).mpr hmax⟩
  exact ⟨x', hx'_mem, by rw [hx'_eq, div_mul_cancel₀ _ hU_vol.ne']⟩

/-- Integral MVT on compact connected $K \subseteq E$ with $0 < \mathrm{vol}(K) < \infty$. -/
theorem exists_setIntegral_eq_mul_volume_of_isCompact_isConnected {K : Set E}
    (hK_cpt : IsCompact K) (hK_conn : IsConnected K) (hK_vol : 0 < volume.real K)
    {f : E → ℝ} (hf : ContinuousOn f K) : ∃ x' ∈ K, ∫ x in K, f x = f x' * volume.real K :=
  exists_setIntegral_eq_mul_volume_of_subset_isCompact hK_cpt.measurableSet hK_vol Subset.rfl
    hK_cpt hK_conn hf

/-- Integral MVT over bounded connected measurable $U \subseteq E$, attaining average on
$\overline{U}$. -/
theorem exists_setIntegral_eq_mul_volume_closure {U : Set E} (hU_meas : MeasurableSet U)
    (hU_conn : IsConnected U) (hU_vol : 0 < volume.real U) (hcl_cpt : IsCompact (closure U))
    {f : E → ℝ} (hf : ContinuousOn f (closure U)) :
    ∃ x' ∈ closure U, ∫ x in U, f x = f x' * volume.real U :=
  exists_setIntegral_eq_mul_volume_of_subset_isCompact hU_meas hU_vol subset_closure hcl_cpt
    hU_conn.closure hf

end IntegralMeanValue

section BasinClosureAndDensity

/-- Under a multistable decomposition of compact $M$, $\overline{B_k} \subseteq M$. -/
theorem IsMultistableDecomposition.closure_basin_subset {m : ℕ} {φ : Flow ℝ E} {M : Set E}
    {A B : Fin m → Set E} {Mtilde : Set E} (hM_cpt : IsCompact M)
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde) (k : Fin m) : closure (B k) ⊆ M :=
  closure_minimal (hdecomp.isAttractor k).basin_subset hM_cpt.isClosed

/-- Under a multistable decomposition of compact $M$,
$\overline{B_k} \setminus B_k \subseteq \tilde{M}$. -/
theorem IsMultistableDecomposition.closure_basin_sdiff_subset {m : ℕ} {φ : Flow ℝ E} {M : Set E}
    {A B : Fin m → Set E} {Mtilde : Set E} (hM_cpt : IsCompact M)
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde) (k : Fin m) :
    closure (B k) \ B k ⊆ Mtilde := by
  intro x ⟨hx_cl, hx_not⟩
  have hx_M := hdecomp.closure_basin_subset hM_cpt k hx_cl
  rw [← hdecomp.union_eq] at hx_M
  rcases hx_M with hx_union | hx_tilde
  · exfalso; rw [mem_iUnion] at hx_union; obtain ⟨j, hj⟩ := hx_union
    have hjk : j ≠ k := fun h ↦ hx_not (h ▸ hj)
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (hdecomp.isAttractor j).isOpen_basin
    obtain ⟨y, hy_U, hy_Bk⟩ := mem_closure_iff.mp hx_cl U hU_open
      ((Set.ext_iff.mp hU_eq ⟨x, (hdecomp.isAttractor j).basin_subset hj⟩).2 hj)
    exact (hdecomp.pairwise_disjoint hjk).le_bot
      ⟨(Set.ext_iff.mp hU_eq ⟨y, (hdecomp.isAttractor k).basin_subset hy_Bk⟩).1 hy_U, hy_Bk⟩
  · exact hx_tilde

/-- Under a multistable decomposition of compact $M$,
$\mathrm{vol}(\overline{B_k}) = \mathrm{vol}(B_k)$. -/
theorem IsMultistableDecomposition.volume_closure_basin {m : ℕ} {φ : Flow ℝ E} {M : Set E}
    {A B : Fin m → Set E} {Mtilde : Set E} (hM_cpt : IsCompact M)
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde) (k : Fin m) :
    volume (closure (B k)) = volume (B k) := by
  have hnull : volume (closure (B k) \ B k) = 0 :=
    measure_mono_null (hdecomp.closure_basin_sdiff_subset hM_cpt k) hdecomp.volume_rem_eq_zero
  refine le_antisymm ?_ (measure_mono subset_closure)
  calc volume (closure (B k))
      ≤ volume (B k ∪ (closure (B k) \ B k)) := measure_mono fun x hx ↦
        by_cases (fun h : x ∈ B k ↦ Or.inl h) (fun h ↦ Or.inr ⟨hx, h⟩)
    _ ≤ volume (B k) + volume (closure (B k) \ B k) := measure_union_le _ _
    _ = volume (B k) := by rw [hnull, add_zero]

/-- Real-valued volume equality $\mathrm{vol}(\overline{B_k}) = \mathrm{vol}(B_k)$. -/
theorem IsMultistableDecomposition.volume_real_closure_basin {m : ℕ} {φ : Flow ℝ E} {M : Set E}
    {A B : Fin m → Set E} {Mtilde : Set E} (hM_cpt : IsCompact M)
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde) (k : Fin m) :
    volume.real (closure (B k)) = volume.real (B k) := by
  simp only [Measure.real, hdecomp.volume_closure_basin hM_cpt k]

/-- Statistical error agrees on $B_k$ and $\overline{B_k}$. -/
theorem IsMultistableDecomposition.statisticalError_closure_basin {m : ℕ} {φ φR : Flow ℝ E}
    {M : Set E} {A B : Fin m → Set E} {Mtilde : Set E} (hM_cpt : IsCompact M)
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde) (k : Fin m) (T : ℝ) :
    statisticalError φ φR T (closure (B k)) = statisticalError φ φR T (B k) := by
  have hnull := measure_mono_null (hdecomp.closure_basin_sdiff_subset hM_cpt k)
    hdecomp.volume_rem_eq_zero
  have hae : (B k : Set E) =ᵐ[volume] closure (B k) :=
    ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr subset_closure, measure_empty], hnull⟩
  simp only [statisticalError_def, Measure.restrict_congr_set hae]

/-- Open subsets of $E$ intersect every neighborhood of each member in positive measure. -/
theorem measure_inter_pos_of_isOpen {B : Set E} (hB_open : IsOpen B) {x : E} (hx : x ∈ B)
    {U : Set E} (hU : U ∈ 𝓝 x) : 0 < volume (B ∩ U) := by
  obtain ⟨V, hV_sub, hV_open, hx_V⟩ := _root_.mem_nhds_iff.mp hU
  exact ((hB_open.inter hV_open).measure_pos volume ⟨x, hx, hx_V⟩).trans_le
    (measure_mono (inter_subset_inter_right B hV_sub))

/-- Open subsets of $M \subseteq \overline{\mathrm{int}(M)}$ intersect every neighborhood of
each member in positive measure. -/
theorem measure_inter_pos_of_subset_closure_interior {M B : Set E} (hB_sub : B ⊆ M)
    (hB_open : IsOpen ((Subtype.val : M → E) ⁻¹' B)) (hM_reg : M ⊆ closure (interior M))
    {x : E} (hx : x ∈ B) {U : Set E} (hU : U ∈ 𝓝 x) : 0 < volume (B ∩ U) := by
  obtain ⟨V, hV_sub, hV_open, hx_V⟩ := _root_.mem_nhds_iff.mp hU
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hB_open
  have hx_W : x ∈ W := (Set.ext_iff.mp hW_eq ⟨x, hB_sub hx⟩).2 hx
  obtain ⟨z, hz_VW, hz_int⟩ :=
    mem_closure_iff.mp (hM_reg (hB_sub hx)) (V ∩ W) (hV_open.inter hW_open) ⟨hx_V, hx_W⟩
  refine ((isOpen_interior.inter (hV_open.inter hW_open)).measure_pos volume
    ⟨z, hz_int, hz_VW⟩).trans_le (measure_mono ?_)
  rintro y ⟨hy_int, hy_V, hy_W⟩
  exact ⟨(Set.ext_iff.mp hW_eq ⟨y, interior_subset hy_int⟩).1 hy_W, hV_sub hy_V⟩

/-- Basin density on $A$ holds automatically when $B$ is open in $E$. -/
theorem IsAttractor.basin_dens_of_isOpen {φ : Flow ℝ E} {M A B : Set E}
    (hA : IsAttractor φ M A B) (hB_open : IsOpen B) : ∀ x ∈ A, ∀ U ∈ 𝓝 x, 0 < volume (B ∩ U) :=
  fun _ hx _ hU ↦ measure_inter_pos_of_isOpen hB_open (hA.attractor_subset_basin hx) hU

/-- Basin density on $A$ holds automatically when $M \subseteq \overline{\mathrm{int}(M)}$. -/
theorem IsAttractor.basin_dens_of_subset_closure_interior {φ : Flow ℝ E} {M A B : Set E}
    (hA : IsAttractor φ M A B) (hM_reg : M ⊆ closure (interior M)) :
    ∀ x ∈ A, ∀ U ∈ 𝓝 x, 0 < volume (B ∩ U) :=
  fun _ hx _ hU ↦ measure_inter_pos_of_subset_closure_interior hA.basin_subset hA.isOpen_basin
    hM_reg (hA.attractor_subset_basin hx) hU

end BasinClosureAndDensity

section OccupationSupportAndInvariance

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Equal occupation measures over $[0, T]$ ($T > 0$) imply trajectory image inclusion
$\varphi([0, T], \bm{x}) \subseteq \varphi_R([0, T], \bm{x})$. -/
theorem mem_image_flow_Icc_of_occupationMeasure_eq {φ φR : Flow ℝ E} {x : E} {T : ℝ}
    (hT : 0 < T) (heq : occupationMeasure φ x T = occupationMeasure φR x T)
    {s : ℝ} (hs : s ∈ Icc 0 T) : φ s x ∈ (fun r : ℝ ↦ φR r x) '' Icc 0 T := by
  let K : Set E := (fun r : ℝ ↦ φR r x) '' Icc 0 T
  have hK_closed : IsClosed K :=
    (isCompact_Icc.image (φR.continuous continuous_id continuous_const)).isClosed
  have hmeas_zero : occupationMeasure φ x T Kᶜ = 0 :=
    heq ▸ occupationMeasure_compl_image_eq_zero φR x T
  by_contra hs_not
  have hcont : Continuous (fun r : ℝ ↦ φ r x) := φ.continuous continuous_id continuous_const
  have hpre_open : IsOpen ((fun r : ℝ ↦ φ r x) ⁻¹' Kᶜ) := hK_closed.isOpen_compl.preimage hcont
  obtain ⟨δ, _, hδ_ball⟩ := Metric.isOpen_iff.mp hpre_open s hs_not
  have hab : max 0 (s - δ) < min T (s + δ) := by
    simp only [lt_min_iff, max_lt_iff]
    refine ⟨⟨hT, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hs.1, hs.2]
  have hIoo_sub : Ioo (max 0 (s - δ)) (min T (s + δ)) ⊆
      ((fun r : ℝ ↦ φ r x) ⁻¹' Kᶜ) ∩ Icc 0 T := by
    intro r ⟨hr_a, hr_b⟩
    refine ⟨hδ_ball ?_, ⟨(le_max_left 0 _).trans hr_a.le, hr_b.le.trans (min_le_left T _)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hr_b.trans_le (min_le_right T (s + δ))],
      by linarith [lt_of_le_of_lt (le_max_right 0 (s - δ)) hr_a]⟩
  have hmeas_eq : occupationMeasure φ x T Kᶜ =
      (ENNReal.ofReal T)⁻¹ * volume (((fun r : ℝ ↦ φ r x) ⁻¹' Kᶜ) ∩ Icc 0 T) := by
    rw [occupationMeasure_def,
      Measure.map_apply hcont.measurable hK_closed.isOpen_compl.measurableSet,
      smul_apply, smul_eq_mul, Measure.restrict_apply hpre_open.measurableSet]
  rw [hmeas_zero] at hmeas_eq
  exact (Real.volume_Ioo ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    (measure_mono_null hIoo_sub ((mul_eq_zero.mp hmeas_eq.symm).resolve_left
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma flow_mem_of_mem_Icc {ψ : Flow ℝ E} {S : Set E} {T : ℝ} (hT : 0 < T)
    (hstep : ∀ x ∈ S, ∀ s ∈ Icc 0 T, ψ s x ∈ S) : ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → ψ t x ∈ S := by
  have hnat : ∀ n : ℕ, ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ (n : ℝ) * T → ψ t x ∈ S := by
    intro n; induction n with
    | zero => intro x hx t ht0 ht_le; simpa [le_antisymm (by simpa using ht_le) ht0] using hx
    | succ n ih =>
      intro x hx t ht0 ht_le
      by_cases hle : t ≤ (n : ℝ) * T
      · exact ih x hx t ht0 hle
      · rw [show ψ t x = ψ (t - (n : ℝ) * T) (ψ ((n : ℝ) * T) x) by
          rw [← ψ.map_add, sub_add_cancel]]
        exact hstep _ (ih x hx _ (mul_nonneg n.cast_nonneg hT.le) le_rfl) _
          ⟨sub_nonneg.mpr (lt_of_not_ge hle).le, by push_cast at ht_le; linarith⟩
  intro x hx t ht0; obtain ⟨n, hn⟩ := exists_nat_gt (t / T)
  exact hnat n x hx t ht0 ((div_lt_iff₀ hT).mp hn |>.le)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma omegaLimitPt_subset_of_forwardInvariant {ψ : Flow ℝ E} {S : Set E}
    (hS_closed : IsClosed S) {x : E} (hinv : ∀ t : ℝ, 0 ≤ t → ψ t x ∈ S) :
    ψ.omegaLimitPt x ⊆ S := by
  intro y hy; obtain ⟨t, ht_top, ht_lim⟩ := (Flow.mem_omegaLimitPt_iff_exists_seq (φ := ψ)).mp hy
  exact hS_closed.mem_of_tendsto ht_lim ((tendsto_atTop.mp ht_top 0).mono fun _ hn ↦ hinv _ hn)

private lemma forwardInvariant_fst_of_statisticalError_zero [Nontrivial E]
    {φ₁ φ₂ : Flow ℝ E} {M B S : Set E} (hM_cpt : IsCompact M) {T : ℝ} (hT : 0 < T)
    (hB_sub : B ⊆ M) (hB_meas : MeasurableSet B)
    (hS_inv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ S, φ₂ t x ∈ S)
    (hdens : ∀ x ∈ S, ∀ U ∈ 𝓝 x, 0 < volume (B ∩ U))
    (hzero : statisticalError φ₁ φ₂ T B = 0) : ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → φ₁ t x ∈ S := by
  let f : E → ℝ := fun x ↦ slicedWassersteinOne (occupationMeasure φ₁ x T)
    (occupationMeasure φ₂ x T)
  have hf_cont := continuous_slicedWassersteinOne_occupationMeasure φ₁ φ₂ hT
  have hae : f =ᵐ[volume.restrict B] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ slicedWassersteinOne_nonneg _ _)
      ((hf_cont.continuousOn.integrableOn_compact hM_cpt).mono_set hB_sub)).mp
      (statisticalError_def φ₁ φ₂ T B ▸ hzero)
  have hsub : {x ∈ B | f x ≠ 0} ⊆ {a | ¬ (a ∈ B → f a = 0)} := fun _ ⟨hxB, hxf⟩ h ↦ hxf (h hxB)
  have hnull := measure_mono_null hsub (ae_iff.mp ((ae_restrict_iff' hB_meas).mp hae))
  refine flow_mem_of_mem_Icc hT fun x hx s hs ↦ ?_
  have hf_x : f x = 0 := by
    by_contra hne
    have hpos : 0 < f x := lt_of_le_of_ne (slicedWassersteinOne_nonneg _ _) (Ne.symm hne)
    have hsub' : B ∩ (f ⁻¹' Ioi 0) ⊆ {y ∈ B | f y ≠ 0} :=
      fun _ ⟨hyB, hy_pos⟩ ↦ ⟨hyB, ne_of_gt hy_pos⟩
    exact (hdens x hx (f ⁻¹' Ioi 0) ((isOpen_Ioi.preimage hf_cont).mem_nhds hpos)).ne'
      (measure_mono_null hsub' hnull)
  obtain ⟨r, hr_Icc, hr_eq⟩ := mem_image_flow_Icc_of_occupationMeasure_eq hT
    ((slicedWassersteinOne_occupationMeasure_eq_zero_iff φ₁ φ₂ x x hT).mp hf_x) hs
  exact hr_eq ▸ hS_inv r hr_Icc.1 x hx

end OccupationSupportAndInvariance

section Theorem3_3_StatisticalError

/-- Symmetry of `statisticalError` in its two flows. -/
theorem statisticalError_comm (φ φR : Flow ℝ E) (T : ℝ) (U : Set E) :
    statisticalError φ φR T U = statisticalError φR φ T U := by
  simp only [statisticalError_def, slicedWassersteinOne_comm]

/-- Monotonicity of `statisticalError` under subset inclusion inside compact $M$. -/
theorem statisticalError_mono_of_subset [Nontrivial E] {φ φR : Flow ℝ E} {M U M_test : Set E}
    (hM_cpt : IsCompact M) {T : ℝ} (hT : 0 < T) (hU : U ⊆ M_test) (hM_test : M_test ⊆ M) :
    statisticalError φ φR T U ≤ statisticalError φ φR T M_test := by
  rw [statisticalError_def, statisticalError_def]
  have hf_cont := continuous_slicedWassersteinOne_occupationMeasure φ φR hT
  exact setIntegral_mono_set ((hf_cont.continuousOn.integrableOn_compact hM_cpt).mono_set hM_test)
    (.of_forall fun _ ↦ slicedWassersteinOne_nonneg _ _) (Eventually.of_forall hU)

private lemma statisticalError_mvt_of_pos [Nontrivial E] {φ φR : Flow ℝ E} {M U : Set E}
    (hM_cpt : IsCompact M) {T : ℝ} (hT : 0 < T) (hU_sub : U ⊆ M) (hU_meas : MeasurableSet U)
    (hU_conn : IsConnected U) (hU_vol : 0 < volume.real U)
    (hpos : 0 < statisticalError φ φR T U) :
    0 < statisticalError φ φR T U ∧ ∃ x' ∈ closure U,
      0 < slicedWassersteinOne (occupationMeasure φ x' T) (occupationMeasure φR x' T) ∧
        statisticalError φ φR T U =
          slicedWassersteinOne (occupationMeasure φ x' T) (occupationMeasure φR x' T) *
            volume.real U := by
  have hcl_cpt :=
    hM_cpt.of_isClosed_subset isClosed_closure (closure_minimal hU_sub hM_cpt.isClosed)
  obtain ⟨x', hx'_mem, hx'_eq⟩ := exists_setIntegral_eq_mul_volume_closure hU_meas hU_conn
    hU_vol hcl_cpt (continuous_slicedWassersteinOne_occupationMeasure φ φR hT).continuousOn
  rw [← statisticalError_def] at hx'_eq
  exact ⟨hpos, x', hx'_mem, pos_of_mul_pos_left (hx'_eq ▸ hpos) hU_vol.le, hx'_eq⟩

/-- **Theorem 3.3, Case (i) (Statistical Error)**: missing attractor
$A_k$ with connected positive-volume basin $B_k$ gives
$\mathcal{E}_{\mathrm{stat}}^{B_k}(\varphi_R) = c \cdot \mathrm{vol}(B_k) > 0$. -/
theorem statisticalError_missingAttractor_case1 [Nontrivial E] {m : ℕ} {φ φR : Flow ℝ E}
    {M : Set E} {A B : Fin m → Set E} {Mtilde : Set E} (hM_cpt : IsCompact M)
    (hM_invR : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φR t x ∈ M) {T : ℝ} (hT : 0 < T)
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde) (k : Fin m)
    (hB_conn : IsConnected (B k)) (hB_meas : MeasurableSet (B k)) (hB_vol : 0 < volume.real (B k))
    (hB_dens : ∀ x ∈ A k, ∀ U ∈ 𝓝 x, 0 < volume (B k ∩ U))
    (hmiss : ∀ x ∈ B k, ∃ j ≠ k, φR.omegaLimitPt x ⊆ A j) :
    0 < statisticalError φ φR T (B k) ∧ ∃ x' ∈ closure (B k),
      0 < slicedWassersteinOne (occupationMeasure φ x' T) (occupationMeasure φR x' T) ∧
        statisticalError φ φR T (B k) =
          slicedWassersteinOne (occupationMeasure φ x' T) (occupationMeasure φR x' T) *
            volume.real (B k) := by
  refine statisticalError_mvt_of_pos hM_cpt hT (hdecomp.isAttractor k).basin_subset hB_meas
    hB_conn hB_vol ?_
  by_contra hnot
  have hzero : statisticalError φR φ T (B k) = 0 := (statisticalError_comm φ φR T (B k)) ▸
    le_antisymm (not_lt.mp hnot) (statisticalError_nonneg φ φR T (B k))
  have hinv_R := forwardInvariant_fst_of_statisticalError_zero hM_cpt hT
    (hdecomp.isAttractor k).basin_subset hB_meas
    (fun t _ x hx ↦ (hdecomp.isAttractor k).isInvariant_attractor t hx) hB_dens hzero
  obtain ⟨x₀, hx₀⟩ := (hdecomp.isAttractor k).attractor_nonempty
  have hx₀_Bk := (hdecomp.isAttractor k).attractor_subset_basin hx₀
  obtain ⟨j, hjk, hω_Aj⟩ := hmiss x₀ hx₀_Bk
  obtain ⟨y, hy⟩ := omegaLimitPt_nonempty_of_isCompact hM_cpt hM_invR
    ((hdecomp.isAttractor k).basin_subset hx₀_Bk)
  have hω_Ak := omegaLimitPt_subset_of_forwardInvariant (hdecomp.isAttractor k).isClosed_attractor
    (hinv_R x₀ hx₀)
  exact (hdecomp.pairwise_disjoint hjk).le_bot
    ⟨(hdecomp.isAttractor j).attractor_subset_basin (hω_Aj hy),
      (hdecomp.isAttractor k).attractor_subset_basin (hω_Ak hy)⟩

/-- **Theorem 3.3, Case (i) lower bound on $M_{\mathrm{test}} \supseteq B_k$**. -/
theorem statisticalError_missingAttractor_case1_le_test [Nontrivial E] {m : ℕ}
    {φ φR : Flow ℝ E} {M M_test : Set E} {A B : Fin m → Set E} {Mtilde : Set E}
    (hM_cpt : IsCompact M) (hM_invR : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φR t x ∈ M) {T : ℝ} (hT : 0 < T)
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde) (k : Fin m)
    (hB_conn : IsConnected (B k)) (hB_meas : MeasurableSet (B k)) (hB_vol : 0 < volume.real (B k))
    (hB_dens : ∀ x ∈ A k, ∀ U ∈ 𝓝 x, 0 < volume (B k ∩ U))
    (hmiss : ∀ x ∈ B k, ∃ j ≠ k, φR.omegaLimitPt x ⊆ A j)
    (hBk_sub : B k ⊆ M_test) (hM_test : M_test ⊆ M) :
    ∃ c : ℝ, 0 < c ∧ c * volume.real (B k) ≤ statisticalError φ φR T M_test := by
  obtain ⟨_, _, _, hsw_pos, hx'_eq⟩ := statisticalError_missingAttractor_case1 hM_cpt hM_invR hT
    hdecomp k hB_conn hB_meas hB_vol hB_dens hmiss
  exact ⟨_, hsw_pos, hx'_eq ▸ statisticalError_mono_of_subset hM_cpt hT hBk_sub hM_test⟩

/-- **Theorem 3.3, Multi-attractor generalization**:
$\mathcal{E}_{\mathrm{stat}}^{\bigcup_{k \in S} B_k}(\varphi_R) =
\sum_{k \in S} c_k \mathrm{vol}(B_k)$ with $c_k > 0$. -/
theorem statisticalError_missingAttractors_multi [Nontrivial E] {m : ℕ} {φ φR : Flow ℝ E}
    {M : Set E} {A B : Fin m → Set E} {Mtilde : Set E} (hM_cpt : IsCompact M)
    (hM_invR : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φR t x ∈ M) {T : ℝ} (hT : 0 < T)
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde) (S : Finset (Fin m))
    (hB_conn : ∀ k ∈ S, IsConnected (B k)) (hB_meas : ∀ k ∈ S, MeasurableSet (B k))
    (hB_vol : ∀ k ∈ S, 0 < volume.real (B k))
    (hB_dens : ∀ k ∈ S, ∀ x ∈ A k, ∀ U ∈ 𝓝 x, 0 < volume (B k ∩ U))
    (hmiss : ∀ k ∈ S, ∀ x ∈ B k, ∃ j ≠ k, φR.omegaLimitPt x ⊆ A j) :
    ∃ c : Fin m → ℝ, (∀ k ∈ S, 0 < c k) ∧
      statisticalError φ φR T (⋃ k ∈ S, B k) = ∑ k ∈ S, c k * volume.real (B k) := by
  classical
  have hf_int : ∀ k ∈ S, IntegrableOn
      (fun x ↦ slicedWassersteinOne (occupationMeasure φ x T) (occupationMeasure φR x T))
      (B k) volume := fun k _ ↦
    ((continuous_slicedWassersteinOne_occupationMeasure φ φR hT).continuousOn.integrableOn_compact
      hM_cpt).mono_set (hdecomp.isAttractor k).basin_subset
  have hint_union : statisticalError φ φR T (⋃ k ∈ S, B k) =
      ∑ k ∈ S, statisticalError φ φR T (B k) := by
    simp only [statisticalError_def]
    exact integral_biUnion_finset S hB_meas
      (fun _ _ _ _ hne ↦ hdecomp.pairwise_disjoint hne) hf_int
  have hchoice : ∀ k : Fin m, ∃ c : ℝ, (k ∈ S → 0 < c ∧
      statisticalError φ φR T (B k) = c * volume.real (B k)) := by
    intro k; by_cases hk : k ∈ S
    · obtain ⟨_, _, _, hsw_pos, hx'_eq⟩ := statisticalError_missingAttractor_case1 hM_cpt
        hM_invR hT hdecomp k (hB_conn k hk) (hB_meas k hk) (hB_vol k hk) (hB_dens k hk)
        (hmiss k hk)
      exact ⟨_, fun _ ↦ ⟨hsw_pos, hx'_eq⟩⟩
    · exact ⟨0, fun hk' ↦ False.elim (hk hk')⟩
  choose c hc using hchoice
  exact ⟨c, fun k hk ↦ (hc k hk).1,
    hint_union.trans (Finset.sum_congr rfl fun k hk ↦ (hc k hk).2)⟩

/-- Multi-attractor lower bound on $M_{\mathrm{test}} \supseteq \bigcup_{k \in S} B_k$. -/
theorem statisticalError_missingAttractors_multi_le_test [Nontrivial E] {m : ℕ}
    {φ φR : Flow ℝ E} {M M_test : Set E} {A B : Fin m → Set E} {Mtilde : Set E}
    (hM_cpt : IsCompact M) (hM_invR : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φR t x ∈ M) {T : ℝ} (hT : 0 < T)
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde) (S : Finset (Fin m))
    (hB_conn : ∀ k ∈ S, IsConnected (B k)) (hB_meas : ∀ k ∈ S, MeasurableSet (B k))
    (hB_vol : ∀ k ∈ S, 0 < volume.real (B k))
    (hB_dens : ∀ k ∈ S, ∀ x ∈ A k, ∀ U ∈ 𝓝 x, 0 < volume (B k ∩ U))
    (hmiss : ∀ k ∈ S, ∀ x ∈ B k, ∃ j ≠ k, φR.omegaLimitPt x ⊆ A j)
    (hS_sub : (⋃ k ∈ S, B k) ⊆ M_test) (hM_test : M_test ⊆ M) :
    ∃ c : Fin m → ℝ, (∀ k ∈ S, 0 < c k) ∧
      ∑ k ∈ S, c k * volume.real (B k) ≤ statisticalError φ φR T M_test := by
  obtain ⟨c, hc_pos, hsum⟩ := statisticalError_missingAttractors_multi hM_cpt hM_invR hT hdecomp S
    hB_conn hB_meas hB_vol hB_dens hmiss
  exact ⟨c, hc_pos, hsum ▸ statisticalError_mono_of_subset hM_cpt hT hS_sub hM_test⟩

/-- **Theorem 3.3, Case (ii) (Statistical Error, intersecting branch)**: spurious attractor
$A_{\mathrm{new}} \subseteq B_{\mathrm{new}}$ intersecting some ground-truth basin $B_i$. -/
theorem statisticalError_spuriousAttractor_case2_of_inter [Nontrivial E] {m : ℕ}
    {φ φR : Flow ℝ E} {M : Set E} {A B : Fin m → Set E} {Mtilde Anew Bnew : Set E}
    (hM_cpt : IsCompact M) (hM_inv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φ t x ∈ M) {T : ℝ} (hT : 0 < T)
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde) (hAnew_sub : Anew ⊆ Bnew)
    (hAnew_closed : IsClosed Anew) (hAnew_inv : IsInvariant φR Anew) (hBnew_sub : Bnew ⊆ M)
    (hBnew_conn : IsConnected Bnew) (hBnew_meas : MeasurableSet Bnew)
    (hBnew_vol : 0 < volume.real Bnew) (hBnew_dens : ∀ x ∈ Bnew, ∀ U ∈ 𝓝 x, 0 < volume (Bnew ∩ U))
    (hdisj : ∀ i, Disjoint (A i) Bnew) (hinter : ∃ i, (Anew ∩ B i).Nonempty) :
    0 < statisticalError φ φR T Bnew ∧ ∃ x' ∈ closure Bnew,
      0 < slicedWassersteinOne (occupationMeasure φ x' T) (occupationMeasure φR x' T) ∧
        statisticalError φ φR T Bnew =
          slicedWassersteinOne (occupationMeasure φ x' T) (occupationMeasure φR x' T) *
            volume.real Bnew := by
  refine statisticalError_mvt_of_pos hM_cpt hT hBnew_sub hBnew_meas hBnew_conn hBnew_vol ?_
  by_contra hnot
  have hzero := le_antisymm (not_lt.mp hnot) (statisticalError_nonneg φ φR T Bnew)
  have hinv_phi := forwardInvariant_fst_of_statisticalError_zero hM_cpt hT hBnew_sub hBnew_meas
    (fun t _ x hx ↦ hAnew_inv t hx) (fun x hx U hU ↦ hBnew_dens x (hAnew_sub hx) U hU) hzero
  obtain ⟨i, x₀, hx₀_Anew, hx₀_Bi⟩ := hinter
  have hω_Anew := omegaLimitPt_subset_of_forwardInvariant hAnew_closed (hinv_phi x₀ hx₀_Anew)
  obtain ⟨y, hy⟩ := omegaLimitPt_nonempty_of_isCompact hM_cpt hM_inv
    ((hdecomp.isAttractor i).basin_subset hx₀_Bi)
  exact (hdisj i).le_bot
    ⟨((hdecomp.isAttractor i).basin_eq ▸ hx₀_Bi).2 hy, hAnew_sub (hω_Anew hy)⟩

/-- **Theorem 3.3, Case (ii) (Statistical Error, disjoint-closure branch)**: forward-invariant
basin $B_{\mathrm{new}} \subseteq M$ with $\overline{B_{\mathrm{new}}}$ disjoint from $A_i$. -/
theorem statisticalError_spuriousAttractor_case2_of_disjoint_closure [Nontrivial E] {m : ℕ}
    {φ φR : Flow ℝ E} {M : Set E} {A B : Fin m → Set E} {Mtilde Bnew : Set E}
    (hM_cpt : IsCompact M) (hM_inv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φ t x ∈ M) {T : ℝ} (hT : 0 < T)
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde) (hBnew_sub : Bnew ⊆ M)
    (hBnew_conn : IsConnected Bnew) (hBnew_meas : MeasurableSet Bnew)
    (hBnew_vol : 0 < volume.real Bnew) (hBnew_dens : ∀ x ∈ Bnew, ∀ U ∈ 𝓝 x, 0 < volume (Bnew ∩ U))
    (hBnew_inv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Bnew, φR t x ∈ Bnew)
    (hdisj_cl : ∀ i, Disjoint (A i) (closure Bnew)) :
    0 < statisticalError φ φR T Bnew ∧ ∃ x' ∈ closure Bnew,
      0 < slicedWassersteinOne (occupationMeasure φ x' T) (occupationMeasure φR x' T) ∧
        statisticalError φ φR T Bnew =
          slicedWassersteinOne (occupationMeasure φ x' T) (occupationMeasure φR x' T) *
            volume.real Bnew := by
  refine statisticalError_mvt_of_pos hM_cpt hT hBnew_sub hBnew_meas hBnew_conn hBnew_vol ?_
  by_contra hnot
  have hzero := le_antisymm (not_lt.mp hnot) (statisticalError_nonneg φ φR T Bnew)
  have hinv_phi := forwardInvariant_fst_of_statisticalError_zero hM_cpt hT hBnew_sub hBnew_meas
    hBnew_inv hBnew_dens hzero
  have hnot_tilde : ¬ Bnew ⊆ Mtilde := fun hsub ↦ (ENNReal.toReal_pos_iff.mp hBnew_vol).1.ne'
    (measure_mono_null hsub hdecomp.volume_rem_eq_zero)
  obtain ⟨x₀, hx₀_Bnew, hx₀_nt⟩ := not_subset.mp hnot_tilde
  have hx₀_un : x₀ ∈ (⋃ i, B i) ∪ Mtilde := hdecomp.union_eq.symm ▸ hBnew_sub hx₀_Bnew
  obtain ⟨i, hx₀_Bi⟩ : ∃ i, x₀ ∈ B i := by
    rcases hx₀_un with hx_i | htilde
    · rwa [mem_iUnion] at hx_i
    · exact False.elim (hx₀_nt htilde)
  have hω_cl := omegaLimitPt_subset_of_forwardInvariant isClosed_closure
    fun t ht ↦ subset_closure (hinv_phi x₀ hx₀_Bnew t ht)
  obtain ⟨y, hy⟩ := omegaLimitPt_nonempty_of_isCompact hM_cpt hM_inv (hBnew_sub hx₀_Bnew)
  exact (hdisj_cl i).le_bot ⟨((hdecomp.isAttractor i).basin_eq ▸ hx₀_Bi).2 hy, hω_cl hy⟩

/-- **Theorem 3.3, Case (ii) (Statistical Error)**. -/
theorem statisticalError_spuriousAttractor_case2 [Nontrivial E] {m : ℕ} {φ φR : Flow ℝ E}
    {M : Set E} {A B : Fin m → Set E} {Mtilde Anew Bnew : Set E} (hM_cpt : IsCompact M)
    (hM_inv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φ t x ∈ M) {T : ℝ} (hT : 0 < T)
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde) (hAnew_sub : Anew ⊆ Bnew)
    (hAnew_closed : IsClosed Anew) (hAnew_inv : IsInvariant φR Anew) (hBnew_sub : Bnew ⊆ M)
    (hBnew_conn : IsConnected Bnew) (hBnew_meas : MeasurableSet Bnew)
    (hBnew_vol : 0 < volume.real Bnew) (hBnew_dens : ∀ x ∈ Bnew, ∀ U ∈ 𝓝 x, 0 < volume (Bnew ∩ U))
    (hBnew_inv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Bnew, φR t x ∈ Bnew) (hdisj : ∀ i, Disjoint (A i) Bnew)
    (hor : (∃ i, (Anew ∩ B i).Nonempty) ∨ (∀ i, Disjoint (A i) (closure Bnew))) :
    0 < statisticalError φ φR T Bnew ∧ ∃ x' ∈ closure Bnew,
      0 < slicedWassersteinOne (occupationMeasure φ x' T) (occupationMeasure φR x' T) ∧
        statisticalError φ φR T Bnew =
          slicedWassersteinOne (occupationMeasure φ x' T) (occupationMeasure φR x' T) *
            volume.real Bnew := by
  rcases hor with hinter | hdisj_cl
  · exact statisticalError_spuriousAttractor_case2_of_inter hM_cpt hM_inv hT hdecomp hAnew_sub
      hAnew_closed hAnew_inv hBnew_sub hBnew_conn hBnew_meas hBnew_vol hBnew_dens hdisj hinter
  · exact statisticalError_spuriousAttractor_case2_of_disjoint_closure hM_cpt hM_inv hT hdecomp
      hBnew_sub hBnew_conn hBnew_meas hBnew_vol hBnew_dens hBnew_inv hdisj_cl

end Theorem3_3_StatisticalError

section Theorem3_3_TopologicalError

omit [MeasurableSpace E] [BorelSpace E] in
private lemma topologicalAgreeIndicator_le_one (φ φR : Flow ℝ E) (epsLam epsDist : ℝ) (x : E) :
    topologicalAgreeIndicator φ φR epsLam epsDist x ≤ 1 := by
  classical rw [topologicalAgreeIndicator_def]; split_ifs <;> norm_num

omit [MeasurableSpace E] [BorelSpace E] in
private lemma topologicalAgreeIndicator_eq_zero_of_hausdorffDist_le {φ φR : Flow ℝ E}
    {epsLam epsDist : ℝ} {x : E}
    (hle : epsDist ≤ Metric.hausdorffDist (φR.omegaLimitPt x) (φ.omegaLimitPt x)) :
    topologicalAgreeIndicator φ φR epsLam epsDist x = 0 :=
  (topologicalAgreeIndicator_eq_zero_iff φ φR epsLam epsDist x).mpr fun h ↦ not_lt_of_ge hle h.2.2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hausdorffDist_omegaLimit_le_of_sep {φ φR : Flow ℝ E} {M S₁ S₂ : Set E}
    (hM_cpt : IsCompact M) (hM_inv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φ t x ∈ M)
    (hM_invR : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φR t x ∈ M) {x : E} (hx_M : x ∈ M)
    (hsubR : φR.omegaLimitPt x ⊆ S₁) (hsub : φ.omegaLimitPt x ⊆ S₂) {epsDist : ℝ}
    (hsep : ∀ a ∈ S₁, ∀ b ∈ S₂, epsDist ≤ dist a b) :
    epsDist ≤ Metric.hausdorffDist (φR.omegaLimitPt x) (φ.omegaLimitPt x) := by
  obtain ⟨a, ha⟩ := omegaLimitPt_nonempty_of_isCompact hM_cpt hM_invR hx_M
  have hne := omegaLimitPt_nonempty_of_isCompact hM_cpt hM_inv hx_M
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨a, ha⟩ hne
    (hM_cpt.isBounded.subset
      (omegaLimitPt_subset_of_forwardInvariant hM_cpt.isClosed fun t ht ↦ hM_invR t ht x hx_M))
    (hM_cpt.isBounded.subset
      (omegaLimitPt_subset_of_forwardInvariant hM_cpt.isClosed fun t ht ↦ hM_inv t ht x hx_M))
  exact ((Metric.le_infDist hne).mpr fun b hb ↦ hsep a (hsubR ha) b (hsub hb)).trans
    (Metric.infDist_le_hausdorffDist_of_mem ha hfin)

/-- **Hausdorff separation lemma (Case (i))**. -/
theorem epsDist_le_hausdorffDist_missingAttractor_case1 {m : ℕ} {φ φR : Flow ℝ E}
    {M : Set E} {A B : Fin m → Set E} {Mtilde : Set E} (hM_cpt : IsCompact M)
    (hM_inv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φ t x ∈ M)
    (hM_invR : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φR t x ∈ M)
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde) (k : Fin m)
    (hmiss : ∀ x ∈ B k, ∃ j ≠ k, φR.omegaLimitPt x ⊆ A j)
    {epsDist : ℝ} (hsep : ∀ j ≠ k, ∀ a ∈ A k, ∀ b ∈ A j, epsDist ≤ dist a b) :
    ∀ x ∈ B k, epsDist ≤ Metric.hausdorffDist (φR.omegaLimitPt x) (φ.omegaLimitPt x) := by
  intro x hx; obtain ⟨j, hjk, hωR_Aj⟩ := hmiss x hx
  exact hausdorffDist_omegaLimit_le_of_sep hM_cpt hM_inv hM_invR
    ((hdecomp.isAttractor k).basin_subset hx) hωR_Aj ((hdecomp.isAttractor k).basin_eq ▸ hx).2
    fun a ha b hb ↦ dist_comm a b ▸ hsep j hjk b hb a ha

/-- **Hausdorff separation lemma (Case (ii))**. -/
theorem epsDist_le_hausdorffDist_spuriousAttractor_case2 {m : ℕ} {φ φR : Flow ℝ E}
    {M : Set E} {A B : Fin m → Set E} {Mtilde Anew Bnew : Set E} (hM_cpt : IsCompact M)
    (hM_inv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φ t x ∈ M)
    (hM_invR : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φR t x ∈ M)
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde) (hBnew_sub : Bnew ⊆ M)
    (hBnew_omega : ∀ x ∈ Bnew, φR.omegaLimitPt x ⊆ Anew) {epsDist : ℝ}
    (hsep : ∀ i, ∀ a ∈ Anew, ∀ b ∈ A i, epsDist ≤ dist a b) :
    ∀ x ∈ Bnew \ Mtilde,
      epsDist ≤ Metric.hausdorffDist (φR.omegaLimitPt x) (φ.omegaLimitPt x) := by
  intro x ⟨hx_Bnew, hx_nt⟩
  have hx_un : x ∈ (⋃ i, B i) ∪ Mtilde := hdecomp.union_eq.symm ▸ hBnew_sub hx_Bnew
  obtain ⟨i, hx_Bi⟩ : ∃ i, x ∈ B i := by
    rcases hx_un with hx_i | htilde
    · rwa [mem_iUnion] at hx_i
    · exact False.elim (hx_nt htilde)
  exact hausdorffDist_omegaLimit_le_of_sep hM_cpt hM_inv hM_invR (hBnew_sub hx_Bnew)
    (hBnew_omega x hx_Bnew) ((hdecomp.isAttractor i).basin_eq ▸ hx_Bi).2 (hsep i)

private lemma setIntegral_split_sdiff {M U : Set E} (hU_sub : U ⊆ M) (hM_meas : MeasurableSet M)
    (hU_meas : MeasurableSet U) {g : E → ℝ} (hg_U : IntegrableOn g U volume)
    (hg_diff : IntegrableOn g (M \ U) volume) :
    ∫ x in M, g x = (∫ x in U, g x) + ∫ x in M \ U, g x := by
  conv_lhs => rw [← union_sdiff_cancel hU_sub]
  exact setIntegral_union disjoint_sdiff_self_right (hM_meas.diff hU_meas) hg_U hg_diff

/-- Unconditional lower bound on `topologicalError` whenever `topologicalAgreeIndicator`
vanishes a.e. on $U \subseteq M$. -/
theorem topologicalError_ge_of_ae_agree_zero (φ φR : Flow ℝ E) {epsLam epsDist : ℝ}
    {M U : Set E} (hU_sub : U ⊆ M) (hM_meas : MeasurableSet M) (hU_meas : MeasurableSet U)
    (hM_vol : 0 < volume.real M)
    (hzero : ∀ᵐ x ∂(volume.restrict U), topologicalAgreeIndicator φ φR epsLam epsDist x = 0) :
    volume.real U / volume.real M ≤ topologicalError φ φR epsLam epsDist M := by
  let g := topologicalAgreeIndicator φ φR epsLam epsDist
  have hM_lt : volume M < ⊤ := (ENNReal.toReal_pos_iff.mp hM_vol).2
  rw [topologicalError_def]
  by_cases hg_int : IntegrableOn g M volume
  · have hint_diff : ∫ x in M \ U, g x ≤ volume.real (M \ U) := by
      simpa [smul_eq_mul, mul_one] using setIntegral_mono_on (hg_int.mono_set sdiff_subset)
        (integrableOn_const ((measure_mono sdiff_subset).trans_lt hM_lt).ne)
        (hM_meas.diff hU_meas) fun x _ ↦ topologicalAgreeIndicator_le_one φ φR epsLam epsDist x
    have hint_M : ∫ x in M, g x ≤ volume.real M - volume.real U := by
      rw [setIntegral_split_sdiff hU_sub hM_meas hU_meas (hg_int.mono_set hU_sub)
          (hg_int.mono_set sdiff_subset), integral_eq_zero_of_ae hzero, zero_add,
        ← measureReal_sdiff hU_sub hU_meas hM_lt.ne]
      exact hint_diff
    have hmul := mul_le_mul_of_nonneg_left hint_M (inv_nonneg.mpr hM_vol.le)
    have hcalc : 1 - (volume.real M)⁻¹ * (volume.real M - volume.real U) =
        volume.real U / volume.real M := by have hne := hM_vol.ne'; field_simp; ring
    linarith
  · rw [integral_undef hg_int, mul_zero, sub_zero]
    exact (div_le_one hM_vol).mpr (measureReal_mono hU_sub hM_lt.ne)

/-- Exact topological error formula when `topologicalAgreeIndicator` vanishes a.e. on $U$ and
equals $1$ a.e. on $M \setminus U$. -/
theorem topologicalError_eq_of_ae_agree (φ φR : Flow ℝ E) {epsLam epsDist : ℝ}
    {M U : Set E} (hU_sub : U ⊆ M) (hM_meas : MeasurableSet M) (hU_meas : MeasurableSet U)
    (hM_vol : 0 < volume.real M)
    (hzero : ∀ᵐ x ∂(volume.restrict U), topologicalAgreeIndicator φ φR epsLam epsDist x = 0)
    (hone : ∀ᵐ x ∂(volume.restrict (M \ U)),
      topologicalAgreeIndicator φ φR epsLam epsDist x = 1) :
    topologicalError φ φR epsLam epsDist M = volume.real U / volume.real M := by
  let g := topologicalAgreeIndicator φ φR epsLam epsDist
  have hM_lt : volume M < ⊤ := (ENNReal.toReal_pos_iff.mp hM_vol).2
  have hg_U : IntegrableOn g U volume :=
    (integrableOn_const ((measure_mono hU_sub).trans_lt hM_lt).ne (C := (0 : ℝ))).congr_fun_ae
      (Filter.Eventually.mono hzero fun _ h ↦ h.symm)
  have hg_diff : IntegrableOn g (M \ U) volume :=
    (integrableOn_const ((measure_mono sdiff_subset).trans_lt hM_lt).ne
      (C := (1 : ℝ))).congr_fun_ae (Filter.Eventually.mono hone fun _ h ↦ h.symm)
  have hint_diff : ∫ x in M \ U, g x = volume.real (M \ U) := by
    rw [integral_congr_ae hone]; simp [smul_eq_mul, mul_one]
  rw [topologicalError_def]
  change 1 - (volume.real M)⁻¹ * ∫ x in M, g x = volume.real U / volume.real M
  rw [setIntegral_split_sdiff hU_sub hM_meas hU_meas hg_U hg_diff, integral_eq_zero_of_ae hzero,
    zero_add, hint_diff, measureReal_sdiff hU_sub hU_meas hM_lt.ne]
  have hne := hM_vol.ne'; field_simp; ring

/-- **Theorem 3.3, Case (i) (Topological Error lower bound)**. -/
theorem topologicalError_missingAttractor_case1_le {m : ℕ} (φ φR : Flow ℝ E)
    {M : Set E} {A B : Fin m → Set E} {Mtilde : Set E}
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde) (k : Fin m) (hM_meas : MeasurableSet M)
    (hB_meas : MeasurableSet (B k)) (hM_vol : 0 < volume.real M) {epsLam epsDist : ℝ}
    (hdist : ∀ x ∈ B k, epsDist ≤ Metric.hausdorffDist (φR.omegaLimitPt x) (φ.omegaLimitPt x)) :
    volume.real (B k) / volume.real M ≤ topologicalError φ φR epsLam epsDist M :=
  topologicalError_ge_of_ae_agree_zero φ φR (hdecomp.isAttractor k).basin_subset hM_meas hB_meas
    hM_vol ((ae_restrict_iff' hB_meas).mpr (Eventually.of_forall fun x hx ↦
      topologicalAgreeIndicator_eq_zero_of_hausdorffDist_le (hdist x hx)))

/-- **Theorem 3.3, Case (i) (Topological Error from attractor separation)**. -/
theorem topologicalError_missingAttractor_case1_le_of_sep {m : ℕ} (φ φR : Flow ℝ E)
    {M : Set E} {A B : Fin m → Set E} {Mtilde : Set E} (hM_cpt : IsCompact M)
    (hM_inv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φ t x ∈ M)
    (hM_invR : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φR t x ∈ M)
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde) (k : Fin m)
    (hB_meas : MeasurableSet (B k)) (hM_vol : 0 < volume.real M)
    (hmiss : ∀ x ∈ B k, ∃ j ≠ k, φR.omegaLimitPt x ⊆ A j) {epsLam epsDist : ℝ}
    (hsep : ∀ j ≠ k, ∀ a ∈ A k, ∀ b ∈ A j, epsDist ≤ dist a b) :
    volume.real (B k) / volume.real M ≤ topologicalError φ φR epsLam epsDist M :=
  topologicalError_missingAttractor_case1_le φ φR hdecomp k hM_cpt.measurableSet hB_meas hM_vol
    (epsDist_le_hausdorffDist_missingAttractor_case1 hM_cpt hM_inv hM_invR hdecomp k hmiss hsep)

/-- **Theorem 3.3, Case (i) (Exact Topological Error)**. -/
theorem topologicalError_missingAttractor_case1_eq {m : ℕ} (φ φR : Flow ℝ E)
    {M : Set E} {A B : Fin m → Set E} {Mtilde : Set E}
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde) (k : Fin m) (hM_meas : MeasurableSet M)
    (hB_meas : MeasurableSet (B k)) (hM_vol : 0 < volume.real M) {epsLam epsDist : ℝ}
    (hdist : ∀ x ∈ B k, epsDist ≤ Metric.hausdorffDist (φR.omegaLimitPt x) (φ.omegaLimitPt x))
    (hagree : ∀ᵐ x ∂(volume.restrict (M \ B k)),
      topologicalAgreeIndicator φ φR epsLam epsDist x = 1) :
    topologicalError φ φR epsLam epsDist M = volume.real (B k) / volume.real M :=
  topologicalError_eq_of_ae_agree φ φR (hdecomp.isAttractor k).basin_subset hM_meas hB_meas
    hM_vol ((ae_restrict_iff' hB_meas).mpr (Eventually.of_forall fun x hx ↦
      topologicalAgreeIndicator_eq_zero_of_hausdorffDist_le (hdist x hx))) hagree

/-- **Theorem 3.3, Multi-attractor Topological Error lower bound**. -/
theorem topologicalError_missingAttractors_multi_le {m : ℕ} (φ φR : Flow ℝ E)
    {M : Set E} {A B : Fin m → Set E} {Mtilde : Set E}
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde) (S : Finset (Fin m))
    (hM_meas : MeasurableSet M) (hB_meas : ∀ k ∈ S, MeasurableSet (B k))
    (hM_vol : 0 < volume.real M) {epsLam epsDist : ℝ}
    (hdist : ∀ k ∈ S, ∀ x ∈ B k,
      epsDist ≤ Metric.hausdorffDist (φR.omegaLimitPt x) (φ.omegaLimitPt x)) :
    (∑ k ∈ S, volume.real (B k)) / volume.real M ≤ topologicalError φ φR epsLam epsDist M := by
  have hM_lt : volume M < ⊤ := (ENNReal.toReal_pos_iff.mp hM_vol).2
  have hU_meas : MeasurableSet (⋃ k ∈ S, B k) := S.measurableSet_biUnion hB_meas
  rw [← measureReal_biUnion_finset (fun _ _ _ _ hne ↦ hdecomp.pairwise_disjoint hne) hB_meas
    fun k _ ↦ ((measure_mono (hdecomp.isAttractor k).basin_subset).trans_lt hM_lt).ne]
  refine topologicalError_ge_of_ae_agree_zero φ φR
    (iUnion₂_subset fun k _ ↦ (hdecomp.isAttractor k).basin_subset) hM_meas hU_meas hM_vol
    ((ae_restrict_iff' hU_meas).mpr (Eventually.of_forall fun x hx ↦ ?_))
  rw [mem_iUnion₂] at hx; obtain ⟨k, hk, hx_Bk⟩ := hx
  exact topologicalAgreeIndicator_eq_zero_of_hausdorffDist_le (hdist k hk x hx_Bk)

/-- **Theorem 3.3, Case (ii) (Topological Error lower bound)**. -/
theorem topologicalError_spuriousAttractor_case2_le (φ φR : Flow ℝ E) {M Bnew : Set E}
    (hBnew_sub : Bnew ⊆ M) (hM_meas : MeasurableSet M) (hBnew_meas : MeasurableSet Bnew)
    (hM_vol : 0 < volume.real M) {epsLam epsDist : ℝ}
    (hdist : ∀ x ∈ Bnew, epsDist ≤ Metric.hausdorffDist (φR.omegaLimitPt x) (φ.omegaLimitPt x)) :
    volume.real Bnew / volume.real M ≤ topologicalError φ φR epsLam epsDist M :=
  topologicalError_ge_of_ae_agree_zero φ φR hBnew_sub hM_meas hBnew_meas hM_vol
    ((ae_restrict_iff' hBnew_meas).mpr (Eventually.of_forall fun x hx ↦
      topologicalAgreeIndicator_eq_zero_of_hausdorffDist_le (hdist x hx)))

/-- **Theorem 3.3, Case (ii) (Topological Error from attractor separation)**. -/
theorem topologicalError_spuriousAttractor_case2_le_of_sep {m : ℕ} (φ φR : Flow ℝ E)
    {M : Set E} {A B : Fin m → Set E} {Mtilde Anew Bnew : Set E} (hM_cpt : IsCompact M)
    (hM_inv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φ t x ∈ M)
    (hM_invR : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φR t x ∈ M)
    (hdecomp : IsMultistableDecomposition φ M A B Mtilde)
    (hBnew_sub : Bnew ⊆ M) (hBnew_meas : MeasurableSet Bnew) (hM_vol : 0 < volume.real M)
    (hBnew_omega : ∀ x ∈ Bnew, φR.omegaLimitPt x ⊆ Anew) {epsLam epsDist : ℝ}
    (hsep : ∀ i, ∀ a ∈ Anew, ∀ b ∈ A i, epsDist ≤ dist a b) :
    volume.real Bnew / volume.real M ≤ topologicalError φ φR epsLam epsDist M := by
  refine topologicalError_ge_of_ae_agree_zero φ φR hBnew_sub hM_cpt.measurableSet hBnew_meas
    hM_vol ?_
  have hsep_pt := epsDist_le_hausdorffDist_spuriousAttractor_case2 hM_cpt hM_inv hM_invR hdecomp
    hBnew_sub hBnew_omega hsep
  rw [ae_restrict_iff' hBnew_meas, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hdecomp.volume_rem_eq_zero
  simp only [mem_ofPred_eq, not_forall] at hx; obtain ⟨hx_Bnew, hx_ne⟩ := hx
  by_contra hx_nt
  exact hx_ne (topologicalAgreeIndicator_eq_zero_of_hausdorffDist_le (hsep_pt x ⟨hx_Bnew, hx_nt⟩))

/-- **Theorem 3.3, Case (ii) (Exact Topological Error)**. -/
theorem topologicalError_spuriousAttractor_case2_eq (φ φR : Flow ℝ E) {M Bnew : Set E}
    (hBnew_sub : Bnew ⊆ M) (hM_meas : MeasurableSet M) (hBnew_meas : MeasurableSet Bnew)
    (hM_vol : 0 < volume.real M) {epsLam epsDist : ℝ}
    (hdist : ∀ x ∈ Bnew, epsDist ≤ Metric.hausdorffDist (φR.omegaLimitPt x) (φ.omegaLimitPt x))
    (hagree : ∀ᵐ x ∂(volume.restrict (M \ Bnew)),
      topologicalAgreeIndicator φ φR epsLam epsDist x = 1) :
    topologicalError φ φR epsLam epsDist M = volume.real Bnew / volume.real M :=
  topologicalError_eq_of_ae_agree φ φR hBnew_sub hM_meas hBnew_meas hM_vol
    ((ae_restrict_iff' hBnew_meas).mpr (Eventually.of_forall fun x hx ↦
      topologicalAgreeIndicator_eq_zero_of_hausdorffDist_le (hdist x hx))) hagree

end Theorem3_3_TopologicalError

end Papers.arxiv_2402_18377
