module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "Weighted cone-volume
   measures of pseudo-cones", arXiv:2407.05095v1, https://arxiv.org/abs/2407.05095v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PseudoCone.Integral
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Papers.arxiv_2407_05095.Defs
public import Papers.arxiv_2407_05095.Measures
public import Papers.arxiv_2407_05095.WeightedProperties

/-!
# Uniform Support Convergence and Weak Continuity of Weighted Surface Area Measures

Formalization of the support-function uniform convergence lemma and Lemma 2 (`\label{L3.1w}`) from
Section 4 (`\label{sec3}`) of Rolf Schneider, *Weighted cone-volume measures of pseudo-cones*
(`arXiv:2407.05095`):

- **Uniform convergence of unsigned support functions**
  (`tendstoUniformlyOn_absPseudoSupportFun_of_cap` and
  `tendstoUniformlyOn_absPseudoSupportFun`): when $K_j \cap C^-(t) \to K_0 \cap C^-(t)$ and
  all support points of $K_0$ for directions in a compact set $\varpi \subset \Omega_{C^\circ}$
  lie in $\{y \mid \langle y, \mathfrak{v} \rangle < t\}$ (or globally when $K_j \to K_0$),
  $\overline{h}_{K_j} \to \overline{h}_{K_0}$ uniformly on $\varpi$.
- **Radial normal localization & support boundary nullity**
  (`radialGaussMapPC_mem_of_isCDetermined`,
  `weightedSurfaceAreaMeasure_compl_eq_zero_of_isCDetermined`): for $K \in \mathcal{K}(C, \varpi)$,
  every regular radial direction $w \in \Omega_C$ has $\alpha_K(w) \in \varpi$, and
  $S_{n-1}^\Theta(K, \Omega_{C^\circ} \setminus \varpi) = 0$.
- **Weak convergence of $\Theta$-weighted surface area measures**
  (`tendsto_weightedSurfaceAreaMeasure_of_isCDetermined`, Lemma 2 / `\label{L3.1w}`):
  for $K_j, K_0 \in \mathcal{K}(C, \varpi)$, $K_j \to K_0$ implies
  $S_{n-1}^\Theta(K_j, \cdot) \xrightarrow{w} S_{n-1}^\Theta(K_0, \cdot)$.

## Source correspondence

`main.tex` (Section `\label{sec3}`):
- Support-function uniform convergence on compact $\varpi \subset \Omega_{C^\circ}$:
  `tendstoUniformlyOn_absPseudoSupportFun_of_cap`, `tendstoUniformlyOn_absPseudoSupportFun`.
- Lemma 2 (`\label{L3.1w}`): `tendsto_weightedSurfaceAreaMeasure_of_isCDetermined`.
-/

@[expose] public section
noncomputable section

open BoundedContinuousFunction Convex Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Function NNReal Pointwise RealInnerProductSpace

attribute [local instance] Subtype.borelSpace

namespace Papers.arxiv_2407_05095

section WeakConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Section 1: Uniform convergence of unsigned support functions -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma inner_sphere_le_norm (u : Metric.sphere (0 : E) 1) (y : E) : ⟪u.1, y⟫ ≤ ‖y‖ := by
  have h1 := (le_abs_self _).trans (abs_real_inner_le_norm u.1 y)
  have hu1 : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
  rwa [hu1, one_mul] at h1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma neg_norm_le_inner_sphere (u : Metric.sphere (0 : E) 1) (y : E) :
    -‖y‖ ≤ ⟪u.1, y⟫ := by
  have h1 := (neg_le_abs _).trans (abs_real_inner_le_norm u.1 y)
  have hu1 : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
  rw [hu1, one_mul] at h1
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma nontrivial_of_isPseudoCone {K : Set E} (hK : IsPseudoCone K) : Nontrivial E :=
  let ⟨y, hy⟩ := hK.nonempty; ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- If `K_j ∩ C^-(t) → K_0 ∩ C^-(t)` in Hausdorff distance and every support point of `K_0` in
directions `ϖ ⊆ omegaDualCone C` satisfies `⟪x, v⟫ < t`, then eventually every support point of
`K_j` in directions `ϖ` also satisfies `⟪x, v⟫ < t`, and `absPseudoSupportFun (Kseq j) →
absPseudoSupportFun K₀` uniformly on `ϖ`. -/
theorem tendstoUniformlyOn_absPseudoSupportFun_of_cap
    {C : ProperCone ℝ E} {v : E} (hv : -v ∈ interior (polarCone C : Set E))
    {ϖ : Set (Metric.sphere (0 : E) 1)} (hϖ_cpt : IsCompact ϖ) (hϖ_sub : ϖ ⊆ omegaDualCone C)
    {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCPseudoCone C (Kseq j)) (hK₀ : IsCPseudoCone C K₀)
    {t : ℝ} (hcap_seq : ∀ j, (Kseq j ∩ coneCap C v t).Nonempty)
    (_hcap₀ : (K₀ ∩ coneCap C v t).Nonempty)
    (hhd : Tendsto (fun j ↦ hausdorffDist (Kseq j ∩ coneCap C v t) (K₀ ∩ coneCap C v t))
      atTop (nhds 0))
    (hloc₀ : ∀ x ∈ K₀, ∀ u ∈ ϖ, ⟪x, u.1⟫ = pseudoSupportFun K₀ u.1 → ⟪x, v⟫ < t) :
    (∀ᶠ j in atTop, ∀ x ∈ Kseq j, ∀ u ∈ ϖ,
      ⟪x, u.1⟫ = pseudoSupportFun (Kseq j) u.1 → ⟪x, v⟫ < t) ∧
      TendstoUniformlyOn
        (fun j (u : Metric.sphere (0 : E) 1) ↦ absPseudoSupportFun (Kseq j) u.1)
        (fun u ↦ absPseudoSupportFun K₀ u.1) atTop ϖ := by
  rcases ϖ.eq_empty_or_nonempty with rfl | hϖ_ne
  · exact ⟨Eventually.of_forall fun _ _ _ _ hu ↦ False.elim hu,
      Metric.tendstoUniformlyOn_iff.mpr fun _ _ ↦ Eventually.of_forall fun _ _ hu ↦ False.elim hu⟩
  have hbdd : Bornology.IsBounded (coneCap C v t) := (isCompact_coneCap hv t).isBounded
  have hex_strict : ∃ q₀ ∈ K₀ ∩ coneCap C v t, ⟪q₀, v⟫ < t := by
    obtain ⟨u₀, hu₀⟩ := hϖ_ne
    obtain ⟨x₀, hx₀K₀, hx₀_eq⟩ := exists_mem_inner_eq_pseudoSupportFun hK₀ (hϖ_sub hu₀)
    have hx₀_lt : ⟪x₀, v⟫ < t := hloc₀ x₀ hx₀K₀ u₀ hu₀ (by rw [real_inner_comm]; exact hx₀_eq)
    exact ⟨x₀, ⟨hx₀K₀, hK₀.subset hx₀K₀, hx₀_lt.le⟩, hx₀_lt⟩
  obtain ⟨q₀, hq₀_mem, hq₀_lt⟩ := hex_strict
  have hfin : ∀ j, hausdorffEDist (Kseq j ∩ coneCap C v t) (K₀ ∩ coneCap C v t) ≠ ⊤ := fun j ↦
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hcap_seq j) ⟨q₀, hq₀_mem⟩
      (hbdd.subset Set.inter_subset_right) (hbdd.subset Set.inter_subset_right)
  have hev_loc : ∀ᶠ j in atTop, ∀ x ∈ Kseq j, ∀ u ∈ ϖ,
      ⟪x, u.1⟫ = pseudoSupportFun (Kseq j) u.1 → ⟪x, v⟫ < t := by
    by_contra hnot_ev
    rw [Filter.not_eventually] at hnot_ev
    have hex_step : ∀ N : ℕ, ∃ j ≥ N, ∃ x ∈ Kseq j, ∃ u ∈ ϖ,
        ⟪x, u.1⟫ = pseudoSupportFun (Kseq j) u.1 ∧ t ≤ ⟪x, v⟫ := by
      intro N
      obtain ⟨j, hbad, hjN⟩ := (hnot_ev.and_eventually (eventually_ge_atTop N)).exists
      push Not at hbad
      obtain ⟨x, hxK, u, huϖ, hx_eq, hx_ge⟩ := hbad
      exact ⟨j, hjN, x, hxK, u, huϖ, hx_eq, hx_ge⟩
    let φ : ℕ → ℕ := Nat.rec (hex_step 0).choose fun _ prev ↦ (hex_step (prev + 1)).choose
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
      have hspec := (hex_step (φ n + 1)).choose_spec.1
      change φ n < (hex_step (φ n + 1)).choose
      omega
    have hφ_prop : ∀ n, ∃ x ∈ Kseq (φ n), ∃ u ∈ ϖ,
        ⟪x, u.1⟫ = pseudoSupportFun (Kseq (φ n)) u.1 ∧ t ≤ ⟪x, v⟫ := by
      intro n
      cases n with
      | zero => exact (hex_step 0).choose_spec.2
      | succ n => exact (hex_step (φ n + 1)).choose_spec.2
    choose xseq hxseq_K useq huseq_ϖ hxseq_eq hxseq_ge using hφ_prop
    obtain ⟨u_star, hu_star_ϖ, ψ₁, hψ₁_mono, hu_lim⟩ := hϖ_cpt.tendsto_subseq huseq_ϖ
    obtain ⟨z₀, hz₀K₀, hz₀_eq⟩ := exists_mem_inner_eq_pseudoSupportFun hK₀ (hϖ_sub hu_star_ϖ)
    have hz₀_lt : ⟪z₀, v⟫ < t :=
      hloc₀ z₀ hz₀K₀ u_star hu_star_ϖ (by rw [real_inner_comm]; exact hz₀_eq)
    have hz₀_cap : z₀ ∈ K₀ ∩ coneCap C v t := ⟨hz₀K₀, hK₀.subset hz₀K₀, hz₀_lt.le⟩
    have hz_approx : ∀ n, ∃ z ∈ Kseq (φ (ψ₁ n)) ∩ coneCap C v t,
        dist z z₀ < hausdorffDist (Kseq (φ (ψ₁ n)) ∩ coneCap C v t) (K₀ ∩ coneCap C v t) +
          ((n : ℝ) + 1)⁻¹ := fun n ↦
      exists_dist_lt_of_hausdorffDist_lt' hz₀_cap
        (lt_add_of_pos_right _ (by positivity)) (hfin (φ (ψ₁ n)))
    choose zseq hzseq_mem hzseq_dist using hz_approx
    have hzseq_lim : Tendsto zseq atTop (nhds z₀) := by
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ (hzseq_dist n).le) ?_)
      have h1 := hhd.comp (hφ_mono.comp hψ₁_mono).tendsto_atTop
      have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h1.add h2
    have hzv_lim : Tendsto (fun n ↦ ⟪zseq n, v⟫) atTop (nhds ⟪z₀, v⟫) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp hzseq_lim
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hzv_lim.eventually (Iio_mem_nhds hz₀_lt))
    have hy_ex : ∀ n : ℕ, ∃ y ∈ Kseq (φ (ψ₁ (n + N₀))) ∩ coneCap C v t,
        ⟪y, v⟫ = t ∧
          ⟪zseq (n + N₀), (useq (ψ₁ (n + N₀))).1⟫ ≤
            ⟪y, (useq (ψ₁ (n + N₀))).1⟫ := by
      intro n
      set m : ℕ := n + N₀
      set idx : ℕ := ψ₁ m
      have hzm_lt : ⟪zseq m, v⟫ < t := hN₀ m (Nat.le_add_left N₀ n)
      have hxm_ge : t ≤ ⟪xseq idx, v⟫ := hxseq_ge idx
      set denom : ℝ := ⟪xseq idx, v⟫ - ⟪zseq m, v⟫
      have hdenom : 0 < denom := by dsimp [denom]; linarith
      set lam : ℝ := (t - ⟪zseq m, v⟫) / denom
      have hlam0 : 0 < lam := div_pos (sub_pos.mpr hzm_lt) hdenom
      have hlam1 : lam ≤ 1 := (div_le_one hdenom).mpr (by dsimp [denom]; linarith)
      set y : E := (1 - lam) • zseq m + lam • xseq idx
      have hyK : y ∈ Kseq (φ idx) :=
        (hKseq (φ idx)).convex (hzseq_mem m).1 (hxseq_K idx) (by linarith) hlam0.le (by ring)
      have hyv : ⟪y, v⟫ = t := by
        dsimp [y, lam, denom]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have hne : ⟪xseq idx, v⟫ - ⟪zseq m, v⟫ ≠ 0 := hdenom.ne'
        field_simp [hne]; ring
      have hz_le : ⟪zseq m, (useq idx).1⟫ ≤ pseudoSupportFun (Kseq (φ idx)) (useq idx).1 := by
        rw [real_inner_comm]
        exact inner_le_pseudoSupportFun (hKseq (φ idx)).subset
          (interior_subset (hϖ_sub (huseq_ϖ idx))) (hzseq_mem m).1
      have hy_ge : ⟪zseq m, (useq idx).1⟫ ≤ ⟪y, (useq idx).1⟫ := by
        dsimp [y]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hxseq_eq idx]
        have h1 : (1 - lam) * ⟪zseq m, (useq idx).1⟫ + lam * ⟪zseq m, (useq idx).1⟫ ≤
            (1 - lam) * ⟪zseq m, (useq idx).1⟫ +
              lam * pseudoSupportFun (Kseq (φ idx)) (useq idx).1 :=
          add_le_add_right (mul_le_mul_of_nonneg_left hz_le hlam0.le) _
        have h2 : (1 - lam) * ⟪zseq m, (useq idx).1⟫ + lam * ⟪zseq m, (useq idx).1⟫ =
            ⟪zseq m, (useq idx).1⟫ := by ring
        exact h2.symm.trans_le h1
      exact ⟨y, ⟨hyK, (hKseq (φ idx)).subset hyK, hyv.le⟩, hyv, hy_ge⟩
    choose yseq hyseq_mem hyseq_v hyseq_ge using hy_ex
    obtain ⟨y_star, hy_star_cap, ψ₂, hψ₂_mono, hy_lim⟩ :=
      (isCompact_coneCap hv t).tendsto_subseq (fun n ↦ (hyseq_mem n).2)
    have hshift_mono : StrictMono (fun k ↦ k + N₀) := fun _ _ hab ↦ Nat.add_lt_add_right hab N₀
    have hu_lim' : Tendsto (fun k ↦ useq (ψ₁ (ψ₂ k + N₀))) atTop (nhds u_star) :=
      hu_lim.comp (hshift_mono.comp hψ₂_mono).tendsto_atTop
    have hz_lim' : Tendsto (fun k ↦ zseq (ψ₂ k + N₀)) atTop (nhds z₀) :=
      hzseq_lim.comp (hshift_mono.comp hψ₂_mono).tendsto_atTop
    have hy_v_star : ⟪y_star, v⟫ = t := by
      have hv_lim : Tendsto (fun k ↦ ⟪yseq (ψ₂ k), v⟫) atTop (nhds ⟪y_star, v⟫) :=
        (continuous_id.inner continuous_const).continuousAt.tendsto.comp hy_lim
      simp_rw [hyseq_v] at hv_lim
      exact tendsto_nhds_unique hv_lim tendsto_const_nhds
    have hy_star_K₀ : y_star ∈ K₀ := by
      have hcl : IsClosed (K₀ ∩ coneCap C v t) :=
        hK₀.isClosed.inter (isClosed_coneCap C v t)
      have hmem_cap : y_star ∈ K₀ ∩ coneCap C v t := by
        rw [hcl.mem_iff_infDist_zero ⟨q₀, hq₀_mem⟩]
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) infDist_nonneg
        rw [zero_add]
        have hev1 : ∀ᶠ k in atTop, dist (yseq (ψ₂ k)) y_star < ε / 2 :=
          (Metric.tendsto_nhds.mp hy_lim) (ε / 2) (half_pos hε)
        have hev2 : ∀ᶠ j in atTop,
            dist (hausdorffDist (Kseq j ∩ coneCap C v t) (K₀ ∩ coneCap C v t)) 0 < ε / 2 :=
          (Metric.tendsto_nhds.mp hhd) (ε / 2) (half_pos hε)
        obtain ⟨k, hk1, hk2⟩ := (hev1.and
          ((hφ_mono.comp (hψ₁_mono.comp (hshift_mono.comp hψ₂_mono))).tendsto_atTop.eventually
            hev2)).exists
        have hd : hausdorffDist (Kseq (φ (ψ₁ (ψ₂ k + N₀))) ∩ coneCap C v t)
            (K₀ ∩ coneCap C v t) < ε / 2 := by
          simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hk2
        obtain ⟨z, hzK₀, hyz⟩ := exists_dist_lt_of_hausdorffDist_lt (hyseq_mem (ψ₂ k)) hd
          (hfin (φ (ψ₁ (ψ₂ k + N₀))))
        refine (infDist_le_dist_of_mem hzK₀).trans ?_
        calc dist y_star z ≤ dist y_star (yseq (ψ₂ k)) + dist (yseq (ψ₂ k)) z := dist_triangle _ _ _
          _ = dist (yseq (ψ₂ k)) y_star + dist (yseq (ψ₂ k)) z := by rw [dist_comm]
          _ ≤ ε / 2 + ε / 2 := add_le_add hk1.le hyz.le
          _ = ε := add_halves ε
      exact hmem_cap.1
    have hy_star_supp : ⟪y_star, u_star.1⟫ = pseudoSupportFun K₀ u_star.1 := by
      refine le_antisymm ?_ ?_
      · rw [real_inner_comm]
        exact inner_le_pseudoSupportFun hK₀.subset (interior_subset (hϖ_sub hu_star_ϖ)) hy_star_K₀
      · have h_lhs_lim : Tendsto (fun k ↦ ⟪zseq (ψ₂ k + N₀), (useq (ψ₁ (ψ₂ k + N₀))).1⟫) atTop
            (nhds ⟪z₀, u_star.1⟫) :=
          hz_lim'.inner (continuous_subtype_val.continuousAt.tendsto.comp hu_lim')
        have h_rhs_lim : Tendsto (fun k ↦ ⟪yseq (ψ₂ k), (useq (ψ₁ (ψ₂ k + N₀))).1⟫) atTop
            (nhds ⟪y_star, u_star.1⟫) :=
          hy_lim.inner (continuous_subtype_val.continuousAt.tendsto.comp hu_lim')
        have hge : ⟪z₀, u_star.1⟫ ≤ ⟪y_star, u_star.1⟫ :=
          le_of_tendsto_of_tendsto h_lhs_lim h_rhs_lim
            (Eventually.of_forall fun k ↦ hyseq_ge (ψ₂ k))
        rw [real_inner_comm] at hz₀_eq
        linarith
    exact not_lt_of_ge hy_v_star.ge (hloc₀ y_star hy_star_K₀ u_star hu_star_ϖ hy_star_supp)
  refine ⟨hev_loc, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hev_loc, (Metric.tendsto_nhds.mp hhd) ε hε] with j hj_loc hj_hd u huϖ
  have hj_lt : hausdorffDist (Kseq j ∩ coneCap C v t) (K₀ ∩ coneCap C v t) < ε := by
    simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hj_hd
  rw [Real.dist_eq, absPseudoSupportFun_def, absPseudoSupportFun_def, neg_sub_neg,
    abs_sub_comm, abs_sub_lt_iff]
  constructor
  · obtain ⟨y, hyK, hy_eq⟩ := exists_mem_inner_eq_pseudoSupportFun hK₀ (hϖ_sub huϖ)
    have hyv : ⟪y, v⟫ ≤ t := (hloc₀ y hyK u huϖ (by rw [real_inner_comm]; exact hy_eq)).le
    have hyCap : y ∈ K₀ ∩ coneCap C v t := ⟨hyK, hK₀.subset hyK, hyv⟩
    obtain ⟨x, hxCap, hyx⟩ := exists_dist_lt_of_hausdorffDist_lt' hyCap hj_lt (hfin j)
    have hx_le := inner_le_pseudoSupportFun (hKseq j).subset (interior_subset (hϖ_sub huϖ)) hxCap.1
    have hcs := inner_sphere_le_norm u (y - x)
    rw [inner_sub_right] at hcs; rw [dist_eq_norm, norm_sub_rev] at hyx; linarith
  · obtain ⟨x, hxK, hx_eq⟩ := exists_mem_inner_eq_pseudoSupportFun (hKseq j) (hϖ_sub huϖ)
    have hxv : ⟪x, v⟫ ≤ t := (hj_loc x hxK u huϖ (by rw [real_inner_comm]; exact hx_eq)).le
    have hxCap : x ∈ Kseq j ∩ coneCap C v t := ⟨hxK, (hKseq j).subset hxK, hxv⟩
    obtain ⟨y, hyCap, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hxCap hj_lt (hfin j)
    have hy_le := inner_le_pseudoSupportFun hK₀.subset (interior_subset (hϖ_sub huϖ)) hyCap.1
    have hcs := inner_sphere_le_norm u (x - y)
    rw [inner_sub_right] at hcs; rw [dist_eq_norm] at hxy; linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- Uniform convergence of unsigned support functions on compact subsets `ϖ ⊆ omegaDualCone C`
under $C$-pseudo-cone convergence `TendstoPseudoCone C v Kseq K₀`. -/
theorem tendstoUniformlyOn_absPseudoSupportFun
    {C : ProperCone ℝ E} {v : E} (hv : -v ∈ interior (polarCone C : Set E))
    {ϖ : Set (Metric.sphere (0 : E) 1)} (hϖ_cpt : IsCompact ϖ) (hϖ_sub : ϖ ⊆ omegaDualCone C)
    {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCPseudoCone C (Kseq j)) (hK₀ : IsCPseudoCone C K₀)
    (hlim : TendstoPseudoCone C v Kseq K₀) :
    TendstoUniformlyOn
      (fun j (u : Metric.sphere (0 : E) 1) ↦ absPseudoSupportFun (Kseq j) u.1)
      (fun u ↦ absPseudoSupportFun K₀ u.1) atTop ϖ := by
  obtain ⟨t₀, ht₀, hcap_seq, hcap₀, hhd⟩ := hlim
  obtain ⟨R₀, _, hR₀_bound⟩ := (isCompact_coneCap hv t₀).isBounded.exists_pos_norm_le
  obtain ⟨a, ha, ha_bound⟩ :=
    exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone hϖ_cpt hϖ_sub
  set t₁ : ℝ := max (t₀ + 1) ((R₀ / a + 1) * ‖v‖ + 1)
  have ht₀_lt : t₀ < t₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨q₀, hq₀K₀, hq₀Cap⟩ := hcap₀
  refine (tendstoUniformlyOn_absPseudoSupportFun_of_cap hv hϖ_cpt hϖ_sub hKseq hK₀
    (fun j ↦ (hcap_seq j).mono (Set.inter_subset_inter_right _ (coneCap_mono C v ht₀_lt.le)))
    ⟨q₀, hq₀K₀, coneCap_mono C v ht₀_lt.le hq₀Cap⟩ (hhd t₁ ht₀_lt.le) fun x hxK₀ u huϖ hx_eq ↦ ?_).2
  have hlow : -R₀ ≤ pseudoSupportFun K₀ u.1 :=
    (by linarith [neg_norm_le_inner_sphere u q₀, hR₀_bound q₀ hq₀Cap] : -R₀ ≤ ⟪u.1, q₀⟫).trans
      (inner_le_pseudoSupportFun hK₀.subset (interior_subset (hϖ_sub huϖ)) hq₀K₀)
  have hx_norm : ‖x‖ ≤ R₀ / a := by
    have h1 := ha_bound x (hK₀.subset hxK₀) u huϖ
    rw [hx_eq] at h1
    exact (le_div_iff₀' ha).mpr (by linarith)
  have hcs : ⟪x, v⟫ ≤ ‖x‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm x v)
  have h2 : (R₀ / a + 1) * ‖v‖ + 1 ≤ t₁ := le_max_right _ _
  nlinarith [norm_nonneg v]

/-! ### Section 2: Lemma 2 (`\label{L3.1w}`) — Weak convergence of $S_{n-1}^\Theta(K_j, \cdot)$ -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a $C$-determined pseudo-cone `K ∈ K(C, ϖ)` (`ϖ ⊆ omegaDualCone C` compact), the radial
Gauss map `radialGaussMapPC K w` lies in `ϖ` for every smooth radial direction
`w ∈ omegaCone C \ singularRadialDirs K`. -/
theorem radialGaussMapPC_mem_of_isCDetermined
    {C : ProperCone ℝ E}
    {ϖ : Set (Metric.sphere (0 : E) 1)} (hϖ_cpt : IsCompact ϖ) (hϖ_sub : ϖ ⊆ omegaDualCone C)
    {K : Set E} (hK : IsCDetermined C ϖ K)
    {w : Metric.sphere (0 : E) 1} (hw : w ∈ omegaCone C) (hw_reg : w ∉ singularRadialDirs K) :
    radialGaussMapPC K w ∈ ϖ := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hK.isCPseudoCone.isPseudoCone
  have hϖ_ne : ϖ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hK_eq_C : K = (C : Set E) := by
      rw [hK.eq_inter, hemp]; simp
    exact hK.isCPseudoCone.zero_notMem (hK_eq_C ▸ C.zero_mem)
  set x : E := pseudoRadialMap K w
  have hx_in : x ∈ innerFrontier C K :=
    pseudoRadialMap_image_omegaCone_eq_innerFrontier hK.isCPseudoCone ▸ ⟨w, hw, rfl⟩
  have hex_u : ∃ u ∈ ϖ, ⟪x, u.1⟫ = pseudoSupportFun K u.1 := by
    by_contra hno
    push Not at hno
    have hlt_all : ∀ u ∈ ϖ, ⟪x, u.1⟫ + absPseudoSupportFun K u.1 < 0 := by
      intro u huϖ
      have hle : ⟪x, u.1⟫ ≤ pseudoSupportFun K u.1 := by
        rw [real_inner_comm]
        exact inner_le_pseudoSupportFun hK.isCPseudoCone.subset (interior_subset (hϖ_sub huϖ))
          (hK.isCPseudoCone.isClosed.frontier_subset hx_in.1)
      have hne := hno u huϖ
      rw [absPseudoSupportFun_def]
      exact sub_neg.mpr (lt_of_le_of_ne hle hne)
    have hcont : ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦
        ⟪x, u.1⟫ + absPseudoSupportFun K u.1) ϖ :=
      ((continuous_const.inner continuous_subtype_val).continuousOn).add
        ((continuousOn_absPseudoSupportFun hK.isCPseudoCone.nonempty
          hK.isCPseudoCone.subset).comp continuous_subtype_val.continuousOn fun u hu ↦ hϖ_sub hu)
    obtain ⟨u_max, hu_max, hmax⟩ := hϖ_cpt.exists_isMaxOn hϖ_ne hcont
    set δ : ℝ := -(⟪x, u_max.1⟫ + absPseudoSupportFun K u_max.1)
    have hδ : 0 < δ := neg_pos.mpr (hlt_all u_max hu_max)
    obtain ⟨r₀, hr₀, hball_C⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_in.2)
    have hball_K : Metric.ball x (min r₀ δ) ⊆ K := by
      intro z hz
      rw [Metric.mem_ball] at hz
      rw [hK.eq_inter]
      refine ⟨hball_C (Metric.mem_ball.mpr (hz.trans_le (min_le_left _ _))), ?_⟩
      rw [Set.mem_iInter₂]
      intro u huϖ
      rw [mem_pseudoSupportHalfspace, real_inner_comm]
      have hcs := inner_sphere_le_norm u (z - x)
      rw [inner_sub_right] at hcs
      have hdist : ‖z - x‖ < δ := (dist_eq_norm z x) ▸ (hz.trans_le (min_le_right _ _))
      have hmax_u : ⟪u.1, x⟫ + absPseudoSupportFun K u.1 ≤ -δ := by
        dsimp [δ]
        rw [real_inner_comm]
        linarith [show ⟪x, u.1⟫ + absPseudoSupportFun K u.1 ≤
          ⟪x, u_max.1⟫ + absPseudoSupportFun K u_max.1 from hmax huϖ]
      rw [absPseudoSupportFun_def] at hmax_u
      linarith
    exact hx_in.1.2 (mem_interior_iff_mem_nhds.mpr
      (Metric.mem_nhds_iff.mpr ⟨min r₀ δ, lt_min hr₀ hδ, hball_K⟩))
  obtain ⟨u₀, hu₀ϖ, hu₀_eq⟩ := hex_u
  have hnor : IsPseudoOuterNormal K x u₀.1 := by
    refine ⟨hx_in.1, norm_eq_of_mem_sphere u₀, fun z hz ↦ ?_⟩
    rw [inner_sub_left, hu₀_eq, real_inner_comm u₀.1 z]
    linarith [inner_le_pseudoSupportFun hK.isCPseudoCone.subset (interior_subset (hϖ_sub hu₀ϖ)) hz]
  have huniq : radialGaussMapPC K w = u₀ := by
    apply Subtype.ext
    exact congrArg Subtype.val
      (eq_sphericalImageMap_of_isPseudoOuterNormal ⟨hx_in.1, hw_reg⟩ hnor).symm
  rwa [huniq]

/-- For `K ∈ K(C, ϖ)` (`ϖ ⊆ omegaDualCone C` compact), `weightedSurfaceAreaMeasure C K Θ` is
supported on `ϖ`: its measure of `{u : omegaDualCone C | u.1 ∉ ϖ}` vanishes. -/
theorem weightedSurfaceAreaMeasure_compl_eq_zero_of_isCDetermined
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {ϖ : Set (Metric.sphere (0 : E) 1)} (hϖ_cpt : IsCompact ϖ) (hϖ_sub : ϖ ⊆ omegaDualCone C)
    {K : Set E} (hK : IsCDetermined C ϖ K)
    {Θ : E → ℝ} {q : ℝ} (_hΘ : IsWeightDensity C q Θ) :
    weightedSurfaceAreaMeasure C K Θ {u : omegaDualCone C | u.1 ∉ ϖ} = 0 := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hK.isCPseudoCone.isPseudoCone
  have hϖ_closed : IsClosed ϖ := hϖ_cpt.isClosed
  have hs_meas : MeasurableSet {u : omegaDualCone C | u.1 ∉ ϖ} :=
    (hϖ_closed.preimage continuous_subtype_val).isOpen_compl.measurableSet
  rw [weightedSurfaceAreaMeasure_apply hsal hint hK.isCPseudoCone Θ hs_meas]
  have hemp : nuPreimage C K (coeDualSet C {u : omegaDualCone C | u.1 ∉ ϖ}) = ∅ := by
    ext y
    simp only [mem_nuPreimage, mem_smoothInnerBoundary, coeDualSet_def, mem_image,
      Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨⟨hy_if, hy_ns⟩, _⟩ ⟨_, ⟨u, hu_not, rfl⟩, hnor⟩
    obtain ⟨v, hv_om, rfl⟩ : y ∈ pseudoRadialMap K '' omegaCone C :=
      (pseudoRadialMap_image_omegaCone_eq_innerFrontier hK.isCPseudoCone).symm ▸ hy_if
    have hv_reg : v ∉ singularRadialDirs K := fun hv_sing ↦ hy_ns hv_sing
    have hα_eq : radialGaussMapPC K v = u.1 :=
      (eq_sphericalImageMap_of_isPseudoOuterNormal ⟨hy_if.1, hy_ns⟩ hnor).symm
    exact hu_not (hα_eq ▸ radialGaussMapPC_mem_of_isCDetermined hϖ_cpt hϖ_sub hK hv_om hv_reg)
  rw [hemp, setLIntegral_empty]

/-- Bundling a finite measure on a measurable space as `MeasureTheory.FiniteMeasure`. -/
def mkFiniteMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h : IsFiniteMeasure μ) : FiniteMeasure Ω := ⟨μ, h⟩

/-- **Lemma 2 (`\label{L3.1w}`)**: if $\varpi \subset \Omega_{C^\circ}$ is nonempty and compact and
$K_j \in \mathcal{K}(C, \varpi)$ ($j \in \mathbb{N}_0$) satisfy $K_j \to K_0$, then
$S_{n-1}^\Theta(K_j, \cdot) \xrightarrow{w} S_{n-1}^\Theta(K_0, \cdot)$. -/
theorem tendsto_weightedSurfaceAreaMeasure_of_isCDetermined
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {v : E} (hv : -v ∈ interior (polarCone C : Set E))
    {ϖ : Set (Metric.sphere (0 : E) 1)} (hϖ_ne : ϖ.Nonempty) (hϖ_cpt : IsCompact ϖ)
    (hϖ_sub : ϖ ⊆ omegaDualCone C)
    {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCDetermined C ϖ (Kseq j)) (hK₀ : IsCDetermined C ϖ K₀)
    (hlim : TendstoPseudoCone C v Kseq K₀)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ) :
    Tendsto
      (fun j ↦ mkFiniteMeasure (weightedSurfaceAreaMeasure C (Kseq j) Θ)
        (isFiniteMeasure_weightedSurfaceAreaMeasure hsal hint (hKseq j).isCPseudoCone hΘ))
      atTop
      (nhds (mkFiniteMeasure (weightedSurfaceAreaMeasure C K₀ Θ)
        (isFiniteMeasure_weightedSurfaceAreaMeasure hsal hint hK₀.isCPseudoCone hΘ))) := by
  classical
  have : Nontrivial E := nontrivial_of_isPseudoCone hK₀.isCPseudoCone.isPseudoCone
  have hC_ne : ∃ p ∈ C, p ≠ 0 := by
    obtain ⟨w, hw⟩ := hK₀.isCPseudoCone.nonempty
    exact ⟨w, hK₀.isCPseudoCone.subset hw, fun h0 ↦ hK₀.isCPseudoCone.zero_notMem (h0 ▸ hw)⟩
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hunif := tendstoUniformlyOn_absPseudoSupportFun hv hϖ_cpt hϖ_sub
    (fun j ↦ (hKseq j).isCPseudoCone) hK₀.isCPseudoCone hlim
  obtain ⟨m₁, hm₁_pos, hm₁⟩ :=
    exists_pos_le_absPseudoSupportFun_of_isCDetermined hϖ_cpt hϖ_sub hK₀
  have hcont₀ : ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦ absPseudoSupportFun K₀ u.1) ϖ :=
    (continuousOn_absPseudoSupportFun hK₀.isCPseudoCone.nonempty
      hK₀.isCPseudoCone.subset).comp continuous_subtype_val.continuousOn fun u hu ↦ hϖ_sub hu
  obtain ⟨u_max, hu_max_ϖ, hM₁⟩ := hϖ_cpt.exists_isMaxOn hϖ_ne hcont₀
  set m₀ : ℝ := m₁ / 2
  set M₀ : ℝ := absPseudoSupportFun K₀ u_max.1 + m₁ / 2
  have hm₀_pos : 0 < m₀ := half_pos hm₁_pos
  have hM₀_pos : 0 < M₀ := by
    dsimp [M₀]; linarith [absPseudoSupportFun_pos hK₀.isCPseudoCone (hϖ_sub hu_max_ϖ)]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hunif) (m₁ / 2) hm₀_pos)
  have hsupp_bounds : ∀ j ≥ N₀, ∀ u ∈ ϖ,
      m₀ ≤ absPseudoSupportFun (Kseq j) u.1 ∧ absPseudoSupportFun (Kseq j) u.1 ≤ M₀ := by
    intro j hj u huϖ
    have hdist := hN₀ j hj u huϖ
    rw [Real.dist_eq, abs_lt] at hdist
    have hlow := hm₁ u huϖ
    have hhigh : absPseudoSupportFun K₀ u.1 ≤ absPseudoSupportFun K₀ u_max.1 := hM₁ huϖ
    dsimp [m₀, M₀]; constructor <;> linarith
  have hsupp₀_bounds : ∀ u ∈ ϖ,
      m₀ ≤ absPseudoSupportFun K₀ u.1 ∧ absPseudoSupportFun K₀ u.1 ≤ M₀ := fun u huϖ ↦ by
    have hlow := hm₁ u huϖ
    have hhigh : absPseudoSupportFun K₀ u.1 ≤ absPseudoSupportFun K₀ u_max.1 := hM₁ huϖ
    dsimp [m₀, M₀]; constructor <;> linarith
  obtain ⟨a, ha, ha_bound⟩ :=
    exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone hϖ_cpt hϖ_sub
  obtain ⟨m_Θ, M_Θ, hm_Θ_pos, _, hΘ_bounds⟩ := hΘ.exists_bounds_sphere hC_ne
  have hrad_bounds : ∀ {K : Set E}, IsCDetermined C ϖ K →
      (∀ u ∈ ϖ, m₀ ≤ absPseudoSupportFun K u.1 ∧ absPseudoSupportFun K u.1 ≤ M₀) →
      ∀ w ∈ omegaCone C, m₀ ≤ pseudoRadialFun K w.1 ∧ pseudoRadialFun K w.1 ≤ M₀ / a := by
    intro K hK hsb w hw
    have hwC : w.1 ∈ C := interior_subset hw
    have hw0 : w.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere w; simp [h0] at h1
    have hinv := inv_pseudoRadialFun_coneWulffShape hϖ_ne hϖ_cpt hϖ_sub
      ((continuousOn_absPseudoSupportFun hK.isCPseudoCone.nonempty
        hK.isCPseudoCone.subset).comp continuous_subtype_val.continuousOn fun u hu ↦ hϖ_sub hu)
      (fun u hu ↦ absPseudoSupportFun_pos hK.isCPseudoCone (hϖ_sub hu)) hw
    change (pseudoRadialFun (coneWulffShape C ϖ (fun u ↦ absPseudoSupportFun K u.1)) w.1)⁻¹ =
      sInf ((fun u : Metric.sphere (0 : E) 1 ↦ |⟪w.1, u.1⟫| / absPseudoSupportFun K u.1) '' ϖ)
      at hinv
    rw [coneWulffShape_absPseudoSupportFun_eq hK] at hinv
    have hleast := isLeast_inv_pseudoRadialFun_coneWulffShape hϖ_ne hϖ_cpt hϖ_sub
      ((continuousOn_absPseudoSupportFun hK.isCPseudoCone.nonempty
        hK.isCPseudoCone.subset).comp continuous_subtype_val.continuousOn fun u hu ↦ hϖ_sub hu)
      (fun u hu ↦ absPseudoSupportFun_pos hK.isCPseudoCone (hϖ_sub hu)) hw
    change IsLeast ((fun u : Metric.sphere (0 : E) 1 ↦
      |⟪w.1, u.1⟫| / absPseudoSupportFun K u.1) '' ϖ)
      (pseudoRadialFun (coneWulffShape C ϖ (fun u ↦ absPseudoSupportFun K u.1)) w.1)⁻¹ at hleast
    rw [coneWulffShape_absPseudoSupportFun_eq hK] at hleast
    obtain ⟨u₀, hu₀ϖ⟩ := hϖ_ne
    have hρ_pos : 0 < pseudoRadialFun K w.1 :=
      (exists_smul_eq_pseudoRadialFun hK.isCPseudoCone.isPseudoCone
        (interior_cone_subset_radialConeDomain hK.isCPseudoCone hw)).1
    have hinv_le : (pseudoRadialFun K w.1)⁻¹ ≤ m₀⁻¹ := by
      calc (pseudoRadialFun K w.1)⁻¹ ≤ |⟪w.1, u₀.1⟫| / absPseudoSupportFun K u₀.1 :=
            hleast.2 ⟨u₀, hu₀ϖ, rfl⟩
        _ ≤ 1 / m₀ := by
            have hcs : |⟪w.1, u₀.1⟫| ≤ 1 :=
              (abs_real_inner_le_norm w.1 u₀.1).trans
                (by rw [norm_eq_of_mem_sphere w, norm_eq_of_mem_sphere u₀, mul_one])
            exact div_le_div₀ zero_le_one hcs hm₀_pos (hsb u₀ hu₀ϖ).1
        _ = m₀⁻¹ := one_div m₀
    have ha_le_inv : a / M₀ ≤ (pseudoRadialFun K w.1)⁻¹ := by
      rw [hinv]
      refine le_csInf ⟨|⟪w.1, u₀.1⟫| / absPseudoSupportFun K u₀.1, u₀, hu₀ϖ, rfl⟩ ?_
      rintro _ ⟨u, huϖ, rfl⟩
      have ha_w : a ≤ |⟪w.1, u.1⟫| := by
        have h1 := ha_bound w.1 hwC u huϖ
        rw [norm_eq_of_mem_sphere w, mul_one] at h1
        exact h1.trans (neg_le_abs _)
      exact div_le_div₀ (abs_nonneg _) ha_w (hm₀_pos.trans_le (hsb u huϖ).1) (hsb u huϖ).2
    refine ⟨(inv_le_inv₀ hρ_pos hm₀_pos).mp hinv_le, ?_⟩
    have h1 := (inv_le_inv₀ (inv_pos.mpr hρ_pos) (div_pos ha hM₀_pos)).mpr ha_le_inv
    rwa [inv_inv, inv_div] at h1
  let F : ℕ → Metric.sphere (0 : E) 1 → ℝ := fun j w ↦
    (if hv_dual : radialGaussMapPC (Kseq j) w ∈ omegaDualCone C then
      g ⟨radialGaussMapPC (Kseq j) w, hv_dual⟩ else 0) *
      (Θ (pseudoRadialMap (Kseq j) w) *
        (pseudoRadialFun (Kseq j) w.1 ^ (Module.finrank ℝ E - 1) /
          |⟪w.1, (radialGaussMapPC (Kseq j) w).1⟫|))
  let F₀ : Metric.sphere (0 : E) 1 → ℝ := fun w ↦
    (if hv_dual : radialGaussMapPC K₀ w ∈ omegaDualCone C then
      g ⟨radialGaussMapPC K₀ w, hv_dual⟩ else 0) *
      (Θ (pseudoRadialMap K₀ w) *
        (pseudoRadialFun K₀ w.1 ^ (Module.finrank ℝ E - 1) /
          |⟪w.1, (radialGaussMapPC K₀ w).1⟫|))
  have hint_eq : ∀ j, ∫ u, g u ∂weightedSurfaceAreaMeasure C (Kseq j) Θ =
      ∫ w in omegaCone C, F j w ∂(volume : Measure E).toSphere := by
    intro j
    rw [← setIntegral_univ,
      integral_weightedSurfaceAreaMeasure_eq_integral_omegaCone hsal hint (hKseq j).isCPseudoCone
        (fun _ hy ↦ hΘ.nonneg hy) hΘ.continuousOn MeasurableSet.univ g.continuous.measurable]
    have hpre : omegaCone C ∩ (radialGaussMapPC (Kseq j)) ⁻¹' coeDualSet C Set.univ =
        omegaCone C ∩ {w | radialGaussMapPC (Kseq j) w ∈ omegaDualCone C} := by
      ext w; simp [coeDualSet_def]
    rw [hpre]
    have hnull_out : ((volume : Measure E).toSphere)
        (omegaCone C \
          (omegaCone C ∩ {w | radialGaussMapPC (Kseq j) w ∈ omegaDualCone C})) = 0 := by
      refine measure_mono_null (fun w hw ↦ ?_)
        (toSphere_singularRadialDirs_eq_zero (hKseq j).isCPseudoCone)
      by_contra hreg
      exact hw.2 ⟨hw.1, hϖ_sub (radialGaussMapPC_mem_of_isCDetermined hϖ_cpt hϖ_sub
        (hKseq j) hw.1 hreg)⟩
    have hae_set : (omegaCone C ∩ {w | radialGaussMapPC (Kseq j) w ∈ omegaDualCone C})
        =ᵐ[(volume : Measure E).toSphere] omegaCone C := by
      rw [MeasureTheory.ae_eq_set]
      exact ⟨measure_mono_null (fun _ h ↦ False.elim (h.2 h.1.1)) measure_empty, hnull_out⟩
    rw [setIntegral_congr_set hae_set]
  have hint₀_eq : ∫ u, g u ∂weightedSurfaceAreaMeasure C K₀ Θ =
      ∫ w in omegaCone C, F₀ w ∂(volume : Measure E).toSphere := by
    rw [← setIntegral_univ,
      integral_weightedSurfaceAreaMeasure_eq_integral_omegaCone hsal hint hK₀.isCPseudoCone
        (fun _ hy ↦ hΘ.nonneg hy) hΘ.continuousOn MeasurableSet.univ g.continuous.measurable]
    have hpre : omegaCone C ∩ (radialGaussMapPC K₀) ⁻¹' coeDualSet C Set.univ =
        omegaCone C ∩ {w | radialGaussMapPC K₀ w ∈ omegaDualCone C} := by
      ext w; simp [coeDualSet_def]
    rw [hpre]
    have hnull_out : ((volume : Measure E).toSphere)
        (omegaCone C \ (omegaCone C ∩ {w | radialGaussMapPC K₀ w ∈ omegaDualCone C})) = 0 := by
      refine measure_mono_null (fun w hw ↦ ?_)
        (toSphere_singularRadialDirs_eq_zero hK₀.isCPseudoCone)
      by_contra hreg
      exact hw.2 ⟨hw.1, hϖ_sub (radialGaussMapPC_mem_of_isCDetermined hϖ_cpt hϖ_sub
        hK₀ hw.1 hreg)⟩
    have hae_set : (omegaCone C ∩ {w | radialGaussMapPC K₀ w ∈ omegaDualCone C})
        =ᵐ[(volume : Measure E).toSphere] omegaCone C := by
      rw [MeasureTheory.ae_eq_set]
      exact ⟨measure_mono_null (fun _ h ↦ False.elim (h.2 h.1.1)) measure_empty, hnull_out⟩
    rw [setIntegral_congr_set hae_set]
  change Tendsto (fun j ↦ ∫ u, g u ∂weightedSurfaceAreaMeasure C (Kseq j) Θ) atTop
    (nhds (∫ u, g u ∂weightedSurfaceAreaMeasure C K₀ Θ))
  have hint_fun_eq : (fun j ↦ ∫ u, g u ∂weightedSurfaceAreaMeasure C (Kseq j) Θ) =
      (fun j ↦ ∫ w in omegaCone C, F j w ∂(volume : Measure E).toSphere) := funext hint_eq
  rw [hint_fun_eq, hint₀_eq]
  set μ_om : Measure (Metric.sphere (0 : E) 1) :=
    ((volume : Measure E).toSphere).restrict (omegaCone C)
  have hF_meas : ∀ j, AEStronglyMeasurable (F (j + N₀)) μ_om := by
    intro j
    obtain ⟨N_sing, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null
      (toSphere_singularRadialDirs_eq_zero (hKseq (j + N₀)).isCPseudoCone)
    let U : Set (Metric.sphere (0 : E) 1) :=
      omegaCone C \ singularRadialDirs (Kseq (j + N₀))
    let U' : Set (Metric.sphere (0 : E) 1) := omegaCone C \ N_sing
    have hU'_sub : U' ⊆ U := Set.sdiff_subset_sdiff_right hN_sub
    have hU'_meas : MeasurableSet U' := (isOpen_omegaCone C).measurableSet.diff hN_meas
    have hμ_U' : μ_om = ((volume : Measure E).toSphere).restrict U' := by
      refine Measure.restrict_congr_set ?_
      rw [MeasureTheory.ae_eq_set]
      have hsub1 : U' \ omegaCone C ⊆ ∅ := (Set.sdiff_eq_empty.mpr Set.sdiff_subset).subset
      have hsub2 : omegaCone C \ U' ⊆ N_sing := by
        intro w hw
        by_contra hnot
        exact hw.2 ⟨hw.1, hnot⟩
      exact ⟨measure_mono_null hsub2 hN_null, measure_mono_null hsub1 measure_empty⟩
    have hcont_U : ContinuousOn (F (j + N₀)) U := by
      have hα_cont := continuousOn_radialGaussMapPC (hKseq (j + N₀)).isCPseudoCone hint
      have hα_dual : ∀ w ∈ U, radialGaussMapPC (Kseq (j + N₀)) w ∈ omegaDualCone C :=
        fun w hw ↦ hϖ_sub (radialGaussMapPC_mem_of_isCDetermined hϖ_cpt hϖ_sub
          (hKseq (j + N₀)) hw.1 hw.2)
      let αU : U → Metric.sphere (0 : E) 1 := U.domRestrict (radialGaussMapPC (Kseq (j + N₀)))
      have hαU_cont : Continuous αU := hα_cont.domRestrict
      let gU : U → ℝ := fun w ↦ g ⟨αU w, hα_dual w.1 w.2⟩
      have hgU_cont : Continuous gU :=
        g.continuous.comp (Continuous.subtype_mk hαU_cont fun w ↦ hα_dual w.1 w.2)
      have h1 : ContinuousOn (fun w ↦ if hv_dual : radialGaussMapPC (Kseq (j + N₀)) w ∈
          omegaDualCone C then g ⟨radialGaussMapPC (Kseq (j + N₀)) w, hv_dual⟩ else 0) U :=
        (continuousOn_iff_continuous_domRestrict.mpr (by
          convert hgU_cont using 1
          ext ⟨w, hw⟩
          dsimp [Set.domRestrict]
          simp only [hα_dual w hw, ↓reduceDIte]
          rfl))
      have h2 : ContinuousOn (fun w ↦ Θ (pseudoRadialMap (Kseq (j + N₀)) w)) U := by
        refine hΘ.continuousOn.comp
          ((continuousOn_pseudoRadialMap (hKseq (j + N₀)).isCPseudoCone).mono Set.sdiff_subset)
          fun w hw ↦ ?_
        have hfr := pseudoRadialMap_mem_innerFrontier (hKseq (j + N₀)).isCPseudoCone hw.1
        exact ⟨interior_subset hfr.2, fun h0 ↦ (hKseq (j + N₀)).isCPseudoCone.zero_notMem
          (h0 ▸ (hKseq (j + N₀)).isCPseudoCone.isClosed.frontier_subset hfr.1)⟩
      have h3 : ContinuousOn (fun w ↦
          pseudoRadialFun (Kseq (j + N₀)) w.1 ^ (Module.finrank ℝ E - 1) /
            |⟪w.1, (radialGaussMapPC (Kseq (j + N₀)) w).1⟫|) U :=
        ContinuousOn.div
          (((continuousOn_pseudoRadialFun_omegaCone (hKseq (j + N₀)).isCPseudoCone).mono
            Set.sdiff_subset).pow _)
          (continuous_abs.comp_continuousOn
            (ContinuousOn.inner continuous_subtype_val.continuousOn
              (continuous_subtype_val.comp_continuousOn hα_cont)))
          fun w hw ↦ (abs_inner_radialGaussMapPC_pos (hKseq (j + N₀)).isCPseudoCone hw.1).ne'
      exact h1.mul (h2.mul h3)
    rw [hμ_U']
    exact (hcont_U.mono hU'_sub).aestronglyMeasurable hU'_meas
  set C_dom : ℝ := ‖g‖ * ((m₀ ^ (-q) * M_Θ) * ((M₀ / a) ^ (Module.finrank ℝ E - 1) / a))
  have hbound_int : Integrable (fun _ : Metric.sphere (0 : E) 1 ↦ C_dom) μ_om :=
    integrable_const C_dom
  have hF_bound : ∀ j, ∀ᵐ w ∂μ_om, ‖F (j + N₀) w‖ ≤ C_dom := by
    intro j
    have hsing_ae : ∀ᵐ w ∂(volume : Measure E).toSphere,
        w ∉ singularRadialDirs (Kseq (j + N₀)) := by
      rw [ae_iff]
      simp only [not_not, Set.ofPred_mem_eq]
      exact toSphere_singularRadialDirs_eq_zero (hKseq (j + N₀)).isCPseudoCone
    rw [ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
    filter_upwards [hsing_ae] with w hw_reg hw_om
    have hmem_ϖ := radialGaussMapPC_mem_of_isCDetermined hϖ_cpt hϖ_sub (hKseq (j + N₀))
      hw_om hw_reg
    have hrad := hrad_bounds (hKseq (j + N₀)) (hsupp_bounds (j + N₀) (Nat.le_add_left N₀ j)) w hw_om
    have hwC : w.1 ∈ C := interior_subset hw_om
    have hw0 : w.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere w; simp [h0] at h1
    have hρ_pos : 0 < pseudoRadialFun (Kseq (j + N₀)) w.1 := hm₀_pos.trans_le hrad.1
    have hΘ_le : Θ (pseudoRadialMap (Kseq (j + N₀)) w) ≤ m₀ ^ (-q) * M_Θ := by
      change Θ (pseudoRadialFun (Kseq (j + N₀)) w.1 • w.1) ≤ _
      rw [hΘ.smul_pos ⟨hwC, hw0⟩ hρ_pos]
      have hpow_le : pseudoRadialFun (Kseq (j + N₀)) w.1 ^ (-q) ≤ m₀ ^ (-q) := by
        have h1 : (1 : ℝ) ≤ Module.finrank ℝ E := by
          exact_mod_cast Nat.succ_le_of_lt Module.finrank_pos
        exact Real.rpow_le_rpow_of_nonpos hm₀_pos hrad.1 (by linarith [hΘ.finrank_sub_one_lt])
      exact mul_le_mul hpow_le (hΘ_bounds w hwC).2 (hΘ.nonneg ⟨hwC, hw0⟩) (by positivity)
    have hinner_ge : a ≤ |⟪w.1, (radialGaussMapPC (Kseq (j + N₀)) w).1⟫| := by
      have h1 := ha_bound w.1 hwC (radialGaussMapPC (Kseq (j + N₀)) w) hmem_ϖ
      rw [norm_eq_of_mem_sphere w, mul_one] at h1
      exact h1.trans (neg_le_abs _)
    have hΘ_nn : 0 ≤ Θ (pseudoRadialMap (Kseq (j + N₀)) w) := by
      change 0 ≤ Θ (pseudoRadialFun (Kseq (j + N₀)) w.1 • w.1)
      rw [hΘ.smul_pos ⟨hwC, hw0⟩ hρ_pos]
      exact mul_nonneg (Real.rpow_nonneg hρ_pos.le _) (hΘ.nonneg ⟨hwC, hw0⟩)
    have hfrac_le : pseudoRadialFun (Kseq (j + N₀)) w.1 ^ (Module.finrank ℝ E - 1) /
        |⟪w.1, (radialGaussMapPC (Kseq (j + N₀)) w).1⟫| ≤
        (M₀ / a) ^ (Module.finrank ℝ E - 1) / a :=
      div_le_div₀ (pow_nonneg (by positivity) _)
        (pow_le_pow_left₀ hρ_pos.le hrad.2 _) ha hinner_ge
    have hg_le : ‖if hv_dual : radialGaussMapPC (Kseq (j + N₀)) w ∈ omegaDualCone C then
        g ⟨radialGaussMapPC (Kseq (j + N₀)) w, hv_dual⟩ else 0‖ ≤ ‖g‖ := by
      split_ifs with hv_dual
      · exact g.norm_coe_le_norm _
      · simp
    dsimp [F]
    rw [abs_mul, abs_of_nonneg (mul_nonneg hΘ_nn
      (div_nonneg (pow_nonneg hρ_pos.le _) (abs_nonneg _)))]
    have hM_Θ_nn : 0 ≤ M_Θ :=
      (hm_Θ_pos.trans_le (hΘ_bounds w hwC).1).le.trans (hΘ_bounds w hwC).2
    exact mul_le_mul hg_le (mul_le_mul hΘ_le hfrac_le (div_nonneg (pow_nonneg hρ_pos.le _)
      (abs_nonneg _)) (mul_nonneg (Real.rpow_nonneg hm₀_pos.le _) hM_Θ_nn))
      (mul_nonneg hΘ_nn (div_nonneg (pow_nonneg hρ_pos.le _) (abs_nonneg _))) (norm_nonneg g)
  have hF_lim : ∀ᵐ w ∂μ_om, Tendsto (fun j ↦ F (j + N₀) w) atTop (nhds (F₀ w)) := by
    have hsing₀_ae : ∀ᵐ w ∂(volume : Measure E).toSphere, w ∉ singularRadialDirs K₀ := by
      rw [ae_iff]
      simp only [not_not, Set.ofPred_mem_eq]
      exact toSphere_singularRadialDirs_eq_zero hK₀.isCPseudoCone
    have hsing_seq_ae : ∀ᵐ w ∂(volume : Measure E).toSphere,
        ∀ j, w ∉ singularRadialDirs (Kseq j) := by
      rw [ae_all_iff]
      intro j
      rw [ae_iff]
      simp only [not_not, Set.ofPred_mem_eq]
      exact toSphere_singularRadialDirs_eq_zero (hKseq j).isCPseudoCone
    rw [ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
    filter_upwards [hsing₀_ae, hsing_seq_ae] with w hw₀_reg hw_reg hw_om
    have hwC : w.1 ∈ C := interior_subset hw_om
    have hw0 : w.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere w; simp [h0] at h1
    have hshift_mono : StrictMono (fun k ↦ k + N₀) := fun _ _ hab ↦ Nat.add_lt_add_right hab N₀
    have hρ_lim : Tendsto (fun j ↦ pseudoRadialFun (Kseq (j + N₀)) w.1) atTop
        (nhds (pseudoRadialFun K₀ w.1)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      by_contra hnot
      rw [Metric.tendsto_nhds] at hnot
      push Not at hnot
      obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
      have hex_sub : ∀ k : ℕ, ∃ j ≥ k,
          ε₀ ≤ dist (pseudoRadialFun (Kseq (j + N₀)) w.1) (pseudoRadialFun K₀ w.1) := by
        intro k
        obtain ⟨j, hj, hjk⟩ := (hfreq.and_eventually (eventually_ge_atTop k)).exists
        refine ⟨j, hjk, ?_⟩
        simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hj
      let φ : ℕ → ℕ := Nat.rec (hex_sub 0).choose fun _ prev ↦ (hex_sub (prev + 1)).choose
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
        have hspec := (hex_sub (φ k + 1)).choose_spec.1
        change φ k < (hex_sub (φ k + 1)).choose
        omega
      have hφ_far : ∀ k, ε₀ ≤ dist (pseudoRadialFun (Kseq (φ k + N₀)) w.1)
          (pseudoRadialFun K₀ w.1) := by
        intro k
        cases k with
        | zero => exact (hex_sub 0).choose_spec.2
        | succ k => exact (hex_sub (φ k + 1)).choose_spec.2
      have hρ_in_Icc : ∀ k, pseudoRadialFun (Kseq (φ k + N₀)) w.1 ∈ Set.Icc m₀ (M₀ / a) :=
        fun k ↦ hrad_bounds (hKseq (φ k + N₀))
          (hsupp_bounds (φ k + N₀) (Nat.le_add_left N₀ _)) w hw_om
      obtain ⟨r_star, hr_star_Icc, ψ, hψ_mono, hr_lim⟩ := isCompact_Icc.tendsto_subseq hρ_in_Icc
      have hr_star_eq : r_star = pseudoRadialFun K₀ w.1 := by
        obtain ⟨t₀, ht₀, hcap_seq, hcap₀, hhd⟩ := hlim
        set t_cap : ℝ := max (t₀ + 1) ((M₀ / a + 1) * ‖v‖ + 1)
        have ht₀_le : t₀ ≤ t_cap := (by linarith : t₀ ≤ t₀ + 1).trans (le_max_left _ _)
        have hfin_cap : ∀ j,
            hausdorffEDist (Kseq j ∩ coneCap C v t_cap) (K₀ ∩ coneCap C v t_cap) ≠ ⊤ := fun j ↦
          hausdorffEDist_ne_top_of_nonempty_of_bounded
            ((hcap_seq j).mono (Set.inter_subset_inter_right _ (coneCap_mono C v ht₀_le)))
            (hcap₀.mono (Set.inter_subset_inter_right _ (coneCap_mono C v ht₀_le)))
            ((isCompact_coneCap hv t_cap).isBounded.subset Set.inter_subset_right)
            ((isCompact_coneCap hv t_cap).isBounded.subset Set.inter_subset_right)
        have hidx_mono : StrictMono (fun k ↦ φ (ψ k) + N₀) :=
          hshift_mono.comp (hφ_mono.comp hψ_mono)
        have hr_mem : r_star • w.1 ∈ K₀ := by
          have hcl : IsClosed (K₀ ∩ coneCap C v t_cap) :=
            hK₀.isCPseudoCone.isClosed.inter (isClosed_coneCap C v t_cap)
          have hmem_cap : r_star • w.1 ∈ K₀ ∩ coneCap C v t_cap := by
            rw [hcl.mem_iff_infDist_zero
              (hcap₀.mono (Set.inter_subset_inter_right _ (coneCap_mono C v ht₀_le)))]
            refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) infDist_nonneg
            rw [zero_add]
            have hev1 := (Metric.tendsto_nhds.mp (hr_lim.smul_const w.1)) (ε / 2) (half_pos hε)
            have hev2 := (Metric.tendsto_nhds.mp ((hhd t_cap ht₀_le).comp hidx_mono.tendsto_atTop))
              (ε / 2) (half_pos hε)
            obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
            have hk_mem : pseudoRadialFun (Kseq (φ (ψ k) + N₀)) w.1 • w.1 ∈
                Kseq (φ (ψ k) + N₀) ∩ coneCap C v t_cap := by
              have h1 := (exists_smul_eq_pseudoRadialFun
                (hKseq (φ (ψ k) + N₀)).isCPseudoCone.isPseudoCone
                (interior_cone_subset_radialConeDomain
                  (hKseq (φ (ψ k) + N₀)).isCPseudoCone hw_om)).2.1
              have hle_cap : pseudoRadialFun (Kseq (φ (ψ k) + N₀)) w.1 ≤ M₀ / a :=
                (hρ_in_Icc (ψ k)).2
              refine ⟨h1, (hKseq (φ (ψ k) + N₀)).isCPseudoCone.subset h1, ?_⟩
              rw [real_inner_smul_left]
              have hcs : ⟪w.1, v⟫ ≤ ‖w.1‖ * ‖v‖ :=
                (le_abs_self _).trans (abs_real_inner_le_norm w.1 v)
              rw [norm_eq_of_mem_sphere w, one_mul] at hcs
              have h2 : (M₀ / a + 1) * ‖v‖ + 1 ≤ t_cap := le_max_right _ _
              nlinarith [norm_nonneg v, hm₀_pos.trans_le (hρ_in_Icc (ψ k)).1]
            have hd : hausdorffDist (Kseq (φ (ψ k) + N₀) ∩ coneCap C v t_cap)
                (K₀ ∩ coneCap C v t_cap) < ε / 2 := by
              simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hk2
            obtain ⟨z, hzK₀, hyz⟩ := exists_dist_lt_of_hausdorffDist_lt hk_mem hd
              (hfin_cap (φ (ψ k) + N₀))
            refine (infDist_le_dist_of_mem hzK₀).trans ?_
            calc dist (r_star • w.1) z
                ≤ dist (r_star • w.1) (pseudoRadialFun (Kseq (φ (ψ k) + N₀)) w.1 • w.1) +
                  dist (pseudoRadialFun (Kseq (φ (ψ k) + N₀)) w.1 • w.1) z := dist_triangle _ _ _
              _ = dist (pseudoRadialFun (Kseq (φ (ψ k) + N₀)) w.1 • w.1) (r_star • w.1) +
                  dist (pseudoRadialFun (Kseq (φ (ψ k) + N₀)) w.1 • w.1) z := by rw [dist_comm]
              _ ≤ ε / 2 + ε / 2 := add_le_add hk1.le hyz.le
              _ = ε := add_halves ε
          exact hmem_cap.1
        have hle_r_star : pseudoRadialFun K₀ w.1 ≤ r_star :=
          (smul_mem_iff_pseudoRadialFun_le hK₀.isCPseudoCone.isPseudoCone
            (interior_cone_subset_radialConeDomain hK₀.isCPseudoCone hw_om)
            (hm₀_pos.trans_le hr_star_Icc.1)).mp hr_mem
        have hr_star_le : r_star ≤ pseudoRadialFun K₀ w.1 := by
          refine le_of_forall_pos_le_add fun δ₀ hδ₀ ↦ ?_
          set δ : ℝ := min δ₀ 1
          have hδ : 0 < δ := lt_min hδ₀ zero_lt_one
          have hδ_le : δ ≤ δ₀ := min_le_left _ _
          have hδ1 : δ ≤ 1 := min_le_right _ _
          suffices r_star ≤ pseudoRadialFun K₀ w.1 + δ by linarith
          set r : ℝ := pseudoRadialFun K₀ w.1 + δ / 2
          have hr_gt : pseudoRadialFun K₀ w.1 < r := lt_add_of_pos_right _ (half_pos hδ)
          have hr_pos : 0 < r :=
            lt_of_le_of_lt (pseudoRadialFun_nonneg K₀ w.1) hr_gt
          have hr_mem_K₀ : r • w.1 ∈ K₀ :=
            (smul_mem_iff_pseudoRadialFun_le hK₀.isCPseudoCone.isPseudoCone
              (interior_cone_subset_radialConeDomain hK₀.isCPseudoCone hw_om) hr_pos).mpr hr_gt.le
          obtain ⟨η, hη, hball_w⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw_om)
          set ε_ball : ℝ := (η / 2) * (δ / 4)
          have hε_ball : 0 < ε_ball := mul_pos (half_pos hη) (div_pos hδ (by norm_num))
          have hr_cap : r • w.1 ∈ K₀ ∩ coneCap C v t_cap := by
            refine ⟨hr_mem_K₀, C.smul_mem hwC hr_pos.le, ?_⟩
            have hle_M₀ : pseudoRadialFun K₀ w.1 ≤ M₀ / a :=
              (hrad_bounds hK₀ hsupp₀_bounds w hw_om).2
            have hr_le : r ≤ M₀ / a + 1 := by dsimp [r]; linarith
            rw [real_inner_smul_left]
            have hcs : ⟪w.1, v⟫ ≤ ‖w.1‖ * ‖v‖ :=
              (le_abs_self _).trans (abs_real_inner_le_norm w.1 v)
            rw [norm_eq_of_mem_sphere w, one_mul] at hcs
            have h2 : (M₀ / a + 1) * ‖v‖ + 1 ≤ t_cap := le_max_right _ _
            nlinarith [norm_nonneg v]
          have hev_m := (Metric.tendsto_nhds.mp ((hhd t_cap ht₀_le).comp hidx_mono.tendsto_atTop))
            ε_ball hε_ball
          have hlim_le : r_star ≤ r + δ / 4 := by
            refine le_of_tendsto hr_lim ?_
            filter_upwards [hev_m] with m hm
            have hd : hausdorffDist (Kseq (φ (ψ m) + N₀) ∩ coneCap C v t_cap)
                (K₀ ∩ coneCap C v t_cap) < ε_ball := by
              simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hm
            obtain ⟨zm, hzm_mem, hzm_dist⟩ := exists_dist_lt_of_hausdorffDist_lt' hr_cap hd
              (hfin_cap (φ (ψ m) + N₀))
            have hr'_mem : (r + δ / 4) • w.1 ∈ Kseq (φ (ψ m) + N₀) := by
              have hvec_mem : (r + δ / 4) • w.1 - zm ∈ C := by
                have hdir_ball : w.1 + (δ / 4)⁻¹ • (r • w.1 - zm) ∈ Metric.ball w.1 η := by
                  have hδ4_pos : 0 < δ / 4 := div_pos hδ (by norm_num)
                  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                    Real.norm_of_nonneg (inv_nonneg.mpr hδ4_pos.le)]
                  rw [dist_comm, dist_eq_norm] at hzm_dist
                  calc (δ / 4)⁻¹ * ‖r • w.1 - zm‖
                      < (δ / 4)⁻¹ * ((η / 2) * (δ / 4)) :=
                        mul_lt_mul_of_pos_left hzm_dist (inv_pos.mpr hδ4_pos)
                    _ = η / 2 := by field_simp
                    _ < η := half_lt_self hη
                have hscaled : (δ / 4) • (w.1 + (δ / 4)⁻¹ • (r • w.1 - zm)) ∈ C :=
                  C.smul_mem (hball_w hdir_ball) (div_nonneg hδ.le (by norm_num))
                have heq_vec : (δ / 4) • (w.1 + (δ / 4)⁻¹ • (r • w.1 - zm)) =
                    (r + δ / 4) • w.1 - zm := by
                  have hδ4_ne : δ / 4 ≠ 0 := (div_pos hδ (by norm_num)).ne'
                  rw [smul_add, smul_smul, mul_inv_cancel₀ hδ4_ne, one_smul]
                  module
                rwa [heq_vec] at hscaled
              have heq : (r + δ / 4) • w.1 = zm + ((r + δ / 4) • w.1 - zm) := by abel
              rw [heq]
              exact (hKseq (φ (ψ m) + N₀)).isCPseudoCone.add_mem_of_mem_cone hzm_mem.1 hvec_mem
            exact (smul_mem_iff_pseudoRadialFun_le (hKseq (φ (ψ m) + N₀)).isCPseudoCone.isPseudoCone
              (interior_cone_subset_radialConeDomain (hKseq (φ (ψ m) + N₀)).isCPseudoCone hw_om)
              (by positivity)).mp hr'_mem
          dsimp [r] at hlim_le
          linarith
        exact le_antisymm hr_star_le hle_r_star
      have hdist_lim := hr_lim.dist (tendsto_const_nhds (x := r_star))
      rw [hr_star_eq, dist_self] at hdist_lim
      obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hdist_lim) ε₀ hε₀).exists
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk
      exact not_lt_of_ge (hφ_far (ψ k)) hk
    have hα_lim : Tendsto (fun j ↦ radialGaussMapPC (Kseq (j + N₀)) w) atTop
        (nhds (radialGaussMapPC K₀ w)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      by_contra hnot
      rw [Metric.tendsto_nhds] at hnot
      push Not at hnot
      obtain ⟨ε₁, hε₁, hfreq⟩ := hnot
      have hex_sub : ∀ k : ℕ, ∃ j ≥ k,
          ε₁ ≤ dist (radialGaussMapPC (Kseq (j + N₀)) w) (radialGaussMapPC K₀ w) := by
        intro k
        obtain ⟨j, hj, hjk⟩ := (hfreq.and_eventually (eventually_ge_atTop k)).exists
        refine ⟨j, hjk, ?_⟩
        simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hj
      let σ : ℕ → ℕ := Nat.rec (hex_sub 0).choose fun _ prev ↦ (hex_sub (prev + 1)).choose
      have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ by
        have hspec := (hex_sub (σ k + 1)).choose_spec.1
        change σ k < (hex_sub (σ k + 1)).choose
        omega
      have hσ_far : ∀ k, ε₁ ≤ dist (radialGaussMapPC (Kseq (σ k + N₀)) w)
          (radialGaussMapPC K₀ w) := by
        intro k
        cases k with
        | zero => exact (hex_sub 0).choose_spec.2
        | succ k => exact (hex_sub (σ k + 1)).choose_spec.2
      have hα_in_ϖ : ∀ k, radialGaussMapPC (Kseq (σ k + N₀)) w ∈ ϖ := fun k ↦
        radialGaussMapPC_mem_of_isCDetermined hϖ_cpt hϖ_sub (hKseq (σ k + N₀)) hw_om
          (hw_reg (σ k + N₀))
      obtain ⟨u_star, hu_star_ϖ, τ, hτ_mono, hu_lim⟩ := hϖ_cpt.tendsto_subseq hα_in_ϖ
      have hu_star_dual : u_star ∈ omegaDualCone C := hϖ_sub hu_star_ϖ
      have hsub_mono : StrictMono (fun k ↦ σ (τ k)) := hσ_mono.comp hτ_mono
      have hu_val_lim : Tendsto (fun k ↦ (radialGaussMapPC (Kseq (σ (τ k) + N₀)) w).1) atTop
          (nhds u_star.1) :=
        (continuous_subtype_val.continuousAt.tendsto).comp hu_lim
      have hρ_sub_lim : Tendsto (fun k ↦ pseudoRadialFun (Kseq (σ (τ k) + N₀)) w.1) atTop
          (nhds (pseudoRadialFun K₀ w.1)) :=
        hρ_lim.comp hsub_mono.tendsto_atTop
      have hρ₀_pos : 0 < pseudoRadialFun K₀ w.1 :=
        hm₀_pos.trans_le (hrad_bounds hK₀ hsupp₀_bounds w hw_om).1
      have hsup_sub_lim : Tendsto
          (fun k ↦ absPseudoSupportFun (Kseq (σ (τ k) + N₀))
            (radialGaussMapPC (Kseq (σ (τ k) + N₀)) w).1)
          atTop (nhds (absPseudoSupportFun K₀ u_star.1)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hunif_ev := (Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε)
        have hcont₀ : ContinuousAt (fun u : Metric.sphere (0 : E) 1 ↦ absPseudoSupportFun K₀ u.1)
            u_star :=
          ((continuousOn_absPseudoSupportFun hK₀.isCPseudoCone.nonempty
            hK₀.isCPseudoCone.subset).comp continuous_subtype_val.continuousOn
            (fun _ hu ↦ hu)).continuousAt ((isOpen_omegaDualCone C).mem_nhds hu_star_dual)
        have hcont_ev := (Metric.tendsto_nhds.mp (hcont₀.tendsto.comp hu_lim)) (ε / 2) (half_pos hε)
        obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hunif_ev
        obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp hcont_ev
        refine eventually_atTop.mpr ⟨max K₁ K₂, fun k hk ↦ ?_⟩
        have hk1 : K₁ ≤ σ (τ k) + N₀ :=
          (le_max_left K₁ K₂).trans (hk.trans ((hsub_mono.id_le k).trans (Nat.le_add_right _ _)))
        have hk2 : K₂ ≤ k := (le_max_right K₁ K₂).trans hk
        have h1 := hK₁ (σ (τ k) + N₀) hk1 _ (hα_in_ϖ (τ k))
        have h2 := hK₂ k hk2
        rw [Real.dist_eq] at h1 h2 ⊢
        calc |absPseudoSupportFun (Kseq (σ (τ k) + N₀))
                (radialGaussMapPC (Kseq (σ (τ k) + N₀)) w).1 - absPseudoSupportFun K₀ u_star.1|
            ≤ |absPseudoSupportFun K₀ (radialGaussMapPC (Kseq (σ (τ k) + N₀)) w).1 -
                absPseudoSupportFun (Kseq (σ (τ k) + N₀))
                  (radialGaussMapPC (Kseq (σ (τ k) + N₀)) w).1| +
              |absPseudoSupportFun K₀ (radialGaussMapPC (Kseq (σ (τ k) + N₀)) w).1 -
                absPseudoSupportFun K₀ u_star.1| := by
              rw [abs_sub_comm (absPseudoSupportFun K₀ _)]
              exact abs_sub_le _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add h1 h2
          _ = ε := add_halves ε
      have hlhs_lim : Tendsto
          (fun k ↦ (pseudoRadialFun (Kseq (σ (τ k) + N₀)) w.1)⁻¹ *
            absPseudoSupportFun (Kseq (σ (τ k) + N₀))
              (radialGaussMapPC (Kseq (σ (τ k) + N₀)) w).1)
          atTop (nhds ((pseudoRadialFun K₀ w.1)⁻¹ * absPseudoSupportFun K₀ u_star.1)) :=
        (hρ_sub_lim.inv₀ hρ₀_pos.ne').mul hsup_sub_lim
      have hrhs_lim : Tendsto
          (fun k ↦ |⟪w.1, (radialGaussMapPC (Kseq (σ (τ k) + N₀)) w).1⟫|)
          atTop (nhds |⟪w.1, u_star.1⟫|) :=
        (continuous_abs.continuousAt.tendsto).comp
          ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hu_val_lim)
      have heq_seq : ∀ k,
          (pseudoRadialFun (Kseq (σ (τ k) + N₀)) w.1)⁻¹ *
            absPseudoSupportFun (Kseq (σ (τ k) + N₀))
              (radialGaussMapPC (Kseq (σ (τ k) + N₀)) w).1 =
          |⟪w.1, (radialGaussMapPC (Kseq (σ (τ k) + N₀)) w).1⟫| := fun k ↦
        (inv_pseudoRadialFun_mul_absPseudoSupportFun_eq_iff (hKseq (σ (τ k) + N₀)).isCPseudoCone
          hw_om (subset_closure (hϖ_sub (hα_in_ϖ (τ k))))).mpr
          (isPseudoOuterNormal_radialGaussMapPC (hKseq (σ (τ k) + N₀)).isCPseudoCone hw_om)
      have heq_lim :
          (pseudoRadialFun K₀ w.1)⁻¹ * absPseudoSupportFun K₀ u_star.1 = |⟪w.1, u_star.1⟫| :=
        tendsto_nhds_unique (by simpa only [heq_seq] using hlhs_lim) hrhs_lim
      have hnor₀ : IsPseudoOuterNormal K₀ (pseudoRadialMap K₀ w) u_star.1 :=
        (inv_pseudoRadialFun_mul_absPseudoSupportFun_eq_iff hK₀.isCPseudoCone hw_om
          (subset_closure hu_star_dual)).mp heq_lim
      have hu_eq : u_star = radialGaussMapPC K₀ w :=
        eq_sphericalImageMap_of_isPseudoOuterNormal
          ⟨(pseudoRadialMap_mem_innerFrontier hK₀.isCPseudoCone hw_om).1, hw₀_reg⟩ hnor₀
      have hdist_lim := hu_lim.dist (tendsto_const_nhds (x := u_star))
      rw [hu_eq, dist_self] at hdist_lim
      obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hdist_lim) ε₁ hε₁).exists
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk
      exact not_lt_of_ge (hσ_far (τ k)) hk
    have hα₀_dual : radialGaussMapPC K₀ w ∈ omegaDualCone C :=
      sphericalImageMap_mem_omegaDualCone_of_mem_smoothInnerBoundary
        ⟨⟨pseudoRadialMap_mem_innerFrontier hK₀.isCPseudoCone hw_om, hw₀_reg⟩,
          ⟨radialGaussMapPC K₀ w, radialGaussMapPC_mem_of_isCDetermined hϖ_cpt hϖ_sub hK₀ hw_om
            hw₀_reg |> hϖ_sub,
            isPseudoOuterNormal_radialGaussMapPC hK₀.isCPseudoCone hw_om⟩⟩
    have hα_ev_dual : ∀ᶠ j in atTop, radialGaussMapPC (Kseq (j + N₀)) w ∈ omegaDualCone C :=
      hα_lim.eventually ((isOpen_omegaDualCone C).mem_nhds hα₀_dual)
    have hg_lim : Tendsto
        (fun j ↦ if hv_dual : radialGaussMapPC (Kseq (j + N₀)) w ∈ omegaDualCone C then
          g ⟨radialGaussMapPC (Kseq (j + N₀)) w, hv_dual⟩ else 0)
        atTop (nhds (if hv_dual : radialGaussMapPC K₀ w ∈ omegaDualCone C then
          g ⟨radialGaussMapPC K₀ w, hv_dual⟩ else 0)) := by
      simp only [hα₀_dual, ↓reduceDIte]
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hα_ev_dual
      let u_seq : ℕ → omegaDualCone C := fun k ↦
        ⟨radialGaussMapPC (Kseq (k + N₂ + N₀)) w, hN₂ (k + N₂) (Nat.le_add_left N₂ k)⟩
      have hu_seq_lim : Tendsto u_seq atTop (nhds ⟨radialGaussMapPC K₀ w, hα₀_dual⟩) :=
        tendsto_subtype_rng.mpr (hα_lim.comp (tendsto_add_atTop_nat N₂))
      have hg_seq_lim : Tendsto (fun k ↦ g (u_seq k)) atTop
          (nhds (g ⟨radialGaussMapPC K₀ w, hα₀_dual⟩)) :=
        (g.continuous.continuousAt.tendsto).comp hu_seq_lim
      rw [Metric.tendsto_nhds] at hg_seq_lim ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hg_seq_lim ε hε)
      refine eventually_atTop.mpr ⟨N₁ + N₂, fun j hj ↦ ?_⟩
      have hj_ge_N₂ : N₂ ≤ j := (Nat.le_add_left N₂ N₁).trans hj
      have hj2 : radialGaussMapPC (Kseq (j + N₀)) w ∈ omegaDualCone C := hN₂ j hj_ge_N₂
      simp only [hj2, ↓reduceDIte]
      have hj_eq : j = (j - N₂) + N₂ := (Nat.sub_add_cancel hj_ge_N₂).symm
      have harg_eq : (⟨radialGaussMapPC (Kseq (j + N₀)) w, hj2⟩ : omegaDualCone C) =
          u_seq (j - N₂) := by
        apply Subtype.ext
        dsimp [u_seq]
        rw [← hj_eq]
      rw [harg_eq]
      exact hN₁ (j - N₂) (Nat.le_sub_of_add_le hj)
    have hrmap_lim : Tendsto (fun j ↦ pseudoRadialMap (Kseq (j + N₀)) w) atTop
        (nhds (pseudoRadialMap K₀ w)) :=
      hρ_lim.smul_const w.1
    have hrmap₀_mem : pseudoRadialMap K₀ w ∈ (C : Set E) \ {0} :=
      ⟨interior_subset (pseudoRadialMap_mem_innerFrontier hK₀.isCPseudoCone hw_om).2,
        fun h0 ↦ hK₀.isCPseudoCone.zero_notMem
          (h0 ▸ hK₀.isCPseudoCone.isClosed.frontier_subset
            (pseudoRadialMap_mem_innerFrontier hK₀.isCPseudoCone hw_om).1)⟩
    have hΘ_lim : Tendsto (fun j ↦ Θ (pseudoRadialMap (Kseq (j + N₀)) w)) atTop
        (nhds (Θ (pseudoRadialMap K₀ w))) :=
      (hΘ.continuousOn.continuousAt
        (Filter.mem_of_superset
          ((isOpen_interior.sdiff isClosed_singleton).mem_nhds
            ⟨(pseudoRadialMap_mem_innerFrontier hK₀.isCPseudoCone hw_om).2, hrmap₀_mem.2⟩)
          (Set.sdiff_subset_sdiff_left interior_subset))).tendsto.comp
        hrmap_lim
    have hden_lim : Tendsto (fun j ↦ |⟪w.1, (radialGaussMapPC (Kseq (j + N₀)) w).1⟫|) atTop
        (nhds |⟪w.1, (radialGaussMapPC K₀ w).1⟫|) :=
      (continuous_abs.continuousAt.tendsto).comp
        ((continuous_const.inner continuous_id).continuousAt.tendsto.comp
          ((continuous_subtype_val.continuousAt.tendsto).comp hα_lim))
    have hden₀_ne : |⟪w.1, (radialGaussMapPC K₀ w).1⟫| ≠ 0 :=
      (abs_inner_radialGaussMapPC_pos hK₀.isCPseudoCone hw_om).ne'
    have hfrac_lim : Tendsto
        (fun j ↦ pseudoRadialFun (Kseq (j + N₀)) w.1 ^ (Module.finrank ℝ E - 1) /
          |⟪w.1, (radialGaussMapPC (Kseq (j + N₀)) w).1⟫|)
        atTop
        (nhds (pseudoRadialFun K₀ w.1 ^ (Module.finrank ℝ E - 1) /
          |⟪w.1, (radialGaussMapPC K₀ w).1⟫|)) :=
      (hρ_lim.pow _).div hden_lim hden₀_ne
    exact hg_lim.mul (hΘ_lim.mul hfrac_lim)
  have hlim_shift :
      Tendsto (fun j ↦ ∫ w in omegaCone C, F (j + N₀) w ∂(volume : Measure E).toSphere)
        atTop (nhds (∫ w in omegaCone C, F₀ w ∂(volume : Measure E).toSphere)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C_dom) hF_meas hbound_int hF_bound hF_lim
  exact (tendsto_add_atTop_iff_nat N₀).mp hlim_shift

end WeakConvergence

end Papers.arxiv_2407_05095
