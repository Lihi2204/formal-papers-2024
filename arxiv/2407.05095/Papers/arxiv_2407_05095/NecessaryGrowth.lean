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

public import Papers.arxiv_2407_05095.Measures

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Necessary Growth Condition for Cone-Volume Measures of $C$-Pseudo-Cones

Formalization of Section 3 (`\label{sec4}`) of Rolf Schneider, *Weighted cone-volume measures
of pseudo-cones* (`arXiv:2407.05095`):

- **Hyperplane cap bound** (`exists_hyperplane_cap_bound`, Lemma 1 / `\label{L3.1}`): for a unit
  axis $\mathfrak{v} \in \mathrm{int}\,C \cap \mathrm{int}(-C^\circ)$, there is a constant
  $c_1 > 0$ depending only on $C$ and $\mathfrak{v}$ such that for every $s > 0$ and every
  compact $\omega \subset \Omega_{C^\circ}$, any hyperplane $H(u, \tau)$ ($u \in \omega$)
  meeting $C^-(s)$ satisfies $H(u, \tau) \cap C \subseteq C^-(t_\omega)$ with
  $t_\omega \le c_1 s / \Delta(\omega)$.
- **Necessary moderate growth near $\partial\Omega_{C^\circ}$**
  (`coneStarSet_measure_le_div_sphericalBoundaryDist_pow` and
  `coneVolumeMeasure_le_div_sphericalBoundaryDist_pow`, Theorem 1 / `\label{T1.1n}`): for any
  $K \in ps(C)$, there exists $c > 0$ depending only on $C, \mathfrak{v}, K$ such that
  $V_K(\omega) \le c / \Delta(\omega)^{n-1}$ for every compact $\omega \subset \Omega_{C^\circ}$.

## Source correspondence

`main.tex` (Section `\label{sec4}`):
- `\label{L3.1}`, `\eqref{4a}`: `exists_hyperplane_cap_bound`.
- `\label{T1.1n}`: `coneStarSet_measure_le_div_sphericalBoundaryDist_pow`,
  `coneVolumeMeasure_le_div_sphericalBoundaryDist_pow`.
-/

@[expose] public section
noncomputable section

open Convex Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Function NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2407_05095

section NecessaryGrowth

private lemma smul_mem_interior_cone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ProperCone ℝ E} {x : E} {c : ℝ}
    (hc : 0 < c) (hx : x ∈ interior (C : Set E)) : c • x ∈ interior (C : Set E) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem (interior_subset hz) hc.le)
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lemma 1 (`\label{L3.1}`)**: For a unit vector $\mathfrak{v} \in \mathrm{int}\,C \cap
\mathrm{int}(-C^\circ)$, there exists $c_1 > 0$ depending only on $C$ and $\mathfrak{v}$ such
that for every $s > 0$ and every compact set $\omega \subseteq \Omega_{C^\circ}$, there exists
$t_\omega \ge 0$ (`0 < tω` when `ω.Nonempty`) with $t_\omega \le c_1 s / \Delta(\omega)$ such
that any hyperplane $\{x \in E \mid \langle x, u \rangle = \tau\}$ ($u \in \omega$) intersecting
$C^-(s)$ satisfies $\{x \in C \mid \langle x, u \rangle = \tau\} \subseteq C^-(t_\omega)$. -/
theorem exists_hyperplane_cap_bound (hn : 2 ≤ Module.finrank ℝ E)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {v : E} (hv_norm : ‖v‖ = 1) (hv_dual : -v ∈ interior (polarCone C : Set E)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ {s : ℝ}, 0 < s → ∀ {ω : Set (Metric.sphere (0 : E) 1)},
      IsCompact ω → ω ⊆ omegaDualCone C →
      ∃ tω : ℝ, 0 ≤ tω ∧ (ω.Nonempty → 0 < tω) ∧
        tω ≤ c₁ * s / sphericalBoundaryDist C ω ∧
        ∀ {u : Metric.sphere (0 : E) 1}, u ∈ ω → ∀ {τ : ℝ},
          ({x ∈ (C : Set E) | ⟪x, u.1⟫ = τ} ∩ coneCap C v s).Nonempty →
          {x ∈ (C : Set E) | ⟪x, u.1⟫ = τ} ⊆ coneCap C v tω := by
  obtain ⟨η, hη_pos, hη⟩ := exists_pos_mul_norm_le_inner_of_neg_mem_interior_polarCone hv_dual
  refine ⟨Real.pi / (2 * η), by positivity, fun {s} hs {ω} hω_cpt hω_sub ↦ ?_⟩
  let tω : ℝ := (Real.pi / (2 * η)) * s / sphericalBoundaryDist C ω
  have htω_nonneg : 0 ≤ tω := by
    dsimp [tω]; exact div_nonneg (by positivity) (sphericalBoundaryDist_nonneg C ω)
  refine ⟨tω, htω_nonneg, fun hω_ne ↦ ?_, le_rfl, fun {u} hu {τ} hmeet x ⟨hxC, hxu⟩ ↦ ?_⟩
  · dsimp [tω]
    exact div_pos (by positivity) (sphericalBoundaryDist_pos hn hsal hint hω_ne hω_cpt hω_sub)
  · obtain ⟨y, ⟨hyC, hyu⟩, ⟨_, hyv⟩⟩ := hmeet
    have hy_norm : ‖y‖ ≤ s / η := by
      rw [le_div_iff₀' hη_pos]
      exact (hη y hyC).trans hyv
    have hneg_τ : -τ ≤ s / η := by
      calc -τ = -⟪y, u.1⟫ := by rw [hyu]
        _ ≤ |⟪y, u.1⟫| := neg_le_abs _
        _ ≤ ‖y‖ * ‖u.1‖ := abs_real_inner_le_norm y u.1
        _ = ‖y‖ := by rw [norm_eq_of_mem_sphere u, mul_one]
        _ ≤ s / η := hy_norm
    refine ⟨hxC, ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simpa using htω_nonneg
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let w : E := ‖x‖⁻¹ • x
      have hwC : w ∈ C := C.smul_mem hxC (inv_nonneg.mpr hx_pos.le)
      have hw_norm : ‖w‖ = 1 := by
        dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
          inv_mul_cancel₀ hx_pos.ne']
      have hΔ_pos : 0 < sphericalBoundaryDist C ω :=
        sphericalBoundaryDist_pos hn hsal hint ⟨u, hu⟩ hω_cpt hω_sub
      have hΔ_lt : sphericalBoundaryDist C ω < Real.pi / 2 :=
        sphericalBoundaryDist_lt_half_pi hn hsal hint ⟨u, hu⟩ hω_sub
      have hsin1 : 2 / Real.pi * sphericalBoundaryDist C ω ≤ Real.sin (sphericalBoundaryDist C ω) :=
        Real.mul_le_sin hΔ_pos.le hΔ_lt.le
      have hsin2 : Real.sin (sphericalBoundaryDist C ω) ≤ -⟪w, u.1⟫ :=
        sin_sphericalBoundaryDist_le_neg_inner hω_sub hu hwC hw_norm
      have hwu : -⟪w, u.1⟫ ≤ ‖x‖⁻¹ * (s / η) := by
        dsimp [w]; rw [real_inner_smul_left, ← mul_neg, hxu]
        exact mul_le_mul_of_nonneg_left hneg_τ (inv_nonneg.mpr hx_pos.le)
      have hmul : 2 / Real.pi * sphericalBoundaryDist C ω * ‖x‖ ≤ s / η := by
        have h1 : 2 / Real.pi * sphericalBoundaryDist C ω ≤ ‖x‖⁻¹ * (s / η) :=
          hsin1.trans (hsin2.trans hwu)
        calc 2 / Real.pi * sphericalBoundaryDist C ω * ‖x‖
            ≤ ‖x‖⁻¹ * (s / η) * ‖x‖ := mul_le_mul_of_nonneg_right h1 hx_pos.le
          _ = s / η := by field_simp [hx_pos.ne']
      have hx_le : ‖x‖ ≤ tω := by
        dsimp [tω]
        have hden : 0 < 2 / Real.pi * sphericalBoundaryDist C ω := by positivity
        calc ‖x‖ ≤ (s / η) / (2 / Real.pi * sphericalBoundaryDist C ω) :=
              (le_div_iff₀' hden).mpr hmul
          _ = Real.pi / (2 * η) * s / sphericalBoundaryDist C ω := by
              field_simp [hη_pos.ne', hΔ_pos.ne', Real.pi_ne_zero]
      calc ⟪x, v⟫ ≤ |⟪x, v⟫| := le_abs_self _
        _ ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
        _ = ‖x‖ := by rw [hv_norm, mul_one]
        _ ≤ tω := hx_le

private lemma volume_coneCap_smul_of_nonneg [MeasurableSpace E] [BorelSpace E]
    (hn : 1 ≤ Module.finrank ℝ E) {C : ProperCone ℝ E} {v : E}
    (hv_dual : -v ∈ interior (polarCone C : Set E)) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure E) (coneCap C v r) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E) * (volume : Measure E) (coneCap C v 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact hn : 0 < Module.finrank ℝ E)
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · obtain ⟨η, hη_pos, hη⟩ := exists_pos_mul_norm_le_inner_of_neg_mem_interior_polarCone hv_dual
    have heq : coneCap C v 0 = {(0 : E)} := by
      ext x; simp only [mem_coneCap, mem_singleton_iff]
      refine ⟨fun ⟨hxC, hxv⟩ ↦ ?_, fun h0 ↦ h0 ▸ ⟨C.zero_mem, by simp⟩⟩
      have hle : η * ‖x‖ ≤ 0 := (hη x hxC).trans hxv
      have hnorm0 : ‖x‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hη_pos
      exact norm_le_zero_iff.mp hnorm0
    rw [heq, measure_singleton, zero_pow (by omega), ENNReal.ofReal_zero, zero_mul]
  · rw [coneCap_eq_smul_one C v hr_pos]
    have himg : (r • coneCap C v 1) = (fun x : E ↦ r⁻¹ • x) ⁻¹' coneCap C v 1 := by
      ext x; simp only [Set.mem_smul_set, mem_preimage]
      refine ⟨?_, fun hx ↦ ⟨r⁻¹ • x, hx, smul_inv_smul₀ hr_pos.ne' x⟩⟩
      rintro ⟨y, hy, rfl⟩
      rwa [inv_smul_smul₀ hr_pos.ne']
    have hmeas_cap : MeasurableSet (coneCap C v 1) := (isClosed_coneCap C v 1).measurableSet
    rw [himg, ← Measure.map_apply (continuous_const_smul r⁻¹).measurable hmeas_cap,
      Measure.map_addHaar_smul volume (inv_ne_zero hr_pos.ne'), smul_apply, smul_eq_mul,
      inv_pow, inv_inv, abs_of_pos (pow_pos hr_pos _)]

private lemma pow_sub_pow_le_nat_mul_sub {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (n : ℕ) :
    a ^ n - b ^ n ≤ (n : ℝ) * (a - b) * a ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have ha0 : 0 ≤ a := hb0.trans hba
    have h1 : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    have hstep1 : a * (a ^ k - b ^ k) ≤ (k : ℝ) * (a - b) * a ^ k := by
      calc a * (a ^ k - b ^ k)
          ≤ a * ((k : ℝ) * (a - b) * a ^ (k - 1)) := mul_le_mul_of_nonneg_left ih ha0
        _ = (k : ℝ) * (a - b) * (a * a ^ (k - 1)) := by ring
        _ ≤ (k : ℝ) * (a - b) * a ^ k := by
          rcases k with _ | m
          · simp
          · simp [pow_succ']
    have hstep2 : (a - b) * b ^ k ≤ (a - b) * a ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hba k) (sub_nonneg.mpr hba)
    calc a ^ (k + 1) - b ^ (k + 1)
        = a * (a ^ k - b ^ k) + (a - b) * b ^ k := h1
      _ ≤ (k : ℝ) * (a - b) * a ^ k + (a - b) * a ^ k := add_le_add hstep1 hstep2
      _ = ((k + 1 : ℕ) : ℝ) * (a - b) * a ^ ((k + 1) - 1) := by push_cast; ring

/-- **Theorem 1 (`\label{T1.1n}`, star-set form)**: For any $C$-pseudo-cone `K` and unit axis
$\mathfrak{v} \in \mathrm{int}\,C \cap \mathrm{int}(-C^\circ)$, there exists a constant $c > 0$
depending only on $C, \mathfrak{v}, K$ such that
$\mathcal{H}^n(M(K, \omega)) \le c / \Delta(\omega)^{n - 1}$ for every compact set
$\omega \subseteq \Omega_{C^\circ}$. -/
theorem coneStarSet_measure_le_div_sphericalBoundaryDist_pow [MeasurableSpace E] [BorelSpace E]
    (hn : 2 ≤ Module.finrank ℝ E)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {v : E} (hv_norm : ‖v‖ = 1) (hv_int : v ∈ interior (C : Set E))
    (hv_dual : -v ∈ interior (polarCone C : Set E))
    {K : Set E} (hK : IsCPseudoCone C K) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ω : Set (Metric.sphere (0 : E) 1)},
      IsCompact ω → ω ⊆ omegaDualCone C →
      (μHE[Module.finrank ℝ E] (coneStarSet C K ω)).toReal ≤
        c / sphericalBoundaryDist C ω ^ (Module.finrank ℝ E - 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact lt_of_lt_of_le two_pos hn)
  obtain ⟨η, hη_pos, hη⟩ := exists_pos_mul_norm_le_inner_of_neg_mem_interior_polarCone hv_dual
  obtain ⟨t₀, _, z₀, hz₀K, hz₀_cap⟩ := hK.exists_coneCap_nonempty hv_dual
  let S : Set E := K ∩ coneCap C v t₀
  have hS_cpt : IsCompact S := (isCompact_coneCap hv_dual t₀).inter_left hK.isClosed
  have hS_ne : S.Nonempty := ⟨z₀, hz₀K, hz₀_cap⟩
  obtain ⟨z, ⟨hzK, hz_cap⟩, hmin⟩ := hS_cpt.exists_isMinOn hS_ne
    (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).continuousOn
  set s : ℝ := ⟪z, v⟫
  have hz0 : z ≠ 0 := fun h0 ↦ hK.zero_notMem (h0 ▸ hzK)
  have hs_pos : 0 < s :=
    lt_of_lt_of_le (mul_pos hη_pos (norm_pos_iff.mpr hz0)) (hη z (hK.subset hzK))
  have hs_le_all : ∀ y ∈ K, s ≤ ⟪y, v⟫ := by
    intro y hyK
    by_cases hyv : ⟪y, v⟫ ≤ t₀
    · exact (hmin ⟨hyK, hK.subset hyK, hyv⟩ : s ≤ ⟪y, v⟫)
    · push Not at hyv
      exact (hz_cap.2).trans hyv.le
  obtain ⟨c₁, hc₁_pos, hcap_bound⟩ := exists_hyperplane_cap_bound hn hsal hint hv_norm hv_dual
  let vol1 : ℝ := ((volume : Measure E) (coneCap C v 1)).toReal
  have hvol1_nonneg : 0 ≤ vol1 := ENNReal.toReal_nonneg
  let c : ℝ := ((Module.finrank ℝ E : ℝ) * s * vol1 + 1) * (c₁ * s) ^ (Module.finrank ℝ E - 1)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc_pos, fun {ω} hω_cpt hω_sub ↦ ?_⟩
  rcases ω.eq_empty_or_nonempty with rfl | hω_ne
  · simp only [coneStarSet_empty, measure_empty, ENNReal.toReal_zero]
    exact div_nonneg hc_pos.le (pow_nonneg (sphericalBoundaryDist_nonneg C ∅) _)
  obtain ⟨tω, _, htω_pos_fn, htω_le, htω_hyper⟩ := hcap_bound hs_pos hω_cpt hω_sub
  have htω_pos : 0 < tω := htω_pos_fn hω_ne
  have hnu_sub : nuPreimage C K ω ⊆ coneCap C v tω := by
    rintro x ⟨hx_smooth, u, huω, hnor⟩
    have hxK : x ∈ K := hK.isClosed.frontier_subset hx_smooth.1.1.1
    have hx0 : x ≠ 0 := fun h0 ↦ hK.zero_notMem (h0 ▸ hxK)
    have hxu_neg : ⟪x, u.1⟫ < 0 := real_inner_comm u.1 x ▸
      (interior_polarCone_iff C u.1).mp (hω_sub huω) x (hK.subset hxK) hx0
    have hzu_neg : ⟪z, u.1⟫ < 0 := real_inner_comm u.1 z ▸
      (interior_polarCone_iff C u.1).mp (hω_sub huω) z (hK.subset hzK) hz0
    have hzu_le_xu : ⟪z, u.1⟫ ≤ ⟪x, u.1⟫ := by
      have h1 := hnor.inner_sub_le hzK
      rw [inner_sub_left] at h1; linarith
    set lam : ℝ := ⟪x, u.1⟫ / ⟪z, u.1⟫
    have hlam_pos : 0 < lam := div_pos_of_neg_of_neg hxu_neg hzu_neg
    have hlam_le_one : lam ≤ 1 := (div_le_one_of_neg hzu_neg).mpr hzu_le_xu
    have hmeet : ({y ∈ (C : Set E) | ⟪y, u.1⟫ = ⟪x, u.1⟫} ∩ coneCap C v s).Nonempty := by
      refine ⟨lam • z, ⟨C.smul_mem (hK.subset hzK) hlam_pos.le, ?_⟩,
        C.smul_mem (hK.subset hzK) hlam_pos.le, ?_⟩
      · rw [real_inner_smul_left]; dsimp [lam]; exact div_mul_cancel₀ _ hzu_neg.ne
      · rw [real_inner_smul_left]; exact mul_le_of_le_one_left hs_pos.le hlam_le_one
    exact htω_hyper huω hmeet ⟨hK.subset hxK, rfl⟩
  have hstar_sub : coneStarSet C K ω ⊆ coneCap C v tω :=
    coneStarSet_subset_coneCap_of_nuPreimage_subset htω_pos.le hnu_sub
  have hs_le_tω : s ≤ tω := by
    obtain ⟨u₀, hu₀⟩ := hω_ne
    have hmeet0 : ({y ∈ (C : Set E) | ⟪y, u₀.1⟫ = ⟪z, u₀.1⟫} ∩ coneCap C v s).Nonempty :=
      ⟨z, ⟨hK.subset hzK, rfl⟩, hK.subset hzK, le_rfl⟩
    exact (htω_hyper hu₀ hmeet0 ⟨hK.subset hzK, rfl⟩).2
  let U_in : Set E := {w ∈ interior (C : Set E) | ⟪w, v⟫ < tω - s}
  have hU_in_open : IsOpen U_in := isOpen_interior.inter
    (isOpen_lt (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const) continuous_const)
  have hdisj : Disjoint (coneStarSet C K ω) (z +ᵥ U_in) := by
    rw [Set.disjoint_iff]
    rintro y ⟨hy_star, w, ⟨hw_int, _⟩, rfl⟩
    obtain ⟨x, hx_nu, a, b, ha, hb, hab, hy_eq⟩ := mem_coneStarSet.mp hy_star
    simp only [smul_zero, zero_add] at hy_eq
    obtain ⟨hx_smooth, u, huω, hnor⟩ := hx_nu
    have hxK : x ∈ K := hK.isClosed.frontier_subset hx_smooth.1.1.1
    have hx0 : x ≠ 0 := fun h0 ↦ hK.zero_notMem (h0 ▸ hxK)
    have hxu_neg : ⟪x, u.1⟫ < 0 := real_inner_comm u.1 x ▸
      (interior_polarCone_iff C u.1).mp (hω_sub huω) x (hK.subset hxK) hx0
    have hzu_le_xu : ⟪z, u.1⟫ ≤ ⟪x, u.1⟫ := by
      have h1 := hnor.inner_sub_le hzK
      rw [inner_sub_left] at h1; linarith
    have hw0 : w ≠ 0 := by
      rintro rfl
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hw_int)
      obtain ⟨w₀, hw₀⟩ := exists_ne (0 : E)
      have hmem : (r / (2 * ‖w₀‖)) • w₀ ∈ Metric.ball (0 : E) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw₀))).le,
          div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hw₀)]
        linarith
      exact hsal _ (interior_subset (hball hmem))
        (smul_ne_zero (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw₀))).ne' hw₀)
        (interior_subset (hball (by simpa [Metric.mem_ball] using hmem)))
    have hwu_neg : ⟪w, u.1⟫ < 0 := real_inner_comm u.1 w ▸
      (interior_polarCone_iff C u.1).mp (hω_sub huω) w (interior_subset hw_int) hw0
    have hb1 : b ≤ 1 := by linarith
    have hge : ⟪x, u.1⟫ ≤ ⟪b • x, u.1⟫ := by
      rw [real_inner_smul_left]
      nlinarith
    change b • x = z +ᵥ w at hy_eq
    rw [hy_eq, vadd_eq_add, inner_add_left] at hge
    linarith
  have hvadd_sub : z +ᵥ U_in ⊆ coneCap C v tω := by
    rintro _ ⟨w, ⟨hw_int, hwv⟩, rfl⟩
    refine ⟨C.add_mem (hK.subset hzK) (interior_subset hw_int), ?_⟩
    change ⟪z +ᵥ w, v⟫ ≤ tω
    rw [vadd_eq_add, inner_add_left]; linarith
  have hmeas_U_in : (volume : Measure E) (coneCap C v (tω - s)) ≤ (volume : Measure E) U_in := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hs_le_tω) with h0 | hpos_diff
    · rw [← h0, volume_coneCap_smul_of_nonneg (by omega) hv_dual le_rfl]
      simp [zero_pow (by omega : Module.finrank ℝ E ≠ 0)]
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hcap_lt_top : (volume : Measure E) (coneCap C v (tω - s)) < ⊤ := by
        rw [volume_coneCap_smul_of_nonneg (by omega) hv_dual hpos_diff.le]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_coneCap hv_dual 1).measure_lt_top
      have htend : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal ((1 - δ) ^ Module.finrank ℝ E) *
          (volume : Measure E) (coneCap C v (tω - s))) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal ((1 - (0 : ℝ)) ^ Module.finrank ℝ E) *
            (volume : Measure E) (coneCap C v (tω - s)))) := by
        refine ENNReal.Tendsto.mul_const ?_ (Or.inr hcap_lt_top.ne)
        exact (ENNReal.continuous_ofReal.comp
            ((continuous_const.sub continuous_id).pow _)).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
      simp only [sub_zero, one_pow, ENNReal.ofReal_one, one_mul] at htend
      have htend_real : Tendsto (fun δ : ℝ ↦ (ENNReal.ofReal ((1 - δ) ^ Module.finrank ℝ E) *
          (volume : Measure E) (coneCap C v (tω - s))).toReal) (𝓝[>] 0)
          (𝓝 ((volume : Measure E) (coneCap C v (tω - s))).toReal) :=
        (ENNReal.tendsto_toReal hcap_lt_top.ne).comp htend
      obtain ⟨δ, hδ_close, hδ0, hδ1⟩ :=
        (((Metric.tendsto_nhds.mp htend_real) (ε : ℝ) (NNReal.coe_pos.mpr hε)).and
          (Ioo_mem_nhdsGT zero_lt_one)).exists
      let T : E → E := fun w ↦ (1 - δ) • w + δ • (((tω - s) / 2) • v)
      have hT_sub : T '' coneCap C v (tω - s) ⊆ U_in := by
        rintro _ ⟨w, ⟨hwC, hwv⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · have h1 : (1 - δ) • w ∈ C := C.smul_mem hwC (sub_nonneg.mpr hδ1.le)
          have h2 : δ • (((tω - s) / 2) • v) ∈ interior (C : Set E) :=
            smul_mem_interior_cone hδ0 (smul_mem_interior_cone (half_pos hpos_diff) hv_int)
          exact interior_maximal (by
            rintro _ ⟨y, hy, rfl⟩
            exact C.add_mem h1 (interior_subset hy))
            ((Homeomorph.addLeft ((1 - δ) • w)).isOpenMap _ isOpen_interior)
            ⟨δ • (((tω - s) / 2) • v), h2, rfl⟩
        · dsimp [T]
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hv_norm]
          nlinarith
      have hT_meas : (volume : Measure E) (T '' coneCap C v (tω - s)) =
          ENNReal.ofReal ((1 - δ) ^ Module.finrank ℝ E) *
            (volume : Measure E) (coneCap C v (tω - s)) := by
        have himg1 : T '' coneCap C v (tω - s) =
            (δ • (((tω - s) / 2) • v)) +ᵥ ((1 - δ) • coneCap C v (tω - s)) := by
          ext y; simp only [T, Set.mem_image]
          constructor
          · rintro ⟨w, hw, rfl⟩; exact ⟨(1 - δ) • w, ⟨w, hw, rfl⟩, add_comm _ _⟩
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, add_comm _ _⟩
        have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
        have himg2 : ((1 - δ) • coneCap C v (tω - s)) =
            (fun w : E ↦ (1 - δ)⁻¹ • w) ⁻¹' coneCap C v (tω - s) := by
          ext y; simp only [Set.mem_smul_set, mem_preimage]
          refine ⟨?_, fun hy ↦ ⟨(1 - δ)⁻¹ • y, hy, smul_inv_smul₀ h1δ_pos.ne' y⟩⟩
          rintro ⟨w, hw, rfl⟩; rwa [inv_smul_smul₀ h1δ_pos.ne']
        rw [himg1, measure_vadd, himg2,
          ← Measure.map_apply (continuous_const_smul (1 - δ)⁻¹).measurable
            (isClosed_coneCap C v (tω - s)).measurableSet,
          Measure.map_addHaar_smul volume (inv_ne_zero h1δ_pos.ne'), smul_apply,
          smul_eq_mul, inv_pow, inv_inv, abs_of_pos (pow_pos h1δ_pos _)]
      have hle_U : ENNReal.ofReal ((1 - δ) ^ Module.finrank ℝ E) *
          (volume : Measure E) (coneCap C v (tω - s)) ≤ (volume : Measure E) U_in := by
        rw [← hT_meas]; exact measure_mono hT_sub
      rw [Real.dist_eq] at hδ_close
      have hreal_bound : ((volume : Measure E) (coneCap C v (tω - s))).toReal ≤
          ((volume : Measure E) U_in).toReal + (ε : ℝ) := by
        have htoReal := ENNReal.toReal_mono (measure_mono (show U_in ⊆ coneCap C v (tω - s) from
          fun _ hw ↦ ⟨interior_subset hw.1, hw.2.le⟩) |>.trans_lt hcap_lt_top).ne hle_U
        have habs := abs_lt.mp hδ_close
        linarith
      calc (volume : Measure E) (coneCap C v (tω - s))
          = ENNReal.ofReal ((volume : Measure E) (coneCap C v (tω - s))).toReal :=
            (ENNReal.ofReal_toReal hcap_lt_top.ne).symm
        _ ≤ ENNReal.ofReal (((volume : Measure E) U_in).toReal + (ε : ℝ)) :=
            ENNReal.ofReal_le_ofReal hreal_bound
        _ = ENNReal.ofReal ((volume : Measure E) U_in).toReal + ENNReal.ofReal (ε : ℝ) :=
            ENNReal.ofReal_add ENNReal.toReal_nonneg ε.coe_nonneg
        _ ≤ (volume : Measure E) U_in + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_coe_nnreal]
            exact add_le_add ENNReal.ofReal_toReal_le le_rfl
  have hstar_sum : (volume : Measure E) (coneStarSet C K ω) + (volume : Measure E) (z +ᵥ U_in) ≤
      (volume : Measure E) (coneCap C v tω) := by
    rw [← measure_union hdisj (hU_in_open.vadd z).measurableSet]
    exact measure_mono (Set.union_subset hstar_sub hvadd_sub)
  have hvadd_eq : (volume : Measure E) (z +ᵥ U_in) = (volume : Measure E) U_in := by
    rw [measure_vadd]
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have hcap_tω_ne_top : (volume : Measure E) (coneCap C v tω) ≠ ⊤ :=
    (isCompact_coneCap hv_dual tω).measure_lt_top.ne
  have hstar_toReal : ((volume : Measure E) (coneStarSet C K ω)).toReal ≤
      (tω ^ Module.finrank ℝ E - (tω - s) ^ Module.finrank ℝ E) * vol1 := by
    have h2 : (volume : Measure E) (z +ᵥ U_in) ≤ (volume : Measure E) (coneCap C v tω) := by
      rw [hvadd_eq]
      exact measure_mono (fun _ hw ↦ ⟨interior_subset hw.1, by linarith [hw.2]⟩)
    have h1 := ENNReal.toReal_mono hcap_tω_ne_top hstar_sum
    rw [ENNReal.toReal_add
      ((measure_mono hstar_sub).trans_lt (isCompact_coneCap hv_dual tω).measure_lt_top).ne
      (h2.trans_lt (isCompact_coneCap hv_dual tω).measure_lt_top).ne, hvadd_eq] at h1
    have h3 : ((volume : Measure E) (coneCap C v (tω - s))).toReal ≤
        ((volume : Measure E) U_in).toReal :=
      ENNReal.toReal_mono (by
        rw [← hvadd_eq]
        exact (h2.trans_lt (isCompact_coneCap hv_dual tω).measure_lt_top).ne) hmeas_U_in
    rw [volume_coneCap_smul_of_nonneg (by omega) hv_dual htω_pos.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg htω_pos.le _)] at h1
    rw [volume_coneCap_smul_of_nonneg (by omega) hv_dual (sub_nonneg.mpr hs_le_tω),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hs_le_tω) _)] at h3
    change _ + ((volume : Measure E) U_in).toReal ≤ tω ^ Module.finrank ℝ E * vol1 at h1
    change (tω - s) ^ Module.finrank ℝ E * vol1 ≤ ((volume : Measure E) U_in).toReal at h3
    linarith
  have hdiff_pow : tω ^ Module.finrank ℝ E - (tω - s) ^ Module.finrank ℝ E ≤
      (Module.finrank ℝ E : ℝ) * s * tω ^ (Module.finrank ℝ E - 1) := by
    have h := pow_sub_pow_le_nat_mul_sub (sub_nonneg.mpr hs_le_tω)
      (by linarith : tω - s ≤ tω) (Module.finrank ℝ E)
    simpa [sub_sub_cancel] using h
  have hΔ_pos : 0 < sphericalBoundaryDist C ω :=
    sphericalBoundaryDist_pos hn hsal hint hω_ne hω_cpt hω_sub
  have htω_pow : tω ^ (Module.finrank ℝ E - 1) ≤
      (c₁ * s) ^ (Module.finrank ℝ E - 1) /
        sphericalBoundaryDist C ω ^ (Module.finrank ℝ E - 1) := by
    rw [← div_pow]
    exact pow_le_pow_left₀ htω_pos.le htω_le _
  calc ((volume : Measure E) (coneStarSet C K ω)).toReal
      ≤ (tω ^ Module.finrank ℝ E - (tω - s) ^ Module.finrank ℝ E) * vol1 := hstar_toReal
    _ ≤ ((Module.finrank ℝ E : ℝ) * s * tω ^ (Module.finrank ℝ E - 1)) * vol1 :=
        mul_le_mul_of_nonneg_right hdiff_pow hvol1_nonneg
    _ = ((Module.finrank ℝ E : ℝ) * s * vol1) * tω ^ (Module.finrank ℝ E - 1) := by ring
    _ ≤ ((Module.finrank ℝ E : ℝ) * s * vol1 + 1) *
          ((c₁ * s) ^ (Module.finrank ℝ E - 1) /
            sphericalBoundaryDist C ω ^ (Module.finrank ℝ E - 1)) :=
        mul_le_mul (by linarith) htω_pow (pow_nonneg htω_pos.le _) (by positivity)
    _ = c / sphericalBoundaryDist C ω ^ (Module.finrank ℝ E - 1) := by
        dsimp [c]; ring

/-- **Theorem 1 (`\label{T1.1n}`, Borel measure form)**: For any $C$-pseudo-cone `K` and unit
axis $\mathfrak{v} \in \mathrm{int}\,C \cap \mathrm{int}(-C^\circ)$, there exists a constant $c > 0$
depending only on $C, \mathfrak{v}, K$ such that
$V_K(\omega) \le c / \Delta(\omega)^{n - 1}$ for every measurable subset
`s : Set (omegaDualCone C)` whose spherical image `coeDualSet C s` is compact. -/
theorem coneVolumeMeasure_le_div_sphericalBoundaryDist_pow [MeasurableSpace E] [BorelSpace E]
    (hn : 2 ≤ Module.finrank ℝ E)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {v : E} (hv_norm : ‖v‖ = 1) (hv_int : v ∈ interior (C : Set E))
    (hv_dual : -v ∈ interior (polarCone C : Set E))
    {K : Set E} (hK : IsCPseudoCone C K) :
    ∃ c : ℝ, 0 < c ∧ ∀ {s : Set (omegaDualCone C)},
      MeasurableSet s → IsCompact (coeDualSet C s) →
      (coneVolumeMeasure C K s).toReal ≤
        c / sphericalBoundaryDist C (coeDualSet C s) ^ (Module.finrank ℝ E - 1) := by
  obtain ⟨c, hc_pos, hbound⟩ :=
    coneStarSet_measure_le_div_sphericalBoundaryDist_pow hn hsal hint hv_norm hv_int hv_dual hK
  refine ⟨c, hc_pos, fun {s} hs hs_cpt ↦ ?_⟩
  rw [coneVolumeMeasure_apply (by omega) hint hK hs]
  exact hbound hs_cpt (coeDualSet_subset_omegaDualCone C s)

end NecessaryGrowth

end Papers.arxiv_2407_05095
