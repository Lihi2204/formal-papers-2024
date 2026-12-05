module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: el Houcein el Abdalaoui, Michael Lin, "Mean
   ergodic theorems in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$", arXiv:2401.00567,
   https://arxiv.org/abs/2401.00567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00567.LrSatoHelpers
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic

/-!
# Sato's Coboundary Theorem in $L^r(\mu)$ ($0 < r < 1$) for `arXiv:2401.00567`

Formalizes Sato's coboundary characterization (`Theorem \ref{sato}` in Section 2 of el Abdalaoui
and Lin, `arXiv:2401.00567`): for an ergodic probability-preserving transformation $\theta$ and
$f \in L^r(\mu)$ ($0 < r < 1$), $f \in (I - T)L^r(\mu)$ if and only if the $L^r$-moments
$\int \left|\sum_{k=0}^{n-1} T^k f\right|^r\,d\mu$ are uniformly bounded in $n \ge 1$.

## Main declarations
- `mem_coboundarySet_iff_bddAbove_birkhoffSum`: Sato's coboundary characterization for
  complex-valued $f \in L^r(\mu)$ (`Theorem \ref{sato}`).

## Source correspondence
Section 2 (`Theorem \ref{sato}`) of `main.tex`.

## Formalization Notes
None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2401_00567

section SatoTheorem

private lemma sato_real_of_measurable_bdd {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {θ : X → X} (hθ : Ergodic θ μ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : X → ℝ} (hf_meas : Measurable f)
    (hf_mem : MemLr μ r f) {C : ℝ} (hC_nonneg : 0 ≤ C)
    (hbdd : ∀ n : ℕ, ∫ x, |∑ k ∈ Finset.range (n + 1), (koopman θ)^[k] f x| ^ r ∂μ ≤ C) :
    ∃ g : X → ℝ, MemLr μ r g ∧ ∀ᵐ x ∂μ, f x = g x - koopman θ g x := by
  classical
  let S : ℕ → X → ℝ := fun n x ↦ ∑ k ∈ Finset.range (n + 1), (koopman θ)^[k] f x
  have hS_meas : ∀ n, Measurable (S n) := fun n ↦
    Finset.measurable_sum _ fun k _ ↦ by
      have hk : (koopman θ)^[k] f = f ∘ θ^[k] := by ext x; exact koopman_iterate_apply θ k f x
      rw [hk]; exact hf_meas.comp (hθ.measurable.iterate k)
  have hS_cocycle : ∀ n x, S (n + 1) x = f x + S n (θ x) := fun n x ↦ by
    simp only [S, Finset.sum_range_succ', Function.iterate_zero_apply, koopman_iterate_apply,
      Function.iterate_succ_apply]; ring
  let F : ℕ → X → ℝ → ℝ := fun N x t ↦
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, if S n x < t then (1 : ℝ) else 0
  have hF_meas : ∀ N t, Measurable (fun x ↦ F N x t) := fun N t ↦
    (Finset.measurable_sum _ fun n _ ↦
      measurable_const.ite (measurableSet_lt (hS_meas n) measurable_const)
        measurable_const).const_mul _
  have hF_nonneg : ∀ N x t, 0 ≤ F N x t := fun N x t ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  have hF_le_one : ∀ N x t, F N x t ≤ 1 := by
    intro N x t
    rcases eq_or_ne N 0 with rfl | hN0
    · simp [F]
    · have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr hN0)
      calc F N x t ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num) (inv_nonneg.mpr hNp.le)
        _ = 1 := by simp [inv_mul_cancel₀ hNp.ne']
  let e : ℚ ↪ ℕ := Encodable.encode' ℚ
  let w_rat : ℚ → ℝ := fun q ↦ 2⁻¹ ^ (e q + 1)
  let ν₀ : Measure (ℚ × X) := Measure.sum fun q : ℚ ↦ (ENNReal.ofReal (w_rat q) • μ).map (Prod.mk q)
  have hν₀_pos : 0 < ν₀ univ := by
    have h0 : ((ENNReal.ofReal (w_rat 0) • μ).map (Prod.mk (0 : ℚ))) univ ≤ ν₀ univ := by
      dsimp only [ν₀]; rw [Measure.sum_apply _ MeasurableSet.univ]
      exact le_tsum (f := fun q : ℚ ↦ ((ENNReal.ofReal (w_rat q) • μ).map (Prod.mk q)) univ) 0
    have hmk : Measurable (Prod.mk (0 : ℚ) : X → ℚ × X) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply hmk MeasurableSet.univ, preimage_univ, smul_apply, measure_univ,
      smul_eq_mul, mul_one] at h0
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) h0
  have hν₀_le_one : ν₀ univ ≤ 1 := by
    dsimp only [ν₀]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hmap : ∀ q : ℚ, ((ENNReal.ofReal (w_rat q) • μ).map (Prod.mk q)) univ =
        ENNReal.ofReal (w_rat q) := fun q ↦ by
      have hmk : Measurable (Prod.mk q : X → ℚ × X) := measurable_const.prodMk measurable_id
      rw [Measure.map_apply hmk MeasurableSet.univ, preimage_univ, smul_apply, measure_univ,
        smul_eq_mul, mul_one]
    simp_rw [hmap]
    refine (tsum_comp_le_tsum_of_injective e.injective
      (fun n : ℕ ↦ ENNReal.ofReal (2⁻¹ ^ (n + 1)))).trans_eq ?_
    have hsumm : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (add_left_injective 1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
    have hgeom : ∑' m : ℕ, (2⁻¹ : ℝ) ^ (m + 1) = 1 := by
      simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [hgeom, ENNReal.ofReal_one]
  let ν : Measure (ℚ × X) := (ν₀ univ)⁻¹ • ν₀
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by dsimp only [ν]; rw [smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel hν₀_pos.ne' (lt_of_le_of_lt hν₀_le_one ENNReal.one_lt_top).ne]⟩
  have hF_prod_meas : ∀ N, Measurable (fun p : ℚ × X ↦ F N p.2 p.1) := fun N s hs ↦ by
    have heq : (fun p : ℚ × X ↦ F N p.2 p.1) ⁻¹' s =
        ⋃ q : ℚ, ({q} ×ˢ ((fun x ↦ F N x q) ⁻¹' s)) := by ext ⟨q, x⟩; simp
    rw [heq]; exact MeasurableSet.iUnion fun q ↦ (MeasurableSet.singleton q).prod (hF_meas N q hs)
  rcases exists_convex_comb_tendsto_ae (ν := ν) (fun N p ↦ F N p.2 p.1) hF_prod_meas
    (fun N p ↦ hF_nonneg N p.2 p.1) (fun N p ↦ hF_le_one N p.2 p.1) with
    ⟨M_c, c, φ_prod, hφ_meas, hφ_bounds, hc_nn, hc_lt, hc_sum, hae_ν⟩
  let Φ_rat : ℚ → X → ℝ := fun q x ↦ φ_prod (q, x)
  have hΦ_rat_meas : ∀ q : ℚ, Measurable (Φ_rat q) := fun q ↦
    hφ_meas.comp (measurable_const.prodMk measurable_id)
  have hΦ_rat_bounds : ∀ q x, 0 ≤ Φ_rat q x ∧ Φ_rat q x ≤ 1 := fun q x ↦ hφ_bounds (q, x)
  have hae_rat : ∀ q : ℚ, ∀ᵐ x ∂μ,
      Tendsto (fun m ↦ ∑ N ∈ Finset.range (M_c m), c m N * F N x q) atTop (nhds (Φ_rat q x)) := by
    intro q
    have hmeas_good : MeasurableSet {p : ℚ × X | Tendsto (fun m ↦
        ∑ N ∈ Finset.range (M_c m), c m N * F N p.2 p.1) atTop (nhds (φ_prod p))} := by
      have heq : {p : ℚ × X | Tendsto (fun m ↦
          ∑ N ∈ Finset.range (M_c m), c m N * F N p.2 p.1) atTop (nhds (φ_prod p))} =
          ⋂ k : ℕ, ⋃ M : ℕ, ⋂ m ≥ M, {p : ℚ × X |
            dist (∑ N ∈ Finset.range (M_c m), c m N * F N p.2 p.1) (φ_prod p) < (k + 1 : ℝ)⁻¹} := by
        ext p; simp only [mem_iInter, mem_iUnion, mem_ofPred_eq, Metric.tendsto_atTop, Real.dist_eq]
        refine ⟨fun h k ↦ h _ (by positivity), fun h ε hε ↦ ?_⟩
        rcases exists_nat_gt ε⁻¹ with ⟨k, hk⟩; rcases h k with ⟨M, hM⟩
        refine ⟨M, fun m hm ↦ (hM m hm).trans ?_⟩
        rw [inv_lt_comm₀ (by positivity) hε]; linarith
      rw [heq]
      refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun M ↦
        MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ ?_
      exact measurableSet_lt ((Finset.measurable_sum _ fun N _ ↦
        measurable_const.mul (hF_prod_meas N)).dist hφ_meas) measurable_const
    have hmeas_bad : MeasurableSet {p : ℚ × X | ¬ Tendsto (fun m ↦
        ∑ N ∈ Finset.range (M_c m), c m N * F N p.2 p.1) atTop (nhds (φ_prod p))} :=
      hmeas_good.compl
    have hν₀_zero : ν₀ {p : ℚ × X | ¬ Tendsto (fun m ↦
        ∑ N ∈ Finset.range (M_c m), c m N * F N p.2 p.1) atTop (nhds (φ_prod p))} = 0 := by
      have h1 : ν {p : ℚ × X | ¬ Tendsto (fun m ↦
          ∑ N ∈ Finset.range (M_c m), c m N * F N p.2 p.1) atTop (nhds (φ_prod p))} = 0 := hae_ν
      dsimp only [ν] at h1; rw [smul_apply, smul_eq_mul, mul_eq_zero] at h1
      exact h1.resolve_left (ENNReal.inv_ne_zero.mpr
        (lt_of_le_of_lt hν₀_le_one ENNReal.one_lt_top).ne)
    have hterm : ENNReal.ofReal (w_rat q) * μ {x | ¬ Tendsto (fun m ↦
        ∑ N ∈ Finset.range (M_c m), c m N * F N x q) atTop (nhds (Φ_rat q x))} = 0 := by
      refine le_antisymm ?_ zero_le
      have hmk : Measurable (Prod.mk q : X → ℚ × X) := measurable_const.prodMk measurable_id
      calc ENNReal.ofReal (w_rat q) * μ {x | ¬ Tendsto (fun m ↦
              ∑ N ∈ Finset.range (M_c m), c m N * F N x q) atTop (nhds (Φ_rat q x))}
          = (ENNReal.ofReal (w_rat q) • μ).map (Prod.mk q) {p : ℚ × X | ¬ Tendsto (fun m ↦
              ∑ N ∈ Finset.range (M_c m), c m N * F N p.2 p.1) atTop (nhds (φ_prod p))} := by
            rw [Measure.map_apply hmk hmeas_bad]; rfl
        _ ≤ ν₀ {p : ℚ × X | ¬ Tendsto (fun m ↦
              ∑ N ∈ Finset.range (M_c m), c m N * F N p.2 p.1) atTop (nhds (φ_prod p))} := by
            dsimp only [ν₀]; rw [Measure.sum_apply _ hmeas_bad]
            exact le_tsum (f := fun i : ℚ ↦ ((ENNReal.ofReal (w_rat i) • μ).map (Prod.mk i)) _) q
        _ = 0 := hν₀_zero
    rw [ae_iff]
    exact (mul_eq_zero.mp hterm).resolve_left ((ENNReal.ofReal_pos.mpr (by positivity)).ne')
  let Φ : X → ℝ → ℝ := fun x t ↦ sSup ((fun q : ℚ ↦ Φ_rat q x) '' {q : ℚ | (q : ℝ) < t})
  have hΦ_bdd : ∀ x t, BddAbove ((fun q : ℚ ↦ Φ_rat q x) '' {q : ℚ | (q : ℝ) < t}) :=
    fun x _ ↦ ⟨1, by rintro _ ⟨q, _, rfl⟩; exact (hΦ_rat_bounds q x).2⟩
  have hΦ_ne : ∀ x t, ((fun q : ℚ ↦ Φ_rat q x) '' {q : ℚ | (q : ℝ) < t}).Nonempty :=
    fun _ t ↦ Set.Nonempty.image _ (exists_rat_lt t)
  have hΦ_meas : ∀ t, Measurable (fun x ↦ Φ x t) := fun t ↦ by
    refine measurable_of_Ioi fun a ↦ ?_
    have heq : (fun x ↦ Φ x t) ⁻¹' Ioi a =
        ⋃ q : ℚ, if (q : ℝ) < t then {x | a < Φ_rat q x} else ∅ := by
      ext x; simp only [Φ, mem_preimage, mem_Ioi, mem_iUnion]
      constructor
      · intro ha; rcases (lt_csSup_iff (hΦ_bdd x t) (hΦ_ne x t)).mp ha with ⟨_, ⟨q, hqt, rfl⟩, hqa⟩
        simp only [mem_ofPred_eq] at hqt; exact ⟨q, by simp [hqt, hqa]⟩
      · rintro ⟨q, hq⟩; split_ifs at hq with hqt
        · exact lt_of_lt_of_le hq (le_csSup (hΦ_bdd x t) ⟨q, hqt, rfl⟩)
        · simp at hq
    rw [heq]; refine MeasurableSet.iUnion fun q ↦ ?_
    split_ifs
    · exact measurableSet_lt measurable_const (hΦ_rat_meas q)
    · exact MeasurableSet.empty
  have hΦ_mono : ∀ x {s t : ℝ}, s ≤ t → Φ x s ≤ Φ x t := fun x {s t} hst ↦
    csSup_le_csSup (hΦ_bdd x t) (hΦ_ne x s) (Set.image_mono fun _ hq ↦ lt_of_lt_of_le hq hst)
  let Ω_conv : Set X := ⋂ q : ℚ, {x |
    Tendsto (fun m ↦ ∑ N ∈ Finset.range (M_c m), c m N * F N x q) atTop (nhds (Φ_rat q x))}
  have hΩ_conv_meas : MeasurableSet Ω_conv := by
    have heq : Ω_conv = ⋂ q : ℚ, ⋂ k : ℕ, ⋃ M : ℕ, ⋂ m ≥ M,
        {x | dist (∑ N ∈ Finset.range (M_c m), c m N * F N x q) (Φ_rat q x) < (k + 1 : ℝ)⁻¹} := by
      ext x
      simp only [Ω_conv, mem_iInter, mem_iUnion, mem_ofPred_eq, Metric.tendsto_atTop,
        Real.dist_eq]
      refine forall_congr' fun q ↦ ⟨fun h k ↦ h _ (by positivity), fun h ε hε ↦ ?_⟩
      rcases exists_nat_gt ε⁻¹ with ⟨k, hk⟩; rcases h k with ⟨M, hM⟩
      refine ⟨M, fun m hm ↦ (hM m hm).trans ?_⟩
      rw [inv_lt_comm₀ (by positivity) hε]; linarith
    rw [heq]
    refine MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun k ↦
      MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_lt ((Finset.measurable_sum _ fun N _ ↦
      measurable_const.mul (hF_meas N q)).dist (hΦ_rat_meas q)) measurable_const
  have hΩ_conv_ae : ∀ᵐ x ∂μ, x ∈ Ω_conv := by
    filter_upwards [ae_all_iff.mpr hae_rat] with x hx; exact mem_iInter.mpr hx
  have hΩ_conv_θ_ae : ∀ᵐ x ∂μ, θ x ∈ Ω_conv := by
    rw [ae_iff]; have hpre : {x | ¬ θ x ∈ Ω_conv} = θ ⁻¹' Ω_convᶜ := rfl
    rw [hpre, hθ.measure_preimage hΩ_conv_meas.compl.nullMeasurableSet]; exact ae_iff.mp hΩ_conv_ae
  have hΦ_rat_mono : ∀ {x}, x ∈ Ω_conv → ∀ {q₁ q₂ : ℚ}, q₁ ≤ q₂ → Φ_rat q₁ x ≤ Φ_rat q₂ x := by
    intro x hx q₁ q₂ hq
    refine le_of_tendsto_of_tendsto' (mem_iInter.mp hx q₁) (mem_iInter.mp hx q₂) fun m ↦
      Finset.sum_le_sum fun N _ ↦ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun n _ ↦ by
          have hq' : (q₁ : ℝ) ≤ q₂ := Rat.cast_le.mpr hq; split_ifs <;> linarith)
        (inv_nonneg.mpr (Nat.cast_nonneg N))) (hc_nn m N)
  have hΦ_shift : ∀ {x}, x ∈ Ω_conv → θ x ∈ Ω_conv → ∀ t : ℝ, Φ x t = Φ (θ x) (t - f x) :=
    fun {x} hx hθx t ↦ sato_shift_eq θ f S hS_cocycle F (fun _ _ _ ↦ rfl) M_c c hc_nn hc_lt hc_sum
      Φ_rat hΦ_rat_bounds (mem_iInter.mp hx) (mem_iInter.mp hθx) t
  let Bad : ℝ → Set X := fun K ↦ {x | 1 / 2 ≤ Φ x (-K)} ∪ {x | Φ x K ≤ 1 / 2}
  have hBad_meas : ∀ K, MeasurableSet (Bad K) := fun K ↦
    (measurableSet_le measurable_const (hΦ_meas (-K))).union
      (measurableSet_le (hΦ_meas K) measurable_const)
  have htail_bound : ∀ {K : ℝ}, 0 < K → μ.real (Bad K) ≤ 8 * C / K ^ r := by
    intro K hK
    rcases exists_rat_btwn (by linarith : -K < -K / 2) with ⟨q_neg, hqn1, hqn2⟩
    rcases exists_rat_btwn (by linarith : K / 2 < K) with ⟨q_pos, hqp1, hqp2⟩
    have hK2_le : C / (K / 2) ^ r ≤ 2 * C / K ^ r := by
      rw [Real.div_rpow hK.le zero_le_two, div_div_eq_mul_div, mul_comm C]
      have h2r : (2 : ℝ) ^ r ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two hr1.le).trans_eq (Real.rpow_one 2)
      gcongr
    have havg_int : ∀ (N : ℕ) (h : X → ℝ), Measurable h → (∀ x, 0 ≤ h x) →
        (∀ x, h x ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, if K / 2 ≤ |S n x| then (1 : ℝ) else 0) →
        ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≤ ENNReal.ofReal (2 * C / K ^ r) := by
      intro N h _ _ hle
      rcases eq_or_ne N 0 with rfl | hN0
      · simp only [Nat.cast_zero, inv_zero, zero_mul] at hle
        exact (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hle x)).trans (by simp)
      · have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr hN0)
        have hS_tail : ∀ n, ∫⁻ x, ENNReal.ofReal (if K / 2 ≤ |S n x| then (1 : ℝ) else 0) ∂μ ≤
            ENNReal.ofReal (C / (K / 2) ^ r) := by
          intro n
          have hms : MeasurableSet {x | K / 2 ≤ |S n x|} :=
            measurableSet_le measurable_const (hS_meas n).norm
          have hset : (fun x ↦ ENNReal.ofReal (if K / 2 ≤ |S n x| then (1 : ℝ) else 0)) =
              ({x | K / 2 ≤ |S n x|}).indicator 1 := by
            ext x; simp only [Set.indicator_apply, Pi.one_apply, mem_ofPred_eq]; split_ifs <;> simp
          rw [hset, lintegral_indicator hms]; simp only [Pi.one_apply, lintegral_const,
            MeasurableSet.univ, Measure.restrict_apply, univ_inter, one_mul]
          have hmk := mul_meas_ge_le_lintegral₀ (μ := μ)
            (f := fun x ↦ ENNReal.ofReal (|S n x| ^ r))
            (((hS_meas n).norm.pow_const r).ennreal_ofReal.aemeasurable)
            (ENNReal.ofReal ((K / 2) ^ r))
          have hsub : {x | K / 2 ≤ |S n x|} ⊆
              {x | ENNReal.ofReal ((K / 2) ^ r) ≤ ENNReal.ofReal (|S n x| ^ r)} := fun _ hx ↦
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hx hr0.le)
          have hint_eq :
              ∫⁻ x, ENNReal.ofReal (|S n x| ^ r) ∂μ = ENNReal.ofReal (∫ x, |S n x| ^ r ∂μ) :=
            (ofReal_integral_eq_lintegral_ofReal
              (by simpa [S] using (birkhoffSum_memLr hθ.toMeasurePreserving hr0 hr1.le hf_mem n).2)
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
          have htr : (0 : ℝ≥0∞) < ENNReal.ofReal ((K / 2) ^ r) :=
            ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) r)
          rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (by positivity) r)]
          have hmk' : μ {x | ENNReal.ofReal ((K / 2) ^ r) ≤ ENNReal.ofReal (|S n x| ^ r)} *
              ENNReal.ofReal ((K / 2) ^ r) ≤ ∫⁻ x, ENNReal.ofReal (|S n x| ^ r) ∂μ := by
            rw [mul_comm]; exact hmk
          exact (ENNReal.le_div_iff_mul_le (Or.inl htr.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
            ((mul_le_mul_left (measure_mono hsub) _).trans
              (hmk'.trans (hint_eq.le.trans (ENNReal.ofReal_le_ofReal (hbdd n)))))
        have hind_m : ∀ n,
            Measurable (fun x ↦ ENNReal.ofReal (if K / 2 ≤ |S n x| then (1 : ℝ) else 0)) :=
          fun n ↦ (measurable_const.ite (measurableSet_le measurable_const (hS_meas n).norm)
            measurable_const).ennreal_ofReal
        refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hle x)).trans ?_
        have hmul_eq : (fun x ↦ ENNReal.ofReal ((N : ℝ)⁻¹ *
              ∑ n ∈ Finset.range N, if K / 2 ≤ |S n x| then (1 : ℝ) else 0)) =
            fun x ↦ ENNReal.ofReal ((N : ℝ)⁻¹) *
              ∑ n ∈ Finset.range N, ENNReal.ofReal (if K / 2 ≤ |S n x| then (1 : ℝ) else 0) := by
          ext x; rw [ENNReal.ofReal_mul (inv_nonneg.mpr hNp.le),
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by split_ifs <;> norm_num]
        rw [hmul_eq, lintegral_const_mul _ (Finset.measurable_sum _ fun n _ ↦ hind_m n),
          lintegral_sum_range hind_m N]
        calc ENNReal.ofReal ((N : ℝ)⁻¹) *
              ∑ n ∈ Finset.range N, ∫⁻ x, ENNReal.ofReal (if K / 2 ≤ |S n x| then (1 : ℝ) else 0) ∂μ
            ≤ ENNReal.ofReal ((N : ℝ)⁻¹) *
                ∑ _n ∈ Finset.range N, ENNReal.ofReal (C / (K / 2) ^ r) :=
              mul_le_mul_right (Finset.sum_le_sum fun n _ ↦ hS_tail n) _
          _ = ENNReal.ofReal (C / (K / 2) ^ r) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hNp.le),
                inv_mul_cancel₀ hNp.ne', ENNReal.ofReal_one, one_mul]
          _ ≤ ENNReal.ofReal (2 * C / K ^ r) := ENNReal.ofReal_le_ofReal hK2_le
    have hΩ_conv_null : μ.real Ω_convᶜ = 0 := by
      have h0 : μ {a | a ∉ Ω_conv} = 0 := ae_iff.mp hΩ_conv_ae
      change μ Ω_convᶜ = 0 at h0; rw [measureReal_def, h0, ENNReal.toReal_zero]
    have hneg_le : μ.real {x | 1 / 2 ≤ Φ x (-K)} ≤ 4 * C / K ^ r := by
      have hsub : {x | 1 / 2 ≤ Φ x (-K)} ⊆ {x | 1 / 2 ≤ Φ_rat q_neg x} ∪ Ω_convᶜ := by
        intro x hx; by_cases hxc : x ∈ Ω_conv
        · left; refine hx.trans (csSup_le (hΦ_ne x (-K)) ?_)
          rintro _ ⟨q, hq, rfl⟩; simp only [mem_ofPred_eq] at hq
          exact hΦ_rat_mono hxc (Rat.cast_le.mp (le_of_lt (lt_trans hq hqn1)))
        · exact Or.inr hxc
      calc μ.real {x | 1 / 2 ≤ Φ x (-K)}
          ≤ μ.real ({x | 1 / 2 ≤ Φ_rat q_neg x} ∪ Ω_convᶜ) := measureReal_mono hsub
        _ ≤ μ.real {x | 1 / 2 ≤ Φ_rat q_neg x} + μ.real Ω_convᶜ := measureReal_union_le _ _
        _ ≤ 4 * C / K ^ r := by
            rw [hΩ_conv_null, add_zero]
            refine (sato_markov_comb hc_nn hc_lt hc_sum (by positivity : 0 ≤ 2 * C / K ^ r)
              (fun N x ↦ F N x q_neg) (Φ_rat q_neg) (fun N ↦ hF_meas N q_neg)
              (fun N x ↦ hF_nonneg N x q_neg) (fun N hN1 ↦ havg_int N _ (hF_meas N q_neg)
                (hF_nonneg N · q_neg) fun x ↦
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ by
                    split_ifs with h1 h2
                    · rfl
                    · exfalso; apply h2; linarith [(abs_lt.mp (not_le.mp h2)).1]
                    · norm_num
                    · rfl) (inv_nonneg.mpr (Nat.cast_nonneg N)))
              (hae_rat q_neg) (hΦ_rat_meas q_neg)).trans_eq (by ring)
    have hpos_le : μ.real {x | Φ x K ≤ 1 / 2} ≤ 4 * C / K ^ r := by
      have hsub : {x | Φ x K ≤ 1 / 2} ⊆ {x | 1 / 2 ≤ 1 - Φ_rat q_pos x} ∪ Ω_convᶜ := by
        intro x hx; by_cases hxc : x ∈ Ω_conv
        · left; simp only [mem_ofPred_eq] at hx ⊢
          linarith [le_csSup (hΦ_bdd x K) ⟨q_pos, show (q_pos : ℝ) < K from hqp2, rfl⟩]
        · exact Or.inr hxc
      calc μ.real {x | Φ x K ≤ 1 / 2}
          ≤ μ.real ({x | 1 / 2 ≤ 1 - Φ_rat q_pos x} ∪ Ω_convᶜ) := measureReal_mono hsub
        _ ≤ μ.real {x | 1 / 2 ≤ 1 - Φ_rat q_pos x} + μ.real Ω_convᶜ := measureReal_union_le _ _
        _ ≤ 4 * C / K ^ r := by
            rw [hΩ_conv_null, add_zero]
            refine (sato_markov_comb hc_nn hc_lt hc_sum (by positivity : 0 ≤ 2 * C / K ^ r)
              (fun N x ↦ 1 - F N x q_pos) (fun x ↦ 1 - Φ_rat q_pos x)
              (fun N ↦ measurable_const.sub (hF_meas N q_pos))
              (fun N x ↦ sub_nonneg.mpr (hF_le_one N x q_pos))
              (fun N hN1 ↦ havg_int N _ (measurable_const.sub (hF_meas N q_pos))
                (fun x ↦ sub_nonneg.mpr (hF_le_one N x q_pos)) fun x ↦ by
                  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
                  have hNsum : (N : ℝ) = ∑ _n ∈ Finset.range N, (1 : ℝ) := by simp
                  have hsub_s :
                      (N : ℝ) - ∑ n ∈ Finset.range N, (if S n x < q_pos then (1 : ℝ) else 0) ≤
                      ∑ n ∈ Finset.range N, if K / 2 ≤ |S n x| then (1 : ℝ) else 0 := by
                    rw [hNsum, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun n _ ↦ ?_
                    by_cases h1 : S n x < q_pos
                    · simp only [h1, ↓reduceIte, sub_self]; split_ifs <;> norm_num
                    · have h2 : K / 2 ≤ |S n x| :=
                        (le_of_lt (lt_of_lt_of_le hqp1 (not_lt.mp h1))).trans (le_abs_self _)
                      simp [h1, h2]
                  calc 1 - F N x q_pos = (N : ℝ)⁻¹ * ((N : ℝ) -
                        ∑ n ∈ Finset.range N, if S n x < q_pos then (1 : ℝ) else 0) := by
                          simp only [F]; field_simp [hNp.ne']
                    _ ≤ (N : ℝ)⁻¹ *
                          ∑ n ∈ Finset.range N, if K / 2 ≤ |S n x| then (1 : ℝ) else 0 :=
                        mul_le_mul_of_nonneg_left hsub_s (inv_nonneg.mpr hNp.le))
              (by filter_upwards [hae_rat q_pos] with x hx
                  have h2 : (fun m ↦ ∑ N ∈ Finset.range (M_c m), c m N * (1 - F N x q_pos)) =
                      fun m ↦ 1 - ∑ N ∈ Finset.range (M_c m), c m N * F N x q_pos := by
                    ext m; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hc_sum m]
                  rw [h2]; exact tendsto_const_nhds.sub hx)
              (measurable_const.sub (hΦ_rat_meas q_pos))).trans_eq (by ring)
    calc μ.real (Bad K) ≤ μ.real {x | 1 / 2 ≤ Φ x (-K)} + μ.real {x | Φ x K ≤ 1 / 2} :=
          measureReal_union_le _ _
      _ ≤ 4 * C / K ^ r + 4 * C / K ^ r := add_le_add hneg_le hpos_le
      _ = 8 * C / K ^ r := by ring
  let g : X → ℝ := fun x ↦ sSup {t : ℝ | Φ x t ≤ 1 / 2}
  have hbound_of_not_Bad : ∀ {K : ℝ} {x : X}, 0 < K → x ∉ Bad K →
      {t : ℝ | Φ x t ≤ 1 / 2}.Nonempty ∧ BddAbove {t : ℝ | Φ x t ≤ 1 / 2} ∧ |g x| ≤ K := by
    intro K x hK hx
    simp only [Bad, mem_union, mem_ofPred_eq, not_or, not_le] at hx
    have hne : {t : ℝ | Φ x t ≤ 1 / 2}.Nonempty := ⟨-K, le_of_lt hx.1⟩
    have hbdd_K : K ∈ upperBounds {t : ℝ | Φ x t ≤ 1 / 2} := fun t ht ↦ by
      by_contra hgt; push Not at hgt
      linarith [hx.2, hΦ_mono x hgt.le, show Φ x t ≤ 1 / 2 from ht]
    refine ⟨hne, ⟨K, hbdd_K⟩,
      abs_le.mpr ⟨le_csSup ⟨K, hbdd_K⟩ (le_of_lt hx.1), csSup_le hne hbdd_K⟩⟩
  let Ω₁ : Set X := ⋃ m : ℕ, {x | x ∉ Bad (m + 1 : ℝ)}
  have hΩ₁_meas : MeasurableSet Ω₁ := MeasurableSet.iUnion fun m ↦ (hBad_meas (m + 1 : ℝ)).compl
  have hΩ₁_null : μ Ω₁ᶜ = 0 := by
    rw [← measureReal_eq_zero_iff]; refine le_antisymm ?_ measureReal_nonneg
    refine ge_of_tendsto' (x := atTop) (f := fun m : ℕ ↦ 8 * C / (m + 1 : ℝ) ^ r)
      (by simpa using tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hr0).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))) fun m ↦ ?_
    have hsub : Ω₁ᶜ ⊆ Bad (m + 1 : ℝ) := fun x hx ↦ by
      simp only [Ω₁, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hx
      exact hx m
    exact (measureReal_mono hsub).trans (htail_bound (by positivity))
  let Ω₀ : Set X := Ω_conv ∩ (θ ⁻¹' Ω_conv) ∩ Ω₁
  have hΩ₀_meas : MeasurableSet Ω₀ :=
    (hΩ_conv_meas.inter (hθ.measurable hΩ_conv_meas)).inter hΩ₁_meas
  have hΩ₀_ae : ∀ᵐ x ∂μ, x ∈ Ω₀ := by
    filter_upwards [hΩ_conv_ae, hΩ_conv_θ_ae, compl_mem_ae_iff.mpr hΩ₁_null] with x h1 h2 h3
    exact ⟨⟨h1, h2⟩, by simpa using h3⟩
  have hΩ₀_null : μ Ω₀ᶜ = 0 := ae_iff.mp hΩ₀_ae
  let g₀ : X → ℝ := fun x ↦ if x ∈ Ω₀ then g x else 0
  have hg₀_meas : Measurable g₀ := by
    refine measurable_of_Iio fun a ↦ ?_
    have heq : g₀ ⁻¹' Iio a =
        (Ω₀ ∩ ⋃ q : ℚ, if (q : ℝ) < a then {x | 1 / 2 < Φ x q} else ∅) ∪
          (if 0 < a then Ω₀ᶜ else ∅) := by
      ext x; simp only [g₀, mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_iUnion]
      by_cases hx : x ∈ Ω₀
      · simp only [hx, ↓reduceIte, true_and]
        rcases mem_iUnion.mp hx.2 with ⟨m, hm⟩
        rcases hbound_of_not_Bad (by positivity) hm with ⟨hne, hbddA, _⟩
        constructor
        · intro hga; rcases exists_rat_btwn hga with ⟨q, hq1, hq2⟩
          refine Or.inl ⟨q, ?_⟩; simp only [hq2, ↓reduceIte, mem_ofPred_eq]
          by_contra hle; push Not at hle; linarith [le_csSup hbddA hle]
        · rintro (⟨q, hq⟩ | hfalse)
          · split_ifs at hq with hqa
            · simp only [mem_ofPred_eq] at hq
              refine lt_of_le_of_lt (csSup_le hne fun t ht ↦ ?_) hqa
              by_contra htq; push Not at htq
              linarith [hΦ_mono x htq.le, show Φ x t ≤ 1 / 2 from ht]
            · simp at hq
          · split_ifs at hfalse with ha
            · exact absurd hx hfalse
            · simp at hfalse
      · simp [hx]
    rw [heq]
    refine (hΩ₀_meas.inter (MeasurableSet.iUnion fun q ↦ ?_)).union
      (by split_ifs <;> simp [hΩ₀_meas])
    split_ifs
    · exact measurableSet_lt measurable_const (hΦ_meas q)
    · exact MeasurableSet.empty
  have hθ_ae : ∀ᵐ x ∂μ, θ x ∈ Ω₀ := by
    rw [ae_iff]; have hpre : {x | ¬ θ x ∈ Ω₀} = θ ⁻¹' Ω₀ᶜ := rfl
    rw [hpre, hθ.measure_preimage hΩ₀_meas.compl.nullMeasurableSet, hΩ₀_null]
  have hcob_eq : ∀ᵐ x ∂μ, f x = g x - koopman θ g x := by
    filter_upwards [hΩ₀_ae, hθ_ae] with x hx1 hx2
    rcases mem_iUnion.mp hx1.2 with ⟨m1, hm1⟩
    rcases mem_iUnion.mp hx2.2 with ⟨m2, hm2⟩
    rcases hbound_of_not_Bad (by positivity) hm1 with ⟨hne1, _, _⟩
    rcases hbound_of_not_Bad (by positivity) hm2 with ⟨hne2, hbdd2, _⟩
    have himg : {t : ℝ | Φ x t ≤ 1 / 2} = (· + f x) '' {s : ℝ | Φ (θ x) s ≤ 1 / 2} := by
      ext t; simp only [mem_ofPred_eq, mem_image]; constructor
      · intro ht; refine ⟨t - f x, ?_, sub_add_cancel t (f x)⟩; rwa [← hΦ_shift hx1.1.1 hx1.1.2]
      · rintro ⟨s, hs, rfl⟩; rw [hΦ_shift hx1.1.1 hx1.1.2, add_sub_cancel_right]; exact hs
    have hbdd_img : BddAbove ((· + f x) '' {s : ℝ | Φ (θ x) s ≤ 1 / 2}) := by
      rcases hbdd2 with ⟨M₂, hM₂⟩
      exact ⟨M₂ + f x, by rintro _ ⟨s, hs, rfl⟩; exact add_le_add_left (hM₂ hs) _⟩
    have hsup_eq : g x = g (θ x) + f x := by
      simp only [g, himg]; refine le_antisymm ?_ ?_
      · refine csSup_le (hne2.image _) ?_; rintro _ ⟨s, hs, rfl⟩
        exact add_le_add_left (le_csSup hbdd2 hs) (f x)
      · have hle : sSup {s | Φ (θ x) s ≤ 1 / 2} ≤
            sSup ((· + f x) '' {s | Φ (θ x) s ≤ 1 / 2}) - f x :=
          csSup_le hne2 fun s hs ↦ le_sub_iff_add_le.mpr (le_csSup hbdd_img ⟨s, hs, rfl⟩)
        linarith
    simp only [koopman_apply]; linarith
  set M : ℝ := (32 * C + 1) ^ r⁻¹
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (by linarith) r⁻¹
  have hMr : M ^ r = 32 * C + 1 := by
    simp only [M, ← Real.rpow_mul (by linarith : 0 ≤ 32 * C + 1), inv_mul_cancel₀ hr0.ne',
      Real.rpow_one]
  let B : Set X := Ω₀ ∩ {x | |g x| ≤ M}
  have hB_meas : MeasurableSet B := by
    have heq : B = Ω₀ ∩ {x | |g₀ x| ≤ M} := by ext x; by_cases hx : x ∈ Ω₀ <;> simp [B, g₀, hx]
    rw [heq]; exact hΩ₀_meas.inter (measurableSet_le hg₀_meas.norm measurable_const)
  have hB_prob : 3 / 4 ≤ μ.real B := by
    have hcomp_sub : Bᶜ ⊆ Ω₀ᶜ ∪ Bad M := by
      intro x hx; simp only [B, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, not_and_or, not_le,
        mem_union] at hx ⊢
      rcases hx with hx1 | hx2
      · exact Or.inl hx1
      · right; by_contra hnot; rcases hbound_of_not_Bad hM_pos hnot with ⟨_, _, hleM⟩; linarith
    have hBc_le : μ.real Bᶜ ≤ 1 / 4 := by
      calc μ.real Bᶜ ≤ μ.real (Ω₀ᶜ ∪ Bad M) := measureReal_mono hcomp_sub
        _ ≤ μ.real Ω₀ᶜ + μ.real (Bad M) := measureReal_union_le _ _
        _ ≤ 8 * C / M ^ r := by
            rw [measureReal_def, hΩ₀_null, ENNReal.toReal_zero, zero_add]; exact htail_bound hM_pos
        _ ≤ 1 / 4 := by rw [hMr, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hsum1 : μ.real B + μ.real Bᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hB_meas.compl, union_compl_self, probReal_univ]
    linarith
  let A : ℕ → X → ℝ≥0∞ := fun N x ↦ ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, |S m x| ^ r)
  have hA_meas : ∀ N, Measurable (A N) := fun N ↦
    ((Finset.measurable_sum _ fun m _ ↦ (hS_meas m).norm.pow_const r).const_mul _).ennreal_ofReal
  have hA_int : ∀ N, ∫⁻ x, A N x ∂μ ≤ ENNReal.ofReal C := by
    intro N; rcases eq_or_ne N 0 with rfl | hN0
    · simp [A]
    · have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr hN0)
      have hintm : ∀ m, Integrable (fun x ↦ |S m x| ^ r) μ := fun m ↦ by
        simpa [S] using (birkhoffSum_memLr hθ.toMeasurePreserving hr0 hr1.le hf_mem m).2
      rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_sum_range hintm N).const_mul _)
        (ae_of_all _ fun _ ↦ mul_nonneg (inv_nonneg.mpr hNp.le)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_const_mul, integral_sum_range hintm N]
      calc (N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, ∫ x, |S m x| ^ r ∂μ
          ≤ (N : ℝ)⁻¹ * ∑ _m ∈ Finset.range N, C :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hbdd m) (inv_nonneg.mpr hNp.le)
        _ = C := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hNp.ne', one_mul]
  have hae_bound : ∀ᵐ x ∂μ, ENNReal.ofReal (|g x| ^ r) ≤
      ENNReal.ofReal (4 * M ^ r) + 4 * Filter.liminf (fun N ↦ A N x) atTop := by
    filter_upwards [hθ.ae_tendsto_birkhoffAverage_indicator_prob hB_meas,
      ae_all_iff.mpr
        (koopman_coboundary_iterate hθ.toMeasurePreserving hcob_eq)] with x hx_birk hx_cob
    have hev_N : ∀ᶠ N in atTop,
        ENNReal.ofReal (|g x| ^ r) ≤ ENNReal.ofReal (4 * M ^ r) + 4 * A N x := by
      refine ((hx_birk.eventually (Ici_mem_nhds (by linarith : (1 / 2 : ℝ) < μ.real B))).and
        (eventually_ge_atTop 4)).mono fun N ⟨havg, hN4⟩ ↦ ?_
      have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hcount : (1 / 2 : ℝ) * N ≤ ∑ n ∈ Finset.range N, B.indicator (1 : X → ℝ) (θ^[n] x) := by
        simpa [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div,
          le_div_iff₀ hNp] using havg
      have hsplit : ∑ n ∈ Finset.range N, B.indicator (1 : X → ℝ) (θ^[n] x) =
          B.indicator (1 : X → ℝ) x + ∑ n ∈ Finset.Ico 1 N, B.indicator (1 : X → ℝ) (θ^[n] x) := by
        have h1 : Finset.range N = insert 0 (Finset.Ico 1 N) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [h1, Finset.sum_insert (by simp), Function.iterate_zero_apply]
      have h0_le : B.indicator (1 : X → ℝ) x ≤ 1 := by by_cases hxB : x ∈ B <;> simp [hxB]
      have hcount_Ico :
          (1 / 4 : ℝ) * N ≤ ∑ n ∈ Finset.Ico 1 N, B.indicator (1 : X → ℝ) (θ^[n] x) := by
        have : (4 : ℝ) ≤ N := Nat.cast_le.mpr hN4; linarith
      have hsum_le :
          ((1 / 4 : ℝ) * N) * |g x| ^ r ≤ N * M ^ r + ∑ m ∈ Finset.range N, |S m x| ^ r := by
        calc ((1 / 4 : ℝ) * N) * |g x| ^ r
            ≤ (∑ n ∈ Finset.Ico 1 N, B.indicator (1 : X → ℝ) (θ^[n] x)) * |g x| ^ r :=
              mul_le_mul_of_nonneg_right hcount_Ico (Real.rpow_nonneg (abs_nonneg _) r)
          _ = ∑ n ∈ Finset.Ico 1 N, B.indicator (1 : X → ℝ) (θ^[n] x) * |g x| ^ r :=
            Finset.sum_mul _ _ _
          _ ≤ ∑ n ∈ Finset.Ico 1 N, (M ^ r + |S (n - 1) x| ^ r) := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
              by_cases hθB : θ^[n] x ∈ B
              · simp only [Set.indicator_of_mem hθB, Pi.one_apply, one_mul]
                have htel : g x - g (θ^[n] x) = S (n - 1) x := by
                  have hsum :
                      ∑ k ∈ Finset.range n, (koopman θ)^[k] f x = g x - (koopman θ)^[n] g x := by
                    simp_rw [hx_cob]
                    simp only [Pi.sub_apply]
                    rw [Finset.sum_range_sub' (fun k ↦ (koopman θ)^[k] g x) n,
                      Function.iterate_zero_apply]
                  have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn1
                  simpa [S, hn_eq, koopman_iterate_apply] using hsum.symm
                have habs : |g x| ≤ M + |S (n - 1) x| := by
                  have h1 : |g x| ≤ |g (θ^[n] x)| + |g x - g (θ^[n] x)| := by
                    simpa [sub_add_cancel] using abs_add_le (g (θ^[n] x)) (g x - g (θ^[n] x))
                  have h2 : |g (θ^[n] x)| ≤ M := hθB.2
                  rw [htel] at h1; linarith
                exact (Real.rpow_le_rpow (abs_nonneg _) habs hr0.le).trans
                  (Real.rpow_add_le_add_rpow hM_pos.le (abs_nonneg _) hr0.le hr1.le)
              · simp only [Set.indicator_of_notMem hθB, zero_mul]
                exact add_nonneg (Real.rpow_nonneg hM_pos.le r) (Real.rpow_nonneg (abs_nonneg _) r)
          _ = ∑ n ∈ Finset.Ico 1 N, M ^ r + ∑ n ∈ Finset.Ico 1 N, |S (n - 1) x| ^ r :=
            Finset.sum_add_distrib
          _ ≤ N * M ^ r + ∑ m ∈ Finset.range N, |S m x| ^ r := by
              refine add_le_add ?_ ?_
              · simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N 1))
                  (Real.rpow_nonneg hM_pos.le r)
              · have hshift : ∑ n ∈ Finset.Ico 1 N, |S (n - 1) x| ^ r =
                    ∑ m ∈ Finset.range (N - 1), |S m x| ^ r :=
                  Finset.sum_bij (fun n _ ↦ n - 1)
                    (fun n hn ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega)
                    (fun n₁ hn₁ n₂ hn₂ h ↦ by simp only [Finset.mem_Ico] at hn₁ hn₂; omega)
                    (fun m hm ↦ ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by
                      simp only [Finset.mem_range] at hm; omega⟩, by omega⟩)
                    (fun _ _ ↦ rfl)
                rw [hshift]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N 1))
                  fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r
      have hreal_le :
          |g x| ^ r ≤ 4 * M ^ r + 4 * ((N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, |S m x| ^ r) := by
        rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div,
          div_le_iff₀ (by norm_num : (0 : ℝ) < 4)] at hsum_le
        have h1 : |g x| ^ r ≤ (N * M ^ r + ∑ m ∈ Finset.range N, |S m x| ^ r) * 4 / N := by
          rw [le_div_iff₀ hNp]; linarith
        calc |g x| ^ r ≤ (N * M ^ r + ∑ m ∈ Finset.range N, |S m x| ^ r) * 4 / N := h1
          _ = 4 * M ^ r + 4 * ((N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, |S m x| ^ r) := by
            field_simp [hNp.ne']
      calc ENNReal.ofReal (|g x| ^ r)
          ≤ ENNReal.ofReal (4 * M ^ r + 4 * ((N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, |S m x| ^ r)) :=
            ENNReal.ofReal_le_ofReal hreal_le
        _ = ENNReal.ofReal (4 * M ^ r) + 4 * A N x := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by norm_num)]
            norm_num [A]
    exact (le_liminf_of_le (h := hev_N)).trans_eq
      ((liminf_const_add_ennreal _ _).symm.trans
        (congr_arg _ (ENNReal.liminf_const_mul_of_ne_top (a := 4) ENNReal.coe_ne_top)))
  have hlint_g : (∫⁻ x, ENNReal.ofReal (|g x| ^ r) ∂μ) < ⊤ := by
    have hfatou_A : ∫⁻ x, Filter.liminf (fun N ↦ A N x) atTop ∂μ ≤ ENNReal.ofReal C :=
      (MeasureTheory.lintegral_liminf_le fun N ↦ hA_meas N).trans
        (Filter.liminf_le_of_frequently_le
          ((eventually_atTop.mpr ⟨0, fun N _ ↦ hA_int N⟩).frequently)
          ⟨0, eventually_atTop.mpr ⟨0, fun _ _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _)⟩⟩)
    calc ∫⁻ x, ENNReal.ofReal (|g x| ^ r) ∂μ
        ≤ ∫⁻ x, (ENNReal.ofReal (4 * M ^ r) + 4 * Filter.liminf (fun N ↦ A N x) atTop) ∂μ :=
          lintegral_mono_ae hae_bound
      _ = ENNReal.ofReal (4 * M ^ r) + 4 * ∫⁻ x, Filter.liminf (fun N ↦ A N x) atTop ∂μ := by
          rw [lintegral_add_left measurable_const,
            lintegral_const_mul _ (Measurable.liminf hA_meas),
            lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (4 * M ^ r) + 4 * ENNReal.ofReal C :=
        add_le_add_right (mul_le_mul_right hfatou_A 4) _
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
          ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top⟩
  have hg_aemeas : AEMeasurable g μ :=
    ⟨g₀, hg₀_meas, hΩ₀_ae.mono fun x hx ↦ by simp [g₀, hx]⟩
  refine ⟨g, ⟨hg_aemeas.aestronglyMeasurable,
    ⟨((Real.continuous_rpow_const hr0.le).comp_aestronglyMeasurable
      hg_aemeas.aestronglyMeasurable.norm).aemeasurable.aestronglyMeasurable, ?_⟩⟩, hcob_eq⟩
  simpa [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)] using
    hlint_g

private lemma sato_real {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {θ : X → X} (hθ : Ergodic θ μ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : X → ℝ} (hf : MemLr μ r f)
    (hbdd : BddAbove (Set.range fun n : ℕ ↦
      ∫ x, ‖∑ k ∈ Finset.range (n + 1), (koopman θ)^[k] f x‖ ^ r ∂μ)) :
    f ∈ coboundarySet θ μ r := by
  let f₀ : X → ℝ := hf.1.mk f
  have hf_eq : f =ᵐ[μ] f₀ := hf.1.ae_eq_mk
  have hf₀_mem : MemLr μ r f₀ := ⟨hf.1.measurable_mk.aestronglyMeasurable,
    hf.2.congr (by filter_upwards [hf_eq] with x hx; simp [hx])⟩
  have hsum_eq : ∀ n : ℕ, (fun x ↦ ∑ k ∈ Finset.range (n + 1), (koopman θ)^[k] f x) =ᵐ[μ]
      fun x ↦ ∑ k ∈ Finset.range (n + 1), (koopman θ)^[k] f₀ x := fun n ↦ by
    have hiter : ∀ k : ℕ, (koopman θ)^[k] f =ᵐ[μ] (koopman θ)^[k] f₀ := fun k ↦ by
      induction k with
      | zero => exact hf_eq
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                     exact hθ.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp ih
    filter_upwards [ae_all_iff.mpr fun k ↦
        (hiter k).mono fun x hx (_ : k ∈ Finset.range (n + 1)) ↦ hx]
      with x hx using Finset.sum_congr rfl fun k hk ↦ hx k hk
  rcases hbdd with ⟨C, hC⟩
  have hC0 : 0 ≤ C :=
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _).trans (hC ⟨0, rfl⟩)
  have hbdd₀ : ∀ n : ℕ,
      ∫ x, |∑ k ∈ Finset.range (n + 1), (koopman θ)^[k] f₀ x| ^ r ∂μ ≤ C := fun n ↦ by
    have hcongr : ∫ x, |∑ k ∈ Finset.range (n + 1), (koopman θ)^[k] f₀ x| ^ r ∂μ =
        ∫ x, ‖∑ k ∈ Finset.range (n + 1), (koopman θ)^[k] f x‖ ^ r ∂μ :=
      integral_congr_ae ((hsum_eq n).mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [← hx, Real.norm_eq_abs])
    rw [hcongr]; exact hC ⟨n, rfl⟩
  rcases sato_real_of_measurable_bdd hθ hr0 hr1 hf.1.measurable_mk hf₀_mem hC0 hbdd₀ with
    ⟨g, hg, hcob⟩
  exact ⟨g, hg, hf_eq.trans hcob⟩

/-- Sato's coboundary characterization: for an ergodic probability-preserving map $\theta$
and $f \in L^r(\mu)$ ($0 < r < 1$), $f \in (I - T)L^r(\mu)$ if and only if the $L^r$ integrals of
the Birkhoff sums $\sum_{k=0}^{n-1} T^k f$ are uniformly bounded in $n \ge 1$. -/
theorem mem_coboundarySet_iff_bddAbove_birkhoffSum
    {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {θ : X → X} (hθ : Ergodic θ μ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : X → ℂ} (hf : MemLr μ r f) :
    f ∈ coboundarySet θ μ r ↔
      BddAbove (Set.range fun n : ℕ ↦
        ∫ x, ‖∑ k ∈ Finset.range (n + 1), (koopman θ)^[k] f x‖ ^ r ∂μ) := by
  constructor
  · rintro ⟨g, hg, hf_eq⟩
    refine ⟨2 * ∫ x, ‖g x‖ ^ r ∂μ, ?_⟩
    rintro _ ⟨n, rfl⟩; dsimp only
    have hall : ∀ᵐ x ∂μ, ∀ k ∈ Finset.range (n + 1),
        (koopman θ)^[k] f x = (koopman θ)^[k] g x - (koopman θ)^[k + 1] g x :=
      ae_all_iff.mpr fun k ↦ (koopman_coboundary_iterate hθ.toMeasurePreserving hf_eq k).mono
        fun x hx _ ↦ hx
    have hsum_ae : (fun x ↦ ‖∑ k ∈ Finset.range (n + 1), (koopman θ)^[k] f x‖ ^ r) =ᵐ[μ]
        fun x ↦ ‖g x - (koopman θ)^[n + 1] g x‖ ^ r := by
      filter_upwards [hall] with x hx; congr 2
      rw [Finset.sum_congr rfl hx, Finset.sum_range_sub' (fun k ↦ (koopman θ)^[k] g x) (n + 1),
        Function.iterate_zero_apply]
    rw [integral_congr_ae hsum_ae]
    calc ∫ x, ‖g x - (koopman θ)^[n + 1] g x‖ ^ r ∂μ
        ≤ ∫ x, (‖g x‖ ^ r + ‖(koopman θ)^[n + 1] g x‖ ^ r) ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (hg.2.add (memLr_koopman_iterate hθ.toMeasurePreserving hg (n + 1)).2)
            (ae_of_all _ fun x ↦ by
              simpa only [sub_zero, zero_sub, norm_neg] using
                norm_sub_rpow_le (u := g x) (v := (0 : ℂ))
                  (w := (koopman θ)^[n + 1] g x) hr0 hr1.le)
      _ = 2 * ∫ x, ‖g x‖ ^ r ∂μ := by
          rw [integral_add hg.2 (memLr_koopman_iterate hθ.toMeasurePreserving hg (n + 1)).2,
            integral_norm_koopman_iterate_rpow hθ.toMeasurePreserving hr0.le hg (n + 1), two_mul]
  · rintro ⟨C, hC⟩
    have hcomp : ∀ (L : ℂ →ₗ[ℝ] ℝ) (hL_cont : Continuous L) (hL_le : ∀ z, |L z| ≤ ‖z‖),
        (fun x ↦ L (f x)) ∈ coboundarySet θ μ r := by
      intro L hL_cont hL_le
      refine sato_real hθ hr0 hr1
        ⟨hL_cont.comp_aestronglyMeasurable hf.1, hf.2.mono'
          ((Real.continuous_rpow_const hr0.le).comp_aestronglyMeasurable
            (hL_cont.comp_aestronglyMeasurable hf.1).norm) (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact Real.rpow_le_rpow (norm_nonneg _) (hL_le (f x)) hr0.le)⟩
        ⟨C, by
          rintro _ ⟨n, rfl⟩
          refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (birkhoffSum_memLr hθ.toMeasurePreserving hr0 hr1.le hf n).2
            (ae_of_all _ fun x ↦ ?_)).trans (hC ⟨n, rfl⟩)
          have hL_sum : ∑ k ∈ Finset.range (n + 1), (koopman θ)^[k] (fun y ↦ L (f y)) x =
              L (∑ k ∈ Finset.range (n + 1), (koopman θ)^[k] f x) := by
            simp only [koopman_iterate_apply, map_sum]
          dsimp only; rw [hL_sum]
          exact Real.rpow_le_rpow (norm_nonneg _) (hL_le _) hr0.le⟩
    rcases hcomp Complex.reLm Complex.continuous_re Complex.abs_re_le_norm with
      ⟨g_re, hg_re, hcob_re⟩
    rcases hcomp Complex.imLm Complex.continuous_im Complex.abs_im_le_norm with
      ⟨g_im, hg_im, hcob_im⟩
    let g : X → ℂ := fun x ↦ Complex.mk (g_re x) (g_im x)
    have hg_mem : MemLr μ r g := by
      have heq : g = (fun x ↦ (g_re x : ℂ)) + fun x ↦ (g_im x : ℂ) * Complex.I := by
        ext x; apply Complex.ext <;> simp [g]
      have hg1 : MemLr μ r (fun x ↦ (g_re x : ℂ)) :=
        ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hg_re.1, by simpa using hg_re.2⟩
      have hg2 : MemLr μ r (fun x ↦ (g_im x : ℂ) * Complex.I) :=
        ⟨(Complex.continuous_ofReal.comp_aestronglyMeasurable hg_im.1).mul
          aestronglyMeasurable_const, by simpa using hg_im.2⟩
      rw [heq]
      exact hg1.add hr0 hr1.le hg2
    refine ⟨g, hg_mem, ?_⟩
    filter_upwards [hcob_re, hcob_im] with x hrx hix
    apply Complex.ext
    · simpa [g, koopman_apply] using hrx
    · simpa [g, koopman_apply] using hix

end SatoTheorem

end Papers.arxiv_2401_00567
