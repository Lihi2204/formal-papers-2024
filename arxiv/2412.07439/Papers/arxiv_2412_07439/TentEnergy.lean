module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rama Rawat, Haripada Roy, "Fractional
   Hardy's inequality for half-spaces in the Heisenberg group", arXiv:2412.07439,
   https://arxiv.org/abs/2412.07439, DOI: https://doi.org/10.1016/j.jmaa.2025.129674. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_07439.FractionalSobolev

import PaperLib.Analysis.HeisenbergHeat.WeightConvolution
import PaperLib.Analysis.MetricMeasure.RieszPotential

/-!
# Radial Power Integrability and Finite Horizontal-Singular Energy of `koranyiTent`

Establishes upper Ahlfors $(2n)$-regularity and local/exterior radial power integrability on
`HorizSpace n`, then proves that the Korányi tent test function `koranyiTent ξ₀ R` has strictly
finite horizontal-singular fractional Gagliardo energy (`horizGagliardoEnergy_koranyiTent_lt_top`)
and belongs to $W^{s,p,\alpha}(\Omega)$ (`memHorizFracSobolev_koranyiTent`) whenever $n \ge 1$,
$R > 0$, $p > 0$, $s > 0$, $0 \le \alpha < 2n$, and $s p + \alpha < p$.

## Main declarations

- `Papers.arxiv_2412_07439.isUpperAhlforsRegularWith_volume_horizSpace`
- `Papers.arxiv_2412_07439.lintegral_horizSpace_norm_rpow_ball_lt_top`
- `Papers.arxiv_2412_07439.lintegral_horizSpace_norm_rpow_compl_ball_lt_top`
- `Papers.arxiv_2412_07439.horizGagliardoEnergy_koranyiTent_lt_top`
- `Papers.arxiv_2412_07439.memHorizFracSobolev_koranyiTent`

## Source correspondence

- `main.tex` (`arXiv:2412.07439`):
  - Section 1 (lines 224–252, intended-domain finiteness of $[f]_{s,p,\alpha,\Omega}$):
    `Papers.arxiv_2412_07439.horizGagliardoEnergy_koranyiTent_lt_top`,
    `Papers.arxiv_2412_07439.memHorizFracSobolev_koranyiTent`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped CompactlySupported ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_07439

open HeisenbergGroupN

section KoranyiTentHorizEnergy
variable {n : ℕ}

/-- Lebesgue `volume` on the $2n$-dimensional Euclidean horizontal plane `HorizSpace n` is upper
Ahlfors $(2n)$-regular with constant `(volume (Metric.ball (0 : HorizSpace n) 1)).toNNReal`. -/
theorem isUpperAhlforsRegularWith_volume_horizSpace :
    IsUpperAhlforsRegularWith (2 * (n : ℝ))
      (volume (Metric.ball (0 : HorizSpace n) 1)).toNNReal
      (volume : Measure (HorizSpace n)) := by
  have hpos : 0 < volume (Metric.ball (0 : HorizSpace n) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hlt : volume (Metric.ball (0 : HorizSpace n) 1) < ⊤ := measure_ball_lt_top
  refine ⟨ENNReal.toNNReal_pos hpos.ne' hlt.ne, fun z r hr ↦ ?_⟩
  rw [Measure.addHaar_closedBall volume z hr.le, finrank_horizSpace,
    ENNReal.coe_toNNReal hlt.ne, ENNReal.ofReal_rpow_of_pos hr, mul_comm]
  refine le_of_eq (congrArg (volume (Metric.ball (0 : HorizSpace n) 1) * ENNReal.ofReal ·) ?_)
  rw [show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

private lemma lintegral_norm_rpow_closedBall_lt_top {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {Q R β : ℝ} {C₂ : ℝ≥0} {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] [ProperSpace E]
    (hμ : IsUpperAhlforsRegularWith Q C₂ μ) (hR : 0 < R) (hβ : β < Q) :
    ∫⁻ x in Metric.closedBall (0 : E) R, ENNReal.ofReal (‖x‖ ^ (-β)) ∂μ < ⊤ := by
  rcases le_or_gt β 0 with hβ0 | hβ0
  · refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (R ^ (-β)))
      isClosed_closedBall.measurableSet fun x hx ↦ ?_).trans_lt ?_
    · have hle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall] using hx
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg x) hle (neg_nonneg.mpr hβ0))
    · rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top
  · obtain ⟨C, _, hC⟩ := MeasureTheory.lintegral_dist_rpow_closedBall_le hμ hβ0 hβ
    simpa only [dist_zero_left] using (hC 0 R hR).trans_lt ENNReal.ofReal_lt_top

private lemma lintegral_norm_rpow_compl_ball_lt_top {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Q R β : ℝ} {C₂ : ℝ≥0} {μ : Measure E}
    (hμ : IsUpperAhlforsRegularWith Q C₂ μ) (hQ : 0 ≤ Q) (hR : 0 < R) (hβ : Q < β) :
    ∫⁻ x in (Metric.ball (0 : E) R)ᶜ, ENNReal.ofReal (‖x‖ ^ (-β)) ∂μ < ⊤ := by
  have hcongr : ∫⁻ x in (Metric.ball (0 : E) R)ᶜ, ENNReal.ofReal (‖x‖ ^ (-β)) ∂μ =
      ∫⁻ x in (Metric.ball (0 : E) R)ᶜ, ENNReal.ofReal (dist (0 : E) x) ^ (-β) ∂μ :=
    setLIntegral_congr_fun measurableSet_ball.compl fun x hx ↦ by
      have hge : R ≤ ‖x‖ := by simpa [Metric.mem_ball, not_lt] using hx
      rw [dist_zero_left, ENNReal.ofReal_rpow_of_pos (hR.trans_le hge)]
  rw [hcongr]
  exact (MeasureTheory.lintegral_compl_ball_dist_rpow_le hμ (hQ.trans hβ.le) hβ hR 0).trans_lt <|
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hR).ne'
        ENNReal.ofReal_ne_top).lt_top

/-- Local radial integrability of `‖z‖ ^ (-β)` on `Metric.ball (0 : HorizSpace n) R` for
$\beta < 2n$. -/
theorem lintegral_horizSpace_norm_rpow_ball_lt_top {R β : ℝ}
    (hR : 0 < R) (hβ : β < 2 * (n : ℝ)) :
    ∫⁻ z in Metric.ball (0 : HorizSpace n) R, ENNReal.ofReal (‖z‖ ^ (-β)) < ⊤ :=
  (lintegral_mono_set Metric.ball_subset_closedBall).trans_lt
    (lintegral_norm_rpow_closedBall_lt_top
      (isUpperAhlforsRegularWith_volume_horizSpace (n := n)) hR hβ)

/-- Exterior radial integrability of `‖z‖ ^ (-β)` on `(Metric.ball (0 : HorizSpace n) R)ᶜ` for
$2n < \beta$. -/
theorem lintegral_horizSpace_norm_rpow_compl_ball_lt_top {R β : ℝ}
    (hR : 0 < R) (hβ : 2 * (n : ℝ) < β) :
    ∫⁻ z in (Metric.ball (0 : HorizSpace n) R)ᶜ, ENNReal.ofReal (‖z‖ ^ (-β)) < ⊤ :=
  lintegral_norm_rpow_compl_ball_lt_top
    (isUpperAhlforsRegularWith_volume_horizSpace (n := n)) (by positivity) hR hβ

private lemma lintegral_real_abs_rpow_closedBall_lt_top {S θ : ℝ} (hS : 0 < S) (hθ : θ < 1) :
    ∫⁻ τ in Metric.closedBall (0 : ℝ) S, ENNReal.ofReal (|τ| ^ (-θ)) < ⊤ := by
  simpa only [Real.norm_eq_abs] using lintegral_norm_rpow_closedBall_lt_top
    isAhlforsRegularWith_one_volume_real.isUpperAhlforsRegularWith hS hθ

private lemma lintegral_real_abs_rpow_compl_ball_lt_top {S θ : ℝ} (hS : 0 < S) (hθ : 1 < θ) :
    ∫⁻ τ in (Metric.ball (0 : ℝ) S)ᶜ, ENNReal.ofReal (|τ| ^ (-θ)) < ⊤ := by
  simpa only [Real.norm_eq_abs] using lintegral_norm_rpow_compl_ball_lt_top
    isAhlforsRegularWith_one_volume_real.isUpperAhlforsRegularWith zero_le_one hS hθ

private lemma setLIntegral_horizProd_mul {S₁ : Set (HorizSpace n)} {S₂ : Set ℝ}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    {g₁ : HorizSpace n → ℝ≥0∞} {g₂ : ℝ → ℝ≥0∞}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    ∫⁻ η in {η : HeisenbergGroupN n | horizProj η ∈ S₁ ∧ η.τ ∈ S₂},
        g₁ (horizProj η) * g₂ η.τ =
      (∫⁻ z in S₁, g₁ z) * (∫⁻ τ in S₂, g₂ τ) := by
  let F : HorizSpace n × ℝ → ℝ≥0∞ := (S₁ ×ˢ S₂).indicator (fun q ↦ g₁ q.1 * g₂ q.2)
  have hpre : {η : HeisenbergGroupN n | horizProj η ∈ S₁ ∧ η.τ ∈ S₂} =
      measurableEquivHorizProd ⁻¹' (S₁ ×ˢ S₂) := by ext η; simp
  have hind : (measurableEquivHorizProd ⁻¹' (S₁ ×ˢ S₂)).indicator
      (fun η : HeisenbergGroupN n ↦ g₁ (horizProj η) * g₂ η.τ) =
      fun η ↦ F (measurableEquivHorizProd η) := by
    ext η; dsimp only [F]
    by_cases h : measurableEquivHorizProd η ∈ S₁ ×ˢ S₂
    · rw [Set.indicator_of_mem (show η ∈ measurableEquivHorizProd ⁻¹' (S₁ ×ˢ S₂) from h),
        Set.indicator_of_mem h]; simp
    · rw [Set.indicator_of_notMem (show η ∉ measurableEquivHorizProd ⁻¹' (S₁ ×ˢ S₂) from h),
        Set.indicator_of_notMem h]
  rw [hpre, ← lintegral_indicator (measurableEquivHorizProd.measurable (hS₁.prod hS₂)), hind,
    measurePreserving_measurableEquivHorizProd.lintegral_comp_emb
      measurableEquivHorizProd.measurableEmbedding,
    lintegral_indicator (hS₁.prod hS₂), Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hg₁.aemeasurable hg₂.aemeasurable]

private lemma setLIntegral_sdiff_le_horizProd_mul
    {A N₀ : Set (HeisenbergGroupN n)} (hA : MeasurableSet A) (hN₀ : MeasurableSet N₀)
    {S₁ : Set (HorizSpace n)} {S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    {g : HeisenbergGroupN n → ℝ≥0∞} {g₁ : HorizSpace n → ℝ≥0∞} {g₂ : ℝ → ℝ≥0∞}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hsub : A \ N₀ ⊆ {η | horizProj η ∈ S₁ ∧ η.τ ∈ S₂})
    (hpt : ∀ η ∈ A \ N₀, g η ≤ g₁ (horizProj η) * g₂ η.τ) :
    ∫⁻ η in A \ N₀, g η ≤ (∫⁻ z in S₁, g₁ z) * (∫⁻ τ in S₂, g₂ τ) :=
  ((setLIntegral_mono' (hA.diff hN₀) hpt).trans (lintegral_mono_set hsub)).trans_eq
    (setLIntegral_horizProd_mul hS₁ hS₂ hg₁ hg₂)

private lemma ofReal_koranyiNorm_mul_horizProj_le {η : HeisenbergGroupN n}
    (hnot : η ∉ ({ξ : HeisenbergGroupN n | horizProj ξ = 0} ∪ {ξ | ξ.τ = 0}))
    {β α γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hsum : γ₁ + γ₂ = β) :
    ENNReal.ofReal (koranyiNorm η ^ (-β) * ‖horizProj η‖ ^ (-α)) ≤
      ENNReal.ofReal (‖horizProj η‖ ^ (-(γ₁ + α))) * ENNReal.ofReal (|η.τ| ^ (-(γ₂ / 2))) := by
  have hz_pos : 0 < ‖horizProj η‖ := norm_pos_iff.mpr fun h ↦ hnot (Or.inl h)
  have hτ_pos : 0 < |η.τ| := abs_pos.mpr fun h ↦ hnot (Or.inr h)
  have hk_pos : 0 < koranyiNorm η := hz_pos.trans_le (norm_horizProj_le_koranyiNorm η)
  have hτ_le : |η.τ| ^ ((1 : ℝ) / 2) ≤ koranyiNorm η := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt (abs_τ_le_koranyiNorm_sq η)).trans_eq
      (Real.sqrt_sq (koranyiNorm_nonneg η))
  have h1 : koranyiNorm η ^ (-γ₁) ≤ ‖horizProj η‖ ^ (-γ₁) :=
    Real.rpow_le_rpow_of_nonpos hz_pos (norm_horizProj_le_koranyiNorm η) (neg_nonpos.mpr hγ₁)
  have h2 : koranyiNorm η ^ (-γ₂) ≤ |η.τ| ^ (-(γ₂ / 2)) :=
    (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hτ_pos _) hτ_le
      (neg_nonpos.mpr hγ₂)).trans_eq <| by rw [← Real.rpow_mul hτ_pos.le]; congr 1; ring
  rw [← hsum, neg_add, Real.rpow_add hk_pos, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc koranyiNorm η ^ (-γ₁) * koranyiNorm η ^ (-γ₂) * ‖horizProj η‖ ^ (-α)
      ≤ ‖horizProj η‖ ^ (-γ₁) * |η.τ| ^ (-(γ₂ / 2)) * ‖horizProj η‖ ^ (-α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
          (by positivity)
    _ = ‖horizProj η‖ ^ (-(γ₁ + α)) * |η.τ| ^ (-(γ₂ / 2)) := by
        rw [mul_right_comm, ← Real.rpow_add hz_pos, neg_add]

private lemma lintegral_koranyiNorm_horizProj_ball_lt_top [NeZero n] {R p s α : ℝ}
    (hR : 0 < R) (hα₁ : α < 2 * (n : ℝ)) (hspα : s * p + α < p) :
    ∫⁻ η in Metric.ball (1 : HeisenbergGroupN n) R,
      ENNReal.ofReal (koranyiNorm η ^ (-((homDimNat n : ℝ) + s * p - p)) *
        ‖horizProj η‖ ^ (-α)) < ⊤ := by
  let β₁ : ℝ := (homDimNat n : ℝ) + s * p - p
  have hQ : (homDimNat n : ℝ) = 2 * (n : ℝ) + 2 := by push_cast; ring
  let N₀ : Set (HeisenbergGroupN n) := {η | horizProj η = 0} ∪ {η | η.τ = 0}
  have hN₀ : volume N₀ = 0 := measure_union_null (volume_horizProj_eq_zero 0) (volume_τ_eq_zero 0)
  have hN₀_meas : MeasurableSet N₀ :=
    (measurable_horizProj (measurableSet_singleton 0)).union
      (continuous_τ.measurable (measurableSet_singleton 0))
  have hsub : Metric.ball (1 : HeisenbergGroupN n) R \ N₀ ⊆
      {η | horizProj η ∈ Metric.ball (0 : HorizSpace n) R ∧
        η.τ ∈ Metric.closedBall (0 : ℝ) (R ^ 2)} := fun η ⟨hη, _⟩ ↦ by
    have hk : koranyiNorm η < R := by simpa [Metric.mem_ball] using hη
    refine ⟨by simpa [Metric.mem_ball] using (norm_horizProj_le_koranyiNorm η).trans_lt hk, ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact (abs_τ_le_koranyiNorm_sq η).trans (pow_le_pow_left₀ (koranyiNorm_nonneg η) hk.le 2)
  rw [← setLIntegral_congr
    (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hN₀))]
  rcases le_or_gt β₁ 0 with hβ₁ | hβ₁
  · have h1 : ∫⁻ z in Metric.ball (0 : HorizSpace n) R,
        ENNReal.ofReal (R ^ (-β₁) * ‖z‖ ^ (-α)) < ⊤ := by
      simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR.le (-β₁))]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lintegral_horizSpace_norm_rpow_ball_lt_top hR hα₁)
    have h2 : ∫⁻ _ in Metric.closedBall (0 : ℝ) (R ^ 2), (1 : ℝ≥0∞) < ⊤ := by
      rw [lintegral_const, Measure.restrict_apply_univ, one_mul]; exact measure_closedBall_lt_top
    refine (setLIntegral_sdiff_le_horizProd_mul measurableSet_ball hN₀_meas
      measurableSet_ball isClosed_closedBall.measurableSet
      (g₁ := fun z ↦ ENNReal.ofReal (R ^ (-β₁) * ‖z‖ ^ (-α))) (g₂ := fun _ ↦ 1)
      (by fun_prop) measurable_const hsub fun η ⟨hη, _⟩ ↦ ?_).trans_lt (ENNReal.mul_lt_top h1 h2)
    have hk : koranyiNorm η ≤ R := (by simpa [Metric.mem_ball] using hη : koranyiNorm η < R).le
    rw [mul_one]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (koranyiNorm_nonneg η) hk (neg_nonneg.mpr hβ₁)) (by positivity))
  · let L : ℝ := max 0 (β₁ - 2)
    let U : ℝ := min β₁ (2 * (n : ℝ) - α)
    have hLU : L < U := max_lt (lt_min hβ₁ (sub_pos.mpr hα₁))
      (lt_min (by linarith) (by dsimp only [β₁]; linarith))
    let γ₁ : ℝ := (L + U) / 2
    let γ₂ : ℝ := β₁ - γ₁
    have hL_lt : L < γ₁ := by dsimp only [γ₁]; linarith
    have hγ₁_lt : γ₁ < U := by dsimp only [γ₁]; linarith
    have hγ₁_nn : 0 ≤ γ₁ := (le_max_left 0 (β₁ - 2)).trans hL_lt.le
    have hγ₂_pos : 0 < γ₂ := sub_pos.mpr (hγ₁_lt.trans_le (min_le_left _ _))
    have hγ₂_lt : γ₂ / 2 < 1 := by
      have : β₁ - 2 < γ₁ := (le_max_right 0 (β₁ - 2)).trans_lt hL_lt
      dsimp only [γ₂]; linarith
    have hγ₁α_lt : γ₁ + α < 2 * (n : ℝ) := by
      have : γ₁ < 2 * (n : ℝ) - α := hγ₁_lt.trans_le (min_le_right _ _)
      linarith
    exact (setLIntegral_sdiff_le_horizProd_mul measurableSet_ball hN₀_meas
      measurableSet_ball isClosed_closedBall.measurableSet
      (g₁ := fun z ↦ ENNReal.ofReal (‖z‖ ^ (-(γ₁ + α))))
      (g₂ := fun τ ↦ ENNReal.ofReal (|τ| ^ (-(γ₂ / 2))))
      (by fun_prop) (by fun_prop) hsub fun η ⟨_, hnot⟩ ↦
        ofReal_koranyiNorm_mul_horizProj_le hnot hγ₁_nn hγ₂_pos.le (by dsimp only [γ₂]; ring)
      ).trans_lt (ENNReal.mul_lt_top (lintegral_horizSpace_norm_rpow_ball_lt_top hR hγ₁α_lt)
        (lintegral_real_abs_rpow_closedBall_lt_top (sq_pos_of_pos hR) hγ₂_lt))

private lemma lintegral_koranyiNorm_horizProj_compl_ball_lt_top [NeZero n] {R p s α : ℝ}
    (hR : 0 < R) (hp : 0 < p) (hs : 0 < s) (hα₀ : 0 ≤ α) (hα₁ : α < 2 * (n : ℝ)) :
    ∫⁻ η in (Metric.ball (1 : HeisenbergGroupN n) R)ᶜ,
      ENNReal.ofReal (koranyiNorm η ^ (-((homDimNat n : ℝ) + s * p)) *
        ‖horizProj η‖ ^ (-α)) < ⊤ := by
  let β₂ : ℝ := (homDimNat n : ℝ) + s * p
  have hQ : (homDimNat n : ℝ) = 2 * (n : ℝ) + 2 := by push_cast; ring
  have hsp : 0 < s * p := mul_pos hs hp
  have hn_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr NeZero.one_le
  have hβ₂_nn : 0 ≤ β₂ := by dsimp only [β₂]; linarith
  let r₀ : ℝ := R / 2
  have hr₀ : 0 < r₀ := half_pos hR
  let N₀ : Set (HeisenbergGroupN n) := {η | horizProj η = 0} ∪ {η | η.τ = 0}
  have hN₀ : volume N₀ = 0 := measure_union_null (volume_horizProj_eq_zero 0) (volume_τ_eq_zero 0)
  have hN₀_meas : MeasurableSet N₀ :=
    (measurable_horizProj (measurableSet_singleton 0)).union
      (continuous_τ.measurable (measurableSet_singleton 0))
  let E₁a : Set (HeisenbergGroupN n) :=
    {η | horizProj η ∈ (Metric.ball (0 : HorizSpace n) r₀)ᶜ ∧
      η.τ ∈ Metric.closedBall (0 : ℝ) (r₀ ^ 2)}
  let E₁b : Set (HeisenbergGroupN n) :=
    {η | horizProj η ∈ (Metric.ball (0 : HorizSpace n) r₀)ᶜ ∧
      η.τ ∈ (Metric.ball (0 : ℝ) (r₀ ^ 2))ᶜ}
  let E₂ : Set (HeisenbergGroupN n) :=
    {η | horizProj η ∈ Metric.ball (0 : HorizSpace n) r₀ ∧
      η.τ ∈ (Metric.ball (0 : ℝ) (r₀ ^ 2))ᶜ}
  have hcov : (Metric.ball (1 : HeisenbergGroupN n) R)ᶜ \ N₀ ⊆
      (E₁a \ N₀) ∪ (E₁b \ N₀) ∪ (E₂ \ N₀) := fun η ⟨hη, hnot⟩ ↦ by
    by_cases hz : horizProj η ∈ Metric.ball (0 : HorizSpace n) r₀
    · refine Or.inr ⟨⟨hz, fun hτ_mem ↦ ?_⟩, hnot⟩
      have hge : R ≤ koranyiNorm η := by simpa [Metric.mem_ball, not_lt] using hη
      have hz_lt : ‖horizProj η‖ ≤ r₀ :=
        (by simpa [Metric.mem_ball] using hz : ‖horizProj η‖ < r₀).le
      have hτ_lt : |η.τ| ≤ r₀ ^ 2 :=
        (by simpa [Metric.mem_ball, Real.dist_eq] using hτ_mem : |η.τ| < r₀ ^ 2).le
      have h4_ge : R ^ 4 ≤ koranyiNorm η ^ 4 := pow_le_pow_left₀ hR.le hge 4
      have hz4 : ‖horizProj η‖ ^ 4 ≤ r₀ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hz_lt 4
      have hτ2 : η.τ ^ 2 ≤ (r₀ ^ 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hτ_lt 2
      rw [koranyiNorm_pow_four_eq_horizProj] at h4_ge
      have hR4 : 0 < R ^ 4 := pow_pos hR 4
      have hr04 : r₀ ^ 4 + (r₀ ^ 2) ^ 2 = R ^ 4 / 8 := by dsimp only [r₀]; ring
      linarith
    · by_cases hτ : η.τ ∈ Metric.closedBall (0 : ℝ) (r₀ ^ 2)
      · exact Or.inl (Or.inl ⟨⟨hz, hτ⟩, hnot⟩)
      · exact Or.inl (Or.inr ⟨⟨hz, fun hb ↦ hτ (Metric.ball_subset_closedBall hb)⟩, hnot⟩)
  let g : HeisenbergGroupN n → ℝ≥0∞ := fun η ↦
    ENNReal.ofReal (koranyiNorm η ^ (-β₂) * ‖horizProj η‖ ^ (-α))
  rw [← setLIntegral_congr
    (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hN₀))]
  have hsplit : ∫⁻ η in (Metric.ball (1 : HeisenbergGroupN n) R)ᶜ \ N₀, g η ≤
      (∫⁻ η in E₁a \ N₀, g η) + (∫⁻ η in E₁b \ N₀, g η) + ∫⁻ η in E₂ \ N₀, g η :=
    (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans
      (add_le_add_left (lintegral_union_le _ _ _) _))
  have h1a : ∫⁻ η in E₁a \ N₀, g η < ⊤ :=
    (setLIntegral_sdiff_le_horizProd_mul
      ((measurable_horizProj measurableSet_ball.compl).inter
        (continuous_τ.measurable isClosed_closedBall.measurableSet)) hN₀_meas
      measurableSet_ball.compl isClosed_closedBall.measurableSet
      (g₁ := fun z ↦ ENNReal.ofReal (‖z‖ ^ (-(β₂ + α))))
      (g₂ := fun τ ↦ ENNReal.ofReal (|τ| ^ (-(0 / 2 : ℝ))))
      (by fun_prop) (by fun_prop) sdiff_subset fun _ ⟨_, hnot⟩ ↦
        ofReal_koranyiNorm_mul_horizProj_le hnot hβ₂_nn le_rfl (add_zero β₂)).trans_lt
      (ENNReal.mul_lt_top
        (lintegral_horizSpace_norm_rpow_compl_ball_lt_top hr₀ (by dsimp only [β₂]; linarith))
        (lintegral_real_abs_rpow_closedBall_lt_top (sq_pos_of_pos hr₀) (by norm_num)))
  let δ₁ : ℝ := 2 * (n : ℝ) + s * p / 2
  let δ₂ : ℝ := 2 + s * p / 2
  have hδ₁_nn : 0 ≤ δ₁ := by positivity
  have hδ₂_nn : 0 ≤ δ₂ := by positivity
  have h1b : ∫⁻ η in E₁b \ N₀, g η < ⊤ :=
    (setLIntegral_sdiff_le_horizProd_mul
      ((measurable_horizProj measurableSet_ball.compl).inter
        (continuous_τ.measurable measurableSet_ball.compl)) hN₀_meas
      measurableSet_ball.compl measurableSet_ball.compl
      (g₁ := fun z ↦ ENNReal.ofReal (‖z‖ ^ (-(δ₁ + α))))
      (g₂ := fun τ ↦ ENNReal.ofReal (|τ| ^ (-(δ₂ / 2))))
      (by fun_prop) (by fun_prop) sdiff_subset fun _ ⟨_, hnot⟩ ↦
        ofReal_koranyiNorm_mul_horizProj_le hnot hδ₁_nn hδ₂_nn
          (by dsimp only [δ₁, δ₂, β₂]; linarith)).trans_lt
      (ENNReal.mul_lt_top
        (lintegral_horizSpace_norm_rpow_compl_ball_lt_top hr₀ (by dsimp only [δ₁]; linarith))
        (lintegral_real_abs_rpow_compl_ball_lt_top (sq_pos_of_pos hr₀)
          (by dsimp only [δ₂]; linarith)))
  have h2 : ∫⁻ η in E₂ \ N₀, g η < ⊤ :=
    (setLIntegral_sdiff_le_horizProd_mul
      ((measurable_horizProj measurableSet_ball).inter
        (continuous_τ.measurable measurableSet_ball.compl)) hN₀_meas
      measurableSet_ball measurableSet_ball.compl
      (g₁ := fun z ↦ ENNReal.ofReal (‖z‖ ^ (-(0 + α))))
      (g₂ := fun τ ↦ ENNReal.ofReal (|τ| ^ (-(β₂ / 2))))
      (by fun_prop) (by fun_prop) sdiff_subset fun _ ⟨_, hnot⟩ ↦
        ofReal_koranyiNorm_mul_horizProj_le hnot le_rfl hβ₂_nn (zero_add β₂)).trans_lt
      (ENNReal.mul_lt_top
        (lintegral_horizSpace_norm_rpow_ball_lt_top hr₀ (by linarith))
        (lintegral_real_abs_rpow_compl_ball_lt_top (sq_pos_of_pos hr₀)
          (by dsimp only [β₂]; linarith)))
  exact hsplit.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨h1a, h1b⟩, h2⟩)

/-- **Intended-domain finite horizontal-singular Gagliardo energy of `koranyiTent`**: for $n \ge 1$,
$R > 0$, $p > 0$, $s > 0$, $0 \le \alpha < 2n$, and $s p + \alpha < p$, the Korányi tent test
function `koranyiTent ξ₀ R` has finite horizontal-singular Gagliardo energy on every subset `Ω` of
`HeisenbergGroupN n`. -/
theorem horizGagliardoEnergy_koranyiTent_lt_top [NeZero n]
    {Ω : Set (HeisenbergGroupN n)} {ξ₀ : HeisenbergGroupN n} {R p s α : ℝ}
    (hR : 0 < R) (hp : 0 < p) (hs : 0 < s) (hα₀ : 0 ≤ α)
    (hα₁ : α < 2 * (n : ℝ)) (hspα : s * p + α < p) :
    horizGagliardoEnergy Ω p s α (koranyiTent ξ₀ R) < ⊤ := by
  classical
  let f := koranyiTent ξ₀ R
  let B₁ := Metric.closedBall ξ₀ R
  let β₂ : ℝ := (homDimNat n : ℝ) + s * p
  let β₁ : ℝ := β₂ - p
  let K : HeisenbergGroupN n → HeisenbergGroupN n → ℝ≥0∞ := fun ξ ξ' ↦
    ENNReal.ofReal (|f ξ - f ξ'| ^ p / (dist ξ ξ' ^ β₂ * ‖horizProj ξ - horizProj ξ'‖ ^ α))
  let Φ₀ : HeisenbergGroupN n → ℝ≥0∞ := fun η ↦
    if koranyiNorm η < R then
      ENNReal.ofReal (koranyiNorm η ^ (-β₁) * ‖horizProj η‖ ^ (-α))
    else
      ENNReal.ofReal (R ^ p) * ENNReal.ofReal (koranyiNorm η ^ (-β₂) * ‖horizProj η‖ ^ (-α))
  let Φ : HeisenbergGroupN n → HeisenbergGroupN n → ℝ≥0∞ := fun ξ ξ' ↦ Φ₀ (ξ⁻¹ * ξ')
  let indB : HeisenbergGroupN n → ℝ≥0∞ := B₁.indicator 1
  have hkn_meas : Measurable (koranyiNorm (n := n)) := by
    rw [show (koranyiNorm : HeisenbergGroupN n → ℝ) = fun η ↦ dist 1 η by ext; simp]
    exact (continuous_const.dist continuous_id).measurable
  have hΦ₀_meas : Measurable Φ₀ :=
    Measurable.ite (measurableSet_lt hkn_meas measurable_const)
      (ENNReal.measurable_ofReal.comp
        ((hkn_meas.pow_const (-β₁)).mul ((measurable_norm.comp measurable_horizProj).pow_const _)))
      (measurable_const.mul (ENNReal.measurable_ofReal.comp
        ((hkn_meas.pow_const (-β₂)).mul ((measurable_norm.comp measurable_horizProj).pow_const _))))
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    hΦ₀_meas.comp ((continuous_fst.inv.mul continuous_snd).measurable)
  have hindB_meas : Measurable indB :=
    measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  have hΦ_symm : ∀ ξ ξ', Φ ξ' ξ = Φ ξ ξ' := fun ξ ξ' ↦ by
    have hinv : ξ'⁻¹ * ξ = (ξ⁻¹ * ξ')⁻¹ := by group
    dsimp only [Φ, Φ₀]; rw [hinv, koranyiNorm_inv, horizProj_inv, norm_neg]
  have hpt : ∀ ξ ∈ Ω, ∀ᵐ ξ' ∂(volume.restrict Ω),
      K ξ ξ' ≤ indB ξ * Φ ξ ξ' + indB ξ' * Φ ξ ξ' := fun ξ _ ↦
    (ae_horizProj_ne Ω ξ).mono fun ξ' hne ↦ by
      by_cases hor : ξ ∈ B₁ ∨ ξ' ∈ B₁
      · have hind_ge : 1 ≤ indB ξ + indB ξ' := by
          rcases hor with h1 | h2 <;> [exact le_trans (by simp [indB, h1]) le_self_add;
            exact le_trans (by simp [indB, h2]) le_add_self]
        suffices hK : K ξ ξ' ≤ Φ ξ ξ' from (by simpa using hK : K ξ ξ' ≤ 1 * Φ ξ ξ').trans
          ((mul_le_mul_left hind_ge _).trans_eq (add_mul _ _ _))
        have hz_eq : ‖horizProj ξ - horizProj ξ'‖ = ‖horizProj (ξ⁻¹ * ξ')‖ := by
          rw [norm_sub_rev, show horizProj ξ' - horizProj ξ = horizProj (ξ⁻¹ * ξ') by
            simp [sub_eq_add_neg, add_comm]]
        have hd_eq : dist ξ ξ' = koranyiNorm (ξ⁻¹ * ξ') := by rw [dist_comm, dist_eq]
        have hz_pos : 0 < ‖horizProj (ξ⁻¹ * ξ')‖ :=
          hz_eq ▸ norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
        have hd_pos : 0 < koranyiNorm (ξ⁻¹ * ξ') :=
          hz_pos.trans_le (norm_horizProj_le_koranyiNorm _)
        by_cases hdR : koranyiNorm (ξ⁻¹ * ξ') < R
        · have hfp : |f ξ - f ξ'| ^ p ≤ koranyiNorm (ξ⁻¹ * ξ') ^ p :=
            Real.rpow_le_rpow (abs_nonneg _)
              (hd_eq ▸ by simpa [Real.dist_eq, one_mul] using
                (lipschitzWith_koranyiTent ξ₀ R).dist_le_mul ξ ξ') hp.le
          have hval : |f ξ - f ξ'| ^ p /
              (koranyiNorm (ξ⁻¹ * ξ') ^ β₂ * ‖horizProj (ξ⁻¹ * ξ')‖ ^ α) ≤
              koranyiNorm (ξ⁻¹ * ξ') ^ (-β₁) * ‖horizProj (ξ⁻¹ * ξ')‖ ^ (-α) :=
            (div_le_div_of_nonneg_right hfp (by positivity)).trans_eq <| by
              rw [div_mul_eq_div_div, ← Real.rpow_sub hd_pos, div_eq_mul_inv,
                ← Real.rpow_neg hz_pos.le]
              congr 2; dsimp only [β₁]; ring
          simpa only [K, Φ, Φ₀, hd_eq, hz_eq, hdR, ↓reduceIte] using ENNReal.ofReal_le_ofReal hval
        · have hfp : |f ξ - f ξ'| ^ p ≤ R ^ p := Real.rpow_le_rpow (abs_nonneg _)
            (by dsimp only [f]; rw [abs_sub_le_iff]
                exact ⟨by linarith [koranyiTent_nonneg ξ₀ R ξ', koranyiTent_le ξ₀ hR.le ξ],
                       by linarith [koranyiTent_nonneg ξ₀ R ξ, koranyiTent_le ξ₀ hR.le ξ']⟩) hp.le
          have hval : |f ξ - f ξ'| ^ p /
              (koranyiNorm (ξ⁻¹ * ξ') ^ β₂ * ‖horizProj (ξ⁻¹ * ξ')‖ ^ α) ≤
              R ^ p * (koranyiNorm (ξ⁻¹ * ξ') ^ (-β₂) * ‖horizProj (ξ⁻¹ * ξ')‖ ^ (-α)) :=
            (div_le_div_of_nonneg_right hfp (by positivity)).trans_eq <| by
              rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hd_pos.le, ← Real.rpow_neg hz_pos.le]
          simpa only [K, Φ, Φ₀, hd_eq, hz_eq, hdR, ↓reduceIte,
            ENNReal.ofReal_mul (Real.rpow_nonneg hR.le p)] using ENNReal.ofReal_le_ofReal hval
      · push Not at hor
        have hfξ : f ξ = 0 := by
          dsimp only [f]; rw [koranyiTent_def]
          exact max_eq_left (sub_nonpos.mpr (not_le.mp hor.1).le)
        have hfξ' : f ξ' = 0 := by
          dsimp only [f]; rw [koranyiTent_def]
          exact max_eq_left (sub_nonpos.mpr (not_le.mp hor.2).le)
        simp [K, hfξ, hfξ', Real.zero_rpow hp.ne']
  let H : HeisenbergGroupN n → HeisenbergGroupN n → ℝ≥0∞ :=
    fun ξ ξ' ↦ indB ξ * Φ ξ ξ' + indB ξ' * Φ ξ ξ'
  have hH_meas : Measurable (Function.uncurry H) :=
    ((hindB_meas.comp measurable_fst).mul hΦ_meas).add
      ((hindB_meas.comp measurable_snd).mul hΦ_meas)
  have hdom : horizGagliardoEnergy Ω p s α f ≤ ∫⁻ ξ, ∫⁻ ξ', H ξ ξ' := by
    rw [horizGagliardoEnergy_def]
    exact (setLIntegral_mono hH_meas.lintegral_prod_right' fun ξ hξ ↦
      (lintegral_mono_ae (hpt ξ hξ)).trans (setLIntegral_le_lintegral Ω _)).trans
      (setLIntegral_le_lintegral Ω _)
  let J : ℝ≥0∞ := ∫⁻ η : HeisenbergGroupN n, Φ₀ η
  have hJ_lt : J < ⊤ := by
    rw [show J = (∫⁻ η in Metric.ball (1 : HeisenbergGroupN n) R, Φ₀ η) +
        ∫⁻ η in (Metric.ball (1 : HeisenbergGroupN n) R)ᶜ, Φ₀ η from
        (lintegral_add_compl Φ₀ measurableSet_ball).symm,
      show (∫⁻ η in Metric.ball (1 : HeisenbergGroupN n) R, Φ₀ η) =
        ∫⁻ η in Metric.ball (1 : HeisenbergGroupN n) R,
          ENNReal.ofReal (koranyiNorm η ^ (-β₁) * ‖horizProj η‖ ^ (-α)) from
        setLIntegral_congr_fun measurableSet_ball fun η hη ↦ by
          have hd : koranyiNorm η < R := by simpa [Metric.mem_ball] using hη
          simp only [Φ₀, hd, ↓reduceIte],
      show (∫⁻ η in (Metric.ball (1 : HeisenbergGroupN n) R)ᶜ, Φ₀ η) =
        ENNReal.ofReal (R ^ p) * ∫⁻ η in (Metric.ball (1 : HeisenbergGroupN n) R)ᶜ,
          ENNReal.ofReal (koranyiNorm η ^ (-β₂) * ‖horizProj η‖ ^ (-α)) by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_congr_fun measurableSet_ball.compl fun η hη ↦ by
          have hd : ¬koranyiNorm η < R := by simpa [Metric.mem_ball] using hη
          simp only [Φ₀, hd, ↓reduceIte]]
    exact ENNReal.add_lt_top.mpr
      ⟨lintegral_koranyiNorm_horizProj_ball_lt_top hR hα₁ hspα,
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top
         (lintegral_koranyiNorm_horizProj_compl_ball_lt_top hR hp hs hα₀ hα₁)⟩
  have hinner_eq : ∀ ξ : HeisenbergGroupN n, ∫⁻ ξ', Φ ξ ξ' = J := fun ξ ↦ by
    rw [← lintegral_mul_left_eq_self (Φ ξ) ξ]
    exact lintegral_congr fun η ↦ by simp only [Φ, inv_mul_cancel_left]
  have hI₁ : (∫⁻ ξ, ∫⁻ ξ', indB ξ * Φ ξ ξ') = volume B₁ * J := by
    rw [lintegral_congr fun ξ ↦ by
      rw [lintegral_const_mul' (indB ξ) (Φ ξ) (by by_cases h : ξ ∈ B₁ <;> simp [indB, h]),
        hinner_eq], lintegral_mul_const _ hindB_meas,
      lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
  have hI₂ : (∫⁻ ξ, ∫⁻ ξ', indB ξ' * Φ ξ ξ') = volume B₁ * J := by
    rw [lintegral_lintegral_swap ((hindB_meas.comp measurable_snd).mul hΦ_meas).aemeasurable]
    simp_rw [hΦ_symm]
    exact hI₁
  have hsum : (∫⁻ ξ, ∫⁻ ξ', H ξ ξ') = volume B₁ * J + volume B₁ * J := by
    rw [lintegral_congr fun ξ ↦ lintegral_add_left' (f := fun ξ' ↦ indB ξ * Φ ξ ξ')
      (measurable_const.mul (hΦ_meas.comp (measurable_const.prodMk measurable_id))).aemeasurable _,
      lintegral_add_left' (f := fun ξ ↦ ∫⁻ ξ', indB ξ * Φ ξ ξ')
        (((hindB_meas.comp measurable_fst).mul hΦ_meas).lintegral_prod_right').aemeasurable,
      hI₁, hI₂]
  have hB₁_lt : volume B₁ < ⊤ := by
    dsimp only [B₁]; rw [volume_closedBall_eq ξ₀ hR.le]
    exact ENNReal.mul_lt_top (unitKoranyiBallVol_lt_top n) ENNReal.ofReal_lt_top
  exact hdom.trans_lt (hsum ▸ ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top hB₁_lt hJ_lt, ENNReal.mul_lt_top hB₁_lt hJ_lt⟩)

/-- For $n \ge 1$, $R > 0$, $p > 0$, $s > 0$, $0 \le \alpha < 2n$, and $s p + \alpha < p$,
`koranyiTent ξ₀ R` belongs to the horizontal-singular fractional Sobolev space
`MemHorizFracSobolev Ω p s α` on every subset `Ω` of `HeisenbergGroupN n`. -/
theorem memHorizFracSobolev_koranyiTent [NeZero n]
    {Ω : Set (HeisenbergGroupN n)} {ξ₀ : HeisenbergGroupN n} {R p s α : ℝ}
    (hR : 0 < R) (hp : 0 < p) (hs : 0 < s) (hα₀ : 0 ≤ α)
    (hα₁ : α < 2 * (n : ℝ)) (hspα : s * p + α < p) :
    MemHorizFracSobolev Ω p s α (koranyiTent ξ₀ R) :=
  (memHorizFracSobolev_iff_energy_lt_top hp).mpr
    ⟨((continuous_koranyiTent ξ₀ R).memLp_of_hasCompactSupport
        (hasCompactSupport_koranyiTent ξ₀ R)).restrict Ω,
     horizGagliardoEnergy_koranyiTent_lt_top hR hp hs hα₀ hα₁ hspα⟩

end KoranyiTentHorizEnergy

end Papers.arxiv_2412_07439
