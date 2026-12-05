module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harald Hanche-Olsen and Helge Holden,
"The Aubin-Lions-Dubinskii theorems on compactness in Bochner spaces", arXiv:2402.07308 (v1),
https://arxiv.org/abs/2402.07308 (published in Pure and Applied Functional Analysis, Vol. 9,
No. 5, pp. 1133-1144, 2024). Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2402_07308/README.md.
-/

public import Papers.arxiv_2402_07308.BoundedInterval
public import Papers.arxiv_2402_07308.EuclideanBochner

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.TotallyBounded

/-!
# Interpolation Inequalities and Chen–Jüngel–Liu Compactness (`p ∈ [1, ∞]`)

This module formalizes the interpolation inequalities and Chen–Jüngel–Liu compactness theorem
from Section 1 of Harald Hanche-Olsen and Helge Holden, *"The Aubin–Lions–Dubinskiĭ theorems on
compactness in Bochner spaces"* (`arXiv:2402.07308v1`):

1. **Aubin–Lions inequality** (Lions 1961): for normed spaces `X ↪ B ↪ Y` with `X ↪ B` compact
   and `B ↪ Y` continuous, `‖v‖_B ≤ ε ‖v‖_X + η ‖v‖_Y` for all `v ∈ X`.
2. **Aubin–Lions–Dubinskiĭ inequality** (Dubinskiĭ 1965): for normed spaces `A₀ ↪ A₁` and a
   compactly gauged cone `M ⊆ A₀`, `‖u - v‖_{A₀} ≤ ε ([u]_M + [v]_M) + N(ε) ‖u - v‖_{A₁}` for all
   `u, v ∈ M`.
3. **Chen–Jüngel–Liu nonlinear Ehrling lemma** (2014): replacing `B ↪ Y` by Banach subspaces `B, Y`
   of a common vector space `V` with sequential zero-limit compatibility yields
   `‖u - v‖_B ≤ ε ([u]_M + [v]_M) + N(ε) ‖u - v‖_Y` for all `u, v ∈ M`.
4. **Chen–Jüngel–Liu compactness theorem on `(0, T)` for `p ∈ [1, ∞]`**: proved for `1 ≤ p < ∞`
   via `totallyBounded_interval_cjl` and for `p = ∞` via piecewise Steklov regularization and
   grid compactness on `[0, T/2]` and `[T/2, T]`.

## Main declarations

* `Papers.arxiv_2402_07308.aubinLions_inequality`: classical Aubin–Lions inequality for compactly
  embedded normed spaces `X ↪ B ↪ Y`.
* `Papers.arxiv_2402_07308.aubinLionsDubinskii_inequality`: Aubin–Lions–Dubinskiĭ cone
  interpolation inequality for `M ⊂ A₀ ↪ A₁`.
* `Papers.arxiv_2402_07308.chenJungelLiu_nonlinear_ehrling`: Chen–Jüngel–Liu nonlinear Ehrling
  lemma for Banach subspaces `B, Y` of a common vector space.
* `Papers.arxiv_2402_07308.totallyBounded_interval_cjl_of_lt_top`,
  `Papers.arxiv_2402_07308.totallyBounded_interval_cjl_top`: Chen–Jüngel–Liu compactness theorem
  on `Lᵖ(0, T; B)` for `1 ≤ p < ∞` and `p = ∞`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.07308v1`), Section 1:
* Lines 139–146 (`\begin{lemma*}[Aubin–Lions inequality]`) — `aubinLions_inequality`.
* Lines 206–215 (`\begin{lemma*}[Aubin--Lions–Dubinski\u{\i} inequality]`) —
  `aubinLionsDubinskii_inequality`.
* Lines 256–266 (`\begin{lemma*}` of Chen–Jüngel–Liu) — `chenJungelLiu_nonlinear_ehrling`.
* Lines 270–279 (`\begin{theorem*}` of Chen–Jüngel–Liu for `p ∈ [1, ∞]`) —
  `totallyBounded_interval_cjl_of_lt_top`, `totallyBounded_interval_cjl_top`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07308

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### 1. Classical Interpolation Inequalities -/

section InterpolationInequalities

/-- **Aubin–Lions inequality (Lions 1961).** Let `X, B, Y` be normed real vector spaces with a
compact linear operator `T : X →ₗ[ℝ] B` and an injective continuous linear embedding
`J : B →L[ℝ] Y`. Then for every `ε > 0` there exists `η > 0` such that
`‖T v‖ ≤ ε * ‖v‖ + η * ‖J (T v)‖` for all `v : X`. -/
theorem aubinLions_inequality {X B Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →ₗ[ℝ] B) (hT_comp : IsCompactOperator T)
    (J : B →L[ℝ] Y) (hJ_inj : Function.Injective J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ v : X, ‖T v‖ ≤ ε * ‖v‖ + η * ‖J (T v)‖ :=
  GaugedCone.exists_norm_le_of_isCompactOperator hT_comp hJ_inj hε

/-- **Aubin–Lions–Dubinskiĭ inequality (Dubinskiĭ 1965).** Let `A₀` and `A₁` be normed spaces,
`M` be a compactly gauged cone in `A₀`, and `J : A₀ →L[ℝ] A₁` be an injective continuous linear
embedding. Then for every `ε > 0` there exists `N > 0` such that
`‖u - v‖ ≤ ε * (M.gauge u + M.gauge v) + N * ‖J u - J v‖` for all `u, v ∈ M`. -/
theorem aubinLionsDubinskii_inequality {A₀ A₁ : Type*}
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    {M : GaugedCone A₀} (hM : M.IsCompactlyGauged)
    (J : A₀ →L[ℝ] A₁) (hJ_inj : Function.Injective J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, 0 < N ∧ ∀ u ∈ M, ∀ v ∈ M,
      ‖u - v‖ ≤ ε * (M.gauge u + M.gauge v) + N * ‖J u - J v‖ :=
  hM.exists_norm_sub_le_of_continuousLinearMap J hJ_inj hε

/-- **Chen–Jüngel–Liu nonlinear Ehrling lemma (2014).** Let `B` and `Y` be normed spaces linearly
embedded into a common real vector space `V` via `ιB : B →ₗ[ℝ] V` and `ιY : Y →ₗ[ℝ] V`, and let
`M` be a compactly gauged cone in `B` contained in `B ∩ Y` via `toY : B → Y` with
`∀ x ∈ M, ιB x = ιY (toY x)`. If no sequence `(wB, wY)` with `ιB (wB n) = ιY (wY n)` converges to
`0` in `Y` and to a nonzero element in `B`, then for every `ε > 0` there exists `N > 0` such that
`‖u - v‖ ≤ ε * (M.gauge u + M.gauge v) + N * ‖toY u - toY v‖` for all `u, v ∈ M`. -/
theorem chenJungelLiu_nonlinear_ehrling {V B Y : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ιB : B →ₗ[ℝ] V) (ιY : Y →ₗ[ℝ] V)
    {M : GaugedCone B} (hM : M.IsCompactlyGauged)
    {toY : B → Y} (hMY : ∀ x ∈ M, ιB x = ιY (toY x))
    (hno_seq : ∀ (wB : ℕ → B) (wY : ℕ → Y) (w : B),
      (∀ n, ιB (wB n) = ιY (wY n)) →
      Tendsto wY atTop (𝓝 0) →
      Tendsto wB atTop (𝓝 w) → w = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, 0 < N ∧ ∀ u ∈ M, ∀ v ∈ M,
      ‖u - v‖ ≤ ε * (M.gauge u + M.gauge v) + N * ‖toY u - toY v‖ :=
  exists_norm_sub_le_of_cone_in_inter ιB ιY hM hMY hno_seq hε

end InterpolationInequalities

/-! ### 2. Chen–Jüngel–Liu Compactness on `(0, T)` for `p ∈ [1, ∞]` -/

section IntervalCJLAllExponents

/-- **Chen–Jüngel–Liu compactness theorem on `Lᵖ(0, T; B)` (`1 ≤ p < ∞`).** -/
theorem totallyBounded_interval_cjl_of_lt_top {V B Y : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ}
    (ιB : B →ₗ[ℝ] V) (ιY : Y →ₗ[ℝ] V)
    {M : GaugedCone B} (hM : M.IsCompactlyGauged)
    (hno_seq : ∀ (wB : ℕ → B) (wY : ℕ → Y) (w : B),
      (∀ n, ιB (wB n) = ιY (wY n)) →
      Tendsto wY atTop (𝓝 0) →
      Tendsto wB atTop (𝓝 w) → w = 0)
    {U : Set (Lp B p (volume.restrict (Set.Ioo 0 T)))}
    (hUM : ∀ f ∈ U, MemLpCone M (f : ℝ → B) p (volume.restrict (Set.Ioo 0 T)))
    (hUY : ∀ f ∈ U, ∃ g : Lp Y p (volume.restrict (Set.Ioo 0 T)),
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ιB (f t) = ιY (g t))
    (hbdd : ∃ R : ℝ, ∀ f ∈ U,
      lpGaugeNorm M (f : ℝ → B) p (volume.restrict (Set.Ioo 0 T)) ≤ R)
    (hecY : IsIntervalLpEquicontinuous
      {g : Lp Y p (volume.restrict (Set.Ioo 0 T)) |
        ∃ f ∈ U, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ιB (f t) = ιY (g t)}) :
    TotallyBounded U :=
  totallyBounded_interval_cjl hp ιB ιY hM hno_seq hUM hUY hbdd hecY

private lemma ae_gauge_le_of_lpGaugeNorm_top_le {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {T R : ℝ} {M : GaugedCone B} {f : Lp B ∞ (volume.restrict (Set.Ioo 0 T))}
    (hfM : MemLpCone M (f : ℝ → B) ∞ (volume.restrict (Set.Ioo 0 T)))
    (hR : lpGaugeNorm M (f : ℝ → B) ∞ (volume.restrict (Set.Ioo 0 T)) ≤ R) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), M.gauge (f t) ≤ max R 0 := by
  let μT : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have hne : eLpNorm (fun t ↦ M.gauge (f t)) ∞ μT ≠ ∞ := hfM.memLp_gauge.eLpNorm_ne_top
  have hle : eLpNorm (fun t ↦ M.gauge (f t)) ∞ μT ≤ ENNReal.ofReal (max R 0) := by
    rw [← ENNReal.ofReal_toReal hne, ← lpGaugeNorm_def]
    exact ENNReal.ofReal_le_ofReal (hR.trans (le_max_left R 0))
  rw [eLpNorm_exponent_top hfM.memLp_gauge.aestronglyMeasurable] at hle
  filter_upwards [eNorm_ae_le_eLpNormEssSup (fun t ↦ M.gauge (f t)) μT] with t ht
  have h1 : ‖M.gauge (f t)‖ₑ ≤ ENNReal.ofReal (max R 0) := ht.trans hle
  rw [Real.eNorm_eq_ofReal (M.gauge_nonneg _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (le_max_right R 0)).mp h1

private lemma isIntervalLpEquicontinuous_top_of_compatible {V B Y : Type*}
    [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ℝ} (ιB : B →ₗ[ℝ] V) (ιY : Y →ₗ[ℝ] V)
    {M : GaugedCone B} (hM : M.IsCompactlyGauged)
    (hno_seq : ∀ (wB : ℕ → B) (wY : ℕ → Y) (w : B),
      (∀ n, ιB (wB n) = ιY (wY n)) →
      Tendsto wY atTop (𝓝 0) →
      Tendsto wB atTop (𝓝 w) → w = 0)
    {U : Set (Lp B ∞ (volume.restrict (Set.Ioo 0 T)))}
    (hUM : ∀ f ∈ U, MemLpCone M (f : ℝ → B) ∞ (volume.restrict (Set.Ioo 0 T)))
    (hUY : ∀ f ∈ U, ∃ g : Lp Y ∞ (volume.restrict (Set.Ioo 0 T)),
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ιB (f t) = ιY (g t))
    (hbdd : ∃ R : ℝ, ∀ f ∈ U,
      lpGaugeNorm M (f : ℝ → B) ∞ (volume.restrict (Set.Ioo 0 T)) ≤ R)
    (hecY : IsIntervalLpEquicontinuous
      {g : Lp Y ∞ (volume.restrict (Set.Ioo 0 T)) |
        ∃ f ∈ U, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ιB (f t) = ιY (g t)}) :
    IsIntervalLpEquicontinuous U := by
  obtain ⟨R, hR⟩ := hbdd
  set R' : ℝ := max R 0
  rw [isIntervalLpEquicontinuous_def] at hecY ⊢
  intro ε hε
  set η : ℝ := ε / (8 * (R' + 1))
  have hη : 0 < η := by positivity
  obtain ⟨c, hc, hEhrling⟩ := hM.exists_norm_sub_le_mul_add_mul_norm ιB ιY hno_seq hη
  obtain ⟨δ, hδ, hδY⟩ := hecY (ε / (2 * c)) (by positivity)
  refine ⟨δ, hδ, fun h hh hlt f hf ↦ ?_⟩
  obtain ⟨g, hfg⟩ := hUY f hf
  let μT : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  let ν : Measure ℝ := volume.restrict (Set.Ioo 0 (T - h))
  have hmaps : MapsTo (· + h) (Set.Ioo 0 (T - h)) (Set.Ioo 0 T) :=
    fun _ ht ↦ ⟨add_pos ht.1 hh, lt_sub_iff_add_lt.mp ht.2⟩
  have hsub : Set.Ioo 0 (T - h) ⊆ Set.Ioo 0 T :=
    fun _ ht ↦ ⟨ht.1, ht.2.trans (sub_lt_self T hh)⟩
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) h).restrict_preimage_emb
    (measurableEmbedding_addRight h) (Set.Ioo 0 T)
  have hmono_tr : ν ≤ volume.restrict ((· + h) ⁻¹' Set.Ioo 0 T) :=
    Measure.restrict_mono hmaps.subset_preimage le_rfl
  have hmono_id : ν ≤ μT := Measure.restrict_mono hsub le_rfl
  have hae_tr {P : ℝ → Prop} (hP : ∀ᵐ t ∂μT, P t) : ∀ᵐ t ∂ν, P (t + h) :=
    (hmp.quasiMeasurePreserving.tendsto_ae.eventually hP).filter_mono (ae_mono hmono_tr)
  have hae_id {P : ℝ → Prop} (hP : ∀ᵐ t ∂μT, P t) : ∀ᵐ t ∂ν, P t :=
    hP.filter_mono (ae_mono hmono_id)
  have hgauge_ae : ∀ᵐ t ∂μT, M.gauge (f t) ≤ R' :=
    ae_gauge_le_of_lpGaugeNorm_top_le (hUM f hf) (hR f hf)
  have hY_ae : ∀ᵐ t ∂ν, ‖g (t + h) - g t‖ ≤ ε / (2 * c) := by
    have hY_lt : eLpNorm (fun t ↦ g (t + h) - g t) ∞ ν < ENNReal.ofReal (ε / (2 * c)) :=
      hδY h hh hlt g ⟨f, hf, hfg⟩
    have hmeasY : AEStronglyMeasurable (fun t ↦ g (t + h) - g t) ν :=
      (((Lp.memLp g).comp_add_right_restrict_of_mapsTo hmaps).sub
        ((Lp.memLp g).mono_measure hmono_id)).aestronglyMeasurable
    rw [eLpNorm_exponent_top hmeasY] at hY_lt
    filter_upwards [eNorm_ae_le_eLpNormEssSup (fun t ↦ g (t + h) - g t) ν] with t ht
    have h1 : ‖g (t + h) - g t‖ₑ < ENNReal.ofReal (ε / (2 * c)) := ht.trans_lt hY_lt
    rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)] at h1
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1).le
  have hae_B : ∀ᵐ t ∂ν, ‖f (t + h) - f t‖ₑ ≤ ENNReal.ofReal (ε / 4 + ε / 2) := by
    filter_upwards [hae_tr (hUM f hf).ae_mem, hae_id (hUM f hf).ae_mem,
      hae_tr hgauge_ae, hae_id hgauge_ae, hae_tr hfg, hae_id hfg, hY_ae] with
      t hx1 hx2 hg1 hg2 hy1 hy2 hY
    rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hEhrling (f (t + h)) hx1 (f t) hx2 (g (t + h) - g t)
      (by rw [map_sub, map_sub, hy1, hy2])
    have h2 : η * (M.gauge (f (t + h)) + M.gauge (f t)) < ε / 4 := by
      calc η * (M.gauge (f (t + h)) + M.gauge (f t))
          ≤ η * (R' + R') := mul_le_mul_of_nonneg_left (add_le_add hg1 hg2) hη.le
        _ < η * (2 * (R' + 1)) := mul_lt_mul_of_pos_left (by linarith) hη
        _ = ε / 4 := by dsimp only [η]; field_simp [(by positivity : (0 : ℝ) < R' + 1).ne']; ring
    have h3 : c * ‖g (t + h) - g t‖ ≤ ε / 2 := by
      calc c * ‖g (t + h) - g t‖ ≤ c * (ε / (2 * c)) := mul_le_mul_of_nonneg_left hY hc.le
        _ = ε / 2 := by field_simp [hc.ne']
    linarith
  have hmeasB : AEStronglyMeasurable (fun t ↦ f (t + h) - f t) ν :=
    (((Lp.memLp f).comp_add_right_restrict_of_mapsTo hmaps).sub
      ((Lp.memLp f).mono_measure hmono_id)).aestronglyMeasurable
  rw [eLpNorm_exponent_top hmeasB]
  exact (eLpNormEssSup_le_of_ae_eNorm_bound hae_B).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr
      (by (have : ε / 4 + ε / 2 = (3 / 4) * ε := by ring); linarith))

private lemma totallyBounded_interval_lipschitz_compact_range {B : Type*}
    [NormedAddCommGroup B] {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) {K : Set B}
    (hK : IsCompact K) {ι : Type*} (φ : ι → ℝ → B)
    (hmem : ∀ i t, t ∈ Set.Icc a b → φ i t ∈ K)
    (hlip : ∀ i t₁ t₂, t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b → ‖φ i t₁ - φ i t₂‖ ≤ L * |t₁ - t₂|) :
    ∀ ε > 0, ∃ s : Finset ι, ∀ i : ι, ∃ j ∈ s, ∀ t ∈ Set.Icc a b, ‖φ i t - φ j t‖ < ε := by
  classical
  intro ε hε
  by_cases hι : IsEmpty ι
  · exact ⟨∅, fun i ↦ hι.elim i⟩
  rw [not_isEmpty_iff] at hι
  obtain ⟨ySet, hyfin, hycov⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 4)
    (by positivity)
  have hy_nonempty : ySet.Nonempty := by
    obtain ⟨i₀⟩ := hι
    obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (hycov (hmem i₀ a (left_mem_Icc.mpr hab)))
    exact ⟨y, hy⟩
  let N : ℕ := Nat.ceil ((b - a) * (L + 1) / (ε / 4)) + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  let grid : Fin (N + 1) → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / N)
  have hgrid_mem : ∀ k : Fin (N + 1), grid k ∈ Set.Icc a b := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkN : (k : ℝ) ≤ N := Nat.cast_le.mpr (Nat.le_of_lt_succ k.2)
    have hstep_nn : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.mpr hab) hN_pos.le
    refine ⟨by dsimp only [grid]; nlinarith, ?_⟩
    dsimp only [grid]
    calc a + (k : ℝ) * ((b - a) / N) ≤ a + (N : ℝ) * ((b - a) / N) := by nlinarith
      _ = b := by rw [mul_div_cancel₀ _ hN_pos.ne', add_sub_cancel]
  have hstep_lt : (b - a) / N * L < ε / 4 := by
    have hceil : (b - a) * (L + 1) / (ε / 4) < N :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_succ_self _)
    have h1 : (b - a) * (L + 1) < (N : ℝ) * (ε / 4) := (div_lt_iff₀ (by positivity)).mp hceil
    calc (b - a) / N * L ≤ (b - a) / N * (L + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sub_nonneg.mpr hab) hN_pos.le)
      _ = (b - a) * (L + 1) / N := div_mul_eq_mul_div _ _ _
      _ < ε / 4 := (div_lt_iff₀' hN_pos).mpr h1
  let yFin : Finset B := hyfin.toFinset
  have hyFin_nonempty : yFin.Nonempty := by simpa only [yFin, Set.Finite.toFinset_nonempty]
  have hyFin_cov : ∀ x ∈ K, ∃ y ∈ yFin, ‖x - y‖ < ε / 4 := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hycov hx)
    exact ⟨y, hyfin.mem_toFinset.mpr hy, by simpa only [mem_ball, dist_eq_norm] using hxy⟩
  let code : ι → (Fin (N + 1) → yFin) := fun i k ↦
    let h := hyFin_cov (φ i (grid k)) (hmem i (grid k) (hgrid_mem k))
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hcode_spec : ∀ i k, ‖φ i (grid k) - (code i k : B)‖ < ε / 4 := fun i k ↦
    (Classical.choose_spec (hyFin_cov (φ i (grid k)) (hmem i (grid k) (hgrid_mem k)))).2
  have : Finite yFin := yFin.finite_toSet
  have : Finite (Fin (N + 1) → yFin) := Pi.finite
  have hcodes_fin : (Set.range code).Finite := Set.toFinite _
  let codes : Finset (Fin (N + 1) → yFin) := hcodes_fin.toFinset
  let pick : (Fin (N + 1) → yFin) → ι := fun c ↦
    if h : ∃ i : ι, code i = c then Classical.choose h else Classical.arbitrary ι
  refine ⟨codes.image pick, fun i ↦ ?_⟩
  have hci_mem : code i ∈ codes := hcodes_fin.mem_toFinset.mpr ⟨i, rfl⟩
  have hex_c : ∃ j : ι, code j = code i := ⟨i, rfl⟩
  let j : ι := Classical.choose hex_c
  have hj_code : code j = code i := Classical.choose_spec hex_c
  have hj_mem : j ∈ codes.image pick :=
    Finset.mem_image.mpr ⟨code i, hci_mem, by simp only [pick, j, hex_c, ↓reduceDIte]⟩
  refine ⟨j, hj_mem, fun t ht ↦ ?_⟩
  have hex_k : ∃ k : Fin (N + 1), |t - grid k| ≤ (b - a) / N := by
    by_cases hab_eq : a = b
    · subst hab_eq
      refine ⟨⟨0, Nat.succ_pos N⟩, ?_⟩
      have ht_eq : t = a := le_antisymm ht.2 ht.1
      simp [grid, ht_eq]
    · have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
      have hstep_pos : 0 < (b - a) / N := div_pos (sub_pos.mpr hab_lt) hN_pos
      let m : ℕ := Nat.floor ((t - a) / ((b - a) / N))
      have hm_le_N : m ≤ N := Nat.cast_le.mp <| by
        calc (m : ℝ) ≤ (t - a) / ((b - a) / N) :=
              Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hstep_pos.le)
          _ ≤ (b - a) / ((b - a) / N) :=
              div_le_div_of_nonneg_right (sub_le_sub_right ht.2 a) hstep_pos.le
          _ = N := by field_simp [(sub_pos.mpr hab_lt).ne']
      refine ⟨⟨m, Nat.lt_succ_of_le hm_le_N⟩, ?_⟩
      have hm1 : (m : ℝ) * ((b - a) / N) ≤ t - a :=
        (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hstep_pos.le))
      have hm2 : t - a < ((m : ℝ) + 1) * ((b - a) / N) :=
        (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one _)
      rw [abs_le]
      dsimp only [grid]
      constructor <;> linarith
  obtain ⟨k, hk_dist⟩ := hex_k
  have hgrid_dist : ‖φ i (grid k) - φ j (grid k)‖ < ε / 2 := by
    have hci : (code i k : B) = (code j k : B) := congrArg Subtype.val (congrFun hj_code.symm k)
    calc ‖φ i (grid k) - φ j (grid k)‖
        ≤ ‖φ i (grid k) - (code i k : B)‖ + ‖(code j k : B) - φ j (grid k)‖ := by
          rw [← hci]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖φ i (grid k) - (code i k : B)‖ + ‖φ j (grid k) - (code j k : B)‖ := by
          rw [norm_sub_rev (code j k : B)]
      _ < ε / 4 + ε / 4 := add_lt_add (hcode_spec i k) (hcode_spec j k)
      _ = ε / 2 := by linarith
  have h1 : ‖φ i t - φ i (grid k)‖ < ε / 4 :=
    (hlip i t (grid k) ht (hgrid_mem k)).trans_lt <|
      (mul_le_mul_of_nonneg_left hk_dist hL).trans_lt (by simpa only [mul_comm] using hstep_lt)
  have h2 : ‖φ j (grid k) - φ j t‖ < ε / 4 := by
    rw [norm_sub_rev]
    exact (hlip j t (grid k) ht (hgrid_mem k)).trans_lt <|
      (mul_le_mul_of_nonneg_left hk_dist hL).trans_lt (by simpa only [mul_comm] using hstep_lt)
  calc ‖φ i t - φ j t‖
      ≤ ‖φ i t - φ i (grid k)‖ + ‖φ i (grid k) - φ j (grid k)‖ + ‖φ j (grid k) - φ j t‖ := by
        calc ‖φ i t - φ j t‖
            ≤ ‖φ i t - φ i (grid k)‖ + ‖φ i (grid k) - φ j t‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ‖φ i t - φ i (grid k)‖ +
                (‖φ i (grid k) - φ j (grid k)‖ + ‖φ j (grid k) - φ j t‖) := by
              gcongr
              exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = _ := by ring
    _ < ε / 4 + ε / 2 + ε / 4 := add_lt_add (add_lt_add h1 hgrid_dist) h2
    _ = ε := by ring

private lemma steklov_mem_closure_convexHull {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] {T R : ℝ} {M : GaugedCone B}
    (f : Lp B ∞ (volume.restrict (Set.Ioo 0 T)))
    (hfM : MemLpCone M (f : ℝ → B) ∞ (volume.restrict (Set.Ioo 0 T)))
    (hR : lpGaugeNorm M (f : ℝ → B) ∞ (volume.restrict (Set.Ioo 0 T)) ≤ R)
    {a b δ : ℝ} (ha : 0 ≤ a) (hbT : b ≤ T) (hδ : 0 < δ) (hlen : b - a = δ) :
    (δ⁻¹ • ∫ s in Set.Ioo a b, f s) ∈ closure (convexHull ℝ (M.sublevel (max R 0))) := by
  have hsub_Ioo : Set.Ioo a b ⊆ Set.Ioo 0 T :=
    fun _ hs ↦ ⟨ha.trans_lt hs.1, hs.2.trans_le hbT⟩
  have hvol_eq : volume (Set.Ioo a b) = ENNReal.ofReal δ := by rw [Real.volume_Ioo, hlen]
  have hvol_ne0 : volume (Set.Ioo a b) ≠ 0 := by
    rw [hvol_eq]; exact (ENNReal.ofReal_pos.mpr hδ).ne'
  have hvol_ne_top : volume (Set.Ioo a b) ≠ ∞ := by
    rw [hvol_eq]; exact ENNReal.ofReal_ne_top
  have hsub_K : ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
      f s ∈ closure (convexHull ℝ (M.sublevel (max R 0))) := by
    have hae_ab := (hfM.ae_mem.and (ae_gauge_le_of_lpGaugeNorm_top_le hfM hR)).filter_mono
      (ae_mono (Measure.restrict_mono hsub_Ioo le_rfl))
    filter_upwards [hae_ab] with s hs
    exact subset_closure (subset_convexHull ℝ (M.sublevel (max R 0)) hs)
  have hint_ab : IntegrableOn (f : ℝ → B) (Set.Ioo a b) volume :=
    ((Lp.memLp f).integrable le_top).mono_measure (Measure.restrict_mono hsub_Ioo le_rfl)
  have havg_K : (⨍ s in Set.Ioo a b, f s) ∈ closure (convexHull ℝ (M.sublevel (max R 0))) :=
    (convex_convexHull ℝ (M.sublevel (max R 0))).closure.set_average_mem isClosed_closure
      hvol_ne0 hvol_ne_top hsub_K hint_ab
  have hreal : volume.real (Set.Ioo a b) = δ := by
    rw [Measure.real, hvol_eq, ENNReal.toReal_ofReal hδ.le]
  have hsmul_eq : δ⁻¹ • ∫ s in Set.Ioo a b, f s = ⨍ s in Set.Ioo a b, f s := by
    rw [setAverage_eq, hreal]
  rwa [hsmul_eq]

private lemma steklov_lipschitz {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {T Mbound δ : ℝ} (hM_nn : 0 ≤ Mbound) (hδ : 0 < δ)
    (f : Lp B ∞ (volume.restrict (Set.Ioo 0 T)))
    (hnorm_ae : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), ‖f s‖ ≤ Mbound)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : b₁ ≤ T) (ha₂ : 0 ≤ a₂) (hb₂ : b₂ ≤ T)
    (hlen₁ : b₁ - a₁ = δ) (hlen₂ : b₂ - a₂ = δ) :
    ‖(δ⁻¹ • ∫ s in Set.Ioo a₁ b₁, f s) - (δ⁻¹ • ∫ s in Set.Ioo a₂ b₂, f s)‖ ≤
      (2 * Mbound / δ) * |a₁ - a₂| := by
  have hsub1 : Set.Ioo a₁ b₁ ⊆ Set.Ioo 0 T :=
    fun _ hs ↦ ⟨ha₁.trans_lt hs.1, hs.2.trans_le hb₁⟩
  have hsub2 : Set.Ioo a₂ b₂ ⊆ Set.Ioo 0 T :=
    fun _ hs ↦ ⟨ha₂.trans_lt hs.1, hs.2.trans_le hb₂⟩
  have hint1 : IntegrableOn (f : ℝ → B) (Set.Ioo a₁ b₁) volume :=
    ((Lp.memLp f).integrable le_top).mono_measure (Measure.restrict_mono hsub1 le_rfl)
  have hint2 : IntegrableOn (f : ℝ → B) (Set.Ioo a₂ b₂) volume :=
    ((Lp.memLp f).integrable le_top).mono_measure (Measure.restrict_mono hsub2 le_rfl)
  have hdiff_eq : (∫ s in Set.Ioo a₁ b₁, f s) - (∫ s in Set.Ioo a₂ b₂, f s) =
      (∫ s in Set.Ioo a₁ b₁ \ Set.Ioo a₂ b₂, f s) -
        (∫ s in Set.Ioo a₂ b₂ \ Set.Ioo a₁ b₁, f s) := by
    have hi1 : ∫ s in Set.Ioo a₁ b₁, f s =
        (∫ s in Set.Ioo a₁ b₁ ∩ Set.Ioo a₂ b₂, f s) +
          (∫ s in Set.Ioo a₁ b₁ \ Set.Ioo a₂ b₂, f s) := by
      conv_lhs => rw [(Set.inter_union_sdiff (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂)).symm]
      exact setIntegral_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
        (measurableSet_Ioo.diff measurableSet_Ioo)
        (hint1.mono_set Set.inter_subset_left) (hint1.mono_set Set.sdiff_subset)
    have hi2 : ∫ s in Set.Ioo a₂ b₂, f s =
        (∫ s in Set.Ioo a₁ b₁ ∩ Set.Ioo a₂ b₂, f s) +
          (∫ s in Set.Ioo a₂ b₂ \ Set.Ioo a₁ b₁, f s) := by
      conv_lhs =>
        rw [(Set.inter_union_sdiff (Set.Ioo a₂ b₂) (Set.Ioo a₁ b₁)).symm, Set.inter_comm]
      exact setIntegral_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_left)
        (measurableSet_Ioo.diff measurableSet_Ioo)
        (hint2.mono_set Set.inter_subset_right) (hint2.mono_set Set.sdiff_subset)
    rw [hi1, hi2]
    abel
  have hbound_diff : ∀ {u₁ v₁ u₂ v₂ : ℝ}, 0 ≤ u₁ → v₁ ≤ T →
      v₁ - u₁ = δ → v₂ - u₂ = δ →
      ‖∫ s in Set.Ioo u₁ v₁ \ Set.Ioo u₂ v₂, f s‖ ≤ Mbound * |u₁ - u₂| := by
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ hl₁ hl₂
    have hsub_T : Set.Ioo u₁ v₁ \ Set.Ioo u₂ v₂ ⊆ Set.Ioo 0 T :=
      fun _ hs ↦ ⟨hu₁.trans_lt hs.1.1, hs.1.2.trans_le hv₁⟩
    have hvol_le : volume (Set.Ioo u₁ v₁ \ Set.Ioo u₂ v₂) ≤ ENNReal.ofReal |u₁ - u₂| := by
      by_cases hle12 : u₁ ≤ u₂
      · have hsub_Ioc : Set.Ioo u₁ v₁ \ Set.Ioo u₂ v₂ ⊆ Set.Ioc u₁ u₂ := by
          rintro s ⟨hs1, hs2⟩
          refine ⟨hs1.1, ?_⟩
          by_contra hgt
          push Not at hgt
          exact hs2 ⟨hgt, by linarith [hs1.2]⟩
        calc volume (Set.Ioo u₁ v₁ \ Set.Ioo u₂ v₂)
            ≤ volume (Set.Ioc u₁ u₂) := measure_mono hsub_Ioc
          _ = ENNReal.ofReal (u₂ - u₁) := Real.volume_Ioc
          _ = ENNReal.ofReal |u₁ - u₂| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle12)]
      · push Not at hle12
        have hsub_Ico : Set.Ioo u₁ v₁ \ Set.Ioo u₂ v₂ ⊆ Set.Ico v₂ v₁ := by
          rintro s ⟨hs1, hs2⟩
          refine ⟨?_, hs1.2⟩
          by_contra hlt_v
          push Not at hlt_v
          exact hs2 ⟨by linarith [hs1.1], hlt_v⟩
        calc volume (Set.Ioo u₁ v₁ \ Set.Ioo u₂ v₂)
            ≤ volume (Set.Ico v₂ v₁) := measure_mono hsub_Ico
          _ = ENNReal.ofReal (v₁ - v₂) := Real.volume_Ico
          _ = ENNReal.ofReal |u₁ - u₂| := by
              have hv_eq : v₁ - v₂ = u₁ - u₂ := by linarith
              rw [hv_eq, abs_of_pos (sub_pos.mpr hle12)]
    have hae_d : ∀ᵐ s ∂volume.restrict (Set.Ioo u₁ v₁ \ Set.Ioo u₂ v₂), ‖f s‖ ≤ Mbound :=
      hnorm_ae.filter_mono (ae_mono (Measure.restrict_mono hsub_T le_rfl))
    calc ‖∫ s in Set.Ioo u₁ v₁ \ Set.Ioo u₂ v₂, f s‖
        ≤ Mbound * (volume.real (Set.Ioo u₁ v₁ \ Set.Ioo u₂ v₂)) :=
          norm_setIntegral_le_of_norm_le_const_ae (by
            calc volume (Set.Ioo u₁ v₁ \ Set.Ioo u₂ v₂) ≤ ENNReal.ofReal |u₁ - u₂| := hvol_le
              _ < ∞ := ENNReal.ofReal_lt_top) hae_d
      _ ≤ Mbound * |u₁ - u₂| := by
          refine mul_le_mul_of_nonneg_left ?_ hM_nn
          rw [Measure.real]
          exact ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) hvol_le
  have hsmul_diff : (δ⁻¹ • ∫ s in Set.Ioo a₁ b₁, f s) - (δ⁻¹ • ∫ s in Set.Ioo a₂ b₂, f s) =
      δ⁻¹ • ((∫ s in Set.Ioo a₁ b₁, f s) - (∫ s in Set.Ioo a₂ b₂, f s)) :=
    (smul_sub δ⁻¹ _ _).symm
  rw [hsmul_diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), hdiff_eq]
  calc δ⁻¹ * ‖(∫ s in Set.Ioo a₁ b₁ \ Set.Ioo a₂ b₂, f s) -
          (∫ s in Set.Ioo a₂ b₂ \ Set.Ioo a₁ b₁, f s)‖
      ≤ δ⁻¹ * (‖∫ s in Set.Ioo a₁ b₁ \ Set.Ioo a₂ b₂, f s‖ +
          ‖∫ s in Set.Ioo a₂ b₂ \ Set.Ioo a₁ b₁, f s‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hδ.le)
    _ ≤ δ⁻¹ * (Mbound * |a₁ - a₂| + Mbound * |a₂ - a₁|) := by
        gcongr
        · exact hbound_diff ha₁ hb₁ hlen₁ hlen₂
        · exact hbound_diff ha₂ hb₂ hlen₂ hlen₁
    _ = (2 * Mbound / δ) * |a₁ - a₂| := by rw [abs_sub_comm a₂ a₁]; ring

private lemma steklov_approx_half {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] {T ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (h2δ : 2 * δ < T)
    (f : Lp B ∞ (volume.restrict (Set.Ioo 0 T)))
    (hshift : ∀ u : ℝ, 0 < u → u < δ →
      eLpNorm (fun t ↦ f (t + u) - f t) ∞ (volume.restrict (Set.Ioo 0 (T - u))) <
        ENNReal.ofReal (ε / 5)) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ‖(if t ≤ T / 2 then δ⁻¹ • ∫ s in Set.Ioo t (t + δ), f s
        else δ⁻¹ • ∫ s in Set.Ioo (t - δ) t, f s) - f t‖ ≤ ε / 5 := by
  let μT : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have hvol_δ : volume.real (Set.Ioo (0 : ℝ) δ) = δ := by
    rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hδ.le]
  have hae_shift_pos : ∀ᵐ u ∂volume.restrict (Set.Ioo 0 δ),
      ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (T - u)), ‖f (s + u) - f s‖ ≤ ε / 5 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hmaps_u : MapsTo (· + u) (Set.Ioo 0 (T - u)) (Set.Ioo 0 T) :=
      fun _ hs ↦ ⟨add_pos hs.1 hu.1, lt_sub_iff_add_lt.mp hs.2⟩
    have hsub_u : Set.Ioo 0 (T - u) ⊆ Set.Ioo 0 T :=
      fun _ hs ↦ ⟨hs.1, hs.2.trans (sub_lt_self T hu.1)⟩
    have hmeas_u : AEStronglyMeasurable (fun s ↦ f (s + u) - f s)
        (volume.restrict (Set.Ioo 0 (T - u))) :=
      (((Lp.memLp f).comp_add_right_restrict_of_mapsTo hmaps_u).sub
        ((Lp.memLp f).mono_measure (Measure.restrict_mono hsub_u le_rfl))).aestronglyMeasurable
    have hlt_u := hshift u hu.1 hu.2
    rw [eLpNorm_exponent_top hmeas_u] at hlt_u
    filter_upwards [eNorm_ae_le_eLpNormEssSup (fun s ↦ f (s + u) - f s)
      (volume.restrict (Set.Ioo 0 (T - u)))] with s hs
    have h1 : ‖f (s + u) - f s‖ₑ < ENNReal.ofReal (ε / 5) := hs.trans_lt hlt_u
    rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)] at h1
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1).le
  have hleft : ∀ᵐ t ∂μT, t ≤ T / 2 →
      ‖δ⁻¹ • (∫ s in Set.Ioo t (t + δ), f s) - f t‖ ≤ ε / 5 := by
    have hmeas_add : MeasurableSet {q : ℝ × ℝ | ‖f (q.2 + q.1) - f q.2‖ ≤ ε / 5} :=
      measurableSet_le
        (((Lp.stronglyMeasurable f).comp_measurable (measurable_snd.add measurable_fst)).sub
          ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)).norm.measurable
        measurable_const
    have hprod_swap : ∀ᵐ q : ℝ × ℝ ∂(volume.restrict (Set.Ioo 0 δ)).prod
        (volume.restrict (Set.Ioo 0 (T / 2))), ‖f (q.2 + q.1) - f q.2‖ ≤ ε / 5 := by
      refine (Measure.ae_prod_iff_ae_ae hmeas_add).mpr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_shift_pos] with u hu hsu
      have hsub_half : Set.Ioo 0 (T / 2) ⊆ Set.Ioo 0 (T - u) :=
        fun _ ht ↦ ⟨ht.1, by linarith [ht.2, hu.2, h2δ]⟩
      exact hsu.filter_mono (ae_mono (Measure.restrict_mono hsub_half le_rfl))
    have hprod : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Ioo 0 (T / 2))).prod
        (volume.restrict (Set.Ioo 0 δ)), ‖f (p.1 + p.2) - f p.1‖ ≤ ε / 5 :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually hprod_swap
    have hae_t := Measure.ae_ae_of_ae_prod hprod
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_t
    have hT2_null : μT {T / 2} = 0 := by simp [μT]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_t,
      compl_mem_ae_iff.mpr hT2_null] with t htI htu htne hle
    have ht_lt : t ∈ Set.Ioo 0 (T / 2) := ⟨htI.1, lt_of_le_of_ne hle htne⟩
    have himg : (fun u ↦ t + u) '' Set.Ioo 0 δ = Set.Ioo t (t + δ) := by
      ext s; simp only [Set.mem_image, Set.mem_Ioo]
      exact ⟨by rintro ⟨u, ⟨hu0, huδ⟩, rfl⟩; exact ⟨by linarith, by linarith⟩,
        fun hs ↦ ⟨s - t, ⟨by linarith [hs.1], by linarith [hs.2]⟩, add_sub_cancel t s⟩⟩
    have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) δ,
        HasDerivWithinAt (fun x ↦ t + x) 1 (Set.Ioo 0 δ) u :=
      fun u _ ↦ ((hasDerivAt_id u).const_add t).hasDerivWithinAt
    have hch : (∫ s in Set.Ioo t (t + δ), f s) = ∫ u in Set.Ioo 0 δ, f (t + u) := by
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        hderiv (add_right_injective t).injOn (f : ℝ → B)]
      simp
    have hint_u : IntegrableOn (fun u ↦ f (t + u)) (Set.Ioo 0 δ) volume := by
      have hsub_img : Set.Ioo t (t + δ) ⊆ Set.Ioo 0 T :=
        fun _ hs ↦ ⟨htI.1.trans hs.1, by linarith [hs.2, ht_lt.2, h2δ]⟩
      have hint_img : IntegrableOn (f : ℝ → B) ((fun u ↦ t + u) '' Set.Ioo 0 δ) volume := by
        rw [himg]
        exact ((Lp.memLp f).integrable le_top).mono_measure (Measure.restrict_mono hsub_img le_rfl)
      simpa only [abs_one, one_smul] using
        (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
          hderiv (add_right_injective t).injOn (f : ℝ → B)).mp hint_img
    have hsub_eq : δ⁻¹ • (∫ s in Set.Ioo t (t + δ), f s) - f t =
        δ⁻¹ • ∫ u in Set.Ioo 0 δ, (f (t + u) - f t) := by
      rw [hch, integral_sub hint_u
        (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)),
        setIntegral_const, hvol_δ, smul_sub, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
    rw [hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    calc δ⁻¹ * ‖∫ u in Set.Ioo 0 δ, (f (t + u) - f t)‖
        ≤ δ⁻¹ * (ε / 5 * volume.real (Set.Ioo (0 : ℝ) δ)) :=
          mul_le_mul_of_nonneg_left
            (norm_setIntegral_le_of_norm_le_const_ae
              (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) (htu ht_lt))
            (inv_nonneg.mpr hδ.le)
      _ = ε / 5 := by rw [hvol_δ]; field_simp [hδ.ne']
  have hright : ∀ᵐ t ∂μT, ¬ t ≤ T / 2 →
      ‖δ⁻¹ • (∫ s in Set.Ioo (t - δ) t, f s) - f t‖ ≤ ε / 5 := by
    have hmeas_sub : MeasurableSet {q : ℝ × ℝ | ‖f (q.2 - q.1) - f q.2‖ ≤ ε / 5} :=
      measurableSet_le
        (((Lp.stronglyMeasurable f).comp_measurable (measurable_snd.sub measurable_fst)).sub
          ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)).norm.measurable
        measurable_const
    have hprod_swap : ∀ᵐ q : ℝ × ℝ ∂(volume.restrict (Set.Ioo 0 δ)).prod
        (volume.restrict (Set.Ioo (T / 2) T)), ‖f (q.2 - q.1) - f q.2‖ ≤ ε / 5 := by
      refine (Measure.ae_prod_iff_ae_ae hmeas_sub).mpr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_shift_pos] with u hu hsu
      have hmp_sub := (measurePreserving_sub_right (volume : Measure ℝ) u).restrict_preimage_emb
        (measurableEmbedding_subRight u) (Set.Ioo 0 (T - u))
      have hmaps_sub : MapsTo (· - u) (Set.Ioo (T / 2) T) (Set.Ioo 0 (T - u)) :=
        fun _ ht ↦ ⟨by linarith [ht.1, hu.2, h2δ], sub_lt_sub_right ht.2 u⟩
      exact ((hmp_sub.quasiMeasurePreserving.tendsto_ae.eventually hsu).filter_mono
        (ae_mono (Measure.restrict_mono hmaps_sub.subset_preimage le_rfl))).mono
        fun t ht ↦ by simpa only [sub_add_cancel, norm_sub_rev] using ht
    have hprod : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Ioo (T / 2) T)).prod
        (volume.restrict (Set.Ioo 0 δ)), ‖f (p.1 - p.2) - f p.1‖ ≤ ε / 5 :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually hprod_swap
    have hae_t := Measure.ae_ae_of_ae_prod hprod
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_t
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_t] with t htI htu hgt
    push Not at hgt
    have himg : (fun u ↦ t - u) '' Set.Ioo 0 δ = Set.Ioo (t - δ) t := by
      ext s; simp only [Set.mem_image, Set.mem_Ioo]
      exact ⟨by rintro ⟨u, ⟨hu0, huδ⟩, rfl⟩; exact ⟨by linarith, by linarith⟩,
        fun hs ↦ ⟨t - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, sub_sub_cancel t s⟩⟩
    have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) δ,
        HasDerivWithinAt (fun x ↦ t - x) (-1) (Set.Ioo 0 δ) u :=
      fun u _ ↦ ((hasDerivAt_id u).const_sub t).hasDerivWithinAt
    have hch : (∫ s in Set.Ioo (t - δ) t, f s) = ∫ u in Set.Ioo 0 δ, f (t - u) := by
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        hderiv sub_right_injective.injOn (f : ℝ → B)]
      simp
    have hint_u : IntegrableOn (fun u ↦ f (t - u)) (Set.Ioo 0 δ) volume := by
      have hsub_img : Set.Ioo (t - δ) t ⊆ Set.Ioo 0 T :=
        fun _ hs ↦ ⟨by linarith [hs.1, hgt, h2δ], hs.2.trans htI.2⟩
      have hint_img : IntegrableOn (f : ℝ → B) ((fun u ↦ t - u) '' Set.Ioo 0 δ) volume := by
        rw [himg]
        exact ((Lp.memLp f).integrable le_top).mono_measure (Measure.restrict_mono hsub_img le_rfl)
      simpa only [abs_neg, abs_one, one_smul] using
        (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
          hderiv sub_right_injective.injOn (f : ℝ → B)).mp hint_img
    have hsub_eq : δ⁻¹ • (∫ s in Set.Ioo (t - δ) t, f s) - f t =
        δ⁻¹ • ∫ u in Set.Ioo 0 δ, (f (t - u) - f t) := by
      rw [hch, integral_sub hint_u
        (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)),
        setIntegral_const, hvol_δ, smul_sub, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
    rw [hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    calc δ⁻¹ * ‖∫ u in Set.Ioo 0 δ, (f (t - u) - f t)‖
        ≤ δ⁻¹ * (ε / 5 * volume.real (Set.Ioo (0 : ℝ) δ)) :=
          mul_le_mul_of_nonneg_left
            (norm_setIntegral_le_of_norm_le_const_ae
              (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) (htu ⟨hgt, htI.2⟩))
            (inv_nonneg.mpr hδ.le)
      _ = ε / 5 := by rw [hvol_δ]; field_simp [hδ.ne']
  filter_upwards [hleft, hright] with t hl hr
  by_cases hle : t ≤ T / 2
  · simp only [hle, ↓reduceIte]; exact hl hle
  · simp only [hle, ↓reduceIte]; exact hr hle

/-- **Chen–Jüngel–Liu compactness theorem on `L^∞(0, T; B)`.** -/
theorem totallyBounded_interval_cjl_top {V B Y : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ℝ} (ιB : B →ₗ[ℝ] V) (ιY : Y →ₗ[ℝ] V)
    {M : GaugedCone B} (hM : M.IsCompactlyGauged)
    (hno_seq : ∀ (wB : ℕ → B) (wY : ℕ → Y) (w : B),
      (∀ n, ιB (wB n) = ιY (wY n)) →
      Tendsto wY atTop (𝓝 0) →
      Tendsto wB atTop (𝓝 w) → w = 0)
    {U : Set (Lp B ∞ (volume.restrict (Set.Ioo 0 T)))}
    (hUM : ∀ f ∈ U, MemLpCone M (f : ℝ → B) ∞ (volume.restrict (Set.Ioo 0 T)))
    (hUY : ∀ f ∈ U, ∃ g : Lp Y ∞ (volume.restrict (Set.Ioo 0 T)),
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ιB (f t) = ιY (g t))
    (hbdd : ∃ R : ℝ, ∀ f ∈ U,
      lpGaugeNorm M (f : ℝ → B) ∞ (volume.restrict (Set.Ioo 0 T)) ≤ R)
    (hecY : IsIntervalLpEquicontinuous
      {g : Lp Y ∞ (volume.restrict (Set.Ioo 0 T)) |
        ∃ f ∈ U, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ιB (f t) = ιY (g t)}) :
    TotallyBounded U := by
  classical
  by_cases hT : T ≤ 0
  · have hIoo : Set.Ioo (0 : ℝ) T = ∅ := Set.Ioo_eq_empty_of_le hT
    have hμ0 : (volume.restrict (Set.Ioo (0 : ℝ) T)) = 0 := by rw [hIoo, Measure.restrict_empty]
    have hsub : Subsingleton (Lp B ∞ (volume.restrict (Set.Ioo (0 : ℝ) T))) := ⟨fun x y ↦ by
      ext1
      change ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) T), x t = y t
      rw [ae_iff]
      refine measure_mono_null (Set.subset_univ _) ?_
      rw [hμ0]
      rfl⟩
    exact Set.Subsingleton.totallyBounded fun x _ y _ ↦ hsub.elim x y
  push Not at hT
  have hecB := isIntervalLpEquicontinuous_top_of_compatible ιB ιY hM hno_seq hUM hUY hbdd hecY
  obtain ⟨R, hR⟩ := hbdd
  set R' : ℝ := max R 0
  obtain ⟨C, hC, hCdom⟩ := hM.exists_norm_le_mul_gauge
  let μT : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  let K : Set B := closure (convexHull ℝ (M.sublevel R'))
  have hK_compact : IsCompact K :=
    (hM.totallyBounded_sublevel R').convexHull.closure.isCompact_of_isClosed isClosed_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hδ₀B⟩ := (isIntervalLpEquicontinuous_def U).mp hecB (ε / 5) (by positivity)
  set δ : ℝ := min (δ₀ / 2) (T / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (by positivity)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have h2δ_lt_T : 2 * δ < T := by linarith [min_le_right (δ₀ / 2) (T / 4)]
  let Sminus : U → ℝ → B := fun f t ↦ δ⁻¹ • ∫ s in Set.Ioo t (t + δ), f.1 s
  let Splus : U → ℝ → B := fun f t ↦ δ⁻¹ • ∫ s in Set.Ioo (t - δ) t, f.1 s
  have hnorm_ae : ∀ f : U, ∀ᵐ s ∂μT, ‖f.1 s‖ ≤ C * R' := fun f ↦ by
    filter_upwards [(hUM f.1 f.2).ae_mem,
      ae_gauge_le_of_lpGaugeNorm_top_le (hUM f.1 f.2) (hR f.1 f.2)] with s hx hg
    exact (hCdom (f.1 s) hx).trans (mul_le_mul_of_nonneg_left hg hC)
  let L : ℝ := 2 * (C * R') / δ
  have hL_nn : 0 ≤ L := by positivity
  obtain ⟨s₁, hs₁⟩ := totallyBounded_interval_lipschitz_compact_range
    (a := 0) (b := T / 2) (by linarith) hL_nn hK_compact Sminus
    (fun f t ht ↦ steklov_mem_closure_convexHull f.1 (hUM f.1 f.2) (hR f.1 f.2)
      ht.1 (by linarith [ht.2]) hδ_pos (by abel))
    (fun f t₁ t₂ ht₁ ht₂ ↦ by
      dsimp only [Sminus, L]
      exact steklov_lipschitz (a₁ := t₁) (b₁ := t₁ + δ) (a₂ := t₂) (b₂ := t₂ + δ)
        (by positivity) hδ_pos f.1 (hnorm_ae f)
        ht₁.1 (by linarith [ht₁.2]) ht₂.1 (by linarith [ht₂.2]) (by abel) (by abel))
    (ε / 5) (by positivity)
  obtain ⟨s₂, hs₂⟩ := totallyBounded_interval_lipschitz_compact_range
    (a := T / 2) (b := T) (by linarith) hL_nn hK_compact Splus
    (fun f t ht ↦ steklov_mem_closure_convexHull f.1 (hUM f.1 f.2) (hR f.1 f.2)
      (by linarith [ht.1]) ht.2 hδ_pos (by abel))
    (fun f t₁ t₂ ht₁ ht₂ ↦ by
      dsimp only [Splus, L]
      simpa only [show (t₁ - δ) - (t₂ - δ) = t₁ - t₂ by abel] using
        steklov_lipschitz (a₁ := t₁ - δ) (b₁ := t₁) (a₂ := t₂ - δ) (b₂ := t₂)
          (by positivity) hδ_pos f.1 (hnorm_ae f)
          (by linarith [ht₁.1]) ht₁.2 (by linarith [ht₂.1]) ht₂.2 (by abel) (by abel))
    (ε / 5) (by positivity)
  have hSteklov_approx : ∀ f : U, ∀ᵐ t ∂μT,
      ‖(if t ≤ T / 2 then Sminus f t else Splus f t) - f.1 t‖ ≤ ε / 5 := fun f ↦
    steklov_approx_half hε hδ_pos h2δ_lt_T f.1 fun u hu1 hu2 ↦
      hδ₀B u hu1 (hu2.trans hδ_lt_δ₀) f.1 f.2
  let pairs : Finset (U × U) := s₁ ×ˢ s₂
  let pick : U × U → Lp B ∞ μT := fun p ↦
    if h : ∃ f : U, p.1 ∈ s₁ ∧ p.2 ∈ s₂ ∧
        (∀ t ∈ Set.Icc 0 (T / 2), ‖Sminus f t - Sminus p.1 t‖ < ε / 5) ∧
        (∀ t ∈ Set.Icc (T / 2) T, ‖Splus f t - Splus p.2 t‖ < ε / 5)
    then (Classical.choose h).1
    else 0
  refine ⟨pairs.image pick, Finset.finite_toSet _, fun f hfU ↦ ?_⟩
  let fU : U := ⟨f, hfU⟩
  obtain ⟨j₁, hj₁, hfj₁⟩ := hs₁ fU
  obtain ⟨j₂, hj₂, hfj₂⟩ := hs₂ fU
  have hex : ∃ g : U, (j₁, j₂).1 ∈ s₁ ∧ (j₁, j₂).2 ∈ s₂ ∧
      (∀ t ∈ Set.Icc 0 (T / 2), ‖Sminus g t - Sminus (j₁, j₂).1 t‖ < ε / 5) ∧
      (∀ t ∈ Set.Icc (T / 2) T, ‖Splus g t - Splus (j₁, j₂).2 t‖ < ε / 5) :=
    ⟨fU, hj₁, hj₂, hfj₁, hfj₂⟩
  refine mem_iUnion₂.mpr ⟨pick (j₁, j₂),
    Finset.mem_coe.mpr (Finset.mem_image_of_mem pick (Finset.mem_product.mpr ⟨hj₁, hj₂⟩)), ?_⟩
  rw [mem_ball, dist_eq_norm, Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  have hpick_eq : pick (j₁, j₂) = (Classical.choose hex).1 := by
    dsimp only [pick]
    simp only [hex, ↓reduceDIte]
  set gU : U := Classical.choose hex
  obtain ⟨_, _, hgj₁, hgj₂⟩ := Classical.choose_spec hex
  rw [hpick_eq]
  have hae_fg : ∀ᵐ t ∂μT, ‖(fU.1 - gU.1) t‖ₑ ≤ ENNReal.ofReal (4 * ε / 5) := by
    filter_upwards [Lp.coeFn_sub fU.1 gU.1, ae_restrict_mem measurableSet_Ioo,
      hSteklov_approx fU, hSteklov_approx gU] with t hsub htI hSf hSg
    rw [hsub, Pi.sub_apply, ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hle : t ≤ T / 2
    · have ht1 : t ∈ Set.Icc 0 (T / 2) := ⟨htI.1.le, hle⟩
      have hSf' : ‖Sminus fU t - fU.1 t‖ ≤ ε / 5 := by simpa only [hle, ↓reduceIte] using hSf
      have hSg' : ‖Sminus gU t - gU.1 t‖ ≤ ε / 5 := by simpa only [hle, ↓reduceIte] using hSg
      have hgj₁' : ‖Sminus j₁ t - Sminus gU t‖ < ε / 5 := by
        rw [norm_sub_rev]; exact hgj₁ t ht1
      have hbound_t : ‖fU.1 t - gU.1 t‖ < 4 * ε / 5 := by
        calc ‖fU.1 t - gU.1 t‖
            ≤ ‖fU.1 t - Sminus fU t‖ + ‖Sminus fU t - gU.1 t‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ‖Sminus fU t - fU.1 t‖ +
                (‖Sminus fU t - Sminus j₁ t‖ + ‖Sminus j₁ t - gU.1 t‖) := by
              rw [norm_sub_rev (fU.1 t)]
              gcongr
              exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ‖Sminus fU t - fU.1 t‖ +
                (‖Sminus fU t - Sminus j₁ t‖ +
                  (‖Sminus j₁ t - Sminus gU t‖ + ‖Sminus gU t - gU.1 t‖)) := by
              gcongr
              exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < ε / 5 + (ε / 5 + (ε / 5 + ε / 5)) := by linarith [hfj₁ t ht1]
          _ = 4 * ε / 5 := by ring
      exact hbound_t.le
    · push Not at hle
      have ht2 : t ∈ Set.Icc (T / 2) T := ⟨hle.le, htI.2.le⟩
      have hSf' : ‖Splus fU t - fU.1 t‖ ≤ ε / 5 := by
        simpa only [not_le.mpr hle, ↓reduceIte] using hSf
      have hSg' : ‖Splus gU t - gU.1 t‖ ≤ ε / 5 := by
        simpa only [not_le.mpr hle, ↓reduceIte] using hSg
      have hgj₂' : ‖Splus j₂ t - Splus gU t‖ < ε / 5 := by
        rw [norm_sub_rev]; exact hgj₂ t ht2
      have hbound_t : ‖fU.1 t - gU.1 t‖ < 4 * ε / 5 := by
        calc ‖fU.1 t - gU.1 t‖
            ≤ ‖fU.1 t - Splus fU t‖ + ‖Splus fU t - gU.1 t‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ‖Splus fU t - fU.1 t‖ +
                (‖Splus fU t - Splus j₂ t‖ + ‖Splus j₂ t - gU.1 t‖) := by
              rw [norm_sub_rev (fU.1 t)]
              gcongr
              exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ‖Splus fU t - fU.1 t‖ +
                (‖Splus fU t - Splus j₂ t‖ +
                  (‖Splus j₂ t - Splus gU t‖ + ‖Splus gU t - gU.1 t‖)) := by
              gcongr
              exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < ε / 5 + (ε / 5 + (ε / 5 + ε / 5)) := by linarith [hfj₂ t ht2]
          _ = 4 * ε / 5 := by ring
      exact hbound_t.le
  calc (eLpNormEssSup (fU.1 - gU.1) μT).toReal
      ≤ (ENNReal.ofReal (4 * ε / 5)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (eLpNormEssSup_le_of_ae_eNorm_bound hae_fg)
    _ = 4 * ε / 5 := ENNReal.toReal_ofReal (by positivity)
    _ < ε := by linarith

end IntervalCJLAllExponents

end Papers.arxiv_2402_07308
