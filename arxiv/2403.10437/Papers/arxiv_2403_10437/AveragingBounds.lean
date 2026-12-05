module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, "Boundedness of some
   convolution-type operators on metric measure spaces", arXiv:2403.10437,
   https://arxiv.org/abs/2403.10437v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Papers.arxiv_2403_10437.Defs
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Boundedness of Ball Averaging Operators and Metric Convolutions

This module establishes measurability and $L^p$ boundedness for open-ball and closed-ball
averaging operators and metric convolutions on metric measure spaces with the equal-radius
Besicovitch intersection property, together with counterexamples demonstrating necessity of the
boundedness and bounded-finiteness hypotheses, proved under standard Lean axioms.

## Main declarations

* `lintegral_inv_measure_ball_le_floor`, `lintegral_inv_measure_ball_le`,
  `lintegral_inv_measure_closedBall_le_floor`, `lintegral_inv_measure_closedBall_le`: adjoint
  reciprocal-measure bounds $\int_{B(y_0, r)} \mu(B(x, r))^{-1}\,d\mu(x) \le \lfloor E \rfloor$.
* `lowerSemicontinuous_setLIntegral_ball`, `lowerSemicontinuous_measure_ball`,
  `measurable_openMetricConv_of_aestronglyMeasurable`,
  `measurable_openAveragingOp_of_aestronglyMeasurable`, `aestronglyMeasurable_closedMetricConv`,
  `aestronglyMeasurable_closedAveragingOp`: Borel and a.e. strong measurability.
* `eLpNorm_openAveragingOp_le`, `eLpNorm_openAveragingOp_top_le`, `openAveragingCLM`,
  `norm_openAveragingCLM_le`, `eLpNorm_closedAveragingOp_le`, `eLpNorm_closedAveragingOp_top_le`,
  `closedAveragingCLM`, `norm_closedAveragingCLM_le`: $L^p \to L^p$ bounds with norm $\le E^{1/p}$.

## Source correspondence

* `[Al2, Theorem 4.7]`: `lintegral_inv_measure_ball_le`, `lintegral_inv_measure_closedBall_le`.
* Theorem `\label{constantE}` (`arXiv:2403.10437v1`): `eLpNorm_openAveragingOp_le`,
  `openAveragingCLM`, `norm_openAveragingCLM_le`, `eLpNorm_closedAveragingOp_le`,
  `closedAveragingCLM`, `norm_closedAveragingCLM_le`.

## Formalization Notes

* In Theorem `\label{constantE}` (`arXiv:2403.10437v1`), the statement writes $\tau$-additive,
  locally finite Borel measure without distinguishing open vs. closed balls or requiring bounded
  Borel sets to have finite measure (the standing definition of metric measure space in
  `\label{mms}`). For open balls, Borel measurability holds on every Borel metric space and
  Theorem `\label{constantE}` holds for all $\tau$-additive Borel measures
  (`eLpNorm_openAveragingOp_le`); for closed balls, under `IsMetricMeasure μ` (bounded Borel
  sets have finite measure), $\mathrm{supp}\,\mu$ is separable and Theorem `\label{constantE}`
  holds as well (`eLpNorm_closedAveragingOp_le`, `closedAveragingCLM`), whereas on non-separable
  spaces local finiteness alone does not force $\mathrm{supp}\,\mu$ to be separable
  (`LocallyFiniteCounterexampleSpace` and `locallyFiniteCounterexampleMeasure` in
  `MetricConvBounds.lean`).
-/

public section

namespace Papers.arxiv_2403_10437

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology MeasureTheory

/-! ### 1. Adjoint reciprocal-measure integral bound -/

private lemma card_centers_le_floor_aux {X : Type*} {N : ℕ} (ballFn : X → Set X)
    (hself : ∀ x, x ∈ ballFn x) {y₀ : X} {k : ℕ} {c : Fin k → X} (hy₀ : ∀ i, y₀ ∈ ballFn (c i))
    (hsep : Pairwise (fun i j : Fin k ↦ c i ∉ ballFn (c j)))
    (hfin : ∀ 𝒞 : Set (Set X), (∃ c' : 𝒞 → X, (∀ B : 𝒞, B.1 = ballFn (c' B)) ∧
        Pairwise (fun B₁ B₂ : 𝒞 ↦ c' B₁ ∉ B₂.1 ∧ c' B₂ ∉ B₁.1)) →
      {B : 𝒞 | y₀ ∈ B.1}.Finite ∧ {B : 𝒞 | y₀ ∈ B.1}.ncard ≤ N) : k ≤ N := by
  classical
  let f : Fin k → Set X := fun i ↦ ballFn (c i)
  have hfinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne; have hci := hself (c i); dsimp [f] at hij; rw [hij] at hci; exact hsep hne hci
  let 𝒞 : Set (Set X) := Set.range f
  let g : 𝒞 → Fin k := fun B ↦ B.2.choose
  have hg : ∀ B : 𝒞, f (g B) = B.1 := fun B ↦ B.2.choose_spec
  have hmem := hfin 𝒞 ⟨fun B ↦ c (g B), fun B ↦ (hg B).symm, fun B₁ B₂ hne ↦ by
    have hgne : g B₁ ≠ g B₂ := fun h' ↦ hne (Subtype.ext (by rw [← hg B₁, ← hg B₂, h']))
    change c (g B₁) ∉ B₂.1 ∧ c (g B₂) ∉ B₁.1
    rw [← hg B₁, ← hg B₂]; exact ⟨hsep hgne, hsep hgne.symm⟩⟩
  have huniv : {B : 𝒞 | y₀ ∈ B.1} = Set.univ := by
    ext B; simp only [Set.mem_ofPred_eq, mem_univ, iff_true, ← hg B]; exact hy₀ (g B)
  let emb : Fin k ↪ 𝒞 :=
    ⟨fun i ↦ ⟨f i, mem_range_self i⟩, fun i j h' ↦ hfinj (congrArg Subtype.val h')⟩
  have _ : Finite 𝒞 := by rw [← Set.finite_univ_iff, ← huniv]; exact hmem.1
  exact (by rw [huniv, Set.ncard_univ]; simpa using Nat.card_le_card_of_injective emb emb.injective
    : k ≤ {B : 𝒞 | y₀ ∈ B.1}.ncard).trans hmem.2

private lemma card_centers_le_floor_open {X : Type*} [MetricSpace X] {E : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) {r : ℝ} (hr : 0 < r) {y₀ : X} {k : ℕ} {c : Fin k → X}
    (hy₀ : ∀ i, y₀ ∈ Metric.ball (c i) r)
    (hsep : Pairwise (fun i j : Fin k ↦ c i ∉ Metric.ball (c j) r)) : k ≤ ⌊E⌋₊ :=
  card_centers_le_floor_aux (fun x ↦ Metric.ball x r) (fun _ ↦ Metric.mem_ball_self hr) hy₀ hsep
    fun _ ⟨c', hB, hp⟩ ↦ hE.finite_mem_open ⟨r, c', hr, hB, hp⟩ y₀

private lemma card_centers_le_floor_closed {X : Type*} [MetricSpace X] {E : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) {r : ℝ} (hr : 0 < r) {y₀ : X} {k : ℕ} {c : Fin k → X}
    (hy₀ : ∀ i, y₀ ∈ Metric.closedBall (c i) r)
    (hsep : Pairwise (fun i j : Fin k ↦ c i ∉ Metric.closedBall (c j) r)) : k ≤ ⌊E⌋₊ :=
  card_centers_le_floor_aux (fun x ↦ Metric.closedBall x r)
    (fun _ ↦ Metric.mem_closedBall_self hr.le) hy₀ hsep
    fun _ ⟨c', hB, hp⟩ ↦ hE.finite_mem_closed ⟨r, c', hr, hB, hp⟩ y₀

private lemma greedy_cover_step {X : Type*} (ballFn : X → Set X) (A : Set X) (w : X → ℝ≥0∞)
    {δ θ : ℝ≥0∞} (hδ0 : 0 < δ) (hw_lo : ∀ x ∈ A, δ ≤ w x) (hw_hi : ∀ x ∈ A, w x < ∞)
    (hθ1 : 1 < θ) (n : ℕ) :
    (∃ (k : ℕ) (c : Fin k → X), (∀ i, c i ∈ A) ∧ (∀ i j : Fin k, j < i → c i ∉ ballFn (c j)) ∧
        (∀ i : Fin k, ∀ x ∈ A, (∀ j : Fin k, j < i → x ∉ ballFn (c j)) → w (c i) ≤ θ * w x) ∧
        A ⊆ ⋃ i : Fin k, ballFn (c i)) ∨
      ∃ c : Fin n → X, (∀ i, c i ∈ A) ∧ (∀ i j : Fin n, j < i → c i ∉ ballFn (c j)) ∧
        (∀ i : Fin n, ∀ x ∈ A, (∀ j : Fin n, j < i → x ∉ ballFn (c j)) → w (c i) ≤ θ * w x) := by
  induction n with
  | zero => exact Or.inr ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    rcases ih with ⟨k, c, hcA, hsep, hwle, hcov⟩ | ⟨c, hcA, hsep, hwle⟩
    · exact Or.inl ⟨k, c, hcA, hsep, hwle, hcov⟩
    · let R : Set X := {x ∈ A | ∀ j : Fin n, x ∉ ballFn (c j)}
      rcases R.eq_empty_or_nonempty with hRemp | ⟨x₀, hx₀R⟩
      · refine Or.inl ⟨n, c, hcA, hsep, hwle, fun x hxA ↦ ?_⟩
        by_contra hncov
        have hxR : x ∈ R := ⟨hxA, fun j hxj ↦ hncov (mem_iUnion.mpr ⟨j, hxj⟩)⟩
        rw [hRemp] at hxR; exact hxR
      · let m : ℝ≥0∞ := ⨅ z ∈ R, w z
        have hm0 : m ≠ 0 := (hδ0.trans_le (le_iInf₂ fun z hz ↦ hw_lo z hz.1)).ne'
        have hm_hi : m < ∞ := (iInf₂_le x₀ hx₀R).trans_lt (hw_hi x₀ hx₀R.1)
        have hlt : m < θ * m := by
          rw [mul_comm]; conv_lhs => rw [← mul_one m]
          exact ENNReal.mul_lt_mul_right hm0 hm_hi.ne hθ1
        obtain ⟨z, hz⟩ := iInf_lt_iff.mp hlt; obtain ⟨hzR, hwz⟩ := iInf_lt_iff.mp hz
        let c' : Fin (n + 1) → X := Fin.snoc c z
        refine Or.inr ⟨c', ?_, ?_, ?_⟩
        · intro i; refine Fin.lastCases (by simpa [c'] using hzR.1)
            (fun j ↦ by simpa [c'] using hcA j) i
        · intro i; refine Fin.lastCases (fun j hji ↦ ?_) (fun i₀ j hji ↦ ?_) i
          · obtain ⟨j₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hji.ne; simpa [c'] using hzR.2 j₀
          · obtain ⟨j₀, rfl⟩ := Fin.eq_castSucc_of_ne_last (hji.trans (Fin.castSucc_lt_last i₀)).ne
            simpa [c'] using hsep i₀ j₀ (Fin.castSucc_lt_castSucc_iff.mp hji)
        · intro i x hxA; refine Fin.lastCases (fun hxuncov ↦ ?_) (fun i₀ hxuncov ↦ ?_) i
          · have hxR : x ∈ R := ⟨hxA, fun j ↦ by
              simpa [c'] using hxuncov j.castSucc (Fin.castSucc_lt_last j)⟩
            have hmle : m ≤ w x := iInf₂_le x hxR
            simpa [c'] using hwz.le.trans (by gcongr)
          · simpa [c'] using hwle i₀ x hxA fun j hj ↦ by
              simpa [c'] using hxuncov j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)

private lemma lintegral_inv_measure_ballFn_le {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] {μ : Measure X} (hμ : HasFullSupport μ) {N : ℕ} (ballFn : X → Set X)
    (hmeas : ∀ x, MeasurableSet (ballFn x)) (hsym : ∀ x y, x ∈ ballFn y ↔ y ∈ ballFn x) (y₀ : X)
    (hcard : ∀ (k : ℕ) (c : Fin k → X), (∀ i, y₀ ∈ ballFn (c i)) →
      Pairwise (fun i j : Fin k ↦ c i ∉ ballFn (c j)) → k ≤ N) :
    ∫⁻ x in ballFn y₀, (μ (ballFn x))⁻¹ ∂μ ≤ (N : ℝ≥0∞) := by
  classical
  let ν : Measure X := μ.restrict (ballFn y₀)
  rw [lintegral_eq_nnreal]; refine iSup₂_le fun φ hφ ↦ ?_
  rw [← SimpleFunc.lintegral_eq_lintegral]
  let Spos : Finset ℝ≥0 := φ.range.filter (· > 0)
  rcases Spos.eq_empty_or_nonempty with hSemp | hSne
  · have hφ0 : ∀ x, φ x = 0 := fun x ↦ by
      by_contra hne
      have hmem : φ x ∈ Spos :=
        Finset.mem_filter.mpr ⟨SimpleFunc.mem_range_self φ x, pos_iff_ne_zero.mpr hne⟩
      rw [hSemp] at hmem; exact Finset.notMem_empty _ hmem
    simp [hφ0]
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let vmin : ℝ≥0 := Spos.min' hSne; let vmax : ℝ≥0 := Spos.max' hSne
    have hvmin_pos : 0 < vmin := (Finset.mem_filter.mp (Finset.min'_mem Spos hSne)).2
    have hvmax_pos : 0 < vmax := (Finset.mem_filter.mp (Finset.max'_mem Spos hSne)).2
    let δ : ℝ≥0∞ := (vmax : ℝ≥0∞)⁻¹
    have hδ0 : 0 < δ := ENNReal.inv_pos.mpr ENNReal.coe_ne_top
    have hδtop : δ < ∞ := ENNReal.inv_lt_top.mpr (by exact_mod_cast hvmax_pos)
    let w : X → ℝ≥0∞ := fun x ↦ max (μ (ballFn x)) δ
    let A : Set X := {x ∈ ballFn y₀ ∩ μ.support | 0 < φ x}
    have hw_lo : ∀ x ∈ A, δ ≤ w x := fun _ _ ↦ le_max_right _ _
    have hw_hi : ∀ x ∈ A, w x < ∞ := fun x hx ↦ by
      have hmem : φ x ∈ Spos := Finset.mem_filter.mpr ⟨SimpleFunc.mem_range_self φ x, hx.2⟩
      have hle_φ : (vmin : ℝ≥0∞) ≤ (φ x : ℝ≥0∞) := by exact_mod_cast Finset.min'_le Spos _ hmem
      have hμ_le : μ (ballFn x) ≤ (vmin : ℝ≥0∞)⁻¹ := by
        rw [← inv_inv (μ (ballFn x))]; exact ENNReal.inv_le_inv.mpr (hle_φ.trans (hφ x))
      exact max_lt (hμ_le.trans_lt (ENNReal.inv_lt_top.mpr (by exact_mod_cast hvmin_pos))) hδtop
    let θ : ℝ≥0∞ := 1 + (ε : ℝ≥0∞) / ((N : ℝ≥0∞) + 1)
    have hθ1 : 1 < θ := ENNReal.lt_add_right ENNReal.one_ne_top
      (ENNReal.div_pos (by exact_mod_cast hε.ne') (by simp)).ne'
    have hpair : ∀ {m : ℕ} {c : Fin m → X}, (∀ i, c i ∈ A) →
        (∀ i j : Fin m, j < i → c i ∉ ballFn (c j)) → m ≤ N := fun {m} {c} hcA hsep ↦ by
      refine hcard m c (fun i ↦ (hsym _ _).mp (hcA i).1.1) fun i j hij ↦ ?_
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact fun hmem ↦ hsep j i hlt ((hsym _ _).mp hmem)
      · exact absurd rfl hij
      · exact hsep i j hgt
    rcases greedy_cover_step ballFn A w hδ0 hw_lo hw_hi hθ1 (N + 1) with
      ⟨k, c, hcA, hsep, hwle, hcov⟩ | ⟨c, hcA, hsep, _⟩
    · have hkN : k ≤ N := hpair hcA hsep
      let P : Fin k → Set X := fun i ↦ ballFn (c i) \ ⋃ j ∈ Finset.filter (· < i) Finset.univ,
        ballFn (c j)
      have hPmeas : ∀ i, MeasurableSet (P i) := fun i ↦ (hmeas (c i)).diff
        (Finset.measurableSet_biUnion _ fun j _ ↦ hmeas (c j))
      have hae_mem : ∀ᵐ x ∂ν, x ∈ ballFn y₀ ∩ μ.support := by
        rw [eventually_iff_exists_mem]; refine ⟨ballFn y₀ ∩ μ.support, ?_, fun _ hx ↦ hx⟩
        rw [mem_ae_iff, Measure.restrict_apply' (hmeas y₀)]
        exact measure_mono_null (show (ballFn y₀ ∩ μ.support)ᶜ ∩ ballFn y₀ ⊆ (μ.support)ᶜ from
          fun z hz hsupp ↦ hz.1 ⟨hz.2, hsupp⟩) hμ
      have hae_le : ∀ᵐ x ∂ν, (φ.map ((↑) : ℝ≥0 → ℝ≥0∞)) x ≤
          ∑ i : Fin k, (P i).indicator (fun _ ↦ θ * (w (c i))⁻¹) x := by
        filter_upwards [hae_mem] with x hx
        simp only [SimpleFunc.coe_map, Function.comp_apply]
        by_cases hφx : φ x = 0
        · simp [hφx]
        · have hxA : x ∈ A := ⟨hx, pos_iff_ne_zero.mpr hφx⟩
          obtain ⟨i₁, hi₁⟩ := mem_iUnion.mp (hcov hxA)
          let F : Finset (Fin k) := Finset.univ.filter fun i ↦ x ∈ ballFn (c i)
          have hFne : F.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩⟩
          let i₀ : Fin k := F.min' hFne
          have hxi₀ : x ∈ ballFn (c i₀) := (Finset.mem_filter.mp (Finset.min'_mem F hFne)).2
          have huncov : ∀ j : Fin k, j < i₀ → x ∉ ballFn (c j) := fun j hj hxj ↦
            not_lt_of_ge (Finset.min'_le F j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩)) hj
          have hxPi₀ : x ∈ P i₀ := ⟨hxi₀, by
            simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
            exact fun j hj ↦ huncov j hj⟩
          have hw_ci₀ : w (c i₀) ≤ θ * w x := hwle i₀ x hxA huncov
          have hmemS : φ x ∈ Spos :=
            Finset.mem_filter.mpr ⟨SimpleFunc.mem_range_self φ x, pos_iff_ne_zero.mpr hφx⟩
          have hφ_le_vmax : (φ x : ℝ≥0∞) ≤ δ⁻¹ := by
            rw [inv_inv]; exact_mod_cast Finset.le_max' Spos _ hmemS
          have hφ_le_winv : (φ x : ℝ≥0∞) ≤ (w x)⁻¹ := by
            change (φ x : ℝ≥0∞) ≤ (max (μ (ballFn x)) δ)⁻¹
            rcases le_total (μ (ballFn x)) δ with hle | hle
            · rw [max_eq_right hle]; exact hφ_le_vmax
            · rw [max_eq_left hle]; exact hφ x
          have hwx0 : w x ≠ 0 := (hδ0.trans_le (hw_lo x hxA)).ne'
          have hwx_top : w x ≠ ∞ := (hw_hi x hxA).ne
          have hwci0 : w (c i₀) ≠ 0 := (hδ0.trans_le (hw_lo (c i₀) (hcA i₀))).ne'
          have hwci_top : w (c i₀) ≠ ∞ := (hw_hi (c i₀) (hcA i₀)).ne
          have hwinv_le : (w x)⁻¹ ≤ θ * (w (c i₀))⁻¹ := by
            calc
              (w x)⁻¹ = (w x)⁻¹ * (w (c i₀) * (w (c i₀))⁻¹) := by
                rw [ENNReal.mul_inv_cancel hwci0 hwci_top, mul_one]
              _ ≤ (w x)⁻¹ * ((θ * w x) * (w (c i₀))⁻¹) := by gcongr
              _ = θ * ((w x)⁻¹ * w x) * (w (c i₀))⁻¹ := by ac_rfl
              _ = θ * (w (c i₀))⁻¹ := by rw [ENNReal.inv_mul_cancel hwx0 hwx_top, mul_one]
          exact (hφ_le_winv.trans hwinv_le).trans <|
            (indicator_of_mem hxPi₀ (fun _ ↦ θ * (w (c i₀))⁻¹)).symm ▸
              Finset.single_le_sum (f := fun i ↦ (P i).indicator (fun _ ↦ θ * (w (c i))⁻¹) x)
                (fun _ _ ↦ _root_.zero_le) (Finset.mem_univ i₀)
      have hterm_le : ∀ i : Fin k,
          ∫⁻ x, (P i).indicator (fun _ ↦ θ * (w (c i))⁻¹) x ∂ν ≤ θ := fun i ↦ by
        rw [lintegral_indicator (hPmeas i), setLIntegral_const]
        have hν_le : ν (P i) ≤ w (c i) := (Measure.restrict_apply_le _ _).trans
          ((measure_mono sdiff_subset).trans (le_max_left _ _))
        have hwci0 : w (c i) ≠ 0 := (hδ0.trans_le (hw_lo (c i) (hcA i))).ne'
        have hwci_top : w (c i) ≠ ∞ := (hw_hi (c i) (hcA i)).ne
        calc
          θ * (w (c i))⁻¹ * ν (P i) ≤ θ * (w (c i))⁻¹ * w (c i) := by gcongr
          _ = θ * ((w (c i))⁻¹ * w (c i)) := by ac_rfl
          _ = θ := by rw [ENNReal.inv_mul_cancel hwci0 hwci_top, mul_one]
      have hdiv_le : (N : ℝ≥0∞) * ((ε : ℝ≥0∞) / ((N : ℝ≥0∞) + 1)) ≤ ε :=
        (by gcongr; exact le_self_add : (N : ℝ≥0∞) * _ ≤ ((N : ℝ≥0∞) + 1) * _).trans_eq
          (ENNReal.mul_div_cancel (by simp) (by finiteness))
      calc
        ∫⁻ x, (φ.map ((↑) : ℝ≥0 → ℝ≥0∞)) x ∂ν
          ≤ ∑ i : Fin k, ∫⁻ x, (P i).indicator (fun _ ↦ θ * (w (c i))⁻¹) x ∂ν :=
            (lintegral_mono_ae hae_le).trans_eq
              (lintegral_finsetSum _ fun i _ ↦ measurable_const.indicator (hPmeas i))
        _ ≤ (k : ℝ≥0∞) * θ := (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans_eq (by simp)
        _ ≤ (N : ℝ≥0∞) * θ := by gcongr
        _ = (N : ℝ≥0∞) + (N : ℝ≥0∞) * ((ε : ℝ≥0∞) / ((N : ℝ≥0∞) + 1)) := by
            dsimp [θ]; rw [mul_add, mul_one]
        _ ≤ (N : ℝ≥0∞) + ε := by gcongr
    · exact absurd (hpair hcA hsep) (by omega)

/-- Sharp floor form of the adjoint reciprocal-measure integral bound for open balls. -/
theorem lintegral_inv_measure_ball_le_floor {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X}
    (hμ : HasFullSupport μ) {r : ℝ} (hr : 0 < r) (y₀ : X) :
    ∫⁻ x in Metric.ball y₀ r, (μ (Metric.ball x r))⁻¹ ∂μ ≤ (⌊E⌋₊ : ℝ≥0∞) :=
  lintegral_inv_measure_ballFn_le hμ (fun x ↦ Metric.ball x r)
    (fun _ ↦ Metric.isOpen_ball.measurableSet) (fun _ _ ↦ by simp [Metric.mem_ball, dist_comm]) y₀
    (fun _ _ hy₀ hsep ↦ card_centers_le_floor_open hE hr hy₀ hsep)

/-- Adjoint reciprocal-measure integral bound $\int_{B^o(y_0,r)} \mu(B^o(x,r))^{-1}\,d\mu \le E$. -/
theorem lintegral_inv_measure_ball_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X}
    (hμ : HasFullSupport μ) {r : ℝ} (hr : 0 < r) (y₀ : X) :
    ∫⁻ x in Metric.ball y₀ r, (μ (Metric.ball x r))⁻¹ ∂μ ≤ ENNReal.ofReal E :=
  (lintegral_inv_measure_ball_le_floor hE hμ hr y₀).trans
    (by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (Nat.floor_le hE.1))

/-- Sharp floor form of the adjoint reciprocal-measure integral bound for closed balls. -/
theorem lintegral_inv_measure_closedBall_le_floor {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X}
    (hμ : HasFullSupport μ) {r : ℝ} (hr : 0 < r) (y₀ : X) :
    ∫⁻ x in Metric.closedBall y₀ r, (μ (Metric.closedBall x r))⁻¹ ∂μ ≤ (⌊E⌋₊ : ℝ≥0∞) :=
  lintegral_inv_measure_ballFn_le hμ (fun x ↦ Metric.closedBall x r)
    (fun _ ↦ Metric.isClosed_closedBall.measurableSet)
    (fun _ _ ↦ by simp [Metric.mem_closedBall, dist_comm]) y₀
    (fun _ _ hy₀ hsep ↦ card_centers_le_floor_closed hE hr hy₀ hsep)

/-- Adjoint reciprocal-measure integral bound
$\int_{B^{cl}(y_0,r)} \mu(B^{cl}(x,r))^{-1}\,d\mu \le E$. -/
theorem lintegral_inv_measure_closedBall_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X}
    (hμ : HasFullSupport μ) {r : ℝ} (hr : 0 < r) (y₀ : X) :
    ∫⁻ x in Metric.closedBall y₀ r, (μ (Metric.closedBall x r))⁻¹ ∂μ ≤ ENNReal.ofReal E :=
  (lintegral_inv_measure_closedBall_le_floor hE hμ hr y₀).trans
    (by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (Nat.floor_le hE.1))

/-! ### 2. Measurability of metric convolutions and averaging operators -/

/-- Lower semicontinuity of $x \mapsto \int_{B^o(x, r)} f(y)\,d\mu(y)$ for measurable $f \ge 0$. -/
theorem lowerSemicontinuous_setLIntegral_ball {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f)
    (r : ℝ) : LowerSemicontinuous (fun x ↦ ∫⁻ y in Metric.ball x r, f y ∂μ) := by
  rcases le_or_gt r 0 with hr0 | hr
  · have hemp : (fun x ↦ ∫⁻ y in Metric.ball x r, f y ∂μ) = fun _ ↦ 0 := by
      ext x; rw [Metric.ball_eq_empty.mpr hr0, Measure.restrict_empty, lintegral_zero_measure]
    rw [hemp]; exact lowerSemicontinuous_const
  · intro x₀ a ha
    let B : ℕ → Set X := fun n ↦ Metric.ball x₀ (r - 1 / ((n : ℝ) + 1))
    have hBmeas : ∀ n, MeasurableSet (B n) := fun _ ↦ Metric.isOpen_ball.measurableSet
    have hBmono : Monotone B := fun m n hmn ↦ Metric.ball_subset_ball <| by
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hmn 1 : ((m : ℝ) + 1) ≤ (n : ℝ) + 1)]
    have hBiUnion : ⋃ n : ℕ, B n = Metric.ball x₀ r := by
      ext y; simp only [mem_iUnion, B, Metric.mem_ball]
      refine ⟨fun ⟨n, hn⟩ ↦ hn.trans (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]),
        fun hy ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (r - dist y x₀))
      have h1 : 1 / ((n : ℝ) + 1) < r - dist y x₀ := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ (sub_pos.mpr hy)).mp hn]
      exact ⟨n, by linarith⟩
    have hind : (Metric.ball x₀ r).indicator f = fun y ↦ ⨆ n : ℕ, (B n).indicator f y := by
      ext y; by_cases hy : y ∈ Metric.ball x₀ r
      · obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (hBiUnion.symm ▸ hy)
        rw [indicator_of_mem hy]
        refine le_antisymm (le_iSup_of_le n₀ (by simp [hn₀])) (iSup_le fun n ↦ ?_)
        by_cases hyn : y ∈ B n <;> simp [hyn]
      · simp [hy, show ∀ n, y ∉ B n from fun n hyn ↦ hy (hBiUnion ▸ mem_iUnion.mpr ⟨n, hyn⟩)]
    have hsup_eq : ∫⁻ y in Metric.ball x₀ r, f y ∂μ = ⨆ n : ℕ, ∫⁻ y in B n, f y ∂μ := by
      rw [← lintegral_indicator Metric.isOpen_ball.measurableSet, hind,
        lintegral_iSup (fun n ↦ hf.indicator (hBmeas n))
          (fun m n hmn y ↦ indicator_le_indicator_of_subset (hBmono hmn)
            (fun _ ↦ _root_.zero_le) y)]
      congr 1; ext n; exact lintegral_indicator (hBmeas n) f
    have ha' : a < ⨆ n : ℕ, ∫⁻ y in B n, f y ∂μ := hsup_eq ▸ (by simpa using ha)
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp ha'
    filter_upwards [Metric.ball_mem_nhds x₀ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
      with x hx
    refine hn.trans_le (lintegral_mono_set fun y hy ↦ ?_)
    rw [Metric.mem_ball] at hx hy ⊢; linarith [dist_triangle y x₀ x, dist_comm x x₀]

/-- Lower semicontinuity of $x \mapsto \mu(B^o(x, r) \cap U)$ for any Borel measurable set $U$. -/
theorem lowerSemicontinuous_measure_ball_inter {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) {U : Set X} (hU : MeasurableSet U)
    (r : ℝ) : LowerSemicontinuous (fun x ↦ μ (Metric.ball x r ∩ U)) := by
  have heq : (fun x ↦ μ (Metric.ball x r ∩ U)) =
      fun x ↦ ∫⁻ y in Metric.ball x r, U.indicator (fun _ ↦ 1) y ∂μ := by
    ext x; rw [lintegral_indicator hU, setLIntegral_one, Measure.restrict_apply hU, inter_comm]
  rw [heq]; exact lowerSemicontinuous_setLIntegral_ball μ (measurable_const.indicator hU) r

/-- Lower semicontinuity of $x \mapsto \mu(B^o(x, r))$ on any Borel pseudo-metric space. -/
theorem lowerSemicontinuous_measure_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (r : ℝ) :
    LowerSemicontinuous (fun x ↦ μ (Metric.ball x r)) := by
  simpa using lowerSemicontinuous_measure_ball_inter μ MeasurableSet.univ r

/-- Borel measurability of $x \mapsto \mu(B^o(x, r))$ on any Borel pseudo-metric space. -/
theorem measurable_measure_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (r : ℝ) : Measurable (fun x ↦ μ (Metric.ball x r)) :=
  (lowerSemicontinuous_measure_ball μ r).measurable

/-- Borel measurability of `openMetricConv μ f r` for Borel measurable $f : X \to \mathbb{R}$. -/
theorem measurable_openMetricConv_of_measurable {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) {f : X → ℝ} (hf : Measurable f) (r : ℝ) :
    Measurable (openMetricConv μ f r) := by
  classical
  let Ipos : X → ℝ≥0∞ := fun x ↦ ∫⁻ y in Metric.ball x r, ENNReal.ofReal (f y) ∂μ
  let Ineg : X → ℝ≥0∞ := fun x ↦ ∫⁻ y in Metric.ball x r, ENNReal.ofReal (-f y) ∂μ
  have hIpos : Measurable Ipos :=
    (lowerSemicontinuous_setLIntegral_ball μ hf.ennreal_ofReal r).measurable
  have hIneg : Measurable Ineg :=
    (lowerSemicontinuous_setLIntegral_ball μ hf.neg.ennreal_ofReal r).measurable
  let S : Set X := {x | Ipos x < ∞} ∩ {x | Ineg x < ∞}
  have hS : MeasurableSet S :=
    (measurableSet_lt hIpos measurable_const).inter (measurableSet_lt hIneg measurable_const)
  have heq : openMetricConv μ f r = S.piecewise (fun x ↦ (Ipos x).toReal - (Ineg x).toReal) 0 := by
    ext x
    have hnorm_eq : ∀ y, ‖f y‖ₑ = ENNReal.ofReal (f y) + ENNReal.ofReal (-f y) := fun y ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; rcases le_or_gt 0 (f y) with hy | hy
      · rw [abs_of_nonneg hy, ENNReal.ofReal_of_nonpos (by linarith : -f y ≤ 0), add_zero]
      · rw [abs_of_neg hy, ENNReal.ofReal_of_nonpos hy.le, zero_add]
    have hfin_iff : IntegrableOn f (Metric.ball x r) μ ↔ x ∈ S := by
      rw [IntegrableOn, Integrable, and_iff_right hf.aestronglyMeasurable, HasFiniteIntegral]
      simp_rw [hnorm_eq]; rw [lintegral_add_left hf.ennreal_ofReal, ENNReal.add_lt_top]; rfl
    by_cases hx : x ∈ S
    · rw [piecewise_eq_of_mem _ _ _ hx, openMetricConv_apply,
        integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hfin_iff.mpr hx)]
    · rw [piecewise_eq_of_notMem _ _ _ hx, openMetricConv_apply,
        integral_undef (mt hfin_iff.mp hx), Pi.zero_apply]
  rw [heq]
  exact Measurable.piecewise hS (hIpos.ennreal_toReal.sub hIneg.ennreal_toReal) measurable_const

/-- Borel measurability of `openAveragingOp μ f r` for Borel measurable $f : X \to \mathbb{R}$. -/
theorem measurable_openAveragingOp_of_measurable {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) {f : X → ℝ} (hf : Measurable f) (r : ℝ) :
    Measurable (openAveragingOp μ f r) := by
  have heq : openAveragingOp μ f r =
      fun x ↦ ((μ (Metric.ball x r)).toReal)⁻¹ * openMetricConv μ f r x :=
    funext (openAveragingOp_eq_div μ f r)
  rw [heq]; exact (measurable_measure_ball μ r).ennreal_toReal.inv.mul
    (measurable_openMetricConv_of_measurable μ hf r)

private lemma openMetricConv_congr_ae {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hfg : f =ᵐ[μ] g) (r : ℝ) :
    openMetricConv μ f r = openMetricConv μ g r :=
  funext fun _ ↦ integral_congr_ae (ae_restrict_of_ae hfg)

private lemma openAveragingOp_congr_ae {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hfg : f =ᵐ[μ] g) (r : ℝ) :
    openAveragingOp μ f r = openAveragingOp μ g r := by
  ext x; rw [openAveragingOp_eq_div, openAveragingOp_eq_div,
    congrFun (openMetricConv_congr_ae hfg r) x]

/-- Borel measurability of `openMetricConv μ f r` for $\mu$-a.e. strongly measurable $f$. -/
theorem measurable_openMetricConv_of_aestronglyMeasurable {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) (r : ℝ) : Measurable (openMetricConv μ f r) := by
  rcases hf with ⟨f₀, hf₀, hff₀⟩
  rw [openMetricConv_congr_ae hff₀ r]
  exact measurable_openMetricConv_of_measurable μ hf₀.measurable r

/-- Borel measurability of `openAveragingOp μ f r` for $\mu$-a.e. strongly measurable $f$. -/
theorem measurable_openAveragingOp_of_aestronglyMeasurable {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) (r : ℝ) : Measurable (openAveragingOp μ f r) := by
  rcases hf with ⟨f₀, hf₀, hff₀⟩
  rw [openAveragingOp_congr_ae hff₀ r]
  exact measurable_openAveragingOp_of_measurable μ hf₀.measurable r

/-- Open-ball metric convolution preserves $\mu$-a.e. strong measurability. -/
theorem aestronglyMeasurable_openMetricConv {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} {f : X → ℝ} (hf : AEStronglyMeasurable f μ) (r : ℝ) :
    AEStronglyMeasurable (openMetricConv μ f r) μ :=
  (measurable_openMetricConv_of_aestronglyMeasurable hf r).aestronglyMeasurable

/-- Open-ball averaging preserves $\mu$-a.e. strong measurability. -/
theorem aestronglyMeasurable_openAveragingOp {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} {f : X → ℝ} (hf : AEStronglyMeasurable f μ) (r : ℝ) :
    AEStronglyMeasurable (openAveragingOp μ f r) μ :=
  (measurable_openAveragingOp_of_aestronglyMeasurable hf r).aestronglyMeasurable

private lemma closedMetricConv_congr_ae {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hfg : f =ᵐ[μ] g) (r : ℝ) :
    closedMetricConv μ f r = closedMetricConv μ g r :=
  funext fun _ ↦ integral_congr_ae (ae_restrict_of_ae hfg)

private lemma closedAveragingOp_congr_ae {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hfg : f =ᵐ[μ] g) (r : ℝ) :
    closedAveragingOp μ f r = closedAveragingOp μ g r := by
  ext x; rw [closedAveragingOp_eq_div, closedAveragingOp_eq_div,
    congrFun (closedMetricConv_congr_ae hfg r) x]

private lemma sigmaFinite_comap_support {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} (hμ : IsBoundedFiniteMeasure μ) :
    SigmaFinite (μ.comap (Subtype.val : ↥μ.support → X)) := by
  by_cases hne : Nonempty ↥μ.support
  · obtain ⟨s₀⟩ := hne
    refine ⟨⟨{
      set := fun n ↦ Metric.ball s₀ (n + 1)
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ by
        rw [(MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet).comap_apply]
        have hsub : Subtype.val '' Metric.ball s₀ ((n : ℝ) + 1) ⊆ Metric.ball s₀.1 ((n : ℝ) + 1) :=
          by rintro _ ⟨y, hy, rfl⟩; simpa [Metric.mem_ball, Subtype.dist_eq] using hy
        exact (measure_mono hsub).trans_lt (isBoundedFiniteMeasure_iff_ball.mp hμ s₀.1 (n + 1))
      spanning := by
        ext y; simp only [mem_iUnion, Metric.mem_ball, mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_gt (dist y s₀); exact ⟨n, by linarith⟩ }⟩⟩
  · have _ : IsEmpty ↥μ.support := not_nonempty_iff.mp hne
    rw [Measure.eq_zero_of_isEmpty (μ.comap (Subtype.val : ↥μ.support → X))]; infer_instance

private lemma map_comap_support_eq_self {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} (hμ : HasFullSupport μ) :
    Measure.map (Subtype.val : ↥μ.support → X) (μ.comap Subtype.val) = μ := by
  have hae : ∀ᵐ x ∂μ, x ∈ μ.support := hasFullSupport_iff_ae.mp hμ
  rw [(MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet).map_comap,
    Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem hae]

private lemma measurable_extend_zero_on_support {X α : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace α] [Zero α] (μ : Measure X)
    [DecidablePred (· ∈ μ.support)] {F : X → α} (hF : Measurable (fun s : ↥μ.support ↦ F s.1)) :
    Measurable (fun x ↦ if x ∈ μ.support then F x else 0) := by
  intro B hB
  have hme := MeasurableEmbedding.subtype_coe (s := μ.support)
    Measure.isClosed_support.measurableSet
  by_cases h0 : (0 : α) ∈ B
  · have hpre : (fun x ↦ if x ∈ μ.support then F x else 0) ⁻¹' B =
        (Subtype.val '' ((fun s : ↥μ.support ↦ F s.1) ⁻¹' B)) ∪ (μ.support)ᶜ := by
      ext x; by_cases hx : x ∈ μ.support <;> simp [hx, h0]
    rw [hpre]
    exact (hme.measurableSet_image.mpr (hF hB)).union
      Measure.isClosed_support.isOpen_compl.measurableSet
  · have hpre : (fun x ↦ if x ∈ μ.support then F x else 0) ⁻¹' B =
        Subtype.val '' ((fun s : ↥μ.support ↦ F s.1) ⁻¹' B) := by
      ext x; by_cases hx : x ∈ μ.support <;> simp [hx, h0]
    rw [hpre]; exact hme.measurableSet_image.mpr (hF hB)

private lemma aestronglyMeasurable_of_measurable_on_support {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasFullSupport μ) {F : X → ℝ}
    (hF : Measurable (fun s : ↥μ.support ↦ F s.1)) : AEStronglyMeasurable F μ := by
  classical
  refine (measurable_extend_zero_on_support μ hF).aestronglyMeasurable.congr ?_
  filter_upwards [hasFullSupport_iff_ae.mp hμ] with x hx; simp [hx]

private noncomputable def supportMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) : Measure ↥μ.support := μ.comap Subtype.val

private def supportClosedBallKernel {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) : Set (↥μ.support × ↥μ.support) := {p | dist p.1 p.2 ≤ r}

private lemma measurableSet_supportClosedBallKernel {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (hB : BorelSpace X) {μ : Measure X} (hS : SecondCountableTopology ↥μ.support) (r : ℝ) :
    MeasurableSet (supportClosedBallKernel μ r) :=
  (isClosed_le continuous_dist continuous_const).measurableSet

private lemma measurable_measure_closedBall_on_support {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) (r : ℝ) :
    Measurable (fun s : ↥μ.support ↦ μ (Metric.closedBall s.1 r)) := by
  have _ : BorelSpace X := hμ.borelSpace
  have hS : SecondCountableTopology ↥μ.support :=
    secondCountableTopology_support_of_isBoundedFiniteMeasure hμ.isBoundedFiniteMeasure
  have _ : SigmaFinite (supportMeasure μ) := sigmaFinite_comap_support hμ.isBoundedFiniteMeasure
  have hmap : Measure.map Subtype.val (supportMeasure μ) = μ :=
    map_comap_support_eq_self hμ.hasFullSupport
  have hK := measurableSet_supportClosedBallKernel hμ.borelSpace hS r
  have heq : (fun s : ↥μ.support ↦ μ (Metric.closedBall s.1 r)) =
      fun s : ↥μ.support ↦ ∫⁻ y : ↥μ.support,
        (supportClosedBallKernel μ r).indicator 1 (s, y) ∂(supportMeasure μ) := by
    ext s; have h1 := congrArg (fun ν : Measure X ↦ ν (Metric.closedBall s.1 r)) hmap.symm
    rw [h1, Measure.map_apply measurable_subtype_coe Metric.isClosed_closedBall.measurableSet]
    have hpre : (Subtype.val : ↥μ.support → X) ⁻¹' Metric.closedBall s.1 r =
        Prod.mk s ⁻¹' supportClosedBallKernel μ r := by
      ext y; simp [supportClosedBallKernel, Metric.mem_closedBall, Subtype.dist_eq, dist_comm]
    rw [hpre, ← setLIntegral_one, ← lintegral_indicator (hK.preimage measurable_prodMk_left)]; rfl
  rw [heq]; exact (measurable_const.indicator hK).lintegral_prod_right'

/-- Closed-ball metric convolution preserves $\mu$-a.e. strong measurability on any metric measure
space $(X, d, \mu)$. -/
theorem aestronglyMeasurable_closedMetricConv {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {g : X → ℝ} (hg : AEStronglyMeasurable g μ)
    (r : ℝ) : AEStronglyMeasurable (closedMetricConv μ g r) μ := by
  have _ : BorelSpace X := hμ.borelSpace
  have hS : SecondCountableTopology ↥μ.support :=
    secondCountableTopology_support_of_isBoundedFiniteMeasure hμ.isBoundedFiniteMeasure
  rcases hg with ⟨g₀, hg₀, hgg₀⟩; rw [closedMetricConv_congr_ae hgg₀ r]
  have _ : SigmaFinite (supportMeasure μ) := sigmaFinite_comap_support hμ.isBoundedFiniteMeasure
  have hmap : Measure.map Subtype.val (supportMeasure μ) = μ :=
    map_comap_support_eq_self hμ.hasFullSupport
  have hK := measurableSet_supportClosedBallKernel hμ.borelSpace hS r
  let Φ : ↥μ.support × ↥μ.support → ℝ :=
    (supportClosedBallKernel μ r).indicator (fun p ↦ g₀ p.2.1)
  have hΦ : Measurable Φ :=
    (hg₀.measurable.comp (measurable_subtype_coe.comp measurable_snd)).indicator hK
  have heq : (fun s : ↥μ.support ↦ closedMetricConv μ g₀ r s.1) =
      fun s : ↥μ.support ↦ ∫ y : ↥μ.support, Φ (s, y) ∂(supportMeasure μ) := by
    ext s; have h1 := congrArg
      (fun ν : Measure X ↦ ∫ x, (Metric.closedBall s.1 r).indicator g₀ x ∂ν) hmap.symm
    rw [closedMetricConv_apply, ← integral_indicator Metric.isClosed_closedBall.measurableSet, h1,
      integral_map measurable_subtype_coe.aemeasurable
        (hg₀.indicator Metric.isClosed_closedBall.measurableSet).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hxy : dist s y ≤ r
    · simp [Φ, supportClosedBallKernel, hxy, show y.1 ∈ Metric.closedBall s.1 r by
        simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_comm] using hxy]
    · simp [Φ, supportClosedBallKernel, hxy, show y.1 ∉ Metric.closedBall s.1 r by
        simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_comm] using hxy]
  refine aestronglyMeasurable_of_measurable_on_support hμ.hasFullSupport ?_
  rw [heq]; exact hΦ.stronglyMeasurable.integral_prod_right'.measurable

/-- Closed-ball averaging preserves $\mu$-a.e. strong measurability on any metric measure space. -/
theorem aestronglyMeasurable_closedAveragingOp {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {g : X → ℝ} (hg : AEStronglyMeasurable g μ)
    (r : ℝ) : AEStronglyMeasurable (closedAveragingOp μ g r) μ := by
  have _ : BorelSpace X := hμ.borelSpace
  rcases hg with ⟨g₀, hg₀, hgg₀⟩; rw [closedAveragingOp_congr_ae hgg₀ r]
  have heq : closedAveragingOp μ g₀ r =
      fun x ↦ ((μ (Metric.closedBall x r)).toReal)⁻¹ * closedMetricConv μ g₀ r x :=
    funext (closedAveragingOp_eq_div μ g₀ r)
  rw [heq]; exact (aestronglyMeasurable_of_measurable_on_support hμ.hasFullSupport
    (measurable_measure_closedBall_on_support hμ r).ennreal_toReal.inv).mul
    (aestronglyMeasurable_closedMetricConv hμ hg₀.aestronglyMeasurable r)

/-! ### 3. $L^p$ boundedness of open-ball and closed-ball averaging operators -/

private lemma isTauAdditive_restrict_open {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} (hμ : IsTauAdditive μ) {V : Set X} (hV : IsOpen V) :
    IsTauAdditive (μ.restrict V) := by
  intro 𝒞 h𝒞
  classical
  have hinter : (⋃₀ 𝒞) ∩ V = ⋃₀ ((· ∩ V) '' 𝒞) := by
    ext x; constructor
    · rintro ⟨⟨U, hU, hxU⟩, hxV⟩; exact ⟨U ∩ V, ⟨U, hU, rfl⟩, hxU, hxV⟩
    · rintro ⟨_, ⟨U, hU, rfl⟩, hxU, hxV⟩; exact ⟨⟨U, hU, hxU⟩, hxV⟩
  rw [Measure.restrict_apply (isOpen_sUnion h𝒞).measurableSet, hinter,
    hμ ((· ∩ V) '' 𝒞) (by rintro _ ⟨U, hU, rfl⟩; exact (h𝒞 U hU).inter hV)]
  apply le_antisymm
  · refine iSup₂_le fun ℱ hℱ ↦ ?_
    choose U₀ hU₀𝒞 hU₀eq using fun W : ℱ ↦ hℱ W.2
    let 𝒢 : Finset (Set X) := ℱ.attach.image U₀
    have h𝒢 : (↑𝒢 : Set (Set X)) ⊆ 𝒞 := fun W hW ↦ by
      rcases Finset.mem_image.mp hW with ⟨Z, _, rfl⟩; exact hU₀𝒞 Z
    refine le_iSup₂_of_le 𝒢 h𝒢 ?_
    rw [Measure.restrict_apply
      (Finset.measurableSet_biUnion _ fun W hW ↦ (h𝒞 W (h𝒢 hW)).measurableSet)]
    refine measure_mono fun x hx ↦ ?_
    rcases mem_iUnion₂.mp hx with ⟨W, hWℱ, hxW⟩
    have heqW : U₀ ⟨W, hWℱ⟩ ∩ V = W := hU₀eq ⟨W, hWℱ⟩
    have hxUW : x ∈ U₀ ⟨W, hWℱ⟩ ∩ V := heqW.symm ▸ hxW
    exact ⟨mem_iUnion₂.mpr ⟨U₀ ⟨W, hWℱ⟩,
      Finset.mem_image_of_mem U₀ (Finset.mem_attach _ _), hxUW.1⟩, hxUW.2⟩
  · refine iSup₂_le fun 𝒢 h𝒢 ↦ ?_
    let ℱ : Finset (Set X) := 𝒢.image (· ∩ V)
    have hℱ : (↑ℱ : Set (Set X)) ⊆ (· ∩ V) '' 𝒞 := by rw [Finset.coe_image]; exact image_mono h𝒢
    refine le_iSup₂_of_le ℱ hℱ ?_
    rw [Measure.restrict_apply
      (Finset.measurableSet_biUnion _ fun W hW ↦ (h𝒞 W (h𝒢 hW)).measurableSet)]
    refine measure_mono fun x hx ↦ ?_
    rcases mem_iUnion₂.mp hx.1 with ⟨W, hW𝒢, hxW⟩
    exact mem_iUnion₂.mpr ⟨W ∩ V, Finset.mem_image_of_mem _ hW𝒢, hxW, hx.2⟩

private lemma isTauAdditive_of_add_right_local {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (μ₁ μ₂ : Measure Y) [IsFiniteMeasure μ₂] (h : IsTauAdditive (μ₁ + μ₂)) :
    IsTauAdditive μ₁ := by
  intro 𝒞 h𝒞
  apply le_antisymm
  · have hle : μ₁ (⋃₀ 𝒞) + μ₂ (⋃₀ 𝒞) ≤
        (⨆ (ℱ : Finset (Set Y)) (_ : (↑ℱ : Set (Set Y)) ⊆ 𝒞), μ₁ (⋃ U ∈ ℱ, U)) + μ₂ (⋃₀ 𝒞) := by
      rw [← add_apply, h 𝒞 h𝒞]
      refine iSup₂_le fun ℱ hℱ ↦ (add_apply _ _ _).trans_le (add_le_add (le_iSup₂_of_le ℱ hℱ le_rfl)
        (measure_mono (iUnion₂_subset fun _ hU ↦ subset_sUnion_of_mem (hℱ hU))))
    exact (ENNReal.add_le_add_iff_right (measure_ne_top μ₂ _)).mp hle
  · exact iSup₂_le fun ℱ hℱ ↦ measure_mono (iUnion₂_subset fun _ hU ↦ subset_sUnion_of_mem (hℱ hU))

private lemma separableSpace_iUnion_nat {X : Type*} [PseudoMetricSpace X] (S : ℕ → Set X)
    (hS : ∀ n, SeparableSpace ↥(S n)) : SeparableSpace ↥(⋃ n, S n) := by
  classical
  choose D hDcnt hDdense using fun n ↦ (hS n).exists_countable_dense
  refine ⟨⟨Subtype.val ⁻¹' (⋃ n : ℕ, Subtype.val '' D n),
    (countable_iUnion fun n ↦ (hDcnt n).image Subtype.val).preimage Subtype.val_injective, ?_⟩⟩
  rw [dense_iff_inter_open]
  rintro U hU ⟨⟨x, hx⟩, hxU⟩
  obtain ⟨n, hxn⟩ := mem_iUnion.mp hx
  let ι : ↥(S n) → ↥(⋃ m, S m) := fun z ↦ ⟨z.1, mem_iUnion.mpr ⟨n, z.2⟩⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  obtain ⟨z, hzU, hzD⟩ := (dense_iff_inter_open.mp (hDdense n)) (ι ⁻¹' U) (hU.preimage hι)
    ⟨⟨x, hxn⟩, hxU⟩
  exact ⟨ι z, hzU, mem_iUnion.mpr ⟨n, z, hzD, rfl⟩⟩

private lemma finite_ball_cover_of_besicovitch {X : Type*} [MetricSpace X] {E : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) {r : ℝ} (hr : 0 < r) (y : X) (G : Set X)
    (hGy : ∀ x ∈ G, dist y x < r) :
    ∃ (k : ℕ) (c : Fin k → X), k ≤ ⌊E⌋₊ ∧ (∀ i, c i ∈ G) ∧
      G ⊆ ⋃ i : Fin k, Metric.ball (c i) r := by
  have hpair : ∀ {m : ℕ} {c : Fin m → X}, (∀ i, c i ∈ G) →
      (∀ i j : Fin m, j < i → c i ∉ Metric.ball (c j) r) → m ≤ ⌊E⌋₊ :=
    fun {m} {c} hcG hsep ↦ card_centers_le_floor_open hE hr
      (fun i ↦ Metric.mem_ball.mpr (hGy (c i) (hcG i))) fun i j hij ↦ by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact fun hmem ↦ hsep j i hlt (by simpa [Metric.mem_ball, dist_comm] using hmem)
        · exact absurd rfl hij
        · exact hsep i j hgt
  rcases greedy_cover_step (fun x ↦ Metric.ball x r) G (fun _ ↦ 1) zero_lt_one
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ ENNReal.one_lt_top) ENNReal.one_lt_two (⌊E⌋₊ + 1) with
    ⟨k, c, hcG, hsep, _, hcov⟩ | ⟨c, hcG, hsep, _⟩
  · exact ⟨k, c, hpair hcG hsep, hcG, hcov⟩
  · exact absurd (hpair hcG hsep) (by omega)

private lemma lintegral_inv_ball_mul_inter_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X}
    (hμ : IsTauAdditive μ) {r : ℝ} (hr : 0 < r) {A : Set X} (hA : MeasurableSet A)
    (hAfin : μ A < ∞) :
    ∫⁻ x, (μ (Metric.ball x r))⁻¹ * μ (Metric.ball x r ∩ A) ∂μ ≤ ENNReal.ofReal E * μ A := by
  classical
  let νA : Measure X := μ.restrict A
  have _ : IsFiniteMeasure νA := ⟨by rw [Measure.restrict_apply_univ]; exact hAfin⟩
  let SA : Set X := νA.support
  have hSA_closed : IsClosed SA := Measure.isClosed_support
  let A' : Set X := A ∩ SA
  have hA'meas : MeasurableSet A' := hA.inter hSA_closed.measurableSet
  have hA'fin : μ A' < ∞ := (measure_mono inter_subset_left).trans_lt hAfin
  have hpointwise_A' : ∀ x : X,
      (μ (Metric.ball x r))⁻¹ * μ (Metric.ball x r ∩ A) =
        (μ (Metric.ball x r))⁻¹ * μ (Metric.ball x r ∩ A') := fun x ↦ by
    rcases eq_or_ne (μ (Metric.ball x r)) ∞ with htop | hntop
    · simp [htop]
    · congr 1
      let B : Set X := Metric.ball x r
      have hBtau : IsTauAdditive (μ.restrict B) :=
        isTauAdditive_restrict_open hμ Metric.isOpen_ball
      have _ : IsFiniteMeasure (μ.restrict (B \ A)) := ⟨by
        rw [Measure.restrict_apply_univ]; exact (measure_mono sdiff_subset).trans_lt hntop.lt_top⟩
      have hdecomp : μ.restrict (B ∩ A) + μ.restrict (B \ A) = μ.restrict B :=
        Measure.restrict_inter_add_sdiff B hA
      have hBAtau : IsTauAdditive (μ.restrict (B ∩ A)) :=
        isTauAdditive_of_add_right_local _ _ (hdecomp.symm ▸ hBtau)
      let 𝒞₀ : Set (Set X) := {U : Set X | IsOpen U ∧ νA U = 0}
      have hSA_compl : SAᶜ = ⋃₀ 𝒞₀ := Measure.compl_support_eq_sUnion (μ := νA)
      have hnull_compl : μ (B ∩ A ∩ SAᶜ) = 0 := by
        have h1 : μ (B ∩ A ∩ SAᶜ) = (μ.restrict (B ∩ A)) (SAᶜ) := by
          rw [Measure.restrict_apply hSA_closed.isOpen_compl.measurableSet, inter_comm]
        rw [h1, hSA_compl, hBAtau 𝒞₀ (fun _ hU ↦ hU.1)]
        refine nonpos_iff_eq_zero.mp (iSup₂_le fun ℱ hℱ ↦ nonpos_iff_eq_zero.mpr ?_)
        refine (measure_biUnion_null_iff ℱ.countable_toSet).mpr fun U hU ↦ ?_
        have hU0 : μ (U ∩ A) = 0 := by
          rw [← Measure.restrict_apply (hℱ hU).1.measurableSet]; exact (hℱ hU).2
        rw [Measure.restrict_apply (hℱ hU).1.measurableSet]
        exact measure_mono_null (show U ∩ (B ∩ A) ⊆ U ∩ A from fun z hz ↦ ⟨hz.1, hz.2.2⟩) hU0
      refine le_antisymm ?_ (measure_mono (inter_subset_inter_right B inter_subset_left))
      calc
        μ (B ∩ A) ≤ μ ((B ∩ A') ∪ (B ∩ A ∩ SAᶜ)) := measure_mono fun z hz ↦
          if hzS : z ∈ SA then Or.inl ⟨hz.1, hz.2, hzS⟩ else Or.inr ⟨hz, hzS⟩
        _ ≤ μ (B ∩ A') + μ (B ∩ A ∩ SAᶜ) := measure_union_le _ _
        _ = μ (B ∩ A') := by rw [hnull_compl, add_zero]
  simp_rw [hpointwise_A']
  have hSA_sep : SeparableSpace ↥SA :=
    separableSpace_support_of_isBoundedFiniteMeasure (IsBoundedFiniteMeasure.of_isFiniteMeasure νA)
  rcases SA.eq_empty_or_nonempty with hSAemp | hSAne
  · have hA'emp : A' = ∅ := by simp [A', hSAemp]
    simp [hA'emp]
  · have _ : Nonempty ↥SA := hSAne.to_subtype
    obtain ⟨D, hDcnt, hDdense⟩ := hSA_sep.exists_countable_dense
    obtain ⟨d, rfl⟩ := hDcnt.exists_eq_range hDdense.nonempty
    let Gk : ℕ → Set X := fun k ↦ {x : X | μ (Metric.ball x r) < ∞ ∧ dist (d k).1 x < r}
    choose mk ck _ hcGk hcovGk using fun k ↦
      finite_ball_cover_of_besicovitch hE hr (d k).1 (Gk k) (fun _ hx ↦ hx.2)
    let Uballs : Set (Set X) := ⋃ k : ℕ, Set.range (fun i : Fin (mk k) ↦ Metric.ball (ck k i) r)
    have hWall_cnt : (insert A' Uballs).Countable :=
      (countable_iUnion fun k ↦ countable_range _).insert A'
    obtain ⟨Wn, hWn_eq⟩ := hWall_cnt.exists_eq_range (insert_nonempty A' Uballs)
    have hWn_meas : ∀ n, MeasurableSet (Wn n) := fun n ↦ by
      have hmem : Wn n ∈ insert A' Uballs := hWn_eq ▸ mem_range_self n
      rcases mem_insert_iff.mp hmem with heq | hUb
      · rw [heq]; exact hA'meas
      · rcases mem_iUnion.mp hUb with ⟨k, i, heq⟩; rw [← heq]
        exact Metric.isOpen_ball.measurableSet
    have hWn_fin : ∀ n, μ (Wn n) < ∞ := fun n ↦ by
      have hmem : Wn n ∈ insert A' Uballs := hWn_eq ▸ mem_range_self n
      rcases mem_insert_iff.mp hmem with heq | hUb
      · rw [heq]; exact hA'fin
      · rcases mem_iUnion.mp hUb with ⟨k, i, heq⟩; rw [← heq]; exact (hcGk k i).1
    let Tn : ℕ → Set X := fun n ↦ if n = 0 then SA else (μ.restrict (Wn (n - 1))).support
    have hTn_sep : ∀ n, SeparableSpace ↥(Tn n) := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · change SeparableSpace ↥SA; exact hSA_sep
      · have heqT : Tn n = (μ.restrict (Wn (n - 1))).support := by simp [Tn, hn]
        rw [heqT]
        have _ : IsFiniteMeasure (μ.restrict (Wn (n - 1))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hWn_fin (n - 1)⟩
        exact separableSpace_support_of_isBoundedFiniteMeasure
          (IsBoundedFiniteMeasure.of_isFiniteMeasure _)
    let T : Set X := ⋃ n : ℕ, Tn n
    have hTmeas : MeasurableSet T := MeasurableSet.iUnion fun n ↦ by
      by_cases hn : n = 0 <;> simp only [Tn, hn, ↓reduceIte]
      · exact hSA_closed.measurableSet
      · exact Measure.isClosed_support.measurableSet
    have _ : SeparableSpace ↥T := separableSpace_iUnion_nat Tn hTn_sep
    have _ : SecondCountableTopology ↥T := UniformSpace.secondCountable_of_separable ↥T
    let W : Set X := ⋃ n : ℕ, Wn n
    have hWmeas : MeasurableSet W := MeasurableSet.iUnion hWn_meas
    have hWn_null : ∀ n, μ (Wn n \ T) = 0 := fun n ↦ by
      have hmem : Wn n ∈ insert A' Uballs := hWn_eq ▸ mem_range_self n
      rcases mem_insert_iff.mp hmem with heqA | hUb
      · refine measure_mono_null (fun z hz ↦ ?_) (measure_empty (μ := μ))
        have hzSA : z ∈ Tn 0 := by simp [Tn, (heqA ▸ hz.1 : z ∈ A').2]
        exact False.elim (hz.2 (mem_iUnion.mpr ⟨0, hzSA⟩))
      · rcases mem_iUnion.mp hUb with ⟨k, i, heqB⟩
        have hBtau : IsTauAdditive (μ.restrict (Wn n)) :=
          heqB ▸ isTauAdditive_restrict_open hμ Metric.isOpen_ball
        have hfull := hBtau.hasFullSupport
        have hsub : Wn n \ T ⊆ ((μ.restrict (Wn n)).support)ᶜ ∩ Wn n := fun z hz ↦
          ⟨fun hsupp ↦ hz.2 (mem_iUnion.mpr ⟨n + 1, by simpa [Tn] using hsupp⟩), hz.1⟩
        exact measure_mono_null hsub
          (by rwa [← Measure.restrict_apply Measure.isClosed_support.isOpen_compl.measurableSet])
    have hW_diff_T : μ (W \ T) = 0 := measure_mono_null
      (fun z ⟨hzW, hzT⟩ ↦ by
        obtain ⟨n, hzn⟩ := mem_iUnion.mp hzW; exact mem_iUnion.mpr ⟨n, hzn, hzT⟩)
      (measure_iUnion_null hWn_null)
    let W' : Set X := W ∩ T
    have hW'meas : MeasurableSet W' := hWmeas.inter hTmeas
    have hA'_sub_W' : A' ⊆ W' := fun z hz ↦ by
      obtain ⟨n₀, hn₀⟩ : A' ∈ Set.range Wn := hWn_eq.symm ▸ mem_insert A' Uballs
      exact ⟨mem_iUnion.mpr ⟨n₀, hn₀ ▸ hz⟩, mem_iUnion.mpr ⟨0, by simp [Tn, hz.2]⟩⟩
    have hsupp_in_W : ∀ x : X, (μ (Metric.ball x r))⁻¹ * μ (Metric.ball x r ∩ A') ≠ 0 →
        x ∈ W := fun x hne ↦ by
      have hfin : μ (Metric.ball x r) < ∞ := by
        by_contra htop; rw [not_lt_top_iff] at htop; simp [htop] at hne
      have hne0 : μ (Metric.ball x r ∩ A') ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero])
      obtain ⟨z, hzB, hzA'⟩ := nonempty_of_measure_ne_zero hne0
      obtain ⟨_, hkU, k, rfl⟩ := (dense_iff_inter_open.mp hDdense)
        (Subtype.val ⁻¹' Metric.ball x r) (Metric.isOpen_ball.preimage continuous_subtype_val)
        ⟨⟨z, hzA'.2⟩, hzB⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp
        (hcovGk k ⟨hfin, by simpa [Metric.mem_ball, dist_comm] using hkU⟩)
      obtain ⟨n, hn⟩ : Metric.ball (ck k i) r ∈ Set.range Wn :=
        hWn_eq.symm ▸ mem_insert_of_mem A' (mem_iUnion.mpr ⟨k, i, rfl⟩)
      exact mem_iUnion.mpr ⟨n, hn ▸ hxi⟩
    let F : X → ℝ≥0∞ := fun x ↦ (μ (Metric.ball x r))⁻¹ * μ (Metric.ball x r ∩ A')
    have hint_W' : ∫⁻ x, F x ∂μ = ∫⁻ x in W', F x ∂μ := by
      have hnull : μ (W \ W') = 0 := by
        have heq : W \ W' = W \ T := by ext z; simp [W']
        rwa [heq]
      have hind : F =ᵐ[μ] W'.indicator F := by
        filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
        by_cases hxW' : x ∈ W'
        · simp [hxW']
        · rw [indicator_of_notMem hxW']
          by_contra hFx; exact hx ⟨hsupp_in_W x hFx, hxW'⟩
      rw [lintegral_congr_ae hind, lintegral_indicator hW'meas]
    rw [hint_W']
    let νT : Measure ↥T := (μ.restrict W').comap Subtype.val
    have hmeT := MeasurableEmbedding.subtype_coe hTmeas
    have hmap_νT : Measure.map Subtype.val νT = μ.restrict W' := by
      rw [hmeT.map_comap, Subtype.range_coe, Measure.restrict_restrict hTmeas,
        inter_eq_right.mpr inter_subset_right]
    have _ : SigmaFinite νT := ⟨⟨{
      set := fun n ↦ if n = 0 then (Subtype.val ⁻¹' W)ᶜ else Subtype.val ⁻¹' Wn (n - 1)
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn
        · simp only [↓reduceIte]; rw [hmeT.comap_apply, Measure.restrict_apply' hW'meas]
          have hemp : (Subtype.val : ↥T → X) '' ((Subtype.val : ↥T → X) ⁻¹' W)ᶜ ∩ W' = ∅ := by
            ext z; simp only [mem_inter_iff, mem_image, mem_compl_iff, mem_preimage,
              mem_empty_iff_false, iff_false, not_and]
            rintro ⟨_, hy, rfl⟩ hzW'; exact hy hzW'.1
          rw [hemp]; simp
        · simp only [hn, ↓reduceIte]; rw [hmeT.comap_apply, Measure.restrict_apply' hW'meas]
          have hsub : (Subtype.val : ↥T → X) '' (Subtype.val ⁻¹' Wn (n - 1)) ∩ W' ⊆ Wn (n - 1) :=
            fun z hz ↦ by rcases hz.1 with ⟨_, hy, rfl⟩; exact hy
          exact (measure_mono hsub).trans_lt (hWn_fin (n - 1))
      spanning := by
        ext y; simp only [mem_iUnion, mem_univ, iff_true]
        by_cases hyW : y.1 ∈ W
        · obtain ⟨n, hyn⟩ := mem_iUnion.mp hyW; exact ⟨n + 1, by simp [hyn]⟩
        · exact ⟨0, by simp [hyW]⟩ }⟩⟩
    let K : Set (↥T × ↥T) := {p | dist p.1 p.2 < r ∧ p.2.1 ∈ A'}
    have hK : MeasurableSet K := (isOpen_lt continuous_dist continuous_const).measurableSet.inter
      (hA'meas.preimage (measurable_subtype_coe.comp measurable_snd))
    let Φ : ↥T × ↥T → ℝ≥0∞ := K.indicator (fun p ↦ (μ (Metric.ball p.1.1 r))⁻¹)
    have hΦ : Measurable Φ := ((measurable_measure_ball μ r).inv.comp
      (measurable_subtype_coe.comp measurable_fst)).indicator hK
    have hFmeas : Measurable F := (measurable_measure_ball μ r).inv.mul
      (lowerSemicontinuous_measure_ball_inter μ hA'meas r).measurable
    have hlhs : ∫⁻ x in W', F x ∂μ = ∫⁻ x : ↥T, (∫⁻ y : ↥T, Φ (x, y) ∂νT) ∂νT := by
      rw [← hmap_νT, lintegral_map hFmeas measurable_subtype_coe]
      refine lintegral_congr fun x ↦ ?_
      have hμ_eq : μ (Metric.ball x.1 r ∩ A') = νT (Prod.mk x ⁻¹' K) := by
        have h1 : μ (Metric.ball x.1 r ∩ A') = (μ.restrict W') (Metric.ball x.1 r ∩ A') := by
          rw [Measure.restrict_apply' hW'meas,
            inter_eq_left.mpr (inter_subset_right.trans hA'_sub_W')]
        rw [h1, ← hmap_νT, Measure.map_apply measurable_subtype_coe
          (Metric.isOpen_ball.measurableSet.inter hA'meas)]
        congr 1; ext y; simp [K, Metric.mem_ball, Subtype.dist_eq, dist_comm]
      dsimp only [F]
      rw [hμ_eq, ← setLIntegral_const,
        ← lintegral_indicator (hK.preimage measurable_prodMk_left)]; rfl
    rw [hlhs, lintegral_lintegral_swap (f := fun x y ↦ Φ (x, y)) hΦ.aemeasurable]
    have hinner_le : ∀ y : ↥T, ∫⁻ x : ↥T, Φ (x, y) ∂νT ≤
        (Subtype.val ⁻¹' A').indicator (fun _ ↦ ENNReal.ofReal E) y := fun y ↦ by
      by_cases hyA' : y.1 ∈ A'
      · simp only [mem_preimage, hyA', indicator_of_mem]
        let H : X → ℝ≥0∞ := (Metric.ball y.1 r).indicator (fun z : X ↦ (μ (Metric.ball z r))⁻¹)
        have hH : Measurable H :=
          (measurable_measure_ball μ r).inv.indicator Metric.isOpen_ball.measurableSet
        have hind_eq : ∀ x : ↥T, Φ (x, y) = H x.1 := fun x ↦ by
          by_cases hxy : dist x y < r
          · have hxB : x.1 ∈ Metric.ball y.1 r := by
              simpa [Metric.mem_ball, Subtype.dist_eq] using hxy
            dsimp [H]; rw [indicator_of_mem hxB]; simp [Φ, K, hxy, hyA']
          · have hxB : x.1 ∉ Metric.ball y.1 r := by
              simpa [Metric.mem_ball, Subtype.dist_eq] using hxy
            dsimp [H]; rw [indicator_of_notMem hxB]; simp [Φ, K, hxy]
        simp_rw [hind_eq]
        rw [← lintegral_map hH measurable_subtype_coe, hmap_νT]; dsimp [H]
        rw [lintegral_indicator Metric.isOpen_ball.measurableSet,
          Measure.restrict_restrict Metric.isOpen_ball.measurableSet]
        exact (lintegral_mono_set inter_subset_left).trans
          (lintegral_inv_measure_ball_le hE hμ.hasFullSupport hr y.1)
      · have h0 : ∀ x : ↥T, Φ (x, y) = 0 := fun x ↦ by simp [Φ, K, hyA']
        simp [hyA', h0]
    calc
      ∫⁻ y : ↥T, (∫⁻ x : ↥T, Φ (x, y) ∂νT) ∂νT
        ≤ ∫⁻ y : ↥T, (Subtype.val ⁻¹' A').indicator (fun _ ↦ ENNReal.ofReal E) y ∂νT :=
          lintegral_mono hinner_le
      _ = ENNReal.ofReal E * νT (Subtype.val ⁻¹' A') := by
          rw [lintegral_indicator (hA'meas.preimage measurable_subtype_coe), setLIntegral_const]
      _ = ENNReal.ofReal E * (μ.restrict W') A' := by
          rw [← hmap_νT, Measure.map_apply measurable_subtype_coe hA'meas]
      _ ≤ ENNReal.ofReal E * μ A := mul_le_mul_of_nonneg_left
          ((Measure.restrict_apply_le _ _).trans (measure_mono inter_subset_left)) _root_.zero_le

private lemma lintegral_openAveragingOp_nonneg_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : ℝ} (hE : HasEqualRadiusBesicovitch X E)
    {μ : Measure X} (hμ : IsTauAdditive μ) {r : ℝ} (hr : 0 < r) {g : X → ℝ}
    (hg : Integrable g μ) (hg0 : 0 ≤ g) :
    ∫⁻ x, ENNReal.ofReal (openAveragingOp μ g r x) ∂μ ≤
      ENNReal.ofReal E * ∫⁻ y, ENNReal.ofReal (g y) ∂μ := by
  rcases hg.aestronglyMeasurable with ⟨h, hh_sm, hgh⟩
  let g₀ : X → ℝ := fun y ↦ ‖h y‖
  have hg₀_meas : Measurable g₀ := hh_sm.measurable.norm
  have hgg₀ : g =ᵐ[μ] g₀ := by
    filter_upwards [hgh] with y hy
    change g y = ‖h y‖; rw [Real.norm_eq_abs, ← hy, abs_of_nonneg (hg0 y)]
  have hg₀_int : Integrable g₀ μ := hg.congr hgg₀
  rw [openAveragingOp_congr_ae hgg₀ r]
  have hrhs_congr : ∫⁻ y, ENNReal.ofReal (g y) ∂μ = ∫⁻ y, ENNReal.ofReal (g₀ y) ∂μ :=
    lintegral_congr_ae (hgg₀.mono fun y hy ↦ congrArg ENNReal.ofReal hy)
  rw [hrhs_congr]
  let F : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g₀ y)
  have hF_meas : Measurable F := hg₀_meas.ennreal_ofReal
  have hF_lt_top : ∫⁻ y, F y ∂μ < ∞ := by
    have heq : (fun y ↦ ‖g₀ y‖ₑ) = F := by ext y; rw [Real.eNorm_eq_ofReal (norm_nonneg _)]
    simpa [HasFiniteIntegral, heq] using hg₀_int.hasFiniteIntegral
  have hlhs_eq : ∀ x : X, ENNReal.ofReal (openAveragingOp μ g₀ r x) =
      (μ (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, F y ∂μ := fun x ↦ by
    rcases eq_or_ne (μ (Metric.ball x r)) 0 with hB0 | hBne0
    · rw [openAveragingOp_eq_div, openMetricConv_apply, Measure.real, hB0,
        Measure.restrict_eq_zero.mpr hB0]; simp
    · rcases eq_or_ne (μ (Metric.ball x r)) ∞ with hBtop | hBntop
      · rw [openAveragingOp_eq_div, Measure.real, hBtop]; simp
      · rw [openAveragingOp_eq_div, openMetricConv_apply, Measure.real,
          ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
          ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hBne0 hBntop), ENNReal.ofReal_toReal hBntop,
          ofReal_integral_eq_lintegral_ofReal hg₀_int.integrableOn
            (ae_of_all _ fun _ ↦ norm_nonneg _)]
  simp_rw [hlhs_eq]
  let φ : ℕ → SimpleFunc X ℝ≥0∞ := SimpleFunc.eapprox F
  have hφ_mono : Monotone φ := SimpleFunc.monotone_eapprox F
  have hφ_sup : ∀ y, (⨆ n : ℕ, φ n y) = F y := SimpleFunc.iSup_eapprox_apply hF_meas
  let gn : ℕ → X → ℝ≥0∞ := fun n x ↦
    (μ (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, φ n y ∂μ
  have hgn_meas : ∀ n, Measurable (gn n) := fun n ↦ (measurable_measure_ball μ r).inv.mul
    (lowerSemicontinuous_setLIntegral_ball μ (φ n).measurable r).measurable
  have dinner : ∀ x : X,
      (μ (Metric.ball x r))⁻¹ * (∫⁻ y in Metric.ball x r, F y ∂μ) = ⨆ n : ℕ, gn n x := fun x ↦ by
    simp_rw [← hφ_sup, lintegral_iSup (fun n ↦ (φ n).measurable) hφ_mono, ENNReal.mul_iSup]; rfl
  simp_rw [dinner]
  rw [lintegral_iSup hgn_meas
    (fun m n hmn _ ↦ mul_le_mul_of_nonneg_left (lintegral_mono (hφ_mono hmn)) _root_.zero_le)]
  refine iSup_le fun n ↦ ?_
  let ψ : SimpleFunc X ℝ≥0∞ := φ n
  have hψ_le_F : ∀ y, ψ y ≤ F y := fun y ↦ (hφ_sup y) ▸ le_iSup (fun k ↦ φ k y) n
  let hψ_term : ℝ≥0∞ → X → ℝ≥0∞ := fun c y ↦ c * (ψ ⁻¹' {c}).indicator (fun _ ↦ 1) y
  have hhψ_meas : ∀ c, Measurable (hψ_term c) := fun c ↦
    measurable_const.mul (measurable_const.indicator (ψ.measurableSet_preimage {c}))
  have hφ_decomp : ∀ y, φ n y = ∑ c ∈ ψ.range, hψ_term c y := fun y ↦ by
    classical
    rw [Finset.sum_eq_single (ψ y)]
    · simp [hψ_term, ψ]
    · intro c _ hcne; dsimp only [hψ_term]
      rw [indicator_of_notMem (show y ∉ ψ ⁻¹' {c} from
        fun hy ↦ hcne (mem_singleton_iff.mp hy).symm), mul_zero]
    · intro hnot; exact absurd (SimpleFunc.mem_range_self ψ y) hnot
  let hc_inner : ℝ≥0∞ → X → ℝ≥0∞ := fun c x ↦
    (μ (Metric.ball x r))⁻¹ * μ (Metric.ball x r ∩ (ψ ⁻¹' {c}))
  have hhc_inner : ∀ c, Measurable (hc_inner c) := fun c ↦ (measurable_measure_ball μ r).inv.mul
    (lowerSemicontinuous_measure_ball_inter μ (ψ.measurableSet_preimage {c}) r).measurable
  let hc_fn : ℝ≥0∞ → X → ℝ≥0∞ := fun c x ↦ c * hc_inner c x
  have dinner_sum : ∀ x : X, gn n x = ∑ c ∈ ψ.range, hc_fn c x := fun x ↦ by
    dsimp only [gn]; simp_rw [hφ_decomp]
    rw [lintegral_finsetSum (f := hψ_term) _ (fun c _ ↦ hhψ_meas c), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; dsimp only [hψ_term, hc_fn, hc_inner]
    rw [lintegral_const_mul _ (measurable_const.indicator (ψ.measurableSet_preimage {c})),
      lintegral_indicator (ψ.measurableSet_preimage {c}), setLIntegral_one,
      Measure.restrict_apply (ψ.measurableSet_preimage {c}), inter_comm]; ac_rfl
  simp_rw [dinner_sum]
  rw [lintegral_finsetSum (f := hc_fn) _ fun c _ ↦ measurable_const.mul (hhc_inner c)]
  refine (Finset.sum_le_sum (g := fun c ↦ c * (ENNReal.ofReal E * μ (ψ ⁻¹' {c})))
    fun c _ ↦ ?_).trans ?_
  · dsimp only [hc_fn]; rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · have hmul_lt : c * μ (ψ ⁻¹' {c}) < ∞ :=
        (by rw [← setLIntegral_const, ← lintegral_indicator (ψ.measurableSet_preimage {c})]
            refine lintegral_mono fun y ↦ ?_
            by_cases hy : y ∈ ψ ⁻¹' {c}
            · rw [indicator_of_mem (show y ∈ ψ ⁻¹' {c} from hy), ← mem_singleton_iff.mp hy]
              exact hψ_le_F y
            · rw [indicator_of_notMem (show y ∉ ψ ⁻¹' {c} from hy)]; exact _root_.zero_le
          : c * μ (ψ ⁻¹' {c}) ≤ ∫⁻ y, F y ∂μ).trans_lt hF_lt_top
      rcases eq_or_ne c ∞ with rfl | hctop
      · have h0 : μ (ψ ⁻¹' {∞}) = 0 := by
          by_contra hne0; rw [ENNReal.top_mul hne0] at hmul_lt; exact lt_irrefl _ hmul_lt
        simp [hc_inner, fun x ↦ measure_mono_null (inter_subset_right (s := Metric.ball x r)) h0]
      · rw [lintegral_const_mul c (hhc_inner c)]
        have hcfin : μ (ψ ⁻¹' {c}) < ∞ := by
          by_contra htop; rw [not_lt_top_iff] at htop
          rw [htop, ENNReal.mul_top hc0] at hmul_lt; exact lt_irrefl _ hmul_lt
        gcongr; exact lintegral_inv_ball_mul_inter_le hE hμ hr (ψ.measurableSet_preimage {c}) hcfin
  · rw [show ∑ c ∈ ψ.range, c * (ENNReal.ofReal E * μ (ψ ⁻¹' {c})) =
        ENNReal.ofReal E * ∑ c ∈ ψ.range, c * μ (ψ ⁻¹' {c}) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ac_rfl,
      show ∑ c ∈ ψ.range, c * μ (ψ ⁻¹' {c}) = ∫⁻ y, φ n y ∂μ by
        simp_rw [hφ_decomp]; rw [lintegral_finsetSum (f := hψ_term) _ fun c _ ↦ hhψ_meas c]
        refine (Finset.sum_congr rfl fun c _ ↦ ?_).symm; dsimp only [hψ_term]
        rw [lintegral_const_mul _ (measurable_const.indicator (ψ.measurableSet_preimage {c})),
          lintegral_indicator (ψ.measurableSet_preimage {c}), setLIntegral_one]]
    exact mul_le_mul_of_nonneg_left (lintegral_mono hψ_le_F) _root_.zero_le

private lemma lintegral_closedAveragingOp_nonneg_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X}
    (hμ : IsMetricMeasure μ) {r : ℝ} (hr : 0 < r) {g : X → ℝ}
    (hg : Integrable g μ) (hg0 : 0 ≤ g) :
    ∫⁻ x, ENNReal.ofReal (closedAveragingOp μ g r x) ∂μ ≤
      ENNReal.ofReal E * ∫⁻ y, ENNReal.ofReal (g y) ∂μ := by
  have _ : BorelSpace X := hμ.borelSpace
  have hS : SecondCountableTopology ↥μ.support :=
    secondCountableTopology_support_of_isBoundedFiniteMeasure hμ.isBoundedFiniteMeasure
  rcases hg.aestronglyMeasurable with ⟨h, hh_sm, hgh⟩
  let g₀ : X → ℝ := fun y ↦ ‖h y‖
  have hg₀_meas : Measurable g₀ := hh_sm.measurable.norm
  have hgg₀ : g =ᵐ[μ] g₀ := by
    filter_upwards [hgh] with y hy
    change g y = ‖h y‖; rw [Real.norm_eq_abs, ← hy, abs_of_nonneg (hg0 y)]
  have hg₀_int : Integrable g₀ μ := hg.congr hgg₀
  rw [closedAveragingOp_congr_ae hgg₀ r]
  have hrhs_congr : ∫⁻ y, ENNReal.ofReal (g y) ∂μ = ∫⁻ y, ENNReal.ofReal (g₀ y) ∂μ :=
    lintegral_congr_ae (hgg₀.mono fun y hy ↦ congrArg ENNReal.ofReal hy)
  rw [hrhs_congr]
  let F : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g₀ y)
  have hF_meas : Measurable F := hg₀_meas.ennreal_ofReal
  have hlhs_eq : ∀ x : X, ENNReal.ofReal (closedAveragingOp μ g₀ r x) =
      (μ (Metric.closedBall x r))⁻¹ * ∫⁻ y in Metric.closedBall x r, F y ∂μ := fun x ↦ by
    rcases eq_or_ne (μ (Metric.closedBall x r)) 0 with hB0 | hBne0
    · rw [closedAveragingOp_eq_div, closedMetricConv_apply, Measure.real, hB0,
        Measure.restrict_eq_zero.mpr hB0]; simp
    · have hBntop : μ (Metric.closedBall x r) ≠ ∞ :=
        (isBoundedFiniteMeasure_iff_closedBall.mp hμ.isBoundedFiniteMeasure x r).ne
      rw [closedAveragingOp_eq_div, closedMetricConv_apply, Measure.real,
        ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hBne0 hBntop), ENNReal.ofReal_toReal hBntop,
        ofReal_integral_eq_lintegral_ofReal hg₀_int.integrableOn
          (ae_of_all _ fun _ ↦ norm_nonneg _)]
  simp_rw [hlhs_eq]
  let μS : Measure ↥μ.support := supportMeasure μ
  have _ : SigmaFinite μS := sigmaFinite_comap_support hμ.isBoundedFiniteMeasure
  have hmap : Measure.map Subtype.val μS = μ := map_comap_support_eq_self hμ.hasFullSupport
  let K : Set (↥μ.support × ↥μ.support) := supportClosedBallKernel μ r
  have hK : MeasurableSet K := measurableSet_supportClosedBallKernel hμ.borelSpace hS r
  let Φ : ↥μ.support × ↥μ.support → ℝ≥0∞ :=
    K.indicator (fun p ↦ (μ (Metric.closedBall p.1.1 r))⁻¹ * F p.2.1)
  have hΦ : Measurable Φ := (((measurable_measure_closedBall_on_support hμ r).inv.comp
    measurable_fst).mul (hF_meas.comp (measurable_subtype_coe.comp measurable_snd))).indicator hK
  let G : X → ℝ≥0∞ := fun x ↦
    (μ (Metric.closedBall x r))⁻¹ * ∫⁻ y in Metric.closedBall x r, F y ∂μ
  have hG_on_S : ∀ s : ↥μ.support, G s.1 = ∫⁻ y : ↥μ.support, Φ (s, y) ∂μS := fun s ↦ by
    let Ks : ↥μ.support → ℝ≥0∞ := fun y ↦ K.indicator (fun p ↦ F p.2.1) (s, y)
    have hKs : Measurable Ks := ((hF_meas.comp (measurable_subtype_coe.comp
      measurable_snd)).indicator hK).comp measurable_prodMk_left
    have h0 := congrArg
      (fun ν : Measure X ↦ ∫⁻ x, (Metric.closedBall s.1 r).indicator F x ∂ν) hmap.symm
    have h1 : ∫⁻ y in Metric.closedBall s.1 r, F y ∂μ = ∫⁻ y : ↥μ.support, Ks y ∂μS := by
      rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet, h0,
        lintegral_map (hF_meas.indicator Metric.isClosed_closedBall.measurableSet)
          measurable_subtype_coe]
      refine lintegral_congr fun y ↦ ?_
      by_cases hsy : dist s y ≤ r
      · have hyB : y.1 ∈ Metric.closedBall s.1 r := by
          simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_comm] using hsy
        simp [Ks, K, supportClosedBallKernel, hyB, hsy]
      · have hyB : y.1 ∉ Metric.closedBall s.1 r := by
          simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_comm] using hsy
        simp [Ks, K, supportClosedBallKernel, hyB, hsy]
    dsimp only [G]; rw [h1, ← lintegral_const_mul _ hKs]
    refine lintegral_congr fun y ↦ ?_
    by_cases hKsy : (s, y) ∈ K <;> simp [Ks, Φ, hKsy]
  have hlhs_S : ∫⁻ x, G x ∂μ = ∫⁻ s : ↥μ.support, (∫⁻ y : ↥μ.support, Φ (s, y) ∂μS) ∂μS := by
    classical
    let G' : X → ℝ≥0∞ := fun x ↦ if x ∈ μ.support then G x else 0
    have hG'meas : Measurable G' := measurable_extend_zero_on_support μ
      (by simp_rw [hG_on_S]; exact hΦ.lintegral_prod_right')
    have hGG' : G =ᵐ[μ] G' := by
      filter_upwards [hasFullSupport_iff_ae.mp hμ.hasFullSupport] with x hx; simp [G', hx]
    have h0 := congrArg (fun ν : Measure X ↦ ∫⁻ a, G' a ∂ν) hmap.symm
    rw [lintegral_congr_ae hGG', h0, lintegral_map hG'meas measurable_subtype_coe]
    exact lintegral_congr fun s ↦ by simp [G', s.2, hG_on_S s]
  change ∫⁻ x, G x ∂μ ≤ ENNReal.ofReal E * ∫⁻ y, F y ∂μ
  rw [hlhs_S, lintegral_lintegral_swap (f := fun s y ↦ Φ (s, y)) hΦ.aemeasurable]
  have hinner_le : ∀ y : ↥μ.support,
      ∫⁻ s : ↥μ.support, Φ (s, y) ∂μS ≤ ENNReal.ofReal E * F y.1 := fun y ↦ by
    let Iy : ↥μ.support → ℝ≥0∞ := (Metric.closedBall y r).indicator
      (fun z : ↥μ.support ↦ (μ (Metric.closedBall z.1 r))⁻¹)
    have hIy : Measurable Iy := (measurable_measure_closedBall_on_support hμ r).inv.indicator
      Metric.isClosed_closedBall.measurableSet
    have heq : ∀ s : ↥μ.support, Φ (s, y) = Iy s * F y.1 := fun s ↦ by
      by_cases hsy : dist s y ≤ r
      · have hsB : s ∈ Metric.closedBall y r := hsy
        dsimp [Iy]; rw [indicator_of_mem hsB]; simp [Φ, K, supportClosedBallKernel, hsy]
      · have hsB : s ∉ Metric.closedBall y r := hsy
        dsimp [Iy]; rw [indicator_of_notMem hsB]; simp [Φ, K, supportClosedBallKernel, hsy]
    simp_rw [heq]; rw [lintegral_mul_const _ hIy]; gcongr
    classical
    let H : X → ℝ≥0∞ := (Metric.closedBall y.1 r ∩ μ.support).indicator
      (fun x ↦ if x ∈ μ.support then (μ (Metric.closedBall x r))⁻¹ else 0)
    have hHmeas : Measurable H :=
      (measurable_extend_zero_on_support μ (measurable_measure_closedBall_on_support hμ r).inv)
        |>.indicator
          (Metric.isClosed_closedBall.measurableSet.inter Measure.isClosed_support.measurableSet)
    have h0 := congrArg (fun ν : Measure X ↦ ∫⁻ x, H x ∂ν) hmap.symm
    have hlhs' : ∫⁻ s : ↥μ.support, Iy s ∂μS = ∫⁻ x, H x ∂μ := by
      rw [h0, lintegral_map hHmeas measurable_subtype_coe]
      exact lintegral_congr fun s ↦ by
        by_cases hsB : s ∈ Metric.closedBall y r
        · have hsB' : s.1 ∈ Metric.closedBall y.1 r := hsB
          simp [Iy, H, hsB, hsB', s.2]
        · have hsB' : s.1 ∉ Metric.closedBall y.1 r := hsB
          simp [Iy, H, hsB, hsB', s.2]
    have hae_supp : ∀ᵐ x ∂μ, x ∈ μ.support := hasFullSupport_iff_ae.mp hμ.hasFullSupport
    rw [hlhs', lintegral_indicator
      (Metric.isClosed_closedBall.measurableSet.inter Measure.isClosed_support.measurableSet),
      ← Measure.restrict_restrict Metric.isClosed_closedBall.measurableSet,
      Measure.restrict_eq_self_of_ae_mem hae_supp]
    refine (lintegral_congr_ae ?_).le.trans
      (lintegral_inv_measure_closedBall_le hE hμ.hasFullSupport hr y.1)
    filter_upwards [ae_restrict_of_ae hae_supp] with x hx; simp [hx]
  have hrhs_S : ∫⁻ y : ↥μ.support, F y.1 ∂μS = ∫⁻ y, F y ∂μ := by
    have h0 := congrArg (fun ν : Measure X ↦ ∫⁻ y, F y ∂ν) hmap.symm
    rw [h0, lintegral_map hF_meas measurable_subtype_coe]
  calc
    ∫⁻ y : ↥μ.support, (∫⁻ s : ↥μ.support, Φ (s, y) ∂μS) ∂μS
      ≤ ∫⁻ y : ↥μ.support, ENNReal.ofReal E * F y.1 ∂μS := lintegral_mono hinner_le
    _ = ENNReal.ofReal E * ∫⁻ y : ↥μ.support, F y.1 ∂μS :=
        lintegral_const_mul _ (hF_meas.comp measurable_subtype_coe)
    _ = ENNReal.ofReal E * ∫⁻ y, F y ∂μ := by rw [hrhs_S]

private lemma setAverage_abs_rpow_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : Set X} {f : X → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    |⨍ y in B, f y ∂μ| ^ p.toReal ≤ ⨍ y in B, |f y| ^ p.toReal ∂μ := by
  have hq1 : 1 ≤ p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hptop hp
  have hq0 : p.toReal ≠ 0 := by positivity
  rcases eq_or_ne (μ B) 0 with hB0 | hBne0
  · simp only [setAverage_eq, Measure.real, hB0, ENNReal.toReal_zero, inv_zero, zero_smul,
      abs_zero, Real.zero_rpow hq0, le_rfl]
  · rcases eq_or_ne (μ B) ∞ with hBtop | hBntop
    · simp only [setAverage_eq, Measure.real, hBtop, ENNReal.toReal_top, inv_zero, zero_smul,
        abs_zero, Real.zero_rpow hq0, le_rfl]
    · have _ : Fact (μ B < ∞) := ⟨hBntop.lt_top⟩
      have hfB : IntegrableOn f B μ := (hf.restrict B).integrable hp
      have hpow_int : Integrable (fun y ↦ |f y| ^ p.toReal) μ := by
        simpa [Real.norm_eq_abs] using hf.integrable_norm_rpow (by positivity) hptop
      have hle_abs : |⨍ y in B, f y ∂μ| ≤ ⨍ y in B, |f y| ∂μ := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
        gcongr; simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (f := f) (μ := μ.restrict B)
      exact (Real.rpow_le_rpow (abs_nonneg _) hle_abs (by positivity)).trans
        ((convexOn_rpow hq1).map_set_average_le
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity))
          isClosed_Ici hBne0 hBntop (ae_of_all _ fun _ ↦ abs_nonneg _)
          hfB.norm hpow_int.integrableOn)

private lemma eLpNorm_setAverage_le_engine {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X} (ballFn : X → Set X)
    (haesm : ∀ g : X → ℝ, AEStronglyMeasurable g μ →
      AEStronglyMeasurable (fun x ↦ ⨍ y in ballFn x, g y ∂μ) μ)
    (hl1 : ∀ g : X → ℝ, Integrable g μ → 0 ≤ g →
      ∫⁻ x, ENNReal.ofReal (⨍ y in ballFn x, g y ∂μ) ∂μ ≤
        ENNReal.ofReal E * ∫⁻ y, ENNReal.ofReal (g y) ∂μ)
    (f : X → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (fun x ↦ ⨍ y in ballFn x, f y ∂μ) p μ ≤
      ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm f p μ := by
  by_cases hX : Nonempty X
  · have hE1 : 1 ≤ E := hE.one_le
    rcases eq_or_ne (eLpNorm f p μ) ∞ with hftop | hfntop
    · rw [hftop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
    · have hf : AEStronglyMeasurable f μ := aestronglyMeasurable_of_eLpNorm_ne_top hfntop
      have hmem : MemLp f p μ := hfntop.lt_top
      let q : ℝ := p.toReal
      have hq1 : 1 ≤ q := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hptop hp
      have hqpos : 0 < q := by positivity
      let g : X → ℝ := fun y ↦ |f y| ^ q
      have hg0 : 0 ≤ g := fun _ ↦ by positivity
      have hg_int : Integrable g μ := by
        simpa [g, Real.norm_eq_abs] using hmem.integrable_norm_rpow (by positivity) hptop
      let A : X → ℝ := fun x ↦ ⨍ y in ballFn x, f y ∂μ
      have hA_aesm : AEStronglyMeasurable A μ := haesm f hf
      have hp_eq : 1 * ENNReal.ofReal q = p := by rw [one_mul, ENNReal.ofReal_toReal hptop]
      have hApow : eLpNorm A p μ ^ q = ∫⁻ x, ENNReal.ofReal (|A x| ^ q) ∂μ := by
        have h1 := eLpNorm_norm_rpow (p := 1) A hA_aesm hqpos
        have hA_rpow_aesm : AEStronglyMeasurable (fun x ↦ ‖A x‖ ^ q) μ :=
          (hA_aesm.norm.aemeasurable.pow_const q).aestronglyMeasurable
        rw [hp_eq, eLpNorm_one_eq_lintegral_eNorm hA_rpow_aesm] at h1
        rw [← h1]; refine lintegral_congr fun x ↦ ?_
        rw [Real.eNorm_eq_ofReal (by positivity), Real.norm_eq_abs]
      have hfpow : ∫⁻ y, ENNReal.ofReal (g y) ∂μ = eLpNorm f p μ ^ q := by
        have h1 := eLpNorm_norm_rpow (p := 1) f hf hqpos
        have hf_rpow_aesm : AEStronglyMeasurable (fun y ↦ ‖f y‖ ^ q) μ :=
          (hf.norm.aemeasurable.pow_const q).aestronglyMeasurable
        rw [hp_eq, eLpNorm_one_eq_lintegral_eNorm hf_rpow_aesm] at h1
        rw [← h1]; refine lintegral_congr fun y ↦ ?_
        rw [Real.eNorm_eq_ofReal (by positivity), Real.norm_eq_abs]
      have hbound_q : eLpNorm A p μ ^ q ≤ ENNReal.ofReal E * (eLpNorm f p μ ^ q) := by
        rw [hApow, ← hfpow]
        exact (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
          (setAverage_abs_rpow_le hmem hp hptop)).trans (hl1 g hg_int hg0)
      have hinv_pos : 0 ≤ 1 / q := by positivity
      calc
        eLpNorm A p μ = (eLpNorm A p μ ^ q) ^ (1 / q) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hqpos.ne', ENNReal.rpow_one]
        _ ≤ (ENNReal.ofReal E * (eLpNorm f p μ ^ q)) ^ (1 / q) :=
          ENNReal.rpow_le_rpow hbound_q hinv_pos
        _ = ENNReal.ofReal (E ^ (1 / q)) * eLpNorm f p μ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hinv_pos,
            ← ENNReal.ofReal_rpow_of_nonneg hE.1 hinv_pos,
            ← ENNReal.rpow_mul, mul_one_div_cancel hqpos.ne', ENNReal.rpow_one]
  · have _ : IsEmpty X := not_nonempty_iff.mp hX
    rw [Measure.eq_zero_of_isEmpty μ]; simp

private lemma eLpNormEssSup_setAverage_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (ballFn : X → Set X) (f : X → ℝ) :
    eLpNormEssSup (fun x ↦ ⨍ y in ballFn x, f y ∂μ) μ ≤ eLpNormEssSup f μ := by
  refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
  let B : Set X := ballFn x
  rcases eq_or_ne (μ B) 0 with hB0 | hBne0
  · simp [setAverage_eq, Measure.real, B, hB0]
  · rcases eq_or_ne (μ B) ∞ with hBtop | hBntop
    · simp [setAverage_eq, Measure.real, B, hBtop]
    · rcases eq_or_ne (eLpNormEssSup f μ) ∞ with hMtop | hMntop
      · rw [hMtop]; exact le_top
      · let M : ℝ := (eLpNormEssSup f μ).toReal
        have hae : ∀ᵐ y ∂μ.restrict B, ‖f y‖ ≤ M := by
          filter_upwards [ae_restrict_of_ae (eNorm_ae_le_eLpNormEssSup f μ)] with y hy
          have hto := ENNReal.toReal_mono hMntop hy
          rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
            ← Real.norm_eq_abs] at hto
        have hnorm : ‖⨍ y in B, f y ∂μ‖ ≤ M := by
          have _ : IsFiniteMeasure (μ.restrict B) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact hBntop.lt_top⟩
          rw [setAverage_eq, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
          have hpos : 0 < μ.real B := ENNReal.toReal_pos hBne0 hBntop
          have hint : ‖∫ y in B, f y ∂μ‖ ≤ M * μ.real B := by
            simpa [Measure.real, Measure.restrict_apply_univ] using
              norm_integral_le_of_norm_le_const hae
          calc
            (μ.real B)⁻¹ * ‖∫ y in B, f y ∂μ‖ ≤ (μ.real B)⁻¹ * (M * μ.real B) := by gcongr
            _ = M * ((μ.real B)⁻¹ * μ.real B) := by ac_rfl
            _ = M := by rw [inv_mul_cancel₀ hpos.ne', mul_one]
        rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
        exact (ENNReal.ofReal_le_ofReal hnorm).trans (by rw [ENNReal.ofReal_toReal hMntop])

/-- $L^p$ norm bound for the open-ball averaging operator ($1 \le p < \infty$): on any Borel
metric space with equal-radius Besicovitch constant $E$ and $\tau$-additive measure $\mu$,
$\|A_{r, \mu} f\|_{L^p(\mu)} \le E^{1/p} \|f\|_{L^p(\mu)}$ for all $r > 0$. -/
theorem eLpNorm_openAveragingOp_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X} (hμ : IsTauAdditive μ)
    {r : ℝ} (hr : 0 < r) (f : X → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (openAveragingOp μ f r) p μ ≤ ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm f p μ :=
  eLpNorm_setAverage_le_engine hE (fun x ↦ Metric.ball x r)
    (fun _ hg ↦ aestronglyMeasurable_openAveragingOp hg r)
    (fun _ hg hg0 ↦ lintegral_openAveragingOp_nonneg_le hE hμ hr hg hg0) f hp hptop

/-- $L^\infty$ norm bound for the open-ball averaging operator on any Borel pseudo-metric space:
$\|A_{r, \mu} f\|_{L^\infty(\mu)} \le \|f\|_{L^\infty(\mu)}$. -/
theorem eLpNorm_openAveragingOp_top_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (f : X → ℝ) (r : ℝ) :
    eLpNorm (openAveragingOp μ f r) ∞ μ ≤ eLpNorm f ∞ μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · rw [eLpNorm_exponent_top (aestronglyMeasurable_openAveragingOp hf r), eLpNorm_exponent_top hf]
    exact eLpNormEssSup_setAverage_le μ (fun x ↦ Metric.ball x r) f
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]; exact le_top

/-- Membership in $L^p(\mu)$ ($1 \le p \le \infty$) is preserved by `openAveragingOp` on any Borel
metric space with equal-radius Besicovitch constant $E$ and $\tau$-additive measure $\mu$. -/
theorem memLp_openAveragingOp {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X} (hμ : IsTauAdditive μ)
    {r : ℝ} (hr : 0 < r) {f : X → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) (hp : 1 ≤ p) :
    MemLp (openAveragingOp μ f r) p μ := by
  rw [memLp_iff]
  rcases eq_or_ne p ∞ with rfl | hptop
  · exact (eLpNorm_openAveragingOp_top_le μ f r).trans_lt hf.eLpNorm_lt_top
  · exact (eLpNorm_openAveragingOp_le hE hμ hr f hp hptop).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

private noncomputable def mkSetAverageCLM {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X} (ballFn : X → Set X)
    (hmemLp : ∀ {f : X → ℝ} {p : ℝ≥0∞}, MemLp f p μ → 1 ≤ p →
      MemLp (fun x ↦ ⨍ y in ballFn x, f y ∂μ) p μ)
    (heLp : ∀ (f : X → ℝ) {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ →
      eLpNorm (fun x ↦ ⨍ y in ballFn x, f y ∂μ) p μ ≤
        ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm f p μ)
    (heLp_top : ∀ f : X → ℝ,
      eLpNorm (fun x ↦ ⨍ y in ballFn x, f y ∂μ) ∞ μ ≤ eLpNorm f ∞ μ)
    (hcongr : ∀ {f g : X → ℝ}, f =ᵐ[μ] g →
      (fun x ↦ ⨍ y in ballFn x, f y ∂μ) = fun x ↦ ⨍ y in ballFn x, g y ∂μ)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hmemLp (Lp.memLp f) hp.out).toLp _
      map_add' := fun f g ↦ Lp.ext <| by
        have hfg' : (((hmemLp (Lp.memLp (f + g)) hp.out).toLp _) : X → ℝ) =ᵐ[μ]
            fun x ↦ ⨍ y in ballFn x, (f + g : Lp ℝ p μ) y ∂μ :=
          (hmemLp (Lp.memLp (f + g)) hp.out).coeFn_toLp
        have hf' : (((hmemLp (Lp.memLp f) hp.out).toLp _) : X → ℝ) =ᵐ[μ]
            fun x ↦ ⨍ y in ballFn x, f y ∂μ := (hmemLp (Lp.memLp f) hp.out).coeFn_toLp
        have hg' : (((hmemLp (Lp.memLp g) hp.out).toLp _) : X → ℝ) =ᵐ[μ]
            fun x ↦ ⨍ y in ballFn x, g y ∂μ := (hmemLp (Lp.memLp g) hp.out).coeFn_toLp
        filter_upwards [hfg', Lp.coeFn_add ((hmemLp (Lp.memLp f) hp.out).toLp _)
            ((hmemLp (Lp.memLp g) hp.out).toLp _), hf', hg'] with x hfg hadd hf hg
        rw [hfg, congrFun (hcongr (Lp.coeFn_add f g)) x, hadd, Pi.add_apply, hf, hg]
        let B : Set X := ballFn x
        rcases eq_or_ne (μ B) ∞ with hBtop | hBntop
        · simp [setAverage_eq, Measure.real, B, hBtop]
        · have _ : Fact (μ B < ∞) := ⟨hBntop.lt_top⟩
          have hfB : IntegrableOn f B μ := ((Lp.memLp f).restrict B).integrable hp.out
          have hgB : IntegrableOn g B μ := ((Lp.memLp g).restrict B).integrable hp.out
          simp only [setAverage_eq, smul_eq_mul]; rw [← mul_add, ← integral_add hfB hgB]; rfl
      map_smul' := fun c f ↦ Lp.ext <| by
        have hcf' : (((hmemLp (Lp.memLp (c • f)) hp.out).toLp _) : X → ℝ) =ᵐ[μ]
            fun x ↦ ⨍ y in ballFn x, (c • f : Lp ℝ p μ) y ∂μ :=
          (hmemLp (Lp.memLp (c • f)) hp.out).coeFn_toLp
        have hf' : (((hmemLp (Lp.memLp f) hp.out).toLp _) : X → ℝ) =ᵐ[μ]
            fun x ↦ ⨍ y in ballFn x, f y ∂μ := (hmemLp (Lp.memLp f) hp.out).coeFn_toLp
        filter_upwards [hcf', Lp.coeFn_smul c ((hmemLp (Lp.memLp f) hp.out).toLp _), hf']
          with x hcf hsmul hf
        rw [hcf, congrFun (hcongr (Lp.coeFn_smul c f)) x, RingHom.id_apply, hsmul,
          Pi.smul_apply, hf]
        simp only [setAverage_eq, smul_eq_mul, Pi.smul_apply]
        rw [integral_const_mul]; ring }
    (E ^ (1 / p.toReal)) fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      rcases eq_or_ne p ∞ with rfl | hptop
      · simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, one_mul]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (heLp_top f)
      · have hto := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) (heLp f hp.out hptop)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hE.1 _)] at hto

private lemma norm_mkSetAverageCLM_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X} {ballFn : X → Set X}
    {hmemLp : ∀ {f : X → ℝ} {p : ℝ≥0∞}, MemLp f p μ → 1 ≤ p →
      MemLp (fun x ↦ ⨍ y in ballFn x, f y ∂μ) p μ}
    {heLp : ∀ (f : X → ℝ) {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ →
      eLpNorm (fun x ↦ ⨍ y in ballFn x, f y ∂μ) p μ ≤
        ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm f p μ}
    {heLp_top : ∀ f : X → ℝ,
      eLpNorm (fun x ↦ ⨍ y in ballFn x, f y ∂μ) ∞ μ ≤ eLpNorm f ∞ μ}
    (hcongr : ∀ {f g : X → ℝ}, f =ᵐ[μ] g →
      (fun x ↦ ⨍ y in ballFn x, f y ∂μ) = fun x ↦ ⨍ y in ballFn x, g y ∂μ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖mkSetAverageCLM hE ballFn hmemLp heLp heLp_top hcongr p‖ ≤ E ^ (1 / p.toReal) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg hE.1 _) _

/-- Continuous linear open-ball averaging operator $A_{r, \mu} : L^p(\mu) \to L^p(\mu)$
($1 \le p \le \infty$) on a Borel metric space with equal-radius Besicovitch constant $E$ and
$\tau$-additive measure $\mu$. -/
noncomputable def openAveragingCLM {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X} (hμ : IsTauAdditive μ)
    {r : ℝ} (hr : 0 < r) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  mkSetAverageCLM hE (fun x ↦ Metric.ball x r) (fun hf hp ↦ memLp_openAveragingOp hE hμ hr hf hp)
    (fun f _ hp hptop ↦ eLpNorm_openAveragingOp_le hE hμ hr f hp hptop)
    (fun f ↦ eLpNorm_openAveragingOp_top_le μ f r) (fun hfg ↦ openAveragingOp_congr_ae hfg r) p

/-- Almost-everywhere evaluation of `openAveragingCLM` agrees with `openAveragingOp`. -/
theorem openAveragingCLM_coeFn {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X} (hμ : IsTauAdditive μ)
    {r : ℝ} (hr : 0 < r) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (f : Lp ℝ p μ) :
    (openAveragingCLM hE hμ hr p f : X → ℝ) =ᵐ[μ] openAveragingOp μ f r :=
  (memLp_openAveragingOp hE hμ hr (Lp.memLp f) hp.out).coeFn_toLp

/-- Operator-norm bound $\|A_{r, \mu}\|_{L^p \to L^p} \le E^{1/p}$ for `openAveragingCLM`. -/
theorem norm_openAveragingCLM_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X} (hμ : IsTauAdditive μ)
    {r : ℝ} (hr : 0 < r) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖openAveragingCLM hE hμ hr p‖ ≤ E ^ (1 / p.toReal) :=
  norm_mkSetAverageCLM_le hE (fun hfg ↦ openAveragingOp_congr_ae hfg r) p

/-- Operator-norm bound $\|A_{r, \mu}\|_{L^\infty \to L^\infty} \le 1$ for `openAveragingCLM`. -/
theorem norm_openAveragingCLM_top_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {μ : Measure X} (hμ : IsTauAdditive μ)
    {r : ℝ} (hr : 0 < r) : ‖openAveragingCLM hE hμ hr ∞‖ ≤ 1 := by
  simpa using norm_openAveragingCLM_le hE hμ hr ∞

/-- $L^p$ norm bound for the closed-ball averaging operator ($1 \le p < \infty$) on any metric
measure space $(X, d, \mu)$ with equal-radius Besicovitch constant $E$:
$\|A_{r, \mu} f\|_{L^p(\mu)} \le E^{1/p} \|f\|_{L^p(\mu)}$ for all $r > 0$. -/
theorem eLpNorm_closedAveragingOp_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E : ℝ} (hE : HasEqualRadiusBesicovitch X E)
    {r : ℝ} (hr : 0 < r) (f : X → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (closedAveragingOp μ f r) p μ ≤ ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm f p μ :=
  eLpNorm_setAverage_le_engine hE (fun x ↦ Metric.closedBall x r)
    (fun _ hg ↦ aestronglyMeasurable_closedAveragingOp hμ hg r)
    (fun _ hg hg0 ↦ lintegral_closedAveragingOp_nonneg_le hE hμ hr hg hg0) f hp hptop

/-- $L^\infty$ norm bound for the closed-ball averaging operator on any metric measure space:
$\|A_{r, \mu} f\|_{L^\infty(\mu)} \le \|f\|_{L^\infty(\mu)}$. -/
theorem eLpNorm_closedAveragingOp_top_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) (f : X → ℝ) (r : ℝ) :
    eLpNorm (closedAveragingOp μ f r) ∞ μ ≤ eLpNorm f ∞ μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · rw [eLpNorm_exponent_top (aestronglyMeasurable_closedAveragingOp hμ hf r),
      eLpNorm_exponent_top hf]
    exact eLpNormEssSup_setAverage_le μ (fun x ↦ Metric.closedBall x r) f
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]; exact le_top

/-- Membership in $L^p(\mu)$ ($1 \le p \le \infty$) is preserved by `closedAveragingOp` on any
metric measure space $(X, d, \mu)$ with equal-radius Besicovitch constant $E$. -/
theorem memLp_closedAveragingOp {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E : ℝ} (hE : HasEqualRadiusBesicovitch X E)
    {r : ℝ} (hr : 0 < r) {f : X → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) (hp : 1 ≤ p) :
    MemLp (closedAveragingOp μ f r) p μ := by
  rw [memLp_iff]
  rcases eq_or_ne p ∞ with rfl | hptop
  · exact (eLpNorm_closedAveragingOp_top_le hμ f r).trans_lt hf.eLpNorm_lt_top
  · exact (eLpNorm_closedAveragingOp_le hμ hE hr f hp hptop).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- Continuous linear closed-ball averaging operator $A_{r, \mu} : L^p(\mu) \to L^p(\mu)$
($1 \le p \le \infty$) on a metric measure space with equal-radius Besicovitch constant $E$. -/
noncomputable def closedAveragingCLM {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E : ℝ} (hE : HasEqualRadiusBesicovitch X E)
    {r : ℝ} (hr : 0 < r) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  mkSetAverageCLM hE (fun x ↦ Metric.closedBall x r)
    (fun hf hp ↦ memLp_closedAveragingOp hμ hE hr hf hp)
    (fun f _ hp hptop ↦ eLpNorm_closedAveragingOp_le hμ hE hr f hp hptop)
    (fun f ↦ eLpNorm_closedAveragingOp_top_le hμ f r) (fun hfg ↦ closedAveragingOp_congr_ae hfg r) p

/-- Almost-everywhere evaluation of `closedAveragingCLM` agrees with `closedAveragingOp`. -/
theorem closedAveragingCLM_coeFn {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    (hμ : IsMetricMeasure μ) {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {r : ℝ} (hr : 0 < r)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (f : Lp ℝ p μ) :
    (closedAveragingCLM hμ hE hr p f : X → ℝ) =ᵐ[μ] closedAveragingOp μ f r :=
  (memLp_closedAveragingOp hμ hE hr (Lp.memLp f) hp.out).coeFn_toLp

/-- Operator-norm bound $\|A_{r, \mu}\|_{L^p \to L^p} \le E^{1/p}$ for `closedAveragingCLM`. -/
theorem norm_closedAveragingCLM_le {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    (hμ : IsMetricMeasure μ) {E : ℝ} (hE : HasEqualRadiusBesicovitch X E) {r : ℝ} (hr : 0 < r)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖closedAveragingCLM hμ hE hr p‖ ≤ E ^ (1 / p.toReal) :=
  norm_mkSetAverageCLM_le hE (fun hfg ↦ closedAveragingOp_congr_ae hfg r) p

/-- Operator-norm bound $\|A_{r, \mu}\|_{L^\infty \to L^\infty} \le 1$ for `closedAveragingCLM`. -/
theorem norm_closedAveragingCLM_top_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E : ℝ} (hE : HasEqualRadiusBesicovitch X E)
    {r : ℝ} (hr : 0 < r) : ‖closedAveragingCLM hμ hE hr ∞‖ ≤ 1 := by
  simpa using norm_closedAveragingCLM_le hμ hE hr ∞

end Papers.arxiv_2403_10437
