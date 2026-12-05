module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Dustin G. Mixon, "Compact
   majority-minority districts almost never exist", arXiv:2408.05832,
   https://arxiv.org/abs/2408.05832. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05832.Chernoff
public import Papers.arxiv_2408_05832.Counterexamples

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ConditionalProbability
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Sequence Witnesses and Probabilistic Punctured-Disk Counterexample

Asymptotic sequence non-vacuity witness (`exists_main_result_sequence_witness`) for arbitrary
`α ∈ (0, 1 / 2)` and `β ∈ (0, 1)`, and high-probability smooth punctured-disk counterexample
(`exists_holed_domain_counterexample_main_result`) for Alexeev-Mixon (`arXiv:2408.05832v1`)
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.05832».exists_main_result_sequence_witness`.
* `Papers.«arxiv-2408.05832».exists_holed_domain_counterexample_main_result`.

## Source correspondence

* `main.tex` (`arXiv:2408.05832v1`), Section 1
  (`\label{thm.main result}`, lines 54-64); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_05832

open Bornology Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Pointwise

/-! ### 1. Cardinality and Euclidean Ball Helpers -/

private lemma ncard_fin_lt {n k : ℕ} (hk : k ≤ n) : {i : Fin n | i.1 < k}.ncard = k := by
  have heq : {i : Fin n | i.1 < k} = Set.range (Fin.castLE hk) := by
    ext i; simp only [mem_ofPred_eq, Set.mem_range]
    exact ⟨fun h ↦ ⟨⟨i.1, h⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Set.ncard_range_of_injective (Fin.castLE_injective hk), Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma volume_ball_pos_r2 (c : R2) {r : ℝ} (hr : 0 < r) :
    0 < volume (Metric.ball c r) :=
  pos_iff_ne_zero.2 fun h0 ↦ by
    have hreal : 0 < volume.real (Metric.ball c r) := by
      rw [volume_real_ball c hr.le]; positivity
    simp [measureReal_def, h0] at hreal

private lemma volume_real_closedBall_r2 (c : R2) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall c r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal Real.pi_nonneg, mul_comm]

private lemma hausdorffMeasure_sphere_pos_r2 (c : R2) {r : ℝ} (hr : 0 < r) :
    μH[1] (Metric.sphere c r) = ENNReal.ofReal (2 * Real.pi * r) := by
  rw [← frontier_ball c hr.ne', hausdorffMeasure_frontier_ball c hr]

private noncomputable def toComplexIso : R2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

private lemma countablyRectifiable_sphere_pos_r2 (c : R2) {r : ℝ} (hr : 0 < r) :
    TauCeti.CountablyRectifiable 1 (Metric.sphere c r) := by
  let proj0 : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ u 0
  have hproj : LipschitzWith 1 proj0 := LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [proj0, dist_eq_norm, one_mul] using PiLp.norm_apply_le (u - v) 0
  let g : EuclideanSpace ℝ (Fin 1) → R2 :=
    fun u ↦ toComplexIso.symm (circleMap (toComplexIso c) r (proj0 u))
  have hrange : g '' univ = Metric.sphere c r := by
    rw [image_univ]; ext x; simp only [mem_range, g, proj0]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hx ↦ ?_⟩
    · subst hu; have hm := circleMap_mem_sphere' (toComplexIso c) r (u 0)
      rw [abs_of_nonneg hr.le, Metric.mem_sphere] at hm
      rwa [Metric.mem_sphere, ← toComplexIso.dist_map, toComplexIso.apply_symm_apply]
    · have hx' : toComplexIso x ∈ Metric.sphere (toComplexIso c) |r| := by
        rw [abs_of_nonneg hr.le, Metric.mem_sphere, toComplexIso.dist_map]
        exact Metric.mem_sphere.1 hx
      obtain ⟨θ, hθ⟩ := range_circleMap (toComplexIso c) r ▸ hx'
      exact ⟨WithLp.toLp 2 ![θ], by
        change toComplexIso.symm (circleMap (toComplexIso c) r θ) = x
        rw [hθ, toComplexIso.symm_apply_apply]⟩
  rw [← hrange]
  exact TauCeti.CountablyRectifiable.of_lipschitzOnWith
    (toComplexIso.symm.lipschitzWith.comp
      ((lipschitzWith_circleMap (toComplexIso c) r).comp hproj)).lipschitzOnWith

/-! ### 2. Asymptotic Sequence Non-Vacuity Witness -/

/-- Intended-domain asymptotic sequence witness: for arbitrary real `α ∈ (0, 1 / 2)` and
`β ∈ (0, 1)`, the open disk `S = Metric.ball 0 10` (`polsbyPopper S = 1`) equipped at each
`n : ℕ` with the `n`-fold product uniform probability measure and integer-rounded minority set
of size `⌊α * n⌋₊` satisfies all geometric, distributional, minority-proportion, and
almost-sure district population threshold conditions across all `n`. -/
theorem exists_main_result_sequence_witness {α β : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    ∃ (S : Set R2) (P : ∀ n : ℕ, Measure (Fin n → R2))
      (X : ∀ n : ℕ, Fin n → (Fin n → R2) → R2) (M : ∀ n : ℕ, Set (Fin n)),
      IsBounded S ∧ TauCeti.IsJordanCurve (frontier S) ∧ μH[1] (frontier S) ≠ ∞ ∧
      0 < volume S ∧ polsbyPopper S = 1 ∧ (∀ n : ℕ, IsProbabilityMeasure (P n)) ∧
      (∀ n : ℕ, ProbabilityTheory.iIndepFun (X n) (P n)) ∧
      (∀ (n : ℕ) (i : Fin n), MeasureTheory.pdf.IsUniform (X n i) S (P n)) ∧
      (∀ n : ℕ, |((M n).ncard : ℝ) - α * (n : ℝ)| ≤ 1) ∧
      (∀ n : ℕ, 1 ≤ n → 0 < Real.sqrt (β * (n : ℝ)) ∧
        (P n).real {ω | β * (n : ℝ) < ({i : Fin n | X n i ω ∈ S}.ncard : ℝ)} = 1) := by
  let S : Set R2 := Metric.ball (0 : R2) 10
  have hS_hr : (0 : ℝ) < 10 := by norm_num
  have hS_pos : 0 < volume S := volume_ball_pos_r2 0 hS_hr
  let ν : Measure R2 := ProbabilityTheory.cond volume S
  have hν_prob : IsProbabilityMeasure ν :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hS_pos.ne'
      Metric.isBounded_ball.measure_lt_top.ne
  let P : ∀ n : ℕ, Measure (Fin n → R2) := fun n ↦ Measure.pi (fun _ : Fin n ↦ ν)
  let X : ∀ n : ℕ, Fin n → (Fin n → R2) → R2 := fun _ i ω ↦ ω i
  let M : ∀ n : ℕ, Set (Fin n) := fun n ↦ {i : Fin n | i.1 < ⌊α * (n : ℝ)⌋₊}
  refine ⟨S, P, X, M, Metric.isBounded_ball, isJordanCurve_frontier_ball 0 hS_hr,
    by rw [hausdorffMeasure_frontier_ball 0 hS_hr]; exact ENNReal.ofReal_ne_top,
    hS_pos, polsbyPopper_ball 0 hS_hr, fun _ ↦ inferInstance,
    fun _ ↦ ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id),
    fun n i ↦ (measurePreserving_eval (fun _ : Fin n ↦ ν) i).hasLaw, fun n ↦ ?_, fun n hn ↦ ?_⟩
  · have hαn_nn : 0 ≤ α * (n : ℝ) := mul_nonneg hα.1.le (Nat.cast_nonneg n)
    rw [ncard_fin_lt (Nat.floor_le_of_le (by nlinarith [hα.2, Nat.cast_nonneg (α := ℝ) n])),
      abs_le]
    exact ⟨by linarith [Nat.lt_floor_add_one (α * (n : ℝ))], by linarith [Nat.floor_le hαn_nn]⟩
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine ⟨Real.sqrt_pos.mpr (mul_pos hβ.1 hn_pos), ?_⟩
    let E : Set (Fin n → R2) := {ω | β * (n : ℝ) < ({i : Fin n | X n i ω ∈ S}.ncard : ℝ)}
    have hE_null : NullMeasurableSet E (P n) := by
      simpa only [E, X, Set.mem_univ, true_and, one_smul] using
        nullMeasurableSet_ncard_hit_gt (P := P n) (X := X n) (1 : ℝ) (β * (n : ℝ))
          Metric.isOpen_ball.measurableSet Set.univ
          (fun i _ ↦ (measurable_pi_apply i).aemeasurable)
    have hcompl_sub : Eᶜ ⊆ ⋃ i : Fin n, (fun ω : Fin n → R2 ↦ ω i) ⁻¹' Sᶜ := fun ω hω ↦ by
      by_contra hnot
      have hall : {i : Fin n | X n i ω ∈ S} = Set.univ := by
        ext i; simp only [mem_ofPred_eq, Set.mem_univ, iff_true, X]
        exact not_not.mp fun hi ↦ hnot (Set.mem_iUnion.mpr ⟨i, hi⟩)
      apply hω; change β * (n : ℝ) < ({i : Fin n | X n i ω ∈ S}.ncard : ℝ)
      rw [hall, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; nlinarith [hβ.2]
    have hcompl_zero : P n Eᶜ = 0 := measure_mono_null hcompl_sub <|
      measure_iUnion_null_iff.mpr fun i ↦ by
        rw [(measurePreserving_eval (fun _ : Fin n ↦ ν) i).measure_preimage
          Metric.isOpen_ball.measurableSet.compl.nullMeasurableSet]
        change (ProbabilityTheory.cond volume S) Sᶜ = 0
        rw [ProbabilityTheory.cond_apply Metric.isOpen_ball.measurableSet]; simp [S]
    have hcompl_real : (P n).real Eᶜ = 0 := by
      rw [measureReal_def, hcompl_zero, ENNReal.toReal_zero]
    linarith [probReal_compl_eq_one_sub₀ (μ := P n) hE_null]

/-! ### 3. Punctured-Disk Geometry and Almost-Sure Injectivity -/

private lemma puncturedDisk_properties {R ε : ℝ} (hR_lo : 98 / 10 < R) (hR_hi : R < 99 / 10)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (Q : Finset R2)
    (hQ_sub : ∀ z ∈ Q, Metric.closedBall z ε ⊆ Metric.ball (0 : R2) R)
    (hQ_disj : (Q : Set R2).PairwiseDisjoint (fun z ↦ Metric.closedBall z ε))
    (hQ_eps : (Q.card : ℝ) * ε ≤ 1 / 1000) :
    let D := Metric.ball (0 : R2) R \ ⋃ z ∈ Q, Metric.closedBall z ε
    D ⊆ Metric.ball (0 : R2) 10 ∧ IsOpen D ∧ IsBounded D ∧ IsConnected D ∧
      interior (closure D) = D ∧ TauCeti.CountablyRectifiable 1 (frontier D) ∧
      μH[1] (frontier D) ≠ ∞ ∧ 0 < volume D ∧ 9 / 10 < polsbyPopper D := by
  classical
  intro D; have hR_pos : 0 < R := by linarith
  have hD_conn : IsConnected D :=
    isConnected_ball_sdiff_closedBalls hR_pos hε_pos Q hQ_sub hQ_disj
  let H : Set R2 := ⋃ z ∈ Q, Metric.closedBall z ε
  let F : Set R2 := Metric.closedBall (0 : R2) R \ ⋃ z ∈ Q, Metric.ball z ε
  have hH_closed : IsClosed H :=
    Q.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
  have hD_open : IsOpen D := Metric.isOpen_ball.sdiff hH_closed
  have hD_bdd : IsBounded D := Metric.isBounded_ball.subset sdiff_subset
  have hcl_sub : closure D ⊆ F := closure_minimal
    (fun x hx ↦ ⟨Metric.ball_subset_closedBall hx.1, fun hmem ↦ hx.2 <| Set.mem_iUnion₂.2 <| by
      obtain ⟨z, hzQ, hxz⟩ := Set.mem_iUnion₂.1 hmem
      exact ⟨z, hzQ, Metric.ball_subset_closedBall hxz⟩⟩)
    (Metric.isClosed_closedBall.sdiff (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball))
  have hint_F : interior F ⊆ D := fun x hx ↦ by
    have hx_ball : x ∈ Metric.ball (0 : R2) R := by
      have := interior_mono (sdiff_subset : F ⊆ Metric.closedBall (0 : R2) R) hx
      rwa [interior_closedBall 0 hR_pos.ne'] at this
    refine ⟨hx_ball, fun hmem ↦ ?_⟩; obtain ⟨z, hzQ, hxz⟩ := Set.mem_iUnion₂.1 hmem
    have hsub_compl : F ⊆ (Metric.ball z ε)ᶜ := fun y hy hyb ↦
      hy.2 (Set.mem_iUnion₂.2 ⟨z, hzQ, hyb⟩)
    have hx_compl := interior_mono hsub_compl hx
    rw [interior_compl, closure_ball z hε_pos.ne'] at hx_compl; exact hx_compl hxz
  have hreg : interior (closure D) = D :=
    Subset.antisymm ((interior_mono hcl_sub).trans hint_F)
      (interior_maximal subset_closure hD_open)
  have hfr_sub : frontier D ⊆ Metric.sphere (0 : R2) R ∪ ⋃ z ∈ Q, Metric.sphere z ε :=
    fun x hx ↦ by
      rw [frontier, hD_open.interior_eq] at hx; have hxF : x ∈ F := hcl_sub hx.1
      by_cases hxb : x ∈ Metric.ball (0 : R2) R
      · right; by_contra hnot; apply hx.2; refine ⟨hxb, fun hmem ↦ ?_⟩
        obtain ⟨z, hzQ, hxz⟩ := Set.mem_iUnion₂.1 hmem
        have hnb : x ∉ Metric.ball z ε := fun hb ↦ hxF.2 (Set.mem_iUnion₂.2 ⟨z, hzQ, hb⟩)
        exact hnot (Set.mem_iUnion₂.2 ⟨z, hzQ, Metric.mem_sphere.2
          (le_antisymm (Metric.mem_closedBall.1 hxz) (not_lt.1 (mt Metric.mem_ball.2 hnb)))⟩)
      · exact Or.inl (Metric.mem_sphere.2
          (le_antisymm (Metric.mem_closedBall.1 hxF.1) (not_lt.1 (mt Metric.mem_ball.2 hxb))))
  have hsp_sub : Metric.sphere (0 : R2) R ⊆ frontier D := fun x hx ↦ by
    rw [frontier, hD_open.interior_eq]
    refine ⟨?_, fun hxD ↦ (ne_of_lt (Metric.mem_ball.1 hxD.1)) (Metric.mem_sphere.1 hx)⟩
    have hxHc : x ∈ Hᶜ := fun hxH ↦ by
      obtain ⟨z, hzQ, hxz⟩ := Set.mem_iUnion₂.1 hxH
      exact (ne_of_lt (Metric.mem_ball.1 (hQ_sub z hzQ hxz))) (Metric.mem_sphere.1 hx)
    have hxclB : x ∈ closure (Metric.ball (0 : R2) R) := by
      rw [closure_ball 0 hR_pos.ne']; exact Metric.sphere_subset_closedBall hx
    have hmem := hH_closed.isOpen_compl.inter_closure ⟨hxHc, hxclB⟩
    rwa [Set.inter_comm] at hmem
  have hcr_fr : TauCeti.CountablyRectifiable 1 (frontier D) := by
    refine (TauCeti.CountablyRectifiable.union
      (countablyRectifiable_sphere_pos_r2 0 hR_pos) ?_).mono hfr_sub
    have hcr := TauCeti.CountablyRectifiable.sUnion (k := 1)
      ((Q.finite_toSet.image (fun z ↦ Metric.sphere z ε)).countable)
      (by rintro _ ⟨z, _, rfl⟩; exact countablyRectifiable_sphere_pos_r2 z hε_pos)
    rwa [Set.sUnion_image] at hcr
  have hperim_enn : μH[1] (frontier D) ≤ ENNReal.ofReal (2 * Real.pi * (R + Q.card * ε)) := by
    calc μH[1] (frontier D)
        ≤ μH[1] (Metric.sphere (0 : R2) R) + ∑ z ∈ Q, μH[1] (Metric.sphere z ε) :=
          (measure_mono hfr_sub).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_biUnion_finset_le Q fun z ↦ Metric.sphere z ε)))
      _ = ENNReal.ofReal (2 * Real.pi * R) + Q.card * ENNReal.ofReal (2 * Real.pi * ε) := by
          simp [hausdorffMeasure_sphere_pos_r2 _ hR_pos,
            hausdorffMeasure_sphere_pos_r2 _ hε_pos]
      _ = ENNReal.ofReal (2 * Real.pi * (R + Q.card * ε)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg Q.card),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hfin_fr : μH[1] (frontier D) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hperim_enn
  have hperim_hi : (μH[1] (frontier D)).toReal ≤ 20 * Real.pi := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hperim_enn
    rw [ENNReal.toReal_ofReal (by positivity)] at h1; nlinarith [Real.pi_pos]
  have hperim_pos : 0 < (μH[1] (frontier D)).toReal := by
    have h1 := ENNReal.toReal_mono hfin_fr (measure_mono hsp_sub)
    rw [hausdorffMeasure_sphere_pos_r2 0 hR_pos, ENNReal.toReal_ofReal (by positivity)] at h1
    exact lt_of_lt_of_le (by positivity) h1
  have harea_lo : Real.pi * 96 ≤ volume.real D := by
    have hcov : Metric.ball (0 : R2) R ⊆ D ∪ ⋃ z ∈ Q, Metric.closedBall z ε := fun x hx ↦
      if h : x ∈ ⋃ z ∈ Q, Metric.closedBall z ε then Or.inr h else Or.inl ⟨hx, h⟩
    have hvol_le : volume (Metric.ball (0 : R2) R) ≤
        volume D + ∑ z ∈ Q, volume (Metric.closedBall z ε) :=
      (measure_mono hcov).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl (measure_biUnion_finset_le Q fun z ↦ Metric.closedBall z ε)))
    have hfin_s : ∑ z ∈ Q, volume (Metric.closedBall z ε) ≠ ∞ :=
      ENNReal.sum_ne_top.2 fun _ _ ↦ Metric.isBounded_closedBall.measure_lt_top.ne
    have hto :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD_bdd.measure_lt_top.ne, hfin_s⟩) hvol_le
    rw [ENNReal.toReal_add hD_bdd.measure_lt_top.ne hfin_s,
      ENNReal.toReal_sum fun _ _ ↦ Metric.isBounded_closedBall.measure_lt_top.ne] at hto
    simp only [← measureReal_def, volume_real_ball 0 hR_pos.le,
      volume_real_closedBall_r2 _ hε_pos.le, Finset.sum_const, nsmul_eq_mul] at hto
    have hQε2 : (Q.card : ℝ) * ε ^ 2 ≤ 1 / 1000 :=
      (mul_le_mul hQ_eps hε_le1 hε_pos.le (by norm_num)).trans_eq' (by ring) |>.trans_eq
        (by norm_num)
    nlinarith [Real.pi_pos, sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 98 / 10) hR_pos.le |>.2 hR_lo]
  have hD_vol_pos : 0 < volume D := pos_iff_ne_zero.2 fun h0 ↦ by
    simp only [measureReal_def, h0, ENNReal.toReal_zero] at harea_lo
    linarith [Real.pi_pos]
  have hPP : 9 / 10 < polsbyPopper D := by
    rw [polsbyPopper_def, lt_div_iff₀ (sq_pos_of_pos hperim_pos)]
    nlinarith [sq_pos_of_pos Real.pi_pos,
      sq_le_sq₀ hperim_pos.le (by positivity) |>.2 hperim_hi]
  exact ⟨sdiff_subset.trans (Metric.ball_subset_ball (by linarith)),
    hD_open, hD_bdd, hD_conn, hreg, hcr_fr, hfin_fr, hD_vol_pos, hPP⟩

private lemma measure_not_injective_pi_cond_eq_zero (n : ℕ) {S : Set R2}
    (hS_pos : 0 < volume S) (hS_fin : volume S ≠ ∞) :
    MeasurableSet {ω : Fin n → R2 | ¬ Function.Injective ω} ∧
      (Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.cond volume S))
        {ω : Fin n → R2 | ¬ Function.Injective ω} = 0 := by
  let ν := ProbabilityTheory.cond volume S; let P := Measure.pi (fun _ : Fin n ↦ ν)
  have : IsProbabilityMeasure ν :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hS_pos.ne' hS_fin
  let Δ : Set (R2 × R2) := {p | p.1 = p.2}
  have hΔ : MeasurableSet Δ := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have heq_union : {ω : Fin n → R2 | ¬ Function.Injective ω} =
      ⋃ p : {q : Fin n × Fin n // q.1 ≠ q.2}, {ω : Fin n → R2 | ω p.1.1 = ω p.1.2} := by
    ext ω; simp only [mem_ofPred_eq, Function.Injective, not_forall, Set.mem_iUnion,
      Subtype.exists, Prod.exists]
    exact ⟨fun ⟨i, j, hij_eq, hij_ne⟩ ↦ ⟨i, j, hij_ne, hij_eq⟩,
      fun ⟨i, j, hij_ne, hij_eq⟩ ↦ ⟨i, j, hij_eq, hij_ne⟩⟩
  rw [heq_union]
  refine ⟨MeasurableSet.iUnion fun p ↦ show MeasurableSet
      ((fun ω : Fin n → R2 ↦ (ω p.1.1, ω p.1.2)) ⁻¹' Δ) from
      hΔ.preimage ((measurable_pi_apply p.1.1).prodMk (measurable_pi_apply p.1.2)),
    measure_iUnion_null_iff.2 fun p ↦ ?_⟩
  have h_indep : ProbabilityTheory.iIndepFun (fun k (ω : Fin n → R2) ↦ ω k) P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hmap_k (k : Fin n) : P.map (fun ω : Fin n → R2 ↦ ω k) = ν :=
    (measurePreserving_eval (fun _ : Fin n ↦ ν) k).map_eq
  have hmap_pair : P.map (fun ω : Fin n → R2 ↦ (ω p.1.1, ω p.1.2)) = ν.prod ν := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply p.1.1).aemeasurable (measurable_pi_apply p.1.2).aemeasurable).mp
      (h_indep.indepFun p.2), hmap_k p.1.1, hmap_k p.1.2]
  change P ((fun ω : Fin n → R2 ↦ (ω p.1.1, ω p.1.2)) ⁻¹' Δ) = 0
  rw [← Measure.map_apply ((measurable_pi_apply p.1.1).prodMk (measurable_pi_apply p.1.2)) hΔ,
    hmap_pair, Measure.prod_apply hΔ]
  have hslice (x : R2) : ν (Prod.mk x ⁻¹' Δ) = 0 := by
    rw [show Prod.mk x ⁻¹' Δ = ({x} : Set R2) from by ext y; simp [Δ, eq_comm]]
    exact ProbabilityTheory.cond_absolutelyContinuous (measure_singleton x)
  simp [hslice]

private lemma exists_radius_avoiding_norms {n : ℕ} (ω : Fin n → R2) :
    ∃ R ∈ Ioo (98 / 10 : ℝ) (99 / 10), ∀ k : Fin n, ‖ω k‖ ≠ R := by
  classical
  let cand : Fin (n + 1) → ℝ := fun t ↦ 98 / 10 + ((t.1 : ℝ) + 1) / (20 * ((n : ℝ) + 1))
  have hden_pos : (0 : ℝ) < 20 * ((n : ℝ) + 1) := by positivity
  have hcand_inj : Function.Injective cand := fun t₁ t₂ h ↦ by
    have h1 : ((t₁.1 : ℝ) + 1) / (20 * ((n : ℝ) + 1)) =
        ((t₂.1 : ℝ) + 1) / (20 * ((n : ℝ) + 1)) := by dsimp [cand] at h; linarith
    exact Fin.ext (by exact_mod_cast (by
      linarith [(div_left_inj₀ hden_pos.ne').mp h1] : (t₁.1 : ℝ) = t₂.1))
  have hnot_sub : ¬ Finset.univ.image cand ⊆ Finset.univ.image (fun k : Fin n ↦ ‖ω k‖) :=
    fun hsub ↦ by
      have hc : (Finset.univ.image cand).card = n + 1 := by
        rw [Finset.card_image_of_injective _ hcand_inj, Finset.card_fin]
      have hb := Finset.card_image_le (f := fun k : Fin n ↦ ‖ω k‖) (s := Finset.univ)
      have hle := Finset.card_le_card hsub; rw [Finset.card_fin] at hb; omega
  obtain ⟨R, hRC, hRB⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hRC
  have ht_le : (t.1 : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast t.2
  have hdiv_le : ((t.1 : ℝ) + 1) / (20 * ((n : ℝ) + 1)) ≤ 1 / 20 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
  have hdiv_pos : 0 < ((t.1 : ℝ) + 1) / (20 * ((n : ℝ) + 1)) := by positivity
  exact ⟨cand t, ⟨by dsimp [cand]; linarith, by dsimp [cand]; linarith⟩,
    fun k hk ↦ hRB (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)⟩

private lemma log_sq_div_sqrt_bound {c₀ : ℝ} (hc₀ : 0 < c₀) {m : ℕ}
    (hm : max 1 ⌈Real.exp (3000 * c₀)⌉₊ ≤ m) :
    c₀ * (1 / (1 - 2 * (1 / 3 : ℝ))) *
      (Real.log ((3 * m : ℕ) : ℝ) ^ 2 /
        Real.sqrt ((1 / 6 : ℝ) * ((3 * m : ℕ) : ℝ))) < 9 / 10 := by
  have hm_exp : Real.exp (3000 * c₀) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hm))
  set x : ℝ := ((3 * m : ℕ) : ℝ)
  have hx_eq : x = 3 * (m : ℝ) := by dsimp [x]; push_cast; ring
  have hx_ge_exp : Real.exp (3000 * c₀) ≤ x := by linarith [Real.exp_pos (3000 * c₀)]
  have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx_ge_exp
  have hlog_ge : 3000 * c₀ ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_ge_exp
  set s : ℝ := Real.log x / 8
  have hs_ge : 375 * c₀ ≤ s := by dsimp [s]; linarith
  have hlog_le : Real.log x ≤ 8 * Real.exp s := by
    have : Real.log x = 8 * s := by dsimp [s]; ring
    linarith [Real.add_one_le_exp s]
  have hlog_sq_le : Real.log x ^ 2 ≤ 64 * Real.exp (2 * s) :=
    (pow_le_pow_left₀ (by linarith) hlog_le 2).trans_eq
      (by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf)
  have hsqrt_x : Real.sqrt x = Real.exp (4 * s) := by
    have hx_sq : x = (Real.exp (4 * s)) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_log hx_pos]; congr 1; dsimp [s]; ring
    rw [hx_sq, Real.sqrt_sq (Real.exp_nonneg _)]
  have hexp4_ge : 2 * s * Real.exp (2 * s) ≤ Real.exp (4 * s) := by
    rw [show Real.exp (4 * s) = Real.exp (2 * s) * Real.exp (2 * s) by
      rw [← Real.exp_add]; congr 1; ring]
    exact mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (2 * s)]) (Real.exp_nonneg _)
  have hsqrt_beta_ge : (1 / 3 : ℝ) * Real.sqrt x ≤ Real.sqrt ((1 / 6 : ℝ) * x) :=
    Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt hx_pos.le]; linarith)
  have hden_pos : 0 < Real.sqrt ((1 / 6 : ℝ) * x) := Real.sqrt_pos.mpr (by positivity)
  rw [show c₀ * (1 / (1 - 2 * (1 / 3 : ℝ))) * (Real.log x ^ 2 / Real.sqrt ((1 / 6 : ℝ) * x)) =
      (3 * c₀ * Real.log x ^ 2) / Real.sqrt ((1 / 6 : ℝ) * x) by ring, div_lt_iff₀ hden_pos]
  rw [hsqrt_x] at hsqrt_beta_ge; nlinarith [Real.exp_pos (2 * s)]

/-! ### 4. High-Probability Punctured-Disk Counterexample -/

/-- **High-probability punctured-disk counterexample**: weakening the Jordan-curve boundary
condition on a district `D` to `IsOpen D`, `IsBounded D`, `IsConnected D`,
`interior (closure D) = D`, `TauCeti.CountablyRectifiable 1 (frontier D)`,
`μH[1] (frontier D) ≠ ∞`, and `0 < volume D` allows, for every `c₀ > 0`, on the connected disk
`S = Metric.ball 0 10` (`polsbyPopper S = 1`) with `α = 1 / 3` and `β = 1 / 6`, for all
sufficiently large `n = 3 * m`, a majority-minority punctured-disk district `D ⊆ S` containing at
least `β * n` individuals whose Polsby-Popper score strictly exceeds
`c₀ * (1 / (1 - 2 * α)) * (Real.log n ^ 2 / Real.sqrt (β * n))` with probability at least
`1 - Real.exp (-(3 / 100) * m)`. -/
theorem exists_holed_domain_counterexample_main_result (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ (S : Set R2) (α β : ℝ) (m₀ : ℕ),
      S = Metric.ball (0 : R2) 10 ∧ α = 1 / 3 ∧ β = 1 / 6 ∧ 1 ≤ m₀ ∧
      IsBounded S ∧ TauCeti.IsJordanCurve (frontier S) ∧ μH[1] (frontier S) ≠ ∞ ∧
      0 < volume S ∧ IsConnected S ∧ polsbyPopper S = 1 ∧
      α ∈ Ioo (0 : ℝ) (1 / 2) ∧ β ∈ Ioo (0 : ℝ) 1 ∧
      ∀ m : ℕ, m₀ ≤ m →
        ∃ (n : ℕ) (P : Measure (Fin n → R2))
          (X : Fin n → (Fin n → R2) → R2) (M : Set (Fin n)),
          n = 3 * m ∧ P = Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.cond volume S) ∧
          IsProbabilityMeasure P ∧ ProbabilityTheory.iIndepFun X P ∧
          (∀ i : Fin n, MeasureTheory.pdf.IsUniform (X i) S P) ∧ (M.ncard : ℝ) = α * (n : ℝ) ∧
          1 - Real.exp (-(3 / 100 : ℝ) * (m : ℝ)) ≤
            P.real {ω | ∃ D : Set R2,
              D ⊆ S ∧ IsOpen D ∧ IsBounded D ∧ IsConnected D ∧ interior (closure D) = D ∧
              TauCeti.CountablyRectifiable 1 (frontier D) ∧ μH[1] (frontier D) ≠ ∞ ∧
              0 < volume D ∧ IsMajorityMinority (fun i ↦ X i ω) M D ∧
              β * (n : ℝ) ≤ ({i : Fin n | X i ω ∈ D}.ncard : ℝ) ∧
              c₀ * (1 / (1 - 2 * α)) *
                (Real.log (n : ℝ) ^ 2 / Real.sqrt (β * (n : ℝ))) < polsbyPopper D} := by
  classical
  let S : Set R2 := Metric.ball (0 : R2) 10
  have hS_hr : (0 : ℝ) < 10 := by norm_num
  have hS_pos : 0 < volume S := volume_ball_pos_r2 0 hS_hr
  have hS_fin : volume S ≠ ∞ := Metric.isBounded_ball.measure_lt_top.ne
  have hν_prob : IsProbabilityMeasure (ProbabilityTheory.cond volume S) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hS_pos.ne' hS_fin
  refine ⟨S, 1 / 3, 1 / 6, max 1 ⌈Real.exp (3000 * c₀)⌉₊, rfl, rfl, rfl, le_max_left _ _,
    Metric.isBounded_ball, isJordanCurve_frontier_ball 0 hS_hr,
    by rw [hausdorffMeasure_frontier_ball 0 hS_hr]; exact ENNReal.ofReal_ne_top,
    hS_pos, Metric.isConnected_ball hS_hr, polsbyPopper_ball 0 hS_hr,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  let n : ℕ := 3 * m
  let P : Measure (Fin n → R2) := Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.cond volume S)
  let X : Fin n → (Fin n → R2) → R2 := fun i ω ↦ ω i
  let M : Set (Fin n) := {i : Fin n | i.1 < m}
  have h_indep : ProbabilityTheory.iIndepFun X P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have h_unif : ∀ i : Fin n, MeasureTheory.pdf.IsUniform (X i) S P :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ ProbabilityTheory.cond volume S) i).hasLaw
  have hM_card : M.ncard = m := ncard_fin_lt (by omega)
  refine ⟨n, P, X, M, rfl, rfl, inferInstance, h_indep, h_unif,
    by rw [hM_card]; dsimp [n]; push_cast; ring, ?_⟩
  let A : Set R2 := Metric.ball (0 : R2) 9
  let E_min : Set (Fin n → R2) := {ω | ({i : Fin n | i ∈ M ∧ ω i ∈ A}.ncard : ℝ) <
    (1 - (1 / 3 : ℝ)) * ((81 / 100 : ℝ) * (m : ℝ))}
  have hE_min_null : NullMeasurableSet E_min P := by
    simpa only [E_min, X, one_smul] using nullMeasurableSet_ncard_hit_lt (P := P) (X := X)
      (1 : ℝ) ((1 - (1 / 3 : ℝ)) * ((81 / 100 : ℝ) * (m : ℝ))) Metric.isOpen_ball.measurableSet M
      (fun i _ ↦ (measurable_pi_apply i).aemeasurable)
  have hE_min_prob : P.real E_min ≤ Real.exp (-(3 / 100 : ℝ) * (m : ℝ)) := by
    have hlaw := hasLaw_ncard_hit_binomial (A := A) hS_pos hS_fin zero_lt_one
      Metric.isOpen_ball.measurableSet h_indep h_unif M
    simp only [X, one_smul] at hlaw
    have hSA : S ∩ A = A :=
      inter_eq_self_of_subset_right (Metric.ball_subset_ball (by norm_num))
    have hratio : volume.real (S ∩ A) / (1 ^ 2 * volume.real S) = 81 / 100 := by
      rw [hSA, volume_real_ball 0 (by norm_num : (0 : ℝ) ≤ 9), volume_real_ball 0 hS_hr.le]
      field_simp [Real.pi_ne_zero]; ring
    exact (binomial_chernoff_lower_of_le_mean hlaw (μ_lo := (81 / 100 : ℝ) * (m : ℝ))
      (δ := 1 / 3) (by positivity) (by simp only [hM_card, hratio]; linarith)
      (by norm_num)).trans_eq (by congr 1; ring)
  obtain ⟨hE_inj_meas, hE_inj_zero⟩ := measure_not_injective_pi_cond_eq_zero n hS_pos hS_fin
  let E_bad : Set (Fin n → R2) := E_min ∪ {ω | ¬ Function.Injective ω}
  have hE_bad_prob : P.real E_bad ≤ Real.exp (-(3 / 100 : ℝ) * (m : ℝ)) := by
    have hinj_real : P.real {ω | ¬ Function.Injective ω} = 0 := by
      rw [measureReal_def, show P {ω | ¬ Function.Injective ω} = 0 from hE_inj_zero,
        ENNReal.toReal_zero]
    linarith [measureReal_union_le (μ := P) E_min {ω | ¬ Function.Injective ω}]
  have hcompl_prob : 1 - Real.exp (-(3 / 100 : ℝ) * (m : ℝ)) ≤ P.real E_badᶜ := by
    rw [probReal_compl_eq_one_sub₀ (hE_min_null.union hE_inj_meas.nullMeasurableSet)]; linarith
  refine hcompl_prob.trans (measureReal_mono fun ω hω ↦ ?_)
  have hinj : Function.Injective ω := not_not.mp fun h ↦ hω (Or.inr h)
  have hmin_ge : (27 / 50 : ℝ) * (m : ℝ) ≤ ({i : Fin n | i ∈ M ∧ ω i ∈ A}.ncard : ℝ) := by
    have hge : (1 - (1 / 3 : ℝ)) * ((81 / 100 : ℝ) * (m : ℝ)) ≤
        ({i : Fin n | i ∈ M ∧ ω i ∈ A}.ncard : ℝ) := not_lt.mp fun h ↦ hω (Or.inl h)
    linarith
  obtain ⟨R, ⟨hR_lo, hR_hi⟩, hR_avoid⟩ := exists_radius_avoiding_norms ω
  let k₀ : Fin n := ⟨0, by omega⟩; let k₁ : Fin n := ⟨1, by omega⟩
  let δ_rad : ℝ := Finset.univ.inf' ⟨k₀, Finset.mem_univ k₀⟩ (fun k : Fin n ↦ |‖ω k‖ - R|)
  have hδ_rad_pos : 0 < δ_rad := (Finset.lt_inf'_iff _).2 fun k _ ↦ abs_sub_pos.2 (hR_avoid k)
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hpairs_ne : pairs.Nonempty :=
    ⟨(k₀, k₁), Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [k₀, k₁, Fin.ext_iff]⟩⟩
  let δ_sep : ℝ := pairs.inf' hpairs_ne fun p ↦ dist (ω p.1) (ω p.2)
  have hδ_sep_pos : 0 < δ_sep := (Finset.lt_inf'_iff _).2 fun p hp ↦
    dist_pos.2 (hinj.ne (Finset.mem_filter.1 hp).2)
  let ε : ℝ := min (1 / (1000 * (n : ℝ))) (min (δ_rad / 2) (δ_sep / 3))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hε_ub : ε ≤ 1 / (1000 * (n : ℝ)) := min_le_left _ _
  have hε_le1 : ε ≤ 1 := hε_ub.trans (div_le_one_of_le₀ (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith) (by positivity))
  let Q_hole : Finset R2 :=
    (Finset.univ.filter fun j : Fin n ↦ j ∉ M ∧ ω j ∈ Metric.ball (0 : R2) R).image ω
  have hQ_sub : ∀ z ∈ Q_hole, Metric.closedBall z ε ⊆ Metric.ball (0 : R2) R := by
    intro z hz w hw; obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.1 hz
    have hj_lt : ‖ω j‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using (Finset.mem_filter.1 hj_mem).2.2
    have hd_le : δ_rad ≤ R - ‖ω j‖ := by
      have h1 : δ_rad ≤ |‖ω j‖ - R| := Finset.inf'_le _ (Finset.mem_univ j)
      rwa [abs_of_neg (by linarith), neg_sub] at h1
    have hε_rad : ε ≤ δ_rad / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have htri : ‖w‖ ≤ dist w (ω j) + ‖ω j‖ := by
      simpa [dist_eq_norm] using norm_add_le (w - ω j) (ω j)
    rw [Metric.mem_ball, dist_zero_right]; linarith [Metric.mem_closedBall.1 hw]
  have hQ_disj : (Q_hole : Set R2).PairwiseDisjoint (fun z ↦ Metric.closedBall z ε) := by
    intro z₁ hz₁ z₂ hz₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hz₁ hz₂
    obtain ⟨j₁, _, rfl⟩ := hz₁
    obtain ⟨j₂, _, rfl⟩ := hz₂
    have hjne : j₁ ≠ j₂ := fun heq ↦ hne (congrArg ω heq)
    have hsep_le : δ_sep ≤ dist (ω j₁) (ω j₂) :=
      Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ (j₁, j₂), hjne⟩)
    have hε_sep : ε ≤ δ_sep / 3 := (min_le_right _ _).trans (min_le_right _ _)
    refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
    have h1 : dist (ω j₁) x ≤ ε := by rw [dist_comm]; exact Metric.mem_closedBall.1 hx₁
    have h2 : dist x (ω j₂) ≤ ε := Metric.mem_closedBall.1 hx₂
    have htri := dist_triangle (ω j₁) x (ω j₂)
    linarith
  have hQ_eps : (Q_hole.card : ℝ) * ε ≤ 1 / 1000 := by
    have hcard_le : (Q_hole.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp)))
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    calc (Q_hole.card : ℝ) * ε ≤ (n : ℝ) * (1 / (1000 * (n : ℝ))) :=
          mul_le_mul hcard_le hε_ub hε_pos.le hn_pos.le
      _ = 1 / 1000 := by field_simp [hn_pos.ne']
  let D : Set R2 := Metric.ball (0 : R2) R \ ⋃ z ∈ Q_hole, Metric.closedBall z ε
  obtain ⟨hDS, hD_open, hD_bdd, hD_conn, hD_reg, hD_cr, hD_fin, hD_vol_pos, hPP_gt⟩ :=
    puncturedDisk_properties hR_lo hR_hi hε_pos hε_le1 Q_hole hQ_sub hQ_disj hQ_eps
  have hmaj_empty : {i : Fin n | i ∉ M ∧ X i ω ∈ D} = ∅ := by
    ext i; simp only [mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, X]
    exact fun hnotM hiD ↦ hiD.2 (Set.mem_iUnion₂.2 ⟨ω i,
      Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hnotM, hiD.1⟩, rfl⟩,
      Metric.mem_closedBall_self hε_pos.le⟩)
  have hmin_sub : {i : Fin n | i ∈ M ∧ ω i ∈ A} ⊆ {i : Fin n | i ∈ M ∧ X i ω ∈ D} := by
    intro i ⟨hiM, hiA⟩; refine ⟨hiM, Metric.ball_subset_ball (by linarith) hiA, fun hmem ↦ ?_⟩
    obtain ⟨z, hzQ, hdist⟩ := Set.mem_iUnion₂.1 hmem
    obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.1 hzQ
    have hij : i ≠ j := fun heq ↦ (Finset.mem_filter.1 hj_mem).2.1 (heq ▸ hiM)
    have hsep_le : δ_sep ≤ dist (ω i) (ω j) :=
      Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), hij⟩)
    have hε_sep : ε ≤ δ_sep / 3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [Metric.mem_closedBall.1 hdist]
  have hmin_D_real : (27 / 50 : ℝ) * (m : ℝ) ≤ ({i : Fin n | i ∈ M ∧ X i ω ∈ D}.ncard : ℝ) :=
    hmin_ge.trans (by exact_mod_cast Set.ncard_le_ncard hmin_sub (Set.toFinite _))
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmin_D_pos : 0 < {i : Fin n | i ∈ M ∧ X i ω ∈ D}.ncard :=
    (Nat.cast_pos (α := ℝ)).mp (by linarith)
  have htot_D_real : (1 / 6 : ℝ) * (n : ℝ) ≤ ({i : Fin n | X i ω ∈ D}.ncard : ℝ) := by
    have hsub_tot : {i : Fin n | i ∈ M ∧ X i ω ∈ D} ⊆ {i : Fin n | X i ω ∈ D} := fun _ h ↦ h.2
    have htot_ge : ({i : Fin n | i ∈ M ∧ X i ω ∈ D}.ncard : ℝ) ≤
        ({i : Fin n | X i ω ∈ D}.ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub_tot (Set.toFinite _)
    have hn_cast : (n : ℝ) = 3 * (m : ℝ) := by dsimp [n]; push_cast; ring
    linarith
  refine ⟨D, hDS, hD_open, hD_bdd, hD_conn, hD_reg, hD_cr, hD_fin, hD_vol_pos, ?_, htot_D_real,
    (log_sq_div_sqrt_bound hc₀ hm).trans hPP_gt⟩
  rw [isMajorityMinority_iff, hmaj_empty, Set.ncard_empty]; exact hmin_D_pos

end Papers.arxiv_2408_05832
