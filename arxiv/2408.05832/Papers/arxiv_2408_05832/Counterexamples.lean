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

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2408_05832.GridGeometry
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.ConditionalProbability
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.AreaFormula.Circle

/-!
# Euclidean Ball Witnesses and Holed-Domain Counterexample

Concrete Euclidean ball computations, intended-domain joint non-vacuity witnesses, and the smooth
holed-domain counterexample for Alexeev-Mixon (`arXiv:2408.05832v1`) under standard Lean axioms:

* Euclidean disks `Metric.ball c r` in `R2` (`0 < r`) have Jordan curve frontier `Metric.sphere c r`
  of length `2πr`, Lebesgue area `πr^2`, and maximal Polsby-Popper score `polsbyPopper = 1`.
* Intended-domain joint satisfiability witnesses `exists_model_free_witness` (at subdivision `k = 2`
  with circular Jordan state and district) and `exists_main_result_witness` (on the product uniform
  probability space over `Metric.ball 0 10`).
* Smooth punctured-disk counterexample `exists_holed_domain_counterexample_model_free`: weakening
  the Jordan-curve boundary hypothesis on a district `D` to `IsOpen D`, `IsBounded D`,
  `IsConnected D`, `interior (closure D) = D`, `TauCeti.CountablyRectifiable 1 (frontier D)`,
  `μH[1] (frontier D) ≠ ∞`, and `0 < volume D` allows a majority-minority district `D` obtained by
  excising finitely many tiny closed disks around majority voters from a large open disk,
  achieving `polsbyPopper D` close to `1` while violating the model-free Polsby-Popper upper
  bound (on a connected state `S` with nonempty inner precincts and an injective population in `S`).

## Main declarations

* `Papers.«arxiv-2408.05832».isJordanCurve_frontier_ball`,
  `Papers.«arxiv-2408.05832».hausdorffMeasure_frontier_ball`,
  `Papers.«arxiv-2408.05832».volume_real_ball`,
  `Papers.«arxiv-2408.05832».polsbyPopper_ball`.
* `Papers.«arxiv-2408.05832».exists_model_free_witness`,
  `Papers.«arxiv-2408.05832».exists_main_result_witness`.
* `Papers.«arxiv-2408.05832».exists_holed_domain_counterexample_model_free`.

## Source correspondence

* `main.tex` (`arXiv:2408.05832v1`):
  - Section 1 (`\mathrm{PP}(D)` on disks, lines 41-49; `\label{thm.main result}`, lines 54-64):
    `polsbyPopper_ball`, `exists_main_result_witness`.
  - Section 2 (`\label{thm.model free}`, lines 91-106):
    `exists_model_free_witness`, `exists_holed_domain_counterexample_model_free`.

See `README.md#formalization-notes` for the Jordan-curve boundary note backed by
`exists_holed_domain_counterexample_model_free`.
-/

public section

namespace Papers.arxiv_2408_05832

open Bornology Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Pointwise

/-! ### 1. Concrete Euclidean Ball Carrier Lemmas -/

private noncomputable def toComplexEquiv : R2 ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private lemma toComplexEquiv_image_sphere (c : R2) (r : ℝ) :
    toComplexEquiv '' Metric.sphere c r = Metric.sphere (toComplexEquiv c) r := by
  ext z
  simp only [Set.mem_image, Metric.mem_sphere]
  refine ⟨fun ⟨x, hx, hxz⟩ ↦ by rwa [← hxz, toComplexEquiv.dist_map], fun hz ↦ ?_⟩
  refine ⟨toComplexEquiv.symm z, ?_, toComplexEquiv.apply_symm_apply z⟩
  rwa [← toComplexEquiv.dist_map, toComplexEquiv.apply_symm_apply]

private lemma hausdorffMeasure_sphere_r2 (c : R2) (r : ℝ) :
    μH[1] (Metric.sphere c r) = ENNReal.ofReal (2 * Real.pi * r) := by
  rw [← toComplexEquiv.isometry.hausdorffMeasure_image (Or.inl zero_le_one) _,
    toComplexEquiv_image_sphere, ← Measure.euclideanHausdorffMeasure_one,
    Complex.euclideanHausdorffMeasure_sphere]

private lemma countablyRectifiable_sphere_r2 (c : R2) (r : ℝ) :
    TauCeti.CountablyRectifiable 1 (Metric.sphere c r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Metric.sphere_eq_empty_of_neg hr]
    exact TauCeti.CountablyRectifiable.empty
  · let proj0 : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ u 0
    have hproj : LipschitzWith 1 proj0 := LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [proj0, dist_eq_norm, one_mul] using PiLp.norm_apply_le (u - v) 0
    let g : EuclideanSpace ℝ (Fin 1) → R2 :=
      fun u ↦ toComplexEquiv.symm (circleMap (toComplexEquiv c) r (proj0 u))
    have hg_lip : LipschitzWith (1 * (Real.nnabs r * 1)) g :=
      toComplexEquiv.symm.lipschitzWith.comp
        ((lipschitzWith_circleMap (toComplexEquiv c) r).comp hproj)
    have hrange : g '' univ = Metric.sphere c r := by
      rw [image_univ]
      ext x
      simp only [mem_range, g, proj0]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨u, rfl⟩
        have hm := circleMap_mem_sphere' (toComplexEquiv c) r (u 0)
        rw [abs_of_nonneg hr, Metric.mem_sphere] at hm
        rwa [Metric.mem_sphere, ← toComplexEquiv.dist_map, toComplexEquiv.apply_symm_apply]
      · have hx' : toComplexEquiv x ∈ Metric.sphere (toComplexEquiv c) |r| := by
          rw [abs_of_nonneg hr, ← toComplexEquiv_image_sphere]; exact ⟨x, hx, rfl⟩
        rw [← range_circleMap] at hx'
        obtain ⟨θ, hθ⟩ := hx'
        exact ⟨WithLp.toLp 2 ![θ], by
          change toComplexEquiv.symm (circleMap (toComplexEquiv c) r θ) = x
          rw [hθ, toComplexEquiv.symm_apply_apply]⟩
    rw [← hrange]
    exact TauCeti.CountablyRectifiable.of_lipschitzOnWith hg_lip.lipschitzOnWith

/-- For `0 < r`, the frontier of `Metric.ball c r` in `R2` is a Jordan curve. -/
theorem isJordanCurve_frontier_ball (c : R2) {r : ℝ} (hr : 0 < r) :
    TauCeti.IsJordanCurve (frontier (Metric.ball c r)) := by
  rw [frontier_ball c hr.ne',
    ← TauCeti.isJordanCurve_image_homeomorph_iff toComplexEquiv.toHomeomorph]
  change TauCeti.IsJordanCurve (toComplexEquiv '' Metric.sphere c r)
  rw [toComplexEquiv_image_sphere]
  exact TauCeti.isJordanCurve_sphere (toComplexEquiv c) hr

/-- For `0 < r`, the 1-dimensional Hausdorff measure of `frontier (Metric.ball c r)` in `R2` is
`2 * π * r`. -/
theorem hausdorffMeasure_frontier_ball (c : R2) {r : ℝ} (hr : 0 < r) :
    μH[1] (frontier (Metric.ball c r)) = ENNReal.ofReal (2 * Real.pi * r) := by
  rw [frontier_ball c hr.ne', hausdorffMeasure_sphere_r2]

/-- For `0 ≤ r`, the 2-dimensional Lebesgue area of `Metric.ball c r` in `R2` is `π * r ^ 2`. -/
theorem volume_real_ball (c : R2) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball c r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_nonneg, mul_comm]

private lemma volume_real_closedBall (c : R2) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall c r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_nonneg, mul_comm]

/-- Every open Euclidean disk `Metric.ball c r` (`0 < r`) in `R2` achieves Polsby-Popper score
`1`. -/
theorem polsbyPopper_ball (c : R2) {r : ℝ} (hr : 0 < r) :
    polsbyPopper (Metric.ball c r) = 1 := by
  rw [polsbyPopper_def, volume_real_ball c hr.le, hausdorffMeasure_frontier_ball c hr,
    ENNReal.toReal_ofReal (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr' : r ≠ 0 := hr.ne'
  field_simp
  ring

/-! ### 2. Planar Coordinate Helpers and Non-Vacuity Witnesses -/

private noncomputable def pt (x y : ℝ) : R2 := WithLp.toLp 2 ![x, y]

@[simp] private lemma pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] private lemma pt_one (x y : ℝ) : pt x y 1 = y := rfl

private lemma norm_sq_r2 (v : R2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma dist_sq_r2 (u v : R2) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_r2]; rfl

private lemma mem_ball_zero_iff_sq {r : ℝ} (hr : 0 ≤ r) (v : R2) :
    v ∈ Metric.ball (0 : R2) r ↔ v 0 ^ 2 + v 1 ^ 2 < r ^ 2 := by
  rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg v) hr, norm_sq_r2]

private lemma volume_ball_pos (c : R2) {r : ℝ} (hr : 0 < r) : 0 < volume (Metric.ball c r) := by
  have hreal : 0 < volume.real (Metric.ball c r) := by rw [volume_real_ball c hr.le]; positivity
  exact pos_iff_ne_zero.2 fun h0 ↦ by simp [measureReal_def, h0] at hreal

private def witnessNum20 (i : Fin 28) : ℤ × ℤ :=
  let q := (![(1, 1), (-1, 1), (1, -1), (-1, -1)] : Fin 4 → ℤ × ℤ) ⟨i.1 / 7, by omega⟩
  let r := (![(5, 5), (12, 5), (5, 12), (15, 15), (16, 16), (19, 5), (5, 19)] :
    Fin 7 → ℤ × ℤ) ⟨i.1 % 7, by omega⟩
  (q.1 * r.1, q.2 * r.2)

private noncomputable def witnessLoc28 (i : Fin 28) : R2 :=
  pt (((witnessNum20 i).1 : ℝ) / 20) (((witnessNum20 i).2 : ℝ) / 20)

private def witnessMinority28 : Set (Fin 28) := {i : Fin 28 | i.1 % 7 < 3}

private def inScaledBox (s : ℤ) (p v : ℤ × ℤ) : Prop :=
  (s * p.1 ≤ v.1 ∧ v.1 < s * (p.1 + 1)) ∧ (s * p.2 ≤ v.2 ∧ v.2 < s * (p.2 + 1))

private instance (s : ℤ) (p v : ℤ × ℤ) : Decidable (inScaledBox s p v) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∧ (_ ∧ _)))

private lemma witnessLoc28_mem_ball_div20_iff (i : Fin 28) (m : ℤ) (hm : 0 ≤ m) :
    witnessLoc28 i ∈ Metric.ball (0 : R2) ((m : ℝ) / 20) ↔
      (witnessNum20 i).1 ^ 2 + (witnessNum20 i).2 ^ 2 < m ^ 2 := by
  rw [mem_ball_zero_iff_sq (by positivity)]
  simp only [witnessLoc28, pt_zero, pt_one]
  refine ⟨fun h ↦ by exact_mod_cast (by linarith :
      ((witnessNum20 i).1 : ℝ) ^ 2 + ((witnessNum20 i).2 : ℝ) ^ 2 < (m : ℝ) ^ 2), fun h ↦ ?_⟩
  have hr : ((witnessNum20 i).1 : ℝ) ^ 2 + ((witnessNum20 i).2 : ℝ) ^ 2 < (m : ℝ) ^ 2 := by
    exact_mod_cast h
  linarith

private lemma witnessLoc28_mem_unitPrecinct_iff (i : Fin 28) (p : ℤ × ℤ) :
    witnessLoc28 i ∈ unitPrecinct p ↔ inScaledBox 20 p (witnessNum20 i) := by
  rw [mem_unitPrecinct_iff, inScaledBox]
  simp only [witnessLoc28, pt_zero, pt_one]
  have h1 (z a : ℤ) : ((z : ℝ) ≤ (a : ℝ) / 20 ∧ (a : ℝ) / 20 < (z : ℝ) + 1) ↔
      (20 * z ≤ a ∧ a < 20 * (z + 1)) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast (by linarith : (20 : ℝ) * z ≤ a),
        by exact_mod_cast (by linarith : (a : ℝ) < 20 * (z + 1))⟩,
     fun ⟨h1, h2⟩ ↦ ⟨by linarith [show (20 : ℝ) * z ≤ a by exact_mod_cast h1],
        by linarith [show (a : ℝ) < 20 * (z + 1) by exact_mod_cast h2]⟩⟩
  exact and_congr (h1 p.1 _) (h1 p.2 _)

private lemma witnessLoc28_mem_censusBlock_two_iff (i : Fin 28) (q : ℤ × ℤ) :
    witnessLoc28 i ∈ censusBlock 2 q ↔ inScaledBox 10 q (witnessNum20 i) := by
  rw [mem_censusBlock_iff, inScaledBox]
  simp only [witnessLoc28, pt_zero, pt_one, Nat.cast_ofNat]
  have h1 (z a : ℤ) : ((z : ℝ) / 2 ≤ (a : ℝ) / 20 ∧ (a : ℝ) / 20 < ((z : ℝ) + 1) / 2) ↔
      (10 * z ≤ a ∧ a < 10 * (z + 1)) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast (by linarith : (10 : ℝ) * z ≤ a),
        by exact_mod_cast (by linarith : (a : ℝ) < 10 * (z + 1))⟩,
     fun ⟨h1, h2⟩ ↦ ⟨by linarith [show (10 : ℝ) * z ≤ a by exact_mod_cast h1],
        by linarith [show (a : ℝ) < 10 * (z + 1) by exact_mod_cast h2]⟩⟩
  exact and_congr (h1 q.1 _) (h1 q.2 _)

private lemma ncard_fin28_filter {P Q : Fin 28 → Prop} [DecidablePred Q] (h : ∀ i, P i ↔ Q i) :
    {i : Fin 28 | P i}.ncard = ((Finset.univ : Finset (Fin 28)).filter Q).card := by
  have heq : {i : Fin 28 | P i} = ↑((Finset.univ : Finset (Fin 28)).filter Q) := by
    ext i; simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      h i]
  rw [heq, Set.ncard_coe_finset]

private lemma inner_precincts_ball_nineteen_tenths (p : ℤ × ℤ)
    (hp : unitPrecinctInterior p ⊆ Metric.ball (0 : R2) (19 / 10)) :
    p ∈ Finset.Icc (-1 : ℤ) 0 ×ˢ Finset.Icc (-1 : ℤ) 0 := by
  have hside (z w : ℤ) (h : ∀ δ ∈ Ioo (0 : ℝ) 1,
      ((z : ℝ) + δ) ^ 2 + ((w : ℝ) + 1 / 2) ^ 2 < (19 / 10) ^ 2) : -1 ≤ z ∧ z ≤ 0 := by
    refine ⟨?_, ?_⟩ <;> by_contra hc
    · have hz : (z : ℝ) ≤ -2 := by exact_mod_cast (by omega : z ≤ -2)
      nlinarith [h (1 / 20) ⟨by norm_num, by norm_num⟩, sq_nonneg ((w : ℝ) + 1 / 2)]
    · have hz : (1 : ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
      nlinarith [h (19 / 20) ⟨by norm_num, by norm_num⟩, sq_nonneg ((w : ℝ) + 1 / 2)]
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨hside p.1 p.2 fun δ hδ ↦ ?_, hside p.2 p.1 fun δ hδ ↦ ?_⟩
  · have hm : pt ((p.1 : ℝ) + δ) ((p.2 : ℝ) + 1 / 2) ∈ unitPrecinctInterior p := by
      rw [mem_unitPrecinctInterior_iff]; simp only [pt_zero, pt_one]
      exact ⟨⟨by linarith [hδ.1], by linarith [hδ.2]⟩, ⟨by norm_num, by norm_num⟩⟩
    simpa using (mem_ball_zero_iff_sq (by norm_num) _).1 (hp hm)
  · have hm : pt ((p.1 : ℝ) + 1 / 2) ((p.2 : ℝ) + δ) ∈ unitPrecinctInterior p := by
      rw [mem_unitPrecinctInterior_iff]; simp only [pt_zero, pt_one]
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [hδ.1], by linarith [hδ.2]⟩⟩
    have hb := (mem_ball_zero_iff_sq (by norm_num) _).1 (hp hm)
    simp only [pt_zero, pt_one] at hb; linarith

/-- Concrete Euclidean joint non-vacuity witness at subdivision `k = 2`: there exist a circular
Jordan state `S` with nonempty inner precincts, a circular majority-minority district `D ⊆ S`, and
an injective 28-individual population in `S` simultaneously satisfying all precinct, inner-precinct,
census-block, and minimum-population hypotheses. -/
theorem exists_model_free_witness :
    ∃ (k : ℕ) (a b c : ℝ) (S D : Set R2) (N : ℕ) (loc : Fin N → R2) (M : Set (Fin N)),
      k = 2 ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      IsBounded S ∧ TauCeti.IsJordanCurve (frontier S) ∧ μH[1] (frontier S) ≠ ∞ ∧
      0 < volume S ∧ {p : ℤ × ℤ | unitPrecinctInterior p ⊆ S}.Nonempty ∧
      Function.Injective loc ∧ (∀ i : Fin N, loc i ∈ S) ∧
      (∀ p : ℤ × ℤ, ({i : Fin N | i ∈ M ∧ loc i ∈ unitPrecinct p}.ncard : ℝ) ≤ a) ∧
      (∀ p : ℤ × ℤ, unitPrecinctInterior p ⊆ S →
        ({i : Fin N | i ∈ M ∧ loc i ∈ unitPrecinct p}.ncard : ℝ) + b ≤
          ({i : Fin N | i ∉ M ∧ loc i ∈ unitPrecinct p}.ncard : ℝ)) ∧
      (∀ q : ℤ × ℤ, ({i : Fin N | loc i ∈ censusBlock k q}.ncard : ℝ) ≤ c) ∧
      D ⊆ S ∧ IsOpen D ∧ IsBounded D ∧
      TauCeti.IsJordanCurve (frontier D) ∧ μH[1] (frontier D) ≠ ∞ ∧ 0 < volume D ∧
      IsMajorityMinority loc M D ∧
      4 * c < ({i : Fin N | loc i ∈ D}.ncard : ℝ) := by
  let S : Set R2 := Metric.ball (0 : R2) (19 / 10)
  let D : Set R2 := Metric.ball (0 : R2) (9 / 10)
  have hS_hr : (0 : ℝ) < 19 / 10 := by norm_num
  have hD_hr : (0 : ℝ) < 9 / 10 := by norm_num
  have hS_eq : S = Metric.ball (0 : R2) ((38 : ℤ) / 20) := by dsimp [S]; congr 1; norm_num
  have hD_eq : D = Metric.ball (0 : R2) ((18 : ℤ) / 20) := by dsimp [D]; congr 1; norm_num
  have hnum_range : ∀ i : Fin 28, -20 ≤ (witnessNum20 i).1 ∧ (witnessNum20 i).1 < 20 ∧
      -20 ≤ (witnessNum20 i).2 ∧ (witnessNum20 i).2 < 20 := by decide
  refine ⟨2, 3, 1, 2, S, D, 28, witnessLoc28, witnessMinority28, rfl,
    by norm_num, by norm_num, by norm_num,
    Metric.isBounded_ball, isJordanCurve_frontier_ball 0 hS_hr,
    by rw [hausdorffMeasure_frontier_ball 0 hS_hr]; exact ENNReal.ofReal_ne_top,
    volume_ball_pos 0 hS_hr, ?_, ?_, ?_, ?_, ?_, ?_,
    Metric.ball_subset_ball (by norm_num), Metric.isOpen_ball, Metric.isBounded_ball,
    isJordanCurve_frontier_ball 0 hD_hr,
    by rw [hausdorffMeasure_frontier_ball 0 hD_hr]; exact ENNReal.ofReal_ne_top,
    volume_ball_pos 0 hD_hr, ?_, ?_⟩
  · refine ⟨(0, 0), fun x hx ↦ ?_⟩
    rw [mem_unitPrecinctInterior_iff] at hx; simp only [Int.cast_zero, zero_add] at hx
    rw [mem_ball_zero_iff_sq hS_hr.le]; nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  · have hinj_num : Function.Injective witnessNum20 := by decide
    intro i₁ i₂ heq
    have h0 := congrArg (fun v : R2 ↦ v 0) heq
    have h1 := congrArg (fun v : R2 ↦ v 1) heq
    simp only [witnessLoc28, pt_zero, pt_one] at h0 h1
    apply hinj_num
    ext
    · exact_mod_cast (by linarith : ((witnessNum20 i₁).1 : ℝ) = (witnessNum20 i₂).1)
    · exact_mod_cast (by linarith : ((witnessNum20 i₁).2 : ℝ) = (witnessNum20 i₂).2)
  · have hmem_int : ∀ i : Fin 28,
        (witnessNum20 i).1 ^ 2 + (witnessNum20 i).2 ^ 2 < (38 : ℤ) ^ 2 := by decide
    exact fun i ↦ by rw [hS_eq, witnessLoc28_mem_ball_div20_iff i 38 (by omega)]; exact hmem_int i
  · have hmin_box : ∀ p ∈ Finset.Icc (-1 : ℤ) 0 ×ˢ Finset.Icc (-1 : ℤ) 0,
        ((Finset.univ : Finset (Fin 28)).filter fun i ↦
          i.1 % 7 < 3 ∧ inScaledBox 20 p (witnessNum20 i)).card ≤ 3 := by decide
    intro p
    rw [ncard_fin28_filter (P := fun i ↦ i ∈ witnessMinority28 ∧ witnessLoc28 i ∈ unitPrecinct p)
      (Q := fun i ↦ i.1 % 7 < 3 ∧ inScaledBox 20 p (witnessNum20 i))
      fun i ↦ and_congr Iff.rfl (witnessLoc28_mem_unitPrecinct_iff i p)]
    by_cases hp : p ∈ Finset.Icc (-1 : ℤ) 0 ×ˢ Finset.Icc (-1 : ℤ) 0
    · exact_mod_cast hmin_box p hp
    · have hempty : ((Finset.univ : Finset (Fin 28)).filter fun i ↦
          i.1 % 7 < 3 ∧ inScaledBox 20 p (witnessNum20 i)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro i _ ⟨_, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩; have hr := hnum_range i
        exact hp (Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩,
          Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩)
      rw [hempty, Finset.card_empty]; norm_num
  · have hinner_counts : ∀ p ∈ Finset.Icc (-1 : ℤ) 0 ×ˢ Finset.Icc (-1 : ℤ) 0,
        ((Finset.univ : Finset (Fin 28)).filter fun i ↦
          i.1 % 7 < 3 ∧ inScaledBox 20 p (witnessNum20 i)).card = 3 ∧
        ((Finset.univ : Finset (Fin 28)).filter fun i ↦
          ¬ (i.1 % 7 < 3) ∧ inScaledBox 20 p (witnessNum20 i)).card = 4 := by decide
    intro p hp
    obtain ⟨hc1, hc2⟩ := hinner_counts p (inner_precincts_ball_nineteen_tenths p hp)
    rw [ncard_fin28_filter (P := fun i ↦ i ∈ witnessMinority28 ∧ witnessLoc28 i ∈ unitPrecinct p)
        (Q := fun i ↦ i.1 % 7 < 3 ∧ inScaledBox 20 p (witnessNum20 i))
        (fun i ↦ and_congr Iff.rfl (witnessLoc28_mem_unitPrecinct_iff i p)),
      ncard_fin28_filter (P := fun i ↦ i ∉ witnessMinority28 ∧ witnessLoc28 i ∈ unitPrecinct p)
        (Q := fun i ↦ ¬ (i.1 % 7 < 3) ∧ inScaledBox 20 p (witnessNum20 i))
        (fun i ↦ and_congr Iff.rfl (witnessLoc28_mem_unitPrecinct_iff i p)), hc1, hc2]
    norm_num
  · have hcb_box : ∀ q ∈ Finset.Icc (-2 : ℤ) 1 ×ˢ Finset.Icc (-2 : ℤ) 1,
        ((Finset.univ : Finset (Fin 28)).filter fun i ↦
          inScaledBox 10 q (witnessNum20 i)).card ≤ 2 := by decide
    intro q
    rw [ncard_fin28_filter (Q := fun i ↦ inScaledBox 10 q (witnessNum20 i))
      fun i ↦ witnessLoc28_mem_censusBlock_two_iff i q]
    by_cases hq : q ∈ Finset.Icc (-2 : ℤ) 1 ×ˢ Finset.Icc (-2 : ℤ) 1
    · exact_mod_cast hcb_box q hq
    · have hempty : ((Finset.univ : Finset (Fin 28)).filter fun i ↦
          inScaledBox 10 q (witnessNum20 i)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro i _ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩; have hr := hnum_range i
        exact hq (Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩,
          Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩)
      rw [hempty, Finset.card_empty]; norm_num
  · rw [isMajorityMinority_iff]
    have hm1 := ncard_fin28_filter (P := fun i ↦ i ∉ witnessMinority28 ∧ witnessLoc28 i ∈ D)
      (Q := fun i ↦ ¬ (i.1 % 7 < 3) ∧ (witnessNum20 i).1 ^ 2 + (witnessNum20 i).2 ^ 2 < 18 ^ 2)
      fun i ↦ and_congr Iff.rfl
        (by rw [hD_eq]; exact witnessLoc28_mem_ball_div20_iff i 18 (by omega))
    have hm2 := ncard_fin28_filter (P := fun i ↦ i ∈ witnessMinority28 ∧ witnessLoc28 i ∈ D)
      (Q := fun i ↦ i.1 % 7 < 3 ∧ (witnessNum20 i).1 ^ 2 + (witnessNum20 i).2 ^ 2 < 18 ^ 2)
      fun i ↦ and_congr Iff.rfl
        (by rw [hD_eq]; exact witnessLoc28_mem_ball_div20_iff i 18 (by omega))
    rw [hm1, hm2]; decide
  · have htot := ncard_fin28_filter (P := fun i ↦ witnessLoc28 i ∈ D)
      (Q := fun i ↦ (witnessNum20 i).1 ^ 2 + (witnessNum20 i).2 ^ 2 < 18 ^ 2)
      fun i ↦ by rw [hD_eq]; exact witnessLoc28_mem_ball_div20_iff i 18 (by omega)
    have hc : ((Finset.univ : Finset (Fin 28)).filter fun i ↦
        (witnessNum20 i).1 ^ 2 + (witnessNum20 i).2 ^ 2 < 18 ^ 2).card = 12 := by decide
    rw [htot, hc]; norm_num

/-- Concrete Euclidean probabilistic joint non-vacuity witness: on `S = Metric.ball 0 10` equipped
with the product uniform probability measure over `n = 20` independent draws (`α = 1 / 4`,
`β = 1 / 10`), all probabilistic and geometric hypotheses hold jointly, and there exist a sample
configuration in `S` and a circular district `D = Metric.ball 0 1 ⊆ S` that is majority-minority
and contains at least `β * n` individuals. -/
theorem exists_main_result_witness :
    ∃ (S : Set R2) (α β : ℝ) (n : ℕ) (P : Measure (Fin n → R2))
      (X : Fin n → (Fin n → R2) → R2) (M : Set (Fin n)) (ω₀ : Fin n → R2) (D : Set R2),
      α ∈ Ioo (0 : ℝ) (1 / 2) ∧ β ∈ Ioo (0 : ℝ) 1 ∧ 2 ≤ n ∧
      IsBounded S ∧ TauCeti.IsJordanCurve (frontier S) ∧ μH[1] (frontier S) ≠ ∞ ∧
      0 < volume S ∧ polsbyPopper S = 1 ∧
      IsProbabilityMeasure P ∧ ProbabilityTheory.iIndepFun X P ∧
      (∀ i : Fin n, MeasureTheory.pdf.IsUniform (X i) S P) ∧
      (M.ncard : ℝ) = α * (n : ℝ) ∧
      (∀ i : Fin n, X i ω₀ ∈ S) ∧
      D ⊆ S ∧ IsOpen D ∧ IsBounded D ∧
      TauCeti.IsJordanCurve (frontier D) ∧ μH[1] (frontier D) ≠ ∞ ∧ polsbyPopper D = 1 ∧
      IsMajorityMinority (fun i ↦ X i ω₀) M D ∧
      β * (n : ℝ) ≤ ({i : Fin n | X i ω₀ ∈ D}.ncard : ℝ) := by
  let S : Set R2 := Metric.ball (0 : R2) 10
  let D : Set R2 := Metric.ball (0 : R2) 1
  have hS_hr : (0 : ℝ) < 10 := by norm_num
  have hD_hr : (0 : ℝ) < 1 := by norm_num
  have hS_pos : 0 < volume S := volume_ball_pos 0 hS_hr
  have hν_prob : IsProbabilityMeasure (ProbabilityTheory.cond volume S) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hS_pos.ne'
      Metric.isBounded_ball.measure_lt_top.ne
  let P : Measure (Fin 20 → R2) := Measure.pi (fun _ : Fin 20 ↦ ProbabilityTheory.cond volume S)
  let X : Fin 20 → (Fin 20 → R2) → R2 := fun i ω ↦ ω i
  let M : Set (Fin 20) := {i : Fin 20 | i.1 < 5}
  let ω₀ : Fin 20 → R2 := fun i ↦ if i.1 < 5 then (0 : R2) else pt 5 0
  have hM_card : M.ncard = 5 := by
    have hM : M = ↑((Finset.univ : Finset (Fin 20)).filter fun i ↦ i.1 < 5) := by ext i; simp [M]
    rw [hM, Set.ncard_coe_finset]; decide
  have hpt_not : pt 5 0 ∉ D := by rw [mem_ball_zero_iff_sq hD_hr.le]; simp
  have h0_mem : (0 : R2) ∈ D := Metric.mem_ball_self hD_hr
  refine ⟨S, 1 / 4, 1 / 10, 20, P, X, M, ω₀, D,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by omega,
    Metric.isBounded_ball, isJordanCurve_frontier_ball 0 hS_hr,
    by rw [hausdorffMeasure_frontier_ball 0 hS_hr]; exact ENNReal.ofReal_ne_top,
    hS_pos, polsbyPopper_ball 0 hS_hr, inferInstance,
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id),
    fun i ↦ (measurePreserving_eval (fun _ : Fin 20 ↦ ProbabilityTheory.cond volume S) i).hasLaw,
    by rw [hM_card]; norm_num, ?_,
    Metric.ball_subset_ball (by norm_num), Metric.isOpen_ball, Metric.isBounded_ball,
    isJordanCurve_frontier_ball 0 hD_hr,
    by rw [hausdorffMeasure_frontier_ball 0 hD_hr]; exact ENNReal.ofReal_ne_top,
    polsbyPopper_ball 0 hD_hr, ?_, ?_⟩
  · intro i; dsimp [X, ω₀]; split_ifs
    · exact Metric.mem_ball_self hS_hr
    · rw [mem_ball_zero_iff_sq hS_hr.le]; simp; norm_num
  · rw [isMajorityMinority_iff]
    have hmaj : {i : Fin 20 | i ∉ M ∧ X i ω₀ ∈ D} = ∅ := by
      ext i; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, M, X, ω₀]
      intro hi hmem; rw [ite_eq_right_iff.2 fun h ↦ False.elim (hi h)] at hmem; exact hpt_not hmem
    have hmin : {i : Fin 20 | i ∈ M ∧ X i ω₀ ∈ D} = M := by
      ext i; simp only [mem_ofPred_eq, and_iff_left_iff_imp, M, X, ω₀]
      intro hi; rwa [ite_eq_left_iff.2 fun h ↦ False.elim (h hi)]
    rw [hmaj, hmin, hM_card, Set.ncard_empty]; omega
  · have hset : {i : Fin 20 | X i ω₀ ∈ D} = M := by
      ext i; simp only [mem_ofPred_eq, M, X, ω₀]; split_ifs with hi <;> simp [hi, h0_mem, hpt_not]
    rw [hset, hM_card]; norm_num

/-! ### 3. Smooth Holed-Domain Counterexample -/

private lemma puncturedDisk_topology {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (Q : Finset R2)
    (hQ : ∀ z ∈ Q, Metric.closedBall z ε ⊆ Metric.ball (0 : R2) R) :
    let D := Metric.ball (0 : R2) R \ ⋃ z ∈ Q, Metric.closedBall z ε
    IsOpen D ∧ IsBounded D ∧ interior (closure D) = D ∧
      frontier D ⊆ Metric.sphere (0 : R2) R ∪ ⋃ z ∈ Q, Metric.sphere z ε ∧
      Metric.sphere (0 : R2) R ⊆ frontier D := by
  intro D
  let H : Set R2 := ⋃ z ∈ Q, Metric.closedBall z ε
  let F : Set R2 := Metric.closedBall (0 : R2) R \ ⋃ z ∈ Q, Metric.ball z ε
  have hH_closed : IsClosed H :=
    Q.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
  have hD_open : IsOpen D := Metric.isOpen_ball.sdiff hH_closed
  have hD_bdd : IsBounded D := Metric.isBounded_ball.subset sdiff_subset
  have hF_closed : IsClosed F :=
    Metric.isClosed_closedBall.sdiff (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
  have hDF : D ⊆ F := fun x hx ↦
    ⟨Metric.ball_subset_closedBall hx.1, fun hmem ↦ hx.2 <| Set.mem_iUnion₂.2 <| by
      obtain ⟨z, hzQ, hxz⟩ := Set.mem_iUnion₂.1 hmem
      exact ⟨z, hzQ, Metric.ball_subset_closedBall hxz⟩⟩
  have hcl_sub : closure D ⊆ F := closure_minimal hDF hF_closed
  have hint_F : interior F ⊆ D := fun x hx ↦ by
    have hx_ball : x ∈ Metric.ball (0 : R2) R := by
      have := interior_mono (sdiff_subset : F ⊆ Metric.closedBall (0 : R2) R) hx
      rwa [interior_closedBall 0 hR.ne'] at this
    refine ⟨hx_ball, ?_⟩
    rw [Set.mem_iUnion₂]
    rintro ⟨z, hzQ, hxz⟩
    have hsub_compl : F ⊆ (Metric.ball z ε)ᶜ := fun y hy hyb ↦
      hy.2 (Set.mem_iUnion₂.2 ⟨z, hzQ, hyb⟩)
    have hx_compl := interior_mono hsub_compl hx
    rw [interior_compl, closure_ball z hε.ne'] at hx_compl
    exact hx_compl hxz
  have hreg : interior (closure D) = D :=
    Subset.antisymm ((interior_mono hcl_sub).trans hint_F)
      (interior_maximal subset_closure hD_open)
  have hfr_sub : frontier D ⊆ Metric.sphere (0 : R2) R ∪ ⋃ z ∈ Q, Metric.sphere z ε := by
    intro x hx
    rw [frontier, hD_open.interior_eq] at hx
    have hxF : x ∈ F := hcl_sub hx.1
    by_cases hxb : x ∈ Metric.ball (0 : R2) R
    · right; by_contra hnot; apply hx.2; refine ⟨hxb, ?_⟩; rw [Set.mem_iUnion₂]
      rintro ⟨z, hzQ, hxz⟩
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
      exact (ne_of_lt (Metric.mem_ball.1 (hQ z hzQ hxz))) (Metric.mem_sphere.1 hx)
    have hxclB : x ∈ closure (Metric.ball (0 : R2) R) := by
      rw [closure_ball 0 hR.ne']; exact Metric.sphere_subset_closedBall hx
    have hmem := hH_closed.isOpen_compl.inter_closure ⟨hxHc, hxclB⟩
    rwa [Set.inter_comm] at hmem
  exact ⟨hD_open, hD_bdd, hreg, hfr_sub, hsp_sub⟩

private noncomputable def holedOffset (j : Fin 3) : ℝ := ((j.1 : ℝ) + 1) / 4
private def holedFourCoord (z : ℤ) (j : Fin 3) : ℤ := 4 * z + (j.1 + 1)

private lemma holedOffset_mem_Ioo (j : Fin 3) : holedOffset j ∈ Ioo (0 : ℝ) 1 := by
  fin_cases j <;> simp [holedOffset] <;> norm_num

private lemma holedCoord_eq_div_four (z : ℤ) (j : Fin 3) :
    (z : ℝ) + holedOffset j = (holedFourCoord z j : ℝ) / 4 := by
  dsimp [holedOffset, holedFourCoord]; push_cast; ring

private lemma ncard_preimage_equiv {α β : Type*} (e : α ≃ β) (s : Set β) :
    (e ⁻¹' s).ncard = s.ncard := by
  rw [← Set.ncard_image_of_injective (e ⁻¹' s) e.injective, Equiv.image_preimage]

/-- **Smooth holed-domain counterexample**: if the Jordan-curve boundary condition on a planar
voting district `D` is weakened to `IsOpen D`, `IsBounded D`, `IsConnected D`, regular openness
`interior (closure D) = D`, countable 1-rectifiability
`TauCeti.CountablyRectifiable 1 (frontier D)`, finite perimeter `μH[1] (frontier D) ≠ ∞`, and
`0 < volume D`, then on a connected circular Jordan state `S` with nonempty inner precincts there
exist positive parameters `k, a, b, c`, a finite injective population in `S` satisfying all
precinct, inner-precinct, and census-block bounds, and a majority-minority district `D ⊆ S` with
population strictly above `4 * c` whose Polsby-Popper score strictly exceeds the model-free upper
bound. -/
theorem exists_holed_domain_counterexample_model_free :
    ∃ (k : ℕ) (a b c : ℝ) (S D : Set R2) (N : ℕ) (loc : Fin N → R2) (M : Set (Fin N)),
      0 < k ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      IsBounded S ∧ TauCeti.IsJordanCurve (frontier S) ∧ μH[1] (frontier S) ≠ ∞ ∧
      0 < volume S ∧ IsConnected S ∧
      {p : ℤ × ℤ | unitPrecinctInterior p ⊆ S}.Nonempty ∧
      Function.Injective loc ∧ (∀ i : Fin N, loc i ∈ S) ∧
      (∀ p : ℤ × ℤ, ({i : Fin N | i ∈ M ∧ loc i ∈ unitPrecinct p}.ncard : ℝ) ≤ a) ∧
      (∀ p : ℤ × ℤ, unitPrecinctInterior p ⊆ S →
        ({i : Fin N | i ∈ M ∧ loc i ∈ unitPrecinct p}.ncard : ℝ) + b ≤
          ({i : Fin N | i ∉ M ∧ loc i ∈ unitPrecinct p}.ncard : ℝ)) ∧
      (∀ q : ℤ × ℤ, ({i : Fin N | loc i ∈ censusBlock k q}.ncard : ℝ) ≤ c) ∧
      D ⊆ S ∧ IsOpen D ∧ IsBounded D ∧ IsConnected D ∧ interior (closure D) = D ∧
      TauCeti.CountablyRectifiable 1 (frontier D) ∧ μH[1] (frontier D) ≠ ∞ ∧
      0 < volume D ∧
      IsMajorityMinority loc M D ∧
      4 * c < ({i : Fin N | loc i ∈ D}.ncard : ℝ) ∧
      8 * Real.pi * ((a + b) / b) *
        ((k : ℝ) / (Real.sqrt (({i : Fin N | loc i ∈ D}.ncard : ℝ) / c) - 2)) <
        polsbyPopper D := by
  classical
  let S : Set R2 := Metric.ball (0 : R2) 2000
  let R : ℝ := 10001 / 10
  let ε : ℝ := 1 / 10000000
  have hS_hr : (0 : ℝ) < 2000 := by norm_num
  have hR_pos : 0 < R := by norm_num
  have hε_pos : 0 < ε := by norm_num
  have hPin_fin : {p : ℤ × ℤ | unitPrecinctInterior p ⊆ S}.Finite :=
    (finite_unitPrecinct_inter_nonempty (D := S) Metric.isBounded_ball).subset fun p hp ↦ by
      have hc : pt ((p.1 : ℝ) + 1 / 2) ((p.2 : ℝ) + 1 / 2) ∈ unitPrecinctInterior p := by
        rw [mem_unitPrecinctInterior_iff]; simp; norm_num
      exact ⟨_, unitPrecinctInterior_subset_unitPrecinct p hc, hp hc⟩
  let P_in : Finset (ℤ × ℤ) := hPin_fin.toFinset
  have hmem_Pin (p : ℤ × ℤ) : p ∈ P_in ↔ unitPrecinctInterior p ⊆ S := hPin_fin.mem_toFinset
  let rawLoc : P_in × Fin 3 → R2 := fun q ↦
    pt ((q.1.1.1 : ℝ) + holedOffset q.2) ((q.1.1.2 : ℝ) + holedOffset q.2)
  have hraw_int (q : P_in × Fin 3) : rawLoc q ∈ unitPrecinctInterior q.1.1 := by
    rw [mem_unitPrecinctInterior_iff]; have hj := holedOffset_mem_Ioo q.2
    simp only [rawLoc, pt_zero, pt_one]
    exact ⟨⟨by linarith [hj.1], by linarith [hj.2]⟩, ⟨by linarith [hj.1], by linarith [hj.2]⟩⟩
  have hraw_prec (q : P_in × Fin 3) : rawLoc q ∈ unitPrecinct q.1.1 :=
    unitPrecinctInterior_subset_unitPrecinct q.1.1 (hraw_int q)
  have hraw_prec_iff (q : P_in × Fin 3) (p : ℤ × ℤ) :
      rawLoc q ∈ unitPrecinct p ↔ q.1.1 = p :=
    ⟨fun h ↦ (eq_precinctIndex_of_mem_unitPrecinct (hraw_prec q)).trans
      (eq_precinctIndex_of_mem_unitPrecinct h).symm, fun h ↦ h ▸ hraw_prec q⟩
  have hraw_dist {q₁ q₂ : P_in × Fin 3} (hne : q₁ ≠ q₂) :
      1 / 4 ≤ dist (rawLoc q₁) (rawLoc q₂) := by
    let dx : ℤ := holedFourCoord q₁.1.1.1 q₁.2 - holedFourCoord q₂.1.1.1 q₂.2
    let dy : ℤ := holedFourCoord q₁.1.1.2 q₁.2 - holedFourCoord q₂.1.1.2 q₂.2
    have hnot0 : ¬ (dx = 0 ∧ dy = 0) := by
      rintro ⟨hdx, hdy⟩; apply hne
      have hj1 := q₁.2.2; have hj2 := q₂.2.2
      dsimp [dx, dy, holedFourCoord] at hdx hdy
      ext <;> omega
    have hsq_int : (1 : ℤ) ≤ dx ^ 2 + dy ^ 2 := by
      rcases ne_or_eq dx 0 with hx | hx
      · have h1 := Int.one_le_abs hx; nlinarith [sq_abs dx, sq_nonneg dy]
      · have h1 := Int.one_le_abs (fun hy ↦ hnot0 ⟨hx, hy⟩); nlinarith [sq_abs dy, sq_nonneg dx]
    refine (sq_le_sq₀ (by norm_num) dist_nonneg).1 ?_
    rw [dist_sq_r2]; simp only [rawLoc, pt_zero, pt_one, holedCoord_eq_div_four]
    have hreal : (1 : ℝ) ≤ (dx : ℝ) ^ 2 + (dy : ℝ) ^ 2 := by exact_mod_cast hsq_int
    have hsub : ((holedFourCoord q₁.1.1.1 q₁.2 : ℝ) / 4 -
        (holedFourCoord q₂.1.1.1 q₂.2 : ℝ) / 4) ^ 2 +
        ((holedFourCoord q₁.1.1.2 q₁.2 : ℝ) / 4 -
        (holedFourCoord q₂.1.1.2 q₂.2 : ℝ) / 4) ^ 2 = ((dx : ℝ) ^ 2 + (dy : ℝ) ^ 2) / 16 := by
      dsimp [dx, dy]; push_cast; ring
    linarith
  have hraw_gap {q : P_in × Fin 3} (hq : rawLoc q ∈ Metric.ball (0 : R2) R) :
      ‖rawLoc q‖ + ε < R := by
    let K : ℤ := holedFourCoord q.1.1.1 q.2 ^ 2 + holedFourCoord q.1.1.2 q.2 ^ 2
    have hnorm_sq : ‖rawLoc q‖ ^ 2 = (K : ℝ) / 16 := by
      rw [norm_sq_r2]; simp only [rawLoc, pt_zero, pt_one, holedCoord_eq_div_four]
      dsimp [K]; push_cast; ring
    have hlt_R : ‖rawLoc q‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hq
    have hsq_lt : (K : ℝ) / 16 < R ^ 2 := hnorm_sq ▸ sq_lt_sq₀ (norm_nonneg _) hR_pos.le |>.2 hlt_R
    have hK_int : 25 * K < 400080004 := by
      exact_mod_cast (by dsimp [R] at hsq_lt; linarith : (25 * (K : ℝ)) < 400080004)
    have hK_real : (25 * (K : ℝ)) ≤ 400080003 := by exact_mod_cast (by omega : 25 * K ≤ 400080003)
    have hdiff_sq : 1 / 400 ≤ R ^ 2 - ‖rawLoc q‖ ^ 2 := by rw [hnorm_sq]; dsimp [R]; linarith
    have hsum_ub : R + ‖rawLoc q‖ ≤ 2500 := by dsimp [R] at hlt_R ⊢; linarith
    have h2500 : 1 / 400 ≤ (R - ‖rawLoc q‖) * 2500 := by
      calc (1 : ℝ) / 400 ≤ R ^ 2 - ‖rawLoc q‖ ^ 2 := hdiff_sq
        _ = (R - ‖rawLoc q‖) * (R + ‖rawLoc q‖) := by ring
        _ ≤ (R - ‖rawLoc q‖) * 2500 := mul_le_mul_of_nonneg_left hsum_ub (by linarith)
    dsimp [R, ε] at h2500 ⊢; linarith
  let I_maj : Finset (P_in × Fin 3) :=
    Finset.univ.filter fun q ↦ q.2 ≠ 0 ∧ rawLoc q ∈ Metric.ball (0 : R2) R
  let Q_hole : Finset R2 := I_maj.image rawLoc
  let D : Set R2 := Metric.ball (0 : R2) R \ ⋃ z ∈ Q_hole, Metric.closedBall z ε
  have hQ_sub : ∀ z ∈ Q_hole, Metric.closedBall z ε ⊆ Metric.ball (0 : R2) R := by
    intro z hz w hw
    obtain ⟨q, hq_mem, rfl⟩ := Finset.mem_image.1 hz
    have h1 : ‖w‖ ≤ dist w (rawLoc q) + ‖rawLoc q‖ := by
      simpa [dist_eq_norm] using norm_add_le (w - rawLoc q) (rawLoc q)
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hraw_gap (Finset.mem_filter.1 hq_mem).2.2, Metric.mem_closedBall.1 hw]
  have hQ_disj : (Q_hole : Set R2).PairwiseDisjoint (fun z ↦ Metric.closedBall z ε) := by
    intro z₁ hz₁ z₂ hz₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hz₁ hz₂
    obtain ⟨q₁, _, rfl⟩ := hz₁
    obtain ⟨q₂, _, rfl⟩ := hz₂
    have hqne : q₁ ≠ q₂ := fun heq ↦ hne (congrArg rawLoc heq)
    have hdist : 1 / 4 ≤ dist (rawLoc q₁) (rawLoc q₂) := hraw_dist hqne
    refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
    have h1 : dist (rawLoc q₁) x ≤ ε := by rw [dist_comm]; exact Metric.mem_closedBall.1 hx₁
    have h2 : dist x (rawLoc q₂) ≤ ε := Metric.mem_closedBall.1 hx₂
    have htri := dist_triangle (rawLoc q₁) x (rawLoc q₂)
    dsimp [ε] at h1 h2
    linarith
  have hD_conn : IsConnected D :=
    isConnected_ball_sdiff_closedBalls hR_pos hε_pos Q_hole hQ_sub hQ_disj
  obtain ⟨hD_open, hD_bdd, hD_reg, hfr_sub, hsp_sub⟩ :=
    puncturedDisk_topology hR_pos hε_pos Q_hole hQ_sub
  let N : ℕ := Fintype.card (P_in × Fin 3)
  let e : Fin N ≃ P_in × Fin 3 := (Fintype.equivFin (P_in × Fin 3)).symm
  let loc : Fin N → R2 := rawLoc ∘ e
  have hloc_inj : Function.Injective loc := fun i₁ i₂ h ↦ e.injective <| by
    by_contra hne
    have hd := hraw_dist hne
    change rawLoc (e i₁) = rawLoc (e i₂) at h
    rw [h, dist_self] at hd
    linarith
  have hloc_S : ∀ i : Fin N, loc i ∈ S :=
    fun i ↦ (hmem_Pin _).1 (e i).1.2 (hraw_int (e i))
  let M : Set (Fin N) := {i : Fin N | (e i).2 = 0}
  have hmaj_empty : {i : Fin N | i ∉ M ∧ loc i ∈ D} = ∅ := by
    ext i; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, M, loc, comp_apply]
    intro hmaj hmemD
    have hzQ : rawLoc (e i) ∈ Q_hole :=
      Finset.mem_image.2 ⟨e i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmaj, hmemD.1⟩, rfl⟩
    exact hmemD.2 (Set.mem_iUnion₂.2 ⟨rawLoc (e i), hzQ, Metric.mem_closedBall_self hε_pos.le⟩)
  let boxGrid : Fin 1000 × Fin 1000 → ℤ × ℤ := fun uv ↦ ((uv.1.1 : ℤ) - 500, (uv.2.1 : ℤ) - 500)
  have hB_sub_R (uv : Fin 1000 × Fin 1000) :
      unitPrecinct (boxGrid uv) ⊆ Metric.ball (0 : R2) R := fun x hx ↦ by
    rw [mem_unitPrecinct_iff] at hx; rw [mem_ball_zero_iff_sq hR_pos.le]
    have hb1 : (-500 : ℝ) ≤ (boxGrid uv).1 ∧ ((boxGrid uv).1 : ℝ) ≤ 499 := by
      have := uv.1.2
      exact ⟨by exact_mod_cast (show (-500 : ℤ) ≤ (boxGrid uv).1 by dsimp [boxGrid]; omega),
        by exact_mod_cast (show (boxGrid uv).1 ≤ 499 by dsimp [boxGrid]; omega)⟩
    have hb2 : (-500 : ℝ) ≤ (boxGrid uv).2 ∧ ((boxGrid uv).2 : ℝ) ≤ 499 := by
      have := uv.2.2
      exact ⟨by exact_mod_cast (show (-500 : ℤ) ≤ (boxGrid uv).2 by dsimp [boxGrid]; omega),
        by exact_mod_cast (show (boxGrid uv).2 ≤ 499 by dsimp [boxGrid]; omega)⟩
    dsimp [R]; nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2, hb1.1, hb1.2, hb2.1, hb2.2]
  have hB_Pin (uv : Fin 1000 × Fin 1000) : boxGrid uv ∈ P_in :=
    (hmem_Pin _).2 ((unitPrecinctInterior_subset_unitPrecinct _).trans
      ((hB_sub_R uv).trans (Metric.ball_subset_ball (by dsimp [R]; norm_num))))
  have hmin_ge : 1000000 ≤ {i : Fin N | i ∈ M ∧ loc i ∈ D}.ncard := by
    have hpre : {i : Fin N | i ∈ M ∧ loc i ∈ D} =
        e ⁻¹' {q : P_in × Fin 3 | q.2 = 0 ∧ rawLoc q ∈ D} := rfl
    rw [hpre, ncard_preimage_equiv]
    let emb : Fin 1000 × Fin 1000 → P_in × Fin 3 := fun uv ↦ (⟨boxGrid uv, hB_Pin uv⟩, 0)
    have hemb_inj : Function.Injective emb := fun uv₁ uv₂ h ↦ by
      have h1 := congrArg (fun q : P_in × Fin 3 ↦ q.1.1.1) h
      have h2 := congrArg (fun q : P_in × Fin 3 ↦ q.1.1.2) h
      dsimp [emb, boxGrid] at h1 h2; ext <;> omega
    have hemb_mem : Set.range emb ⊆ {q : P_in × Fin 3 | q.2 = 0 ∧ rawLoc q ∈ D} := by
      rintro _ ⟨uv, rfl⟩
      refine ⟨rfl, hB_sub_R uv (hraw_prec (emb uv)), ?_⟩
      rw [Set.mem_iUnion₂]; rintro ⟨z, hzQ, hdist⟩
      obtain ⟨q', hq'_mem, rfl⟩ := Finset.mem_image.1 hzQ
      have hne : emb uv ≠ q' := fun heq ↦ (Finset.mem_filter.1 hq'_mem).2.1 (by rw [← heq])
      have hd1 := hraw_dist hne; have hd2 := Metric.mem_closedBall.1 hdist
      dsimp [ε] at hd2; linarith
    have hrange_card : (Set.range emb).ncard = 1000000 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective univ hemb_inj, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    rw [← hrange_card]; exact Set.ncard_le_ncard hemb_mem (Set.toFinite _)
  have hd_ge : 1000000 ≤ {i : Fin N | loc i ∈ D}.ncard :=
    hmin_ge.trans (Set.ncard_le_ncard (fun _ h ↦ h.2) (Set.toFinite _))
  have hd_real : (1000000 : ℝ) ≤ ({i : Fin N | loc i ∈ D}.ncard : ℝ) := by exact_mod_cast hd_ge
  have hperim_enn : μH[1] (frontier D) ≤
      ENNReal.ofReal (2 * Real.pi * (R + Q_hole.card * ε)) := by
    calc μH[1] (frontier D)
        ≤ μH[1] (Metric.sphere (0 : R2) R) + ∑ z ∈ Q_hole, μH[1] (Metric.sphere z ε) :=
          (measure_mono hfr_sub).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_biUnion_finset_le Q_hole fun z ↦ Metric.sphere z ε)))
      _ = ENNReal.ofReal (2 * Real.pi * R) + Q_hole.card * ENNReal.ofReal (2 * Real.pi * ε) := by
          simp [hausdorffMeasure_sphere_r2]
      _ = ENNReal.ofReal (2 * Real.pi * (R + Q_hole.card * ε)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg Q_hole.card),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  have hfin_fr : μH[1] (frontier D) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hperim_enn
  have hPin_card : (P_in.card : ℝ) ≤ 16000000 := by
    have h1 := card_inner_unitPrecincts_le_volume_real Metric.isBounded_ball.measure_lt_top.ne
      fun p hp ↦ (hmem_Pin p).1 hp
    rw [volume_real_ball 0 hS_hr.le] at h1; linarith [Real.pi_le_four]
  have hQ_card : (Q_hole.card : ℝ) ≤ 48000000 := by
    have h1 : Q_hole.card ≤ P_in.card * 3 :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
    have h2 : (Q_hole.card : ℝ) ≤ (P_in.card : ℝ) * 3 := by exact_mod_cast h1
    linarith
  have hperim_hi : (μH[1] (frontier D)).toReal ≤ 2 * Real.pi * 1010 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hperim_enn
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    have hRε : R + Q_hole.card * ε ≤ 1010 := by dsimp [R, ε]; linarith
    nlinarith [Real.pi_pos]
  have hperim_pos : 0 < (μH[1] (frontier D)).toReal := by
    have h1 := ENNReal.toReal_mono hfin_fr (measure_mono hsp_sub)
    rw [hausdorffMeasure_sphere_r2, ENNReal.toReal_ofReal (by positivity)] at h1
    exact lt_of_lt_of_le (by positivity) h1
  have harea_lo : Real.pi * 1000000 ≤ volume.real D := by
    have hcov : Metric.ball (0 : R2) R ⊆ D ∪ ⋃ z ∈ Q_hole, Metric.closedBall z ε := fun x hx ↦
      if h : x ∈ ⋃ z ∈ Q_hole, Metric.closedBall z ε then Or.inr h else Or.inl ⟨hx, h⟩
    have hvol_le : volume (Metric.ball (0 : R2) R) ≤
        volume D + ∑ z ∈ Q_hole, volume (Metric.closedBall z ε) :=
      (measure_mono hcov).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl (measure_biUnion_finset_le Q_hole fun z ↦ Metric.closedBall z ε)))
    have hfin_s : ∑ z ∈ Q_hole, volume (Metric.closedBall z ε) ≠ ∞ :=
      ENNReal.sum_ne_top.2 fun _ _ ↦ Metric.isBounded_closedBall.measure_lt_top.ne
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD_bdd.measure_lt_top.ne, hfin_s⟩)
      hvol_le
    rw [ENNReal.toReal_add hD_bdd.measure_lt_top.ne hfin_s,
      ENNReal.toReal_sum fun _ _ ↦ Metric.isBounded_closedBall.measure_lt_top.ne] at hto
    simp only [← measureReal_def, volume_real_ball 0 hR_pos.le,
      volume_real_closedBall _ hε_pos.le, Finset.sum_const, nsmul_eq_mul] at hto
    have hR2 : 1000001 ≤ R ^ 2 := by dsimp [R]; norm_num
    have hQε2 : (Q_hole.card : ℝ) * ε ^ 2 ≤ 1 := by dsimp [ε]; linarith
    nlinarith [Real.pi_pos]
  have hD_vol_pos : 0 < volume D := pos_iff_ne_zero.2 fun h0 ↦ by
    simp only [measureReal_def, h0, ENNReal.toReal_zero] at harea_lo
    linarith [Real.pi_pos]
  refine ⟨1, 1, 1, 3, S, D, N, loc, M, by omega, by norm_num, by norm_num, by norm_num,
    Metric.isBounded_ball, isJordanCurve_frontier_ball 0 hS_hr,
    by rw [hausdorffMeasure_frontier_ball 0 hS_hr]; exact ENNReal.ofReal_ne_top,
    volume_ball_pos 0 hS_hr, Metric.isConnected_ball hS_hr,
    ⟨boxGrid (0, 0), (hmem_Pin _).1 (hB_Pin (0, 0))⟩, hloc_inj, hloc_S, ?_, ?_, ?_,
    sdiff_subset.trans (Metric.ball_subset_ball (by dsimp [R]; norm_num)),
    hD_open, hD_bdd, hD_conn, hD_reg, ?_, hfin_fr, hD_vol_pos, ?_, by linarith, ?_⟩
  · intro p
    have hpre : {i : Fin N | i ∈ M ∧ loc i ∈ unitPrecinct p} =
        e ⁻¹' {q : P_in × Fin 3 | q.2 = 0 ∧ rawLoc q ∈ unitPrecinct p} := rfl
    rw [hpre, ncard_preimage_equiv]; norm_cast
    refine Set.ncard_le_one_iff_subsingleton.2 fun q₁ h₁ q₂ h₂ ↦ ?_
    have hp1 := (hraw_prec_iff q₁ p).1 h₁.2; have hp2 := (hraw_prec_iff q₂ p).1 h₂.2
    ext <;> simp [hp1, hp2, h₁.1, h₂.1]
  · intro p hp
    let p_sub : P_in := ⟨p, (hmem_Pin p).2 hp⟩
    have hmin_eq : {i : Fin N | i ∈ M ∧ loc i ∈ unitPrecinct p}.ncard = 1 := by
      have hpre : {i : Fin N | i ∈ M ∧ loc i ∈ unitPrecinct p} = e ⁻¹' {(p_sub, (0 : Fin 3))} := by
        ext i; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, M, loc, comp_apply,
          hraw_prec_iff, Prod.ext_iff, Subtype.ext_iff]; dsimp [p_sub]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
      rw [hpre, ncard_preimage_equiv, Set.ncard_singleton]
    have hmaj_eq : {i : Fin N | i ∉ M ∧ loc i ∈ unitPrecinct p}.ncard = 2 := by
      have hpre : {i : Fin N | i ∉ M ∧ loc i ∈ unitPrecinct p} =
          e ⁻¹' {(p_sub, (1 : Fin 3)), (p_sub, (2 : Fin 3))} := by
        ext i; simp only [mem_ofPred_eq, mem_preimage, mem_insert_iff, mem_singleton_iff, M, loc,
          comp_apply, hraw_prec_iff, Prod.ext_iff, Subtype.ext_iff]; dsimp [p_sub]
        rcases h : (e i).2 with ⟨j, hj⟩; interval_cases j <;> simp
      have hne12 : (p_sub, (1 : Fin 3)) ≠ (p_sub, (2 : Fin 3)) := fun h ↦ by
        have h2 : (1 : Fin 3) = 2 := congrArg Prod.snd h
        exact absurd h2 (by decide)
      rw [hpre, ncard_preimage_equiv, Set.ncard_pair hne12]
    rw [hmin_eq, hmaj_eq]; norm_num
  · intro q_blk
    have hc_eq : censusBlock 1 q_blk = unitPrecinct q_blk := by
      ext x; simp [mem_censusBlock_iff, mem_unitPrecinct_iff]
    have hpre : {i : Fin N | loc i ∈ censusBlock 1 q_blk} =
        e ⁻¹' {q : P_in × Fin 3 | rawLoc q ∈ unitPrecinct q_blk} := by ext i; simp [loc, hc_eq]
    rw [hpre, ncard_preimage_equiv]; norm_cast
    have hinj : Set.InjOn Prod.snd {q : P_in × Fin 3 | rawLoc q ∈ unitPrecinct q_blk} := by
      intro q₁ h₁ q₂ h₂ hsnd
      have hp1 := (hraw_prec_iff q₁ q_blk).1 h₁; have hp2 := (hraw_prec_iff q₂ q_blk).1 h₂
      ext <;> [rw [hp1, hp2]; rw [hp1, hp2]; exact congrArg Fin.val hsnd]
    rw [← hinj.ncard_image]
    exact (Set.ncard_le_ncard (subset_univ _) (Set.toFinite _)).trans (by simp)
  · refine (TauCeti.CountablyRectifiable.union (countablyRectifiable_sphere_r2 0 R) ?_).mono
      hfr_sub
    have hcr := TauCeti.CountablyRectifiable.sUnion (k := 1)
      ((Q_hole.finite_toSet.image (fun z ↦ Metric.sphere z ε)).countable)
      (by rintro _ ⟨z, _, rfl⟩; exact countablyRectifiable_sphere_r2 z ε)
    rwa [Set.sUnion_image] at hcr
  · rw [isMajorityMinority_iff, hmaj_empty, Set.ncard_empty]; omega
  · have hPP_lo : 9 / 10 < polsbyPopper D := by
      rw [polsbyPopper_def, lt_div_iff₀ (sq_pos_of_pos hperim_pos)]
      have hsq_le := sq_le_sq₀ hperim_pos.le (by positivity) |>.2 hperim_hi
      nlinarith [sq_pos_of_pos Real.pi_pos]
    have hsqrt_ge : 550 ≤ Real.sqrt (({i : Fin N | loc i ∈ D}.ncard : ℝ) / 3) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have hden_pos : 0 < Real.sqrt (({i : Fin N | loc i ∈ D}.ncard : ℝ) / 3) - 2 := by linarith
    have hrhs_lt : 8 * Real.pi * (((1 : ℝ) + 1) / 1) *
        (((1 : ℕ) : ℝ) / (Real.sqrt (({i : Fin N | loc i ∈ D}.ncard : ℝ) / 3) - 2)) < 9 / 10 := by
      have hnum : 8 * Real.pi * (((1 : ℝ) + 1) / 1) *
          (((1 : ℕ) : ℝ) / (Real.sqrt (({i : Fin N | loc i ∈ D}.ncard : ℝ) / 3) - 2)) =
          16 * Real.pi / (Real.sqrt (({i : Fin N | loc i ∈ D}.ncard : ℝ) / 3) - 2) := by ring
      rw [hnum, div_lt_iff₀ hden_pos]; linarith [Real.pi_le_four]
    exact hrhs_lt.trans hPP_lo

end Papers.arxiv_2408_05832
