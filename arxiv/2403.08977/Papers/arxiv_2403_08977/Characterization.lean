module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Chacón-Rivera, Pablo Pérez-Lantero,
   "On maximum-sum matchings of bichromatic points", arXiv:2403.08977,
   https://arxiv.org/abs/2403.08977. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08977.Defs

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characterization of Maximum-Sum Matchings of Six Points

This module formalizes Section 2 (`sec:characterization`) of Chacón-Rivera and Pérez-Lantero,
*On maximum-sum matchings of bichromatic points* (`arXiv:2403.08977`), together with proofs that
both the Euclidean distance and squared Euclidean distance (quadrance) satisfy properties P1--P4.

## Main results

- `Papers.arxiv_2403_08977.quadrance_isAdmissibleSemiMetric`: squared Euclidean distance satisfies
  properties P1--P4 and continuity.
- `Papers.arxiv_2403_08977.dist_isAdmissibleSemiMetric`: Euclidean distance satisfies properties
  P1--P4 and continuity.
- `Papers.arxiv_2403_08977.lemma_one`: Lemma 2.1 (`lem:1`), sufficiency of the five nonempty
  intersections for a 6-point max-sum matching.
- `Papers.arxiv_2403_08977.lemma_two`: Lemma 2.2 (`lem:2`), necessity of the five nonempty
  intersections for a 6-point max-sum matching under any continuous semi-metric satisfying P1--P4.
- `Papers.arxiv_2403_08977.theorem_characterization`: Theorem 2.3 (`theo:characterization`), the
  full equivalence characterizing 6-point max-sum matchings.
-/

public section

namespace Papers.arxiv_2403_08977

/-! ### Admissibility of squared Euclidean distance and Euclidean distance -/

/-- Squared Euclidean distance (quadrance) is a continuous semi-metric satisfying P1--P4. -/
theorem quadrance_isAdmissibleSemiMetric : IsAdmissibleSemiMetric quadrance where
  continuous := continuous_quadrance
  nonneg := quadrance_nonneg
  self_eq_zero := quadrance_self
  symm := quadrance_symm
  levelSet_connected p q _ t := by
    have hconv : Convex ℝ { z : Point | quadrance p z - quadrance q z = t } := by
      intro x hx y hy a b _ _ hab
      change quadrance p x - quadrance q x = t at hx
      change quadrance p y - quadrance q y = t at hy
      change quadrance p (a • x + b • y) - quadrance q (a • x + b • y) = t
      rw [quadrance_sub_eq_inner] at hx hy ⊢
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      linear_combination a * hx + b * hy + t * hab - (‖p‖ ^ 2 - ‖q‖ ^ 2) * hab
    exact hconv.isPreconnected

/-- Helper: in an orthonormal frame `(e₁, e₂)` of `ℝ²` centered at `m = midpoint ℝ p q` with
`q - p = (2c) • e₁`, distances to `p` and `q` express as `√((u ± c)^2 + v^2)`. -/
private lemma dist_frame_coords {p q : Point} (hpq : p ≠ q) :
    ∃ (m e₁ e₂ : Point) (c : ℝ),
      0 < c ∧
      2 * c = ‖q - p‖ ∧
      (∀ z : Point, ∃ u v : ℝ,
        z = m + u • e₁ + v • e₂ ∧
        dist p z = Real.sqrt ((u + c) ^ 2 + v ^ 2) ∧
        dist q z = Real.sqrt ((u - c) ^ 2 + v ^ 2)) ∧
      (∀ u v : ℝ,
        dist p (m + u • e₁ + v • e₂) = Real.sqrt ((u + c) ^ 2 + v ^ 2) ∧
        dist q (m + u • e₁ + v • e₂) = Real.sqrt ((u - c) ^ 2 + v ^ 2)) := by
  have hqp_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  let c : ℝ := ‖q - p‖ / 2
  have hc_pos : 0 < c := by positivity
  let m : Point := midpoint ℝ p q
  let e₁ : Point := (1 / ‖q - p‖) • (q - p)
  let e₂ : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-e₁ 1, e₁ 0]
  have he₁_norm : ‖e₁‖ = 1 := by
    simp only [e₁, norm_smul, one_div, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (ne_of_gt hqp_pos)
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have h1 : ‖e₁‖ ^ 2 = 1 := by rw [he₁_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1
  have he₂_0 : e₂ 0 = -e₁ 1 := rfl
  have he₂_1 : e₂ 1 = e₁ 0 := rfl
  have hnorm_lin : ∀ a b : ℝ, ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs, he₂_0, he₂_1]
    linear_combination (a ^ 2 + b ^ 2) * he₁_sq
  have hm_sub_p : m - p = c • e₁ := by
    ext i
    simp only [m, c, e₁, midpoint_eq_smul_add, invOf_eq_inv, one_div, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have hne : ‖q - p‖ ≠ 0 := ne_of_gt hqp_pos
    field_simp
    ring
  have hm_sub_q : m - q = (-c) • e₁ := by
    ext i
    simp only [m, c, e₁, midpoint_eq_smul_add, invOf_eq_inv, one_div, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have hne : ‖q - p‖ ≠ 0 := ne_of_gt hqp_pos
    field_simp
    ring
  have hdist : ∀ u v : ℝ,
      dist p (m + u • e₁ + v • e₂) = Real.sqrt ((u + c) ^ 2 + v ^ 2) ∧
      dist q (m + u • e₁ + v • e₂) = Real.sqrt ((u - c) ^ 2 + v ^ 2) := by
    intro u v
    constructor
    · rw [dist_comm, dist_eq_norm]
      have hvec : m + u • e₁ + v • e₂ - p = (u + c) • e₁ + v • e₂ := by
        calc
          m + u • e₁ + v • e₂ - p = (m - p) + u • e₁ + v • e₂ := by abel
          _ = c • e₁ + u • e₁ + v • e₂ := by rw [hm_sub_p]
          _ = (u + c) • e₁ + v • e₂ := by rw [← add_smul, add_comm c u]
      rw [hvec, ← Real.sqrt_sq (norm_nonneg _), hnorm_lin]
    · rw [dist_comm, dist_eq_norm]
      have hvec : m + u • e₁ + v • e₂ - q = (u - c) • e₁ + v • e₂ := by
        calc
          m + u • e₁ + v • e₂ - q = (m - q) + u • e₁ + v • e₂ := by abel
          _ = (-c) • e₁ + u • e₁ + v • e₂ := by rw [hm_sub_q]
          _ = (u - c) • e₁ + v • e₂ := by rw [← add_smul]; ring_nf
      rw [hvec, ← Real.sqrt_sq (norm_nonneg _), hnorm_lin]
  refine ⟨m, e₁, e₂, c, hc_pos, by ring, ?_, hdist⟩
  intro z
  let w : Point := z - m
  let u : ℝ := w 0 * e₁ 0 + w 1 * e₁ 1
  let v : ℝ := w 0 * e₂ 0 + w 1 * e₂ 1
  have hz : z = m + u • e₁ + v • e₂ := by
    ext i
    fin_cases i
    · change z 0 = m 0 + u * e₁ 0 + v * e₂ 0
      simp only [u, v, w, he₂_0, he₂_1, PiLp.sub_apply]
      linear_combination (z 0 - m 0) * (-he₁_sq)
    · change z 1 = m 1 + u * e₁ 1 + v * e₂ 1
      simp only [u, v, w, he₂_0, he₂_1, PiLp.sub_apply]
      linear_combination (z 1 - m 1) * (-he₁_sq)
  refine ⟨u, v, hz, ?_⟩
  rw [hz]
  exact hdist u v

/-- Helper: algebraic characterization of a single hyperbola branch `r₁ - r₂ = 2a` for `|a| < c`. -/
private lemma hyperbola_branch_iff {c a u v : ℝ} (hc_pos : 0 < c) (ha_abs : |a| < c) :
    Real.sqrt ((u + c) ^ 2 + v ^ 2) - Real.sqrt ((u - c) ^ 2 + v ^ 2) = 2 * a ↔
      u = a / Real.sqrt (c ^ 2 - a ^ 2) * Real.sqrt ((c ^ 2 - a ^ 2) + v ^ 2) := by
  have ha_sq : a ^ 2 < c ^ 2 := by
    have h1 : |a| < |c| := by rwa [abs_of_pos hc_pos]
    exact sq_lt_sq.mpr h1
  set b : ℝ := Real.sqrt (c ^ 2 - a ^ 2)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb_sq : b ^ 2 = c ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  have hrt_sq : Real.sqrt ((c ^ 2 - a ^ 2) + v ^ 2) ^ 2 = b ^ 2 + v ^ 2 := by
    rw [← hb_sq, Real.sq_sqrt (by positivity)]
  constructor
  · intro hz
    set r₁ : ℝ := Real.sqrt ((u + c) ^ 2 + v ^ 2)
    set r₂ : ℝ := Real.sqrt ((u - c) ^ 2 + v ^ 2)
    have hr₁_sq : r₁ ^ 2 = (u + c) ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
    have hr₂_sq : r₂ ^ 2 = (u - c) ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
    have hcu_sum : c * u = a * ((r₁ + r₂) / 2) := by
      linear_combination (hr₂_sq - hr₁_sq + (r₁ + r₂) * hz) / 4
    have hcu_r₂ : c * u - a ^ 2 = a * r₂ := by
      linear_combination hcu_sum + a / 2 * hz
    have hu_sq : b ^ 2 * u ^ 2 = a ^ 2 * (b ^ 2 + v ^ 2) := by
      have hsq : (c * u - a ^ 2) ^ 2 = (a * r₂) ^ 2 := congrArg (fun x : ℝ ↦ x ^ 2) hcu_r₂
      nlinarith only [hsq, hr₂_sq, hb_sq]
    have hu_abs : u ^ 2 = (a / b * Real.sqrt ((c ^ 2 - a ^ 2) + v ^ 2)) ^ 2 := by
      rw [mul_pow, div_pow, hrt_sq]
      field_simp
      linarith only [hu_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu_abs with h | h
    · exact h
    · by_cases ha0 : a = 0
      · simp only [ha0, zero_div, zero_mul, neg_zero] at h ⊢
        exact h
      · have hprod_nn : 0 ≤ a * u := by
          have : 0 ≤ c * (a * u) := by
            have h1 : c * (a * u) = a ^ 2 * ((r₁ + r₂) / 2) := by linear_combination a * hcu_sum
            rw [h1]
            exact mul_nonneg (sq_nonneg a)
              (div_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num))
          nlinarith only [hc_pos, this]
        have hneg_prod : a * u < 0 := by
          rw [h]
          have hrt_pos : 0 < Real.sqrt ((c ^ 2 - a ^ 2) + v ^ 2) :=
            Real.sqrt_pos.mpr (by linarith [sq_nonneg v])
          have hpos : 0 < a ^ 2 / b * Real.sqrt ((c ^ 2 - a ^ 2) + v ^ 2) :=
            mul_pos (div_pos (sq_pos_of_ne_zero ha0) hb_pos) hrt_pos
          have heq : a * -(a / b * Real.sqrt ((c ^ 2 - a ^ 2) + v ^ 2)) =
              -(a ^ 2 / b * Real.sqrt ((c ^ 2 - a ^ 2) + v ^ 2)) := by ring
          linarith only [hpos, heq]
        linarith only [hprod_nn, hneg_prod]
  · intro hu
    rw [hu]
    have hrt_ge : b ≤ Real.sqrt ((c ^ 2 - a ^ 2) + v ^ 2) := by
      rw [← Real.sqrt_sq hb_pos.le, hb_sq]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v])
    have hterm_ge : c ≤ c / b * Real.sqrt ((c ^ 2 - a ^ 2) + v ^ 2) := by
      have h1 : c * b ≤ c * Real.sqrt ((c ^ 2 - a ^ 2) + v ^ 2) :=
        mul_le_mul_of_nonneg_left hrt_ge hc_pos.le
      rw [div_mul_eq_mul_div, le_div_iff₀ hb_pos]
      exact h1
    have hpos₁ : 0 ≤ c / b * Real.sqrt ((c ^ 2 - a ^ 2) + v ^ 2) + a := by
      linarith [(abs_lt.mp ha_abs).1, hterm_ge]
    have hpos₂ : 0 ≤ c / b * Real.sqrt ((c ^ 2 - a ^ 2) + v ^ 2) - a := by
      linarith [(abs_lt.mp ha_abs).2, hterm_ge]
    have heq₁ : (a / b * Real.sqrt ((c ^ 2 - a ^ 2) + v ^ 2) + c) ^ 2 + v ^ 2 =
        (c / b * Real.sqrt ((c ^ 2 - a ^ 2) + v ^ 2) + a) ^ 2 := by
      field_simp
      nlinarith only [hrt_sq, hb_sq]
    have heq₂ : (a / b * Real.sqrt ((c ^ 2 - a ^ 2) + v ^ 2) - c) ^ 2 + v ^ 2 =
        (c / b * Real.sqrt ((c ^ 2 - a ^ 2) + v ^ 2) - a) ^ 2 := by
      field_simp
      nlinarith only [hrt_sq, hb_sq]
    rw [heq₁, heq₂, Real.sqrt_sq hpos₁, Real.sqrt_sq hpos₂]
    ring

/-- Euclidean distance on `ℝ²` is a continuous metric satisfying properties P1--P4. -/
theorem dist_isAdmissibleSemiMetric : IsAdmissibleSemiMetric (dist : Point → Point → ℝ) where
  continuous := continuous_dist
  nonneg _ _ := dist_nonneg
  self_eq_zero := dist_self
  symm := dist_comm
  levelSet_connected p q hpq t := by
    obtain ⟨m, e₁, e₂, c, hc_pos, h2c, hcoords, hdist⟩ := dist_frame_coords hpq
    by_cases hgt : 2 * c < |t|
    · have hempty : { z : Point | dist p z - dist q z = t } = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hz
        have htri : |dist p z - dist q z| ≤ dist p q := abs_dist_sub_le p q z
        rw [hz, dist_eq_norm, norm_sub_rev, ← h2c] at htri
        linarith
      rw [hempty]
      exact isPreconnected_empty
    · push Not at hgt
      by_cases heq_pos : t = 2 * c
      · have hset : { z : Point | dist p z - dist q z = t } =
            (fun u : ℝ ↦ m + u • e₁) '' Set.Ici c := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ici]
          constructor
          · intro hz
            obtain ⟨u, v, hz_eq, hdp, hdq⟩ := hcoords z
            rw [hdp, hdq, heq_pos] at hz
            have h1 : Real.sqrt ((u + c) ^ 2 + v ^ 2) = Real.sqrt ((u - c) ^ 2 + v ^ 2) + 2 * c :=
              by linarith
            have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h1
            rw [Real.sq_sqrt (by positivity), add_sq (Real.sqrt _), Real.sq_sqrt (by positivity)]
              at hsq
            have hr : Real.sqrt ((u - c) ^ 2 + v ^ 2) = u - c := by nlinarith only [hsq, hc_pos]
            have huc : 0 ≤ u - c := hr ▸ Real.sqrt_nonneg _
            have hsq2 : (u - c) ^ 2 + v ^ 2 = (u - c) ^ 2 := by
              rw [← Real.sq_sqrt (by positivity : 0 ≤ (u - c) ^ 2 + v ^ 2), hr]
            have hv0 : v = 0 := by nlinarith only [hsq2]
            exact ⟨u, by linarith, by rw [hz_eq, hv0, zero_smul, add_zero]⟩
          · rintro ⟨u, hu, rfl⟩
            have hd := hdist u 0
            simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow] at hd
            rw [hd.1, hd.2, Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith), heq_pos]
            ring
        rw [hset]
        exact isPreconnected_Ici.image _ (by fun_prop)
      · by_cases heq_neg : t = -(2 * c)
        · have hset : { z : Point | dist p z - dist q z = t } =
              (fun u : ℝ ↦ m + u • e₁) '' Set.Iic (-c) := by
            ext z
            simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iic]
            constructor
            · intro hz
              obtain ⟨u, v, hz_eq, hdp, hdq⟩ := hcoords z
              rw [hdp, hdq, heq_neg] at hz
              have h1 :
                  Real.sqrt ((u - c) ^ 2 + v ^ 2) = Real.sqrt ((u + c) ^ 2 + v ^ 2) + 2 * c :=
                by linarith
              have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h1
              rw [Real.sq_sqrt (by positivity), add_sq (Real.sqrt _), Real.sq_sqrt (by positivity)]
                at hsq
              have hr : Real.sqrt ((u + c) ^ 2 + v ^ 2) = -(u + c) := by
                nlinarith only [hsq, hc_pos]
              have huc : 0 ≤ -(u + c) := hr ▸ Real.sqrt_nonneg _
              have hsq2 : (u + c) ^ 2 + v ^ 2 = (u + c) ^ 2 := by
                have hsq3 := congrArg (fun x : ℝ ↦ x ^ 2) hr
                rw [Real.sq_sqrt (by positivity)] at hsq3
                linarith only [hsq3]
              have hv0 : v = 0 := by nlinarith only [hsq2]
              exact ⟨u, by linarith, by rw [hz_eq, hv0, zero_smul, add_zero]⟩
            · rintro ⟨u, hu, rfl⟩
              have hd := hdist u 0
              simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                zero_pow] at hd
              have h1 : (u + c) ^ 2 = (-(u + c)) ^ 2 := by ring
              have h2 : (u - c) ^ 2 = (-(u - c)) ^ 2 := by ring
              rw [hd.1, hd.2, h1, h2, Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith),
                heq_neg]
              ring
          rw [hset]
          exact isPreconnected_Iic.image _ (by fun_prop)
        · have habs_lt : |t| < 2 * c := lt_of_le_of_ne hgt (by
            intro habs
            rcases eq_or_eq_neg_of_abs_eq habs with h1 | h2
            · exact heq_pos h1
            · exact heq_neg h2)
          let a : ℝ := t / 2
          have ha_abs : |a| < c := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
          let γ : ℝ → Point := fun v ↦
            m + (a / Real.sqrt (c ^ 2 - a ^ 2) * Real.sqrt ((c ^ 2 - a ^ 2) + v ^ 2)) • e₁ +
              v • e₂
          have hset : { z : Point | dist p z - dist q z = t } = γ '' Set.univ := by
            ext z
            simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
            constructor
            · intro hz
              obtain ⟨u, v, hz_eq, hdp, hdq⟩ := hcoords z
              rw [hdp, hdq] at hz
              have ht_eq : t = 2 * a := by dsimp only [a]; ring
              rw [ht_eq] at hz
              have hu := (hyperbola_branch_iff hc_pos ha_abs).mp hz
              exact ⟨v, by rw [hz_eq, hu]⟩
            · rintro ⟨v, rfl⟩
              have hd := hdist
                (a / Real.sqrt (c ^ 2 - a ^ 2) * Real.sqrt ((c ^ 2 - a ^ 2) + v ^ 2)) v
              have ht_eq : t = 2 * a := by dsimp only [a]; ring
              rw [hd.1, hd.2, ht_eq]
              exact (hyperbola_branch_iff hc_pos ha_abs).mpr rfl
          rw [hset]
          exact isPreconnected_univ.image γ (by unfold γ; fun_prop)

/-! ### Topological helper: superlevel sets of functions with connected level sets -/

/-- If `X` is a connected topological space, `f : X → ℝ` is continuous, and the level set
`{x | f x = t}` is connected and nonempty, then the closed superlevel set `{x | t ≤ f x}` is
connected. -/
theorem isConnected_superlevel_of_isConnected_levelSet {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] {f : X → ℝ} (hf : Continuous f) {t : ℝ}
    (hL : IsConnected { x : X | f x = t }) :
    IsConnected { x : X | t ≤ f x } := by
  have hL_sub : { x : X | f x = t } ⊆ { x : X | t ≤ f x } :=
    fun _ hx ↦ le_of_eq (Eq.symm hx)
  refine ⟨hL.nonempty.mono hL_sub, ?_⟩
  intro V₁ V₂ hV₁ hV₂ hsub hne₁ hne₂
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hL_disj : { x : X | f x = t } ∩ V₁ = ∅ ∨ { x : X | f x = t } ∩ V₂ = ∅ := by
    by_contra hboth
    push Not at hboth
    obtain ⟨x, hxL, hx1, hx2⟩ :=
      hL.isPreconnected V₁ V₂ hV₁ hV₂ (hL_sub.trans hsub) hboth.1 hboth.2
    have hxU : x ∈ { x : X | t ≤ f x } ∩ (V₁ ∩ V₂) := ⟨hL_sub hxL, hx1, hx2⟩
    rw [hempty] at hxU
    exact hxU
  have hclopen_contradiction :
      ∀ (A B : Set X), IsOpen A → IsOpen B → { x : X | t ≤ f x } ⊆ A ∪ B →
        { x : X | t ≤ f x } ∩ (A ∩ B) = ∅ → ({ x : X | t ≤ f x } ∩ B).Nonempty →
        { x : X | f x = t } ∩ B = ∅ → False := by
    intro A B hA hB hAB hdisj hBne hLB
    let W : Set X := { x : X | t ≤ f x } ∩ B
    have hW_closed : IsClosed W := by
      have hWeq : W = { x : X | t ≤ f x } ∩ Aᶜ := by
        ext x
        simp only [W, Set.mem_inter_iff, Set.mem_compl_iff]
        constructor
        · rintro ⟨hxU, hxB⟩
          refine ⟨hxU, fun hxA ↦ ?_⟩
          have hx : x ∈ { x : X | t ≤ f x } ∩ (A ∩ B) := ⟨hxU, hxA, hxB⟩
          rw [hdisj] at hx
          exact hx
        · rintro ⟨hxU, hxA⟩
          rcases hAB hxU with h | h
          · exact absurd h hxA
          · exact ⟨hxU, h⟩
      rw [hWeq]
      exact (isClosed_le continuous_const hf).inter hA.isClosed_compl
    have hW_open : IsOpen W := by
      have hWeq : W = { x : X | t < f x } ∩ B := by
        ext x
        simp only [W, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hxt, hxB⟩
          refine ⟨lt_of_le_of_ne hxt fun heq ↦ ?_, hxB⟩
          have hxL : x ∈ { x : X | f x = t } ∩ B := ⟨heq.symm, hxB⟩
          rw [hLB] at hxL
          exact hxL
        · rintro ⟨hxt, hxB⟩
          exact ⟨le_of_lt hxt, hxB⟩
      rw [hWeq]
      exact (isOpen_lt continuous_const hf).inter hB
    rcases isClopen_iff.mp ⟨hW_closed, hW_open⟩ with hW0 | hWuniv
    · exact hBne.ne_empty hW0
    · obtain ⟨x, hxL⟩ := hL.nonempty
      have hxW : x ∈ W := hWuniv.symm ▸ Set.mem_univ x
      have hxLB : x ∈ { x : X | f x = t } ∩ B := ⟨hxL, hxW.2⟩
      rw [hLB] at hxLB
      exact hxLB
  rcases hL_disj with h1 | h2
  · exact hclopen_contradiction V₂ V₁ hV₂ hV₁ (by rwa [Set.union_comm])
      (by rwa [Set.inter_comm V₂ V₁]) hne₁ h1
  · exact hclopen_contradiction V₁ V₂ hV₁ hV₂ hsub hempty hne₂ h2

/-! ### Section 2: Lemma 2.1, Lemma 2.2, and Theorem 2.3 -/

/-- **Lemma 2.1 (`lem:1`)**: If the five intersections `H(a,b) ∩ H(b,c) ∩ H(c,a)`,
`h(a,b) ∩ h(b,c) ∩ h(c,a)`, `H(a,b) ∩ h(a,b)`, `H(b,c) ∩ h(b,c)`, and `H(c,a) ∩ h(c,a)` are all
nonempty, then `{(a, a'), (b, b'), (c, c')}` is a max-sum matching of `{a, b, c}` and
`{a', b', c'}`. -/
theorem lemma_one (d : Point → Point → ℝ) (a b c a' b' c' : Point)
    (hH : (upperRegion d a b b' ∩ upperRegion d b c c' ∩ upperRegion d c a a').Nonempty)
    (hh : (lowerRegion d a b a' ∩ lowerRegion d b c b' ∩ lowerRegion d c a c').Nonempty)
    (hab : (upperRegion d a b b' ∩ lowerRegion d a b a').Nonempty)
    (hbc : (upperRegion d b c c' ∩ lowerRegion d b c b').Nonempty)
    (hca : (upperRegion d c a a' ∩ lowerRegion d c a c').Nonempty) :
    IsMaxSumTriple d a b c a' b' c' := by
  rw [isMaxSumTriple_iff]
  obtain ⟨z₁, ⟨hz₁ab, hz₁bc⟩, hz₁ca⟩ := hH
  obtain ⟨z₂, ⟨hz₂ab, hz₂bc⟩, hz₂ca⟩ := hh
  obtain ⟨z₃, hz₃H, hz₃h⟩ := hab
  obtain ⟨z₄, hz₄H, hz₄h⟩ := hbc
  obtain ⟨z₅, hz₅H, hz₅h⟩ := hca
  rw [mem_upperRegion_iff] at hz₁ab hz₁bc hz₁ca hz₃H hz₄H hz₅H
  rw [mem_lowerRegion_iff] at hz₂ab hz₂bc hz₂ca hz₃h hz₄h hz₅h
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Core half of Lemma 2.2: under continuity and property P4, a 6-point max-sum matching yields a
nonempty triple intersection `H(a, b) ∩ H(b, c) ∩ H(c, a)`. -/
private lemma upperRegion_triple_nonempty {d : Point → Point → ℝ}
    (hcont : Continuous (Function.uncurry d))
    (hP4 : ∀ p q : Point, p ≠ q → ∀ t : ℝ, IsPreconnected { z : Point | d p z - d q z = t })
    {a b c a' b' c' : Point} (hmax : IsMaxSumTriple d a b c a' b' c') :
    (upperRegion d a b b' ∩ upperRegion d b c c' ∩ upperRegion d c a a').Nonempty := by
  rw [isMaxSumTriple_iff] at hmax
  obtain ⟨hcyc₁, _, hswap_ab, hswap_bc, hswap_ca⟩ := hmax
  have ha'_ab : a' ∈ upperRegion d a b b' := by rw [mem_upperRegion_iff]; linarith
  have hb'_bc : b' ∈ upperRegion d b c c' := by rw [mem_upperRegion_iff]; linarith
  have hc'_ca : c' ∈ upperRegion d c a a' := by rw [mem_upperRegion_iff]; linarith
  by_cases ha' : a' ∈ upperRegion d b c c'
  · exact ⟨a', ⟨ha'_ab, ha'⟩, self_mem_upperRegion d c a a'⟩
  by_cases hb' : b' ∈ upperRegion d c a a'
  · exact ⟨b', ⟨self_mem_upperRegion d a b b', hb'_bc⟩, hb'⟩
  by_cases hc' : c' ∈ upperRegion d a b b'
  · exact ⟨c', ⟨hc', self_mem_upperRegion d b c c'⟩, hc'_ca⟩
  have hab : a ≠ b := by
    rintro rfl
    apply hc'
    simp only [mem_upperRegion_iff, sub_self, le_refl]
  have hbc : b ≠ c := by
    rintro rfl
    apply ha'
    simp only [mem_upperRegion_iff, sub_self, le_refl]
  let f₁ : Point → ℝ := fun z ↦ d a z - d b z
  let f₂ : Point → ℝ := fun z ↦ d b z - d c z
  let t₁ : ℝ := d a b' - d b b'
  let t₂ : ℝ := d b c' - d c c'
  have hf₁ : Continuous f₁ :=
    (hcont.comp (continuous_const.prodMk continuous_id)).sub
      (hcont.comp (continuous_const.prodMk continuous_id))
  have hf₂ : Continuous f₂ :=
    (hcont.comp (continuous_const.prodMk continuous_id)).sub
      (hcont.comp (continuous_const.prodMk continuous_id))
  have hL₁_conn : IsConnected { z : Point | f₁ z = t₁ } :=
    ⟨⟨b', rfl⟩, hP4 a b hab t₁⟩
  have hH₁_eq : upperRegion d a b b' = { z : Point | t₁ ≤ f₁ z } := by
    ext z
    exact mem_upperRegion_iff d a b b' z
  have hH₁_conn : IsConnected (upperRegion d a b b') := by
    rw [hH₁_eq]
    exact isConnected_superlevel_of_isConnected_levelSet hf₁ hL₁_conn
  have hfa' : f₂ a' < t₂ := by
    rw [mem_upperRegion_iff, not_le] at ha'
    exact ha'
  have hfb' : t₂ ≤ f₂ b' := (mem_upperRegion_iff d b c c' b').mp hb'_bc
  have hw_img : t₂ ∈ f₂ '' upperRegion d a b b' :=
    hH₁_conn.isPreconnected.intermediate_value ha'_ab (self_mem_upperRegion d a b b')
      hf₂.continuousOn ⟨hfa'.le, hfb'⟩
  obtain ⟨w, hwH₁, hwf₂⟩ := hw_img
  have hL₂_pre : IsPreconnected { z : Point | f₂ z = t₂ } := hP4 b c hbc t₂
  have hfc' : f₁ c' < t₁ := by
    rw [mem_upperRegion_iff, not_le] at hc'
    exact hc'
  have hfw : t₁ ≤ f₁ w := (mem_upperRegion_iff d a b b' w).mp hwH₁
  have hz_img : t₁ ∈ f₁ '' { z : Point | f₂ z = t₂ } :=
    hL₂_pre.intermediate_value rfl hwf₂ hf₁.continuousOn ⟨hfc'.le, hfw⟩
  obtain ⟨z, hzf₂, hzf₁⟩ := hz_img
  change d b z - d c z = d b c' - d c c' at hzf₂
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_upperRegion_iff]; exact le_of_eq hzf₁.symm
  · rw [mem_upperRegion_iff]; exact le_of_eq hzf₂.symm
  · rw [mem_upperRegion_iff]
    dsimp only [f₁, t₁] at hzf₁
    linarith

/-- **Lemma 2.2 (`lem:2`)**: If `d` is a continuous semi-metric on `ℝ²` satisfying properties
P1--P4 and `{(a, a'), (b, b'), (c, c')}` is a max-sum matching of `{a, b, c}` and `{a', b', c'}`,
then the five intersections `H(a,b) ∩ H(b,c) ∩ H(c,a)`, `h(a,b) ∩ h(b,c) ∩ h(c,a)`,
`H(a,b) ∩ h(a,b)`, `H(b,c) ∩ h(b,c)`, and `H(c,a) ∩ h(c,a)` are all nonempty. -/
theorem lemma_two {d : Point → Point → ℝ} (hd : IsAdmissibleSemiMetric d)
    {a b c a' b' c' : Point} (hmax : IsMaxSumTriple d a b c a' b' c') :
    (upperRegion d a b b' ∩ upperRegion d b c c' ∩ upperRegion d c a a').Nonempty ∧
    (lowerRegion d a b a' ∩ lowerRegion d b c b' ∩ lowerRegion d c a c').Nonempty ∧
    (upperRegion d a b b' ∩ lowerRegion d a b a').Nonempty ∧
    (upperRegion d b c c' ∩ lowerRegion d b c b').Nonempty ∧
    (upperRegion d c a a' ∩ lowerRegion d c a c').Nonempty := by
  have hH : (upperRegion d a b b' ∩ upperRegion d b c c' ∩ upperRegion d c a a').Nonempty :=
    upperRegion_triple_nonempty hd.continuous hd.levelSet_connected hmax
  have hmax_rev : IsMaxSumTriple d a c b a' c' b' := by
    rw [isMaxSumTriple_iff] at hmax ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hmax
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hH_rev := upperRegion_triple_nonempty hd.continuous hd.levelSet_connected hmax_rev
  have hh : (lowerRegion d a b a' ∩ lowerRegion d b c b' ∩ lowerRegion d c a c').Nonempty := by
    obtain ⟨z, ⟨hz₁, hz₂⟩, hz₃⟩ := hH_rev
    rw [← lowerRegion_eq_upperRegion_swap] at hz₁ hz₂ hz₃
    exact ⟨z, ⟨hz₃, hz₂⟩, hz₁⟩
  rw [isMaxSumTriple_iff] at hmax
  obtain ⟨_, _, hswap_ab, hswap_bc, hswap_ca⟩ := hmax
  refine ⟨hH, hh, ?_, ?_, ?_⟩
  · exact ⟨a', by rw [mem_upperRegion_iff]; linarith, self_mem_lowerRegion d a b a'⟩
  · exact ⟨b', by rw [mem_upperRegion_iff]; linarith, self_mem_lowerRegion d b c b'⟩
  · exact ⟨c', by rw [mem_upperRegion_iff]; linarith, self_mem_lowerRegion d c a c'⟩

/-- **Theorem 2.3 (`theo:characterization`)**: Under any continuous semi-metric `d` on `ℝ²`
satisfying properties P1--P4, the matching `{(a, a'), (b, b'), (c, c')}` is a max-sum matching of
`{a, b, c}` and `{a', b', c'}` if and only if the five intersections `H(a,b) ∩ H(b,c) ∩ H(c,a)`,
`h(a,b) ∩ h(b,c) ∩ h(c,a)`, `H(a,b) ∩ h(a,b)`, `H(b,c) ∩ h(b,c)`, and `H(c,a) ∩ h(c,a)` are all
nonempty. -/
theorem theorem_characterization {d : Point → Point → ℝ} (hd : IsAdmissibleSemiMetric d)
    (a b c a' b' c' : Point) :
    IsMaxSumTriple d a b c a' b' c' ↔
      (upperRegion d a b b' ∩ upperRegion d b c c' ∩ upperRegion d c a a').Nonempty ∧
      (lowerRegion d a b a' ∩ lowerRegion d b c b' ∩ lowerRegion d c a c').Nonempty ∧
      (upperRegion d a b b' ∩ lowerRegion d a b a').Nonempty ∧
      (upperRegion d b c c' ∩ lowerRegion d b c b').Nonempty ∧
      (upperRegion d c a a' ∩ lowerRegion d c a c').Nonempty :=
  ⟨lemma_two hd, fun ⟨hH, hh, hab, hbc, hca⟩ ↦ lemma_one d a b c a' b' c' hH hh hab hbc hca⟩

/-! ### Non-degenerate intended-domain witness for Theorem 2.3 -/

/-- Non-degenerate intended-domain witness for `theorem_characterization`: three non-collinear red
points and three distinct blue points forming a max-sum matching under Euclidean distance `dist`. -/
theorem theorem_characterization_witness :
    ∃ a b c a' b' c' : Point,
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      IsAdmissibleSemiMetric (dist : Point → Point → ℝ) ∧
      IsMaxSumTriple (dist : Point → Point → ℝ) a b c a' b' c' := by
  let a : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let b : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  let c : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, -1]
  let a' : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0]
  let b' : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -1]
  let c' : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  refine ⟨a, b, c, a', b', c', ?_, ?_, ?_, dist_isAdmissibleSemiMetric, ?_⟩
  · intro h
    have h0 := congrArg (fun p : Point ↦ p 0) h
    norm_num [a, b] at h0
  · intro h
    have h0 := congrArg (fun p : Point ↦ p 0) h
    norm_num [b, c] at h0
  · intro h
    have h0 := congrArg (fun p : Point ↦ p 0) h
    norm_num [c, a] at h0
  · have hnorm : ∀ (x y : ℝ),
        ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
      intro x y
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      rfl
    have hd : ∀ (x₁ y₁ x₂ y₂ : ℝ),
        dist ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x₁, y₁])
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x₂, y₂]) =
          Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
      intro x₁ y₁ x₂ y₂
      rw [dist_eq_norm]
      have hsub : (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x₁, y₁] -
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x₂, y₂] =
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x₁ - x₂, y₁ - y₂] := by
        ext i; fin_cases i <;> simp
      rw [hsub, hnorm]
    rw [isMaxSumTriple_iff]
    have haa' : dist a a' = 2 := by
      rw [hd]
      have h4 : (1 - (-1 : ℝ)) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 := by norm_num
      rw [h4, Real.sqrt_sq (by norm_num)]
    have hbb' : dist b b' = 2 := by
      rw [hd]
      have h4 : (0 - 0 : ℝ) ^ 2 + (1 - (-1)) ^ 2 = 2 ^ 2 := by norm_num
      rw [h4, Real.sqrt_sq (by norm_num)]
    have hcc' : dist c c' = Real.sqrt 8 := by rw [hd]; norm_num
    have hab' : dist a b' = Real.sqrt 2 := by rw [hd]; norm_num
    have hba' : dist b a' = Real.sqrt 2 := by rw [hd]; norm_num
    have hbc' : dist b c' = 1 := by rw [hd]; norm_num
    have hcb' : dist c b' = 1 := by rw [hd]; norm_num
    have hca' : dist c a' = 1 := by rw [hd]; norm_num
    have hac' : dist a c' = 1 := by rw [hd]; norm_num
    have hsq2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq8 : 2 < Real.sqrt 8 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Papers.arxiv_2403_08977
