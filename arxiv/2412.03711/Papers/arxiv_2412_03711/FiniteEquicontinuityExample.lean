module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Gołębiowski, "Remetrizing
   dynamical systems to control distances of points in time", arXiv:2412.03711,
   https://arxiv.org/abs/2412.03711. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Connected.LocallyConnected
public import Papers.arxiv_2412_03711.Equicontinuity

/-!
# Powerwise Equicontinuity Counterexamples and the Finite Equicontinuity Problem

Counterexample families on `ℕ₁ × ℝ = Set.Ioi (0 : ℕ) × ℝ` separating `k`-fold equicontinuity in a
compatible metric from `(k + 1)`-fold equicontinuity in every compatible metric, together with the
open powerwise-to-finite equicontinuity problem and its affirmative resolution on compact
metrizable spaces for Krzysztof Gołębiowski, *Remetrizing dynamical systems to control distances of
points in time* (`arXiv:2412.03711`, 2025-03-19), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03711.PosNatPlane`, `locallyCompactSpace_posNatPlane`,
  `locallyConnectedSpace_posNatPlane`, `separableSpace_posNatPlane`,
  `metrizableSpace_posNatPlane`: `ℕ₁ × ℝ` and its topological properties.
* `Papers.arxiv_2412_03711.dilationAt`, `contractionSwap`, `baseExampleFamily`, `exampleFamily`:
  vertical dilations, contractions with transposition, and the families `𝓕_k` on `ℕ₁ × ℝ`.
* `Papers.arxiv_2412_03711.verticalCutDist`, `verticalCutMetricSpace`: the compatible metric `d`
  on `ℕ₁ × ℝ` bounding vertical fiber diameters by `1 / a`.
* `Papers.arxiv_2412_03711.not_equicontinuous_familyPow_succ_exampleFamily`,
  `equicontinuous_familyPow_exampleFamily`,
  `exists_compatible_equicontinuous_familyPow_and_not_succ`: `𝓕_k^k` is equicontinuous with
  respect to `d`, whereas `𝓕_k^{k+1}` is not equicontinuous in any compatible metric on `ℕ₁ × ℝ`.
* `Papers.arxiv_2412_03711.HasPowerwiseCompatibleEquicontinuity`,
  `HasFinitelyEquicontinuousMetric`, `PowerwiseEquicontinuityProblem`,
  `hasPowerwiseCompatibleEquicontinuity_iff_of_compactSpace`: the open powerwise-to-finite
  equicontinuity problem and its affirmative equivalence on compact metrizable spaces.

## Source correspondence

* Carrier `X = ℕ₁ × ℝ` and topological properties (`main.tex`,
  lines 285–288): `PosNatPlane`, `locallyCompactSpace_posNatPlane`,
  `locallyConnectedSpace_posNatPlane`, `separableSpace_posNatPlane`,
  `metrizableSpace_posNatPlane`.
* Counterexample family `𝓕_k` and compatible metric `d`
  (`main.tex`, lines 287–343): `dilationAt`, `contractionSwap`,
  `baseExampleFamily`, `exampleFamily`, `verticalCutDist`, `verticalCutMetricSpace`,
  `isCompatibleMetric_verticalCutMetricSpace`, `not_equicontinuous_familyPow_succ_exampleFamily`,
  `equicontinuous_familyPow_exampleFamily`,
  `exists_compatible_equicontinuous_familyPow_and_not_succ`.
* Compact-case equivalence and open problem (`main.tex`,
  lines 283, 347–349): `HasPowerwiseCompatibleEquicontinuity`, `HasFinitelyEquicontinuousMetric`,
  `PowerwiseEquicontinuityProblem`,
  `HasFinitelyEquicontinuousMetric.hasPowerwiseCompatibleEquicontinuity`,
  `hasPowerwiseCompatibleEquicontinuity_iff_of_compactSpace`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2412_03711

open Filter Set Topology
open scoped NNReal ENNReal Uniformity

/-! ### Carrier `ℕ₁ × ℝ` and its topological properties -/

/-- The product space `ℕ₁ × ℝ` of positive natural numbers `Set.Ioi (0 : ℕ)` with the real line. -/
abbrev PosNatPlane : Type := Set.Ioi (0 : ℕ) × ℝ

/-- `ℕ₁ × ℝ` is locally compact. -/
theorem locallyCompactSpace_posNatPlane : LocallyCompactSpace (Set.Ioi (0 : ℕ) × ℝ) := by
  have _ : LocallyCompactSpace (Set.Ioi (0 : ℕ)) := (isOpen_discrete _).locallyCompactSpace
  infer_instance

/-- `ℕ₁ × ℝ` is locally connected. -/
theorem locallyConnectedSpace_posNatPlane : LocallyConnectedSpace (Set.Ioi (0 : ℕ) × ℝ) :=
  inferInstance

/-- `ℕ₁ × ℝ` is separable. -/
theorem separableSpace_posNatPlane : TopologicalSpace.SeparableSpace (Set.Ioi (0 : ℕ) × ℝ) :=
  inferInstance

/-- `ℕ₁ × ℝ` is metrizable. -/
theorem metrizableSpace_posNatPlane : TopologicalSpace.MetrizableSpace (Set.Ioi (0 : ℕ) × ℝ) :=
  inferInstance

/-! ### Dilations, contractions with transposition, and the families `𝓕_k` -/

/-- Vertical dilation at fiber `n ∈ ℕ₁`, scaling `(n, b)` to `(n, n · b)` and fixing all other
fibers. -/
def dilationAt (n : Set.Ioi (0 : ℕ)) (p : Set.Ioi (0 : ℕ) × ℝ) : Set.Ioi (0 : ℕ) × ℝ :=
  if p.1 = n then (p.1, ((n : ℕ) : ℝ) * p.2) else p

theorem dilationAt_def (n : Set.Ioi (0 : ℕ)) :
    dilationAt n = fun p : Set.Ioi (0 : ℕ) × ℝ ↦
      if p.1 = n then (p.1, ((n : ℕ) : ℝ) * p.2) else p := by rfl

@[simp, grind =]
theorem dilationAt_apply (n : Set.Ioi (0 : ℕ)) (p : Set.Ioi (0 : ℕ) × ℝ) :
    dilationAt n p = if p.1 = n then (p.1, ((n : ℕ) : ℝ) * p.2) else p := by rfl

/-- Dilation at fiber `1` is the identity map on `ℕ₁ × ℝ`. -/
theorem dilationAt_one : dilationAt ⟨1, Nat.zero_lt_one⟩ = id := by
  funext ⟨a, b⟩; simp only [dilationAt_apply, id_eq]; split_ifs with h <;> simp

/-- Contraction with fiber transposition between `n` and `m` (`n, m ∈ ℕ₁`) with exponent parameter
`k`, swapping fibers `n` and `m` while scaling their vertical coordinates by `m^{-(k - 2) / 2}` and
fixing all other fibers. -/
noncomputable def contractionSwap (k : ℕ) (n m : Set.Ioi (0 : ℕ))
    (p : Set.Ioi (0 : ℕ) × ℝ) : Set.Ioi (0 : ℕ) × ℝ :=
  if p.1 = n then (m, p.2 * ((m : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2)))
  else if p.1 = m then (n, p.2 * ((m : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2))) else p

theorem contractionSwap_def (k : ℕ) (n m : Set.Ioi (0 : ℕ)) :
    contractionSwap k n m = fun p : Set.Ioi (0 : ℕ) × ℝ ↦
      if p.1 = n then (m, p.2 * ((m : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2)))
      else if p.1 = m then (n, p.2 * ((m : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2))) else p := by rfl

@[simp, grind =]
theorem contractionSwap_apply (k : ℕ) (n m : Set.Ioi (0 : ℕ)) (p : Set.Ioi (0 : ℕ) × ℝ) :
    contractionSwap k n m p =
      if p.1 = n then (m, p.2 * ((m : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2)))
      else if p.1 = m then (n, p.2 * ((m : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2))) else p := by rfl

/-- The base family `{f_n : n ∈ ℕ₁} ∪ {f_{n, m} : n, m ∈ ℕ₁, n < m}` for parameter `k`. -/
def baseExampleFamily (k : ℕ) : Set (Set.Ioi (0 : ℕ) × ℝ → Set.Ioi (0 : ℕ) × ℝ) :=
  Set.range dilationAt ∪ {f | ∃ n m : Set.Ioi (0 : ℕ), n < m ∧ f = contractionSwap k n m}

theorem baseExampleFamily_def (k : ℕ) :
    baseExampleFamily k =
      Set.range dilationAt ∪ {f | ∃ n m : Set.Ioi (0 : ℕ), n < m ∧ f = contractionSwap k n m} := by
  rfl

@[simp, grind =]
theorem mem_baseExampleFamily_iff {k : ℕ} {f : Set.Ioi (0 : ℕ) × ℝ → Set.Ioi (0 : ℕ) × ℝ} :
    f ∈ baseExampleFamily k ↔
      (∃ n : Set.Ioi (0 : ℕ), dilationAt n = f) ∨
        ∃ n m : Set.Ioi (0 : ℕ), n < m ∧ f = contractionSwap k n m := by rfl

/-- For every `k ∈ ℕ`, the family `𝓕_k` of self-maps of `ℕ₁ × ℝ`, given by `baseExampleFamily k`
for `k ≥ 2`, `(baseExampleFamily 2)^2` for `k = 1`, and `(baseExampleFamily 2)^3` for `k = 0`. -/
def exampleFamily : ℕ → Set (Set.Ioi (0 : ℕ) × ℝ → Set.Ioi (0 : ℕ) × ℝ)
  | 0 => familyPow (baseExampleFamily 2) 3
  | 1 => familyPow (baseExampleFamily 2) 2
  | k + 2 => baseExampleFamily (k + 2)

@[simp, grind =]
theorem exampleFamily_zero : exampleFamily 0 = familyPow (baseExampleFamily 2) 3 := by rfl

@[simp, grind =]
theorem exampleFamily_one : exampleFamily 1 = familyPow (baseExampleFamily 2) 2 := by rfl

@[simp, grind =]
theorem exampleFamily_add_two (k : ℕ) : exampleFamily (k + 2) = baseExampleFamily (k + 2) := by rfl

/-! ### Compatible metric `d` with truncated vertical fibers -/

/-- Distance function `d((a, b), (c, y))` on `ℕ₁ × ℝ`, equal to `min(1 / a, |b - y|)` on the same
fiber `a = c` and `|a - c| + min(1 / a, |b|) + min(1 / c, |y|)` across distinct fibers `a ≠ c`. -/
noncomputable def verticalCutDist (p q : Set.Ioi (0 : ℕ) × ℝ) : ℝ :=
  if p.1 = q.1 then min (1 / ((p.1 : ℕ) : ℝ)) |p.2 - q.2|
  else |((p.1 : ℕ) : ℝ) - ((q.1 : ℕ) : ℝ)| +
    min (1 / ((p.1 : ℕ) : ℝ)) |p.2| + min (1 / ((q.1 : ℕ) : ℝ)) |q.2|

theorem verticalCutDist_def :
    verticalCutDist = fun p q : Set.Ioi (0 : ℕ) × ℝ ↦
      if p.1 = q.1 then min (1 / ((p.1 : ℕ) : ℝ)) |p.2 - q.2|
      else |((p.1 : ℕ) : ℝ) - ((q.1 : ℕ) : ℝ)| +
        min (1 / ((p.1 : ℕ) : ℝ)) |p.2| + min (1 / ((q.1 : ℕ) : ℝ)) |q.2| := by rfl

@[simp, grind =]
theorem verticalCutDist_apply (p q : Set.Ioi (0 : ℕ) × ℝ) :
    verticalCutDist p q =
      if p.1 = q.1 then min (1 / ((p.1 : ℕ) : ℝ)) |p.2 - q.2|
      else |((p.1 : ℕ) : ℝ) - ((q.1 : ℕ) : ℝ)| +
        min (1 / ((p.1 : ℕ) : ℝ)) |p.2| + min (1 / ((q.1 : ℕ) : ℝ)) |q.2| := by rfl

private lemma pos_inv_coe_posNat (a : Set.Ioi (0 : ℕ)) : (0 : ℝ) < 1 / ((a : ℕ) : ℝ) := by
  have ha : (0 : ℝ) < ((a : ℕ) : ℝ) := Nat.cast_pos.mpr a.2; positivity

private lemma inv_coe_posNat_le_one (a : Set.Ioi (0 : ℕ)) : 1 / ((a : ℕ) : ℝ) ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt a.2) (by positivity)

private lemma nonneg_min_inv_abs (p : Set.Ioi (0 : ℕ) × ℝ) :
    0 ≤ min (1 / ((p.1 : ℕ) : ℝ)) |p.2| :=
  le_min (pos_inv_coe_posNat p.1).le (abs_nonneg _)

private lemma one_le_abs_sub_of_ne {a c : Set.Ioi (0 : ℕ)} (h : a ≠ c) :
    (1 : ℝ) ≤ |((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)| := by
  rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr h) with hlt | hgt
  · have hle : ((a : ℕ) : ℝ) + 1 ≤ ((c : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · have hle : ((c : ℕ) : ℝ) + 1 ≤ ((a : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    rw [abs_of_nonneg (by linarith)]; linarith

private lemma min_le_min_add_min {C x y z : ℝ} (hC : 0 ≤ C) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxyz : x ≤ y + z) : min C x ≤ min C y + min C z := by
  rcases le_total C y with hCy | hyC
  · linarith [le_min hC hz, min_le_left C x, min_eq_left hCy]
  · rcases le_total C z with hCz | hzC
    · linarith [le_min hC hy, min_le_left C x, min_eq_left hCz]
    · linarith [min_le_right C x, min_eq_right hyC, min_eq_right hzC]

private lemma verticalCutDist_self (p : Set.Ioi (0 : ℕ) × ℝ) : verticalCutDist p p = 0 := by simp

private lemma verticalCutDist_comm (p q : Set.Ioi (0 : ℕ) × ℝ) :
    verticalCutDist p q = verticalCutDist q p := by
  simp only [verticalCutDist_apply]
  by_cases hpq : p.1 = q.1
  · rw [ite_eq_left hpq, ite_eq_left hpq.symm, hpq, abs_sub_comm]
  · rw [ite_eq_right hpq, ite_eq_right (Ne.symm hpq), abs_sub_comm]; ring

private lemma verticalCutDist_triangle (p q r : Set.Ioi (0 : ℕ) × ℝ) :
    verticalCutDist p r ≤ verticalCutDist p q + verticalCutDist q r := by
  simp only [verticalCutDist_apply]
  by_cases hpq : p.1 = q.1
  · by_cases hqr : q.1 = r.1
    · rw [ite_eq_left (hpq.trans hqr), ite_eq_left hpq, ite_eq_left hqr, ← hpq]
      exact min_le_min_add_min (pos_inv_coe_posNat p.1).le (abs_nonneg _) (abs_nonneg _)
        (abs_sub_le p.2 q.2 r.2)
    · have hpr : p.1 ≠ r.1 := fun h ↦ hqr (hpq.symm.trans h)
      rw [ite_eq_right hpr, ite_eq_left hpq, ite_eq_right hqr, ← hpq]
      linarith [min_le_min_add_min (pos_inv_coe_posNat p.1).le (abs_nonneg _) (abs_nonneg _)
        (by simpa using abs_add_le (p.2 - q.2) q.2 : |p.2| ≤ |p.2 - q.2| + |q.2|)]
  · by_cases hqr : q.1 = r.1
    · have hpr : p.1 ≠ r.1 := fun h ↦ hpq (h.trans hqr.symm)
      rw [ite_eq_right hpr, ite_eq_right hpq, ite_eq_left hqr, hqr]
      linarith [min_le_min_add_min (pos_inv_coe_posNat r.1).le (abs_nonneg _) (abs_nonneg _)
        (by simpa [abs_sub_comm] using abs_add_le q.2 (r.2 - q.2) : |r.2| ≤ |q.2| + |q.2 - r.2|)]
    · by_cases hpr : p.1 = r.1
      · rw [ite_eq_left hpr, ite_eq_right hpq, ite_eq_right hqr]
        linarith [(min_le_left (1 / ((p.1 : ℕ) : ℝ)) |p.2 - r.2|).trans
          (inv_coe_posNat_le_one p.1), one_le_abs_sub_of_ne hpq, one_le_abs_sub_of_ne hqr,
          nonneg_min_inv_abs p, nonneg_min_inv_abs q, nonneg_min_inv_abs r]
      · rw [ite_eq_right hpr, ite_eq_right hpq, ite_eq_right hqr]
        linarith [abs_sub_le ((p.1 : ℕ) : ℝ) ((q.1 : ℕ) : ℝ) ((r.1 : ℕ) : ℝ), nonneg_min_inv_abs q]

private lemma eq_of_verticalCutDist_eq_zero {p q : Set.Ioi (0 : ℕ) × ℝ}
    (h : verticalCutDist p q = 0) : p = q := by
  simp only [verticalCutDist_apply] at h
  by_cases hpq : p.1 = q.1
  · rw [ite_eq_left hpq] at h
    have habs : |p.2 - q.2| = 0 := by
      rcases min_cases (1 / ((p.1 : ℕ) : ℝ)) |p.2 - q.2| with ⟨hm, _⟩ | ⟨hm, _⟩
      · linarith [pos_inv_coe_posNat p.1]
      · exact hm.symm.trans h
    exact Prod.ext hpq (sub_eq_zero.mp (abs_eq_zero.mp habs))
  · rw [ite_eq_right hpq] at h
    linarith [one_le_abs_sub_of_ne hpq, nonneg_min_inv_abs p, nonneg_min_inv_abs q]

private lemma verticalCutDist_lt_iff_of_le_min {p q : Set.Ioi (0 : ℕ) × ℝ} {r : ℝ}
    (hr : r ≤ min 1 (1 / ((p.1 : ℕ) : ℝ))) :
    verticalCutDist p q < r ↔ q.1 = p.1 ∧ |q.2 - p.2| < r := by
  simp only [verticalCutDist_apply]
  constructor
  · intro hlt
    by_cases hpq : p.1 = q.1
    · rw [ite_eq_left hpq] at hlt
      have hr2 : r ≤ 1 / ((p.1 : ℕ) : ℝ) := hr.trans (min_le_right _ _)
      have habs : |p.2 - q.2| < r := by
        rcases min_cases (1 / ((p.1 : ℕ) : ℝ)) |p.2 - q.2| with ⟨hm, _⟩ | ⟨hm, _⟩
        · linarith
        · rwa [← hm]
      exact ⟨hpq.symm, by simpa [abs_sub_comm] using habs⟩
    · rw [ite_eq_right hpq] at hlt
      linarith [hr.trans (min_le_left _ _), one_le_abs_sub_of_ne hpq,
        nonneg_min_inv_abs p, nonneg_min_inv_abs q]
  · rintro ⟨hqp, habs⟩
    rw [ite_eq_left hqp.symm, abs_sub_comm]
    exact lt_of_le_of_lt (min_le_right _ _) habs

/-- The compatible metric space structure `d` on `ℕ₁ × ℝ` induced by `verticalCutDist`. -/
@[instance_reducible]
noncomputable def verticalCutMetricSpace : MetricSpace (Set.Ioi (0 : ℕ) × ℝ) :=
  MetricSpace.ofDistTopology verticalCutDist verticalCutDist_self verticalCutDist_comm
    verticalCutDist_triangle
    (fun s ↦ by
      constructor
      · intro hs p hp
        rcases mem_nhds_prod_iff.mp (hs.mem_nhds hp) with ⟨u, hu, v, hv, huv⟩
        rcases Metric.mem_nhds_iff.mp hv with ⟨ε, hε, hball⟩
        let r := min ε (min 1 (1 / ((p.1 : ℕ) : ℝ)))
        refine ⟨r, lt_min hε (lt_min zero_lt_one (pos_inv_coe_posNat p.1)), fun q hq ↦ huv ?_⟩
        rcases (verticalCutDist_lt_iff_of_le_min (min_le_right _ _)).mp hq with ⟨hq1, hq2⟩
        exact ⟨hq1 ▸ mem_of_mem_nhds hu,
          hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hq2.trans_le (min_le_left _ _))⟩
      · intro hs
        rw [isOpen_iff_mem_nhds]
        intro p hp
        rcases hs p hp with ⟨ε, hε, hball⟩
        let r := min ε (min 1 (1 / ((p.1 : ℕ) : ℝ)))
        have hr : 0 < r := lt_min hε (lt_min zero_lt_one (pos_inv_coe_posNat p.1))
        have hu : ({p.1} : Set (Set.Ioi (0 : ℕ))) ∈ 𝓝 p.1 := (isOpen_discrete _).mem_nhds rfl
        refine mem_of_superset (prod_mem_nhds hu (Metric.ball_mem_nhds p.2 hr)) ?_
        rintro q ⟨hq1, hq2⟩
        rw [Metric.mem_ball, Real.dist_eq] at hq2
        exact hball _ (((verticalCutDist_lt_iff_of_le_min (min_le_right _ _)).mpr
          ⟨mem_singleton_iff.mp hq1, hq2⟩).trans_le (min_le_left _ _)))
    (fun _ _ ↦ eq_of_verticalCutDist_eq_zero)

@[simp, grind =]
theorem verticalCutMetricSpace_dist (p q : Set.Ioi (0 : ℕ) × ℝ) :
    verticalCutMetricSpace.dist p q = verticalCutDist p q := by rfl

/-- `verticalCutMetricSpace` induces the standard product topology on `ℕ₁ × ℝ`. -/
theorem isCompatibleMetric_verticalCutMetricSpace :
    IsCompatibleMetric verticalCutMetricSpace := by
  rw [isCompatibleMetric_iff]; rfl

/-! ### Non-equicontinuity of `𝓕_k^{k + 1}` for any compatible metric -/

private lemma id_mem_baseExampleFamily (k : ℕ) : id ∈ baseExampleFamily k :=
  Or.inl ⟨⟨1, Nat.zero_lt_one⟩, dilationAt_one⟩

private lemma familyPow_subset_succ_of_id_mem {X : Type*} {F : Set (X → X)} (hid : id ∈ F)
    (n : ℕ) : familyPow F n ⊆ familyPow F (n + 1) :=
  fun g hg ↦ (familyPow_succ F n).symm ▸ ⟨id, hid, g, hg, Function.id_comp g⟩

private lemma iterate_dilationAt_apply_self (m : Set.Ioi (0 : ℕ)) (j : ℕ) (b : ℝ) :
    ((dilationAt m)^[j]) (m, b) = (m, ((m : ℕ) : ℝ) ^ j * b) := by
  induction j generalizing b with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, dilationAt_apply, ite_eq_left rfl, ih]
    ext <;> simp [pow_succ, mul_assoc, mul_comm]

private lemma conj_dilation_mem_familyPow_base (j : ℕ) {m : Set.Ioi (0 : ℕ)}
    (hm : (⟨1, Nat.zero_lt_one⟩ : Set.Ioi (0 : ℕ)) < m) :
    contractionSwap (j + 2) ⟨1, Nat.zero_lt_one⟩ m ∘ ((dilationAt m)^[j + 1]) ∘
        contractionSwap (j + 2) ⟨1, Nat.zero_lt_one⟩ m ∈
      familyPow (baseExampleFamily (j + 2)) (j + 3) := by
  have hc : contractionSwap (j + 2) ⟨1, Nat.zero_lt_one⟩ m ∈ baseExampleFamily (j + 2) :=
    Or.inr ⟨_, m, hm, rfl⟩
  have hc1 : contractionSwap (j + 2) ⟨1, Nat.zero_lt_one⟩ m ∈
      familyPow (baseExampleFamily (j + 2)) 1 := by rwa [familyPow_one]
  have hsub : ({dilationAt m} : Set (Set.Ioi (0 : ℕ) × ℝ → Set.Ioi (0 : ℕ) × ℝ)) ⊆
      baseExampleFamily (j + 2) := singleton_subset_iff.mpr (Or.inl ⟨m, rfl⟩)
  have hd : ((dilationAt m)^[j + 1]) ∈ familyPow (baseExampleFamily (j + 2)) (j + 1) := by
    have hmem : ((dilationAt m)^[j + 1]) ∈ familyPow {dilationAt m} (j + 1) := by
      rw [familyPow_singleton]; rfl
    exact familyPow_mono hsub (j + 1) hmem
  have h1 := comp_mem_familyPow_add hd hc1
  rw [show j + 3 = ((j + 1) + 1) + 1 from rfl, familyPow_succ]
  exact ⟨contractionSwap (j + 2) ⟨1, Nat.zero_lt_one⟩ m, hc, _, h1, rfl⟩

private lemma conj_dilation_apply_one (j : ℕ) {m : Set.Ioi (0 : ℕ)}
    (hm : (⟨1, Nat.zero_lt_one⟩ : Set.Ioi (0 : ℕ)) < m) (b : ℝ) :
    (contractionSwap (j + 2) ⟨1, Nat.zero_lt_one⟩ m ∘ ((dilationAt m)^[j + 1]) ∘
        contractionSwap (j + 2) ⟨1, Nat.zero_lt_one⟩ m) (⟨1, Nat.zero_lt_one⟩, b) =
      (⟨1, Nat.zero_lt_one⟩, ((m : ℕ) : ℝ) * b) := by
  have hm_pos : (0 : ℝ) < ((m : ℕ) : ℝ) := Nat.cast_pos.mpr m.2
  simp only [Function.comp_apply, contractionSwap_apply, ite_true, iterate_dilationAt_apply_self,
    ite_eq_right hm.ne']
  ext; · rfl
  dsimp only
  set c : ℝ := ((m : ℕ) : ℝ) ^ (-((((j + 2 : ℕ) : ℝ) - 2) / 2))
  have hc_sq : c * c = ((m : ℕ) : ℝ) ^ (-(j : ℝ)) := by
    rw [← Real.rpow_add hm_pos]; congr 1; push_cast; ring
  calc
    ((m : ℕ) : ℝ) ^ (j + 1) * (b * c) * c =
        (((m : ℕ) : ℝ) * (((m : ℕ) : ℝ) ^ (j : ℝ) * ((m : ℕ) : ℝ) ^ (-(j : ℝ)))) * b := by
      rw [pow_succ', ← Real.rpow_natCast]
      linarith [congrArg ((((m : ℕ) : ℝ) * ((m : ℕ) : ℝ) ^ (j : ℝ) * b) * ·) hc_sq]
    _ = ((m : ℕ) : ℝ) * b := by
      rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, mul_one]

private lemma not_equicontinuous_familyPow_base_add_three (j : ℕ)
    (ρ : MetricSpace (Set.Ioi (0 : ℕ) × ℝ)) (hρ : IsCompatibleMetric ρ) :
    ¬ @Set.Equicontinuous (Set.Ioi (0 : ℕ) × ℝ) (Set.Ioi (0 : ℕ) × ℝ)
        _ ρ.toUniformSpace (familyPow (baseExampleFamily (j + 2)) (j + 3)) := by
  intro heq
  let onePos : Set.Ioi (0 : ℕ) := ⟨1, Nat.zero_lt_one⟩
  let x₀ : Set.Ioi (0 : ℕ) × ℝ := (onePos, 0)
  let x₁ : Set.Ioi (0 : ℕ) × ℝ := (onePos, 1)
  set d₀ : ℝ := ρ.dist x₀ x₁
  have hd_pos : 0 < d₀ := (@dist_pos _ ρ x₀ x₁).mpr (by simp [x₀, x₁])
  have h_tendsto : Tendsto (fun m : ℕ ↦ (onePos, 1 / ((m + 2 : ℕ) : ℝ))) atTop (𝓝 x₀) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    have h2 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [one_div, Nat.cast_add] using h2
  have h_dist_zero := hρ.tendsto_nhds_iff.mp h_tendsto
  rcases (equicontinuous_iff_ediam ρ _).mp heq x₀ (d₀ / 2) (half_pos hd_pos) with ⟨U, hU, hU_diam⟩
  have hU_ev : ∀ᶠ m : ℕ in atTop, (onePos, 1 / ((m + 2 : ℕ) : ℝ)) ∈ U := h_tendsto hU
  have hd_ev : ∀ᶠ m : ℕ in atTop, ρ.dist (onePos, 1 / ((m + 2 : ℕ) : ℝ)) x₀ < 1 :=
    h_dist_zero (Iio_mem_nhds zero_lt_one)
  rcases (hU_ev.and hd_ev).exists with ⟨n, hyU, _⟩
  let m : Set.Ioi (0 : ℕ) := ⟨n + 2, Nat.succ_pos _⟩
  have hm_lt : onePos < m := by change 1 < n + 2; omega
  have hm_real_pos : (0 : ℝ) < ((m : ℕ) : ℝ) := Nat.cast_pos.mpr m.2
  let y : Set.Ioi (0 : ℕ) × ℝ := (onePos, 1 / ((m : ℕ) : ℝ))
  let g := contractionSwap (j + 2) onePos m ∘ ((dilationAt m)^[j + 1]) ∘
    contractionSwap (j + 2) onePos m
  have hg_mem := conj_dilation_mem_familyPow_base j hm_lt
  have hgx₀ : g x₀ = x₀ := by
    dsimp only [g, x₀, onePos]; rw [conj_dilation_apply_one j hm_lt 0, mul_zero]
  have hgy : g y = x₁ := by
    dsimp only [g, y, x₁, onePos]
    rw [conj_dilation_apply_one j hm_lt (1 / ((m : ℕ) : ℝ)), mul_one_div_cancel hm_real_pos.ne']
  have hed : @edist _ ρ.toEDist x₀ x₁ ≤ ENNReal.ofReal (d₀ / 2) := by
    rw [← hgx₀, ← hgy]
    exact (@Metric.edist_le_ediam_of_mem _ (g '' U) (g x₀) (g y)
      ρ.toUniformSpace.toTopologicalSpace ρ.toPseudoEMetricSpace.toWeakPseudoEMetricSpace
      ⟨x₀, mem_of_mem_nhds hU, rfl⟩ ⟨y, hyU, rfl⟩).trans (hU_diam g hg_mem)
  have hde : d₀ = (@edist _ ρ.toEDist x₀ x₁).toReal := @dist_edist _ ρ.toPseudoMetricSpace x₀ x₁
  have hle := ENNReal.toReal_le_of_le_ofReal (half_pos hd_pos).le hed
  rw [← hde] at hle; linarith

/-- For every `k ∈ ℕ` and every compatible metric `ρ` on `ℕ₁ × ℝ`, the `(k + 1)`-fold composition
power `(exampleFamily k)^{k + 1}` is not equicontinuous with respect to `ρ`. -/
theorem not_equicontinuous_familyPow_succ_exampleFamily (k : ℕ)
    (ρ : MetricSpace (Set.Ioi (0 : ℕ) × ℝ)) (hρ : IsCompatibleMetric ρ) :
    ¬ @Set.Equicontinuous (Set.Ioi (0 : ℕ) × ℝ) (Set.Ioi (0 : ℕ) × ℝ)
        _ ρ.toUniformSpace (familyPow (exampleFamily k) (k + 1)) := by
  rcases k with _ | _ | j
  · rw [exampleFamily_zero, familyPow_one]
    exact not_equicontinuous_familyPow_base_add_three 0 ρ hρ
  · intro heq; rw [exampleFamily_one] at heq
    have hsub : familyPow (baseExampleFamily 2) 3 ⊆
        familyPow (familyPow (baseExampleFamily 2) 2) 2 := fun f hf ↦ by
      have hf4 := familyPow_subset_succ_of_id_mem (id_mem_baseExampleFamily 2) 3 hf
      rw [familyPow_add (baseExampleFamily 2) 2 2] at hf4
      rcases hf4 with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
      rw [show (2 : ℕ) = 1 + 1 from rfl, familyPow_succ, familyPow_one]
      exact ⟨g₁, hg₁, g₂, hg₂, rfl⟩
    exact not_equicontinuous_familyPow_base_add_three 0 ρ hρ
      (@Set.Equicontinuous.mono _ _ _ ρ.toUniformSpace _ _ heq hsub)
  · rw [exampleFamily_add_two]
    exact not_equicontinuous_familyPow_base_add_three j ρ hρ

/-! ### Equicontinuity of `𝓕_k^k` with respect to `verticalCutMetricSpace` -/

private def stepFiber (h : Set.Ioi (0 : ℕ) × ℝ → Set.Ioi (0 : ℕ) × ℝ)
    (c : Set.Ioi (0 : ℕ)) : Set.Ioi (0 : ℕ) := (h (c, 0)).1

private def stepScale (h : Set.Ioi (0 : ℕ) × ℝ → Set.Ioi (0 : ℕ) × ℝ)
    (c : Set.Ioi (0 : ℕ)) : ℝ := (h (c, 1)).2

private lemma mem_baseExampleFamily_fiberLinear {k : ℕ} (hk : 2 ≤ k)
    {h : Set.Ioi (0 : ℕ) × ℝ → Set.Ioi (0 : ℕ) × ℝ} (hh : h ∈ baseExampleFamily k)
    (c : Set.Ioi (0 : ℕ)) :
    (∀ y : ℝ, h (c, y) = (stepFiber h c, stepScale h c * y)) ∧
      0 ≤ stepScale h c ∧ stepScale h c ≤ max (1 : ℝ) ((c : ℕ) : ℝ) ∧
      (stepFiber h c ≠ c →
        stepScale h c = ((max (c : ℕ) (stepFiber h c : ℕ) : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2))) := by
  have hexp : -(((k : ℝ) - 2) / 2) ≤ 0 := by
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rcases hh with ⟨n, rfl⟩ | ⟨n, m, hnm, rfl⟩
  · by_cases hcn : c = n
    · subst hcn
      exact ⟨fun y ↦ by simp [stepFiber, stepScale], by simp [stepScale],
        by simp [stepScale], fun hne ↦ False.elim (hne (by simp [stepFiber]))⟩
    · exact ⟨fun y ↦ by simp [stepFiber, stepScale, ite_eq_right hcn],
        by simp [stepScale, ite_eq_right hcn],
        by simp [stepScale, ite_eq_right hcn],
        fun hne ↦ False.elim (hne (by simp [stepFiber]))⟩
  · set fac : ℝ := ((m : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2))
    have hm1 : (1 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt m.2
    have hfac_nn : 0 ≤ fac := Real.rpow_nonneg (by positivity) _
    have hfac_le : fac ≤ max (1 : ℝ) ((c : ℕ) : ℝ) :=
      (Real.rpow_le_one_of_one_le_of_nonpos hm1 hexp).trans (le_max_left _ _)
    by_cases hcn : c = n
    · subst hcn
      refine ⟨fun y ↦ by simp [stepFiber, stepScale, mul_comm],
        by simpa [stepScale, fac] using hfac_nn, by simpa [stepScale, fac] using hfac_le,
        fun _ ↦ ?_⟩
      simp [stepFiber, stepScale, max_eq_right (Subtype.coe_le_coe.mpr hnm.le)]
    · by_cases hcm : c = m
      · subst hcm
        refine ⟨fun y ↦ by simp [stepFiber, stepScale, ite_eq_right hnm.ne', mul_comm],
          by simpa [stepScale, ite_eq_right hnm.ne', fac] using hfac_nn,
          by simpa [stepScale, ite_eq_right hnm.ne', fac] using hfac_le, fun _ ↦ ?_⟩
        simp [stepFiber, stepScale, ite_eq_right hnm.ne',
          max_eq_left (Subtype.coe_le_coe.mpr hnm.le)]
      · exact ⟨fun y ↦ by simp [stepFiber, stepScale, ite_eq_right hcn, ite_eq_right hcm],
          by simp [stepScale, ite_eq_right hcn, ite_eq_right hcm],
          by simp [stepScale, ite_eq_right hcn, ite_eq_right hcm],
          fun hne ↦ False.elim (hne (by simp [stepFiber, ite_eq_right hcn, ite_eq_right hcm]))⟩

private lemma exists_trajectory_of_mem_familyPow_base {k : ℕ} (hk : 2 ≤ k) :
    ∀ (r : ℕ) {f : Set.Ioi (0 : ℕ) × ℝ → Set.Ioi (0 : ℕ) × ℝ},
      f ∈ familyPow (baseExampleFamily k) r → ∀ a : Set.Ioi (0 : ℕ),
        ∃ (c : ℕ → Set.Ioi (0 : ℕ)) (lam : ℕ → ℝ),
          c 0 = a ∧ (∀ y : ℝ, f (a, y) = (c r, (∏ i ∈ Finset.range r, lam i) * y)) ∧
          (∀ i < r, 0 ≤ lam i) ∧ (∀ i < r, lam i ≤ ((c i : ℕ) : ℝ)) ∧
          (∀ i < r, c (i + 1) ≠ c i →
            lam i = ((max (c i : ℕ) (c (i + 1) : ℕ) : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2)))
  | 0, f, hf, a => by
    rw [familyPow_zero, mem_singleton_iff] at hf; subst hf
    exact ⟨fun _ ↦ a, fun _ ↦ 1, rfl, fun y ↦ by simp, fun _ hi ↦ by omega,
      fun _ hi ↦ by omega, fun _ hi ↦ by omega⟩
  | r + 1, f, hf, a => by
    rw [familyPow_succ] at hf; rcases hf with ⟨h, hh, g, hg, rfl⟩
    rcases exists_trajectory_of_mem_familyPow_base hk r hg a with
      ⟨c, lam, hc0, hgy, hlam_nn, hlam_le, hlam_jump⟩
    rcases mem_baseExampleFamily_fiberLinear hk hh (c r) with ⟨hhy, hh_nn, hh_le, hh_jump⟩
    let c' : ℕ → Set.Ioi (0 : ℕ) := fun i ↦ if i ≤ r then c i else stepFiber h (c r)
    let lam' : ℕ → ℝ := fun i ↦ if i < r then lam i else stepScale h (c r)
    have hc'_le : ∀ i ≤ r, c' i = c i := fun i hi ↦ by simp [c', ite_eq_left hi]
    have hprod : ∏ i ∈ Finset.range (r + 1), lam' i =
        stepScale h (c r) * ∏ i ∈ Finset.range r, lam i := by
      rw [Finset.prod_range_succ, mul_comm]; congr 1; · simp [lam']
      exact Finset.prod_congr rfl fun i hi ↦ by simp [lam', ite_eq_left (Finset.mem_range.mp hi)]
    refine ⟨c', lam', by simp [c', hc0], fun y ↦ by simp [c', hgy y, hhy, hprod, mul_assoc],
      fun i _ ↦ by by_cases hir : i < r <;> simp [lam', hir, hlam_nn, hh_nn], ?_, ?_⟩
    · intro i hi
      by_cases hir : i < r
      · simpa [lam', ite_eq_left hir, hc'_le i hir.le] using hlam_le i hir
      · obtain rfl : i = r := by omega
        simpa [lam', hc'_le i le_rfl] using
          hh_le.trans (max_eq_right (by exact_mod_cast Nat.succ_le_of_lt (c i).2)).le
    · intro i hi hne
      by_cases hir : i < r
      · rw [hc'_le (i + 1) hir, hc'_le i hir.le] at hne ⊢
        simpa [lam', ite_eq_left hir] using hlam_jump i hir hne
      · obtain rfl : i = r := by omega
        rw [show c' (i + 1) = stepFiber h (c i) by simp [c'], hc'_le i le_rfl] at hne ⊢
        simpa [lam'] using hh_jump hne

private lemma prod_trajectory_le_one_of_peak {k : ℕ} (hk : 2 ≤ k)
    {c : ℕ → Set.Ioi (0 : ℕ)} {lam : ℕ → ℝ} {N : ℕ}
    (hc0 : (c 0 : ℕ) ≤ N) (hck : (c k : ℕ) < N)
    (hlam_nn : ∀ i < k, 0 ≤ lam i) (hlam_le : ∀ i < k, lam i ≤ ((c i : ℕ) : ℝ))
    (hlam_jump : ∀ i < k, c (i + 1) ≠ c i →
      lam i = ((max (c i : ℕ) (c (i + 1) : ℕ) : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2)))
    (hex_gt : ∃ j ≤ k, N < (c j : ℕ)) :
    ∏ i ∈ Finset.range k, lam i ≤ 1 := by
  classical
  rcases Finset.exists_max_image (Finset.range (k + 1)) c ⟨0, Finset.mem_range.mpr (by omega)⟩ with
    ⟨j₀, hj₀_mem, hj₀_max⟩
  set M : Set.Ioi (0 : ℕ) := c j₀
  rcases hex_gt with ⟨j_gt, hj_gt_le, hj_gt⟩
  have hNM : N < (M : ℕ) :=
    hj_gt.trans_le (Subtype.coe_le_coe.mpr (hj₀_max j_gt (Finset.mem_range.mpr (by omega))))
  have hc_le_M : ∀ i ≤ k, c i ≤ M := fun i hi ↦ hj₀_max i (Finset.mem_range.mpr (by omega))
  let S : Finset ℕ := (Finset.range (k + 1)).filter (fun j ↦ c j = M)
  have hS_ne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀_mem, rfl⟩⟩
  let j_min : ℕ := S.min' hS_ne; let j_max : ℕ := S.max' hS_ne
  have hc_min : c j_min = M := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  have hj_max_mem : j_max ∈ S := Finset.max'_mem S hS_ne
  have hc_max : c j_max = M := (Finset.mem_filter.mp hj_max_mem).2
  have hj_min_le_max : j_min ≤ j_max := Finset.min'_le S j_max hj_max_mem
  have hj_min_pos : 0 < j_min := Nat.pos_of_ne_zero fun h0 ↦
    (Subtype.coe_lt_coe.mp (hc0.trans_lt hNM)).ne (by rw [← hc_min, h0])
  have hj_max_lt_k : j_max < k :=
    lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj_max_mem).1))
      fun heq ↦ (Subtype.coe_lt_coe.mp (hck.trans hNM)).ne (by rw [← hc_max, heq])
  let i₁ : ℕ := j_min - 1; let i₂ : ℕ := j_max
  have hi₁_lt_i₂ : i₁ < i₂ := by omega
  have hi₁_mem : i₁ ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have hi₂_mem : i₂ ∈ Finset.range k := Finset.mem_range.mpr hj_max_lt_k
  have hc_i₁_lt : c i₁ < M := lt_of_le_of_ne (hc_le_M i₁ (by omega)) fun heq ↦ by
    have h := Finset.min'_le S i₁ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)
    omega
  have hc_i₂_succ_lt : c (i₂ + 1) < M := lt_of_le_of_ne (hc_le_M (i₂ + 1) (by omega)) fun heq ↦ by
    have h := Finset.le_max' S (i₂ + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)
    omega
  have hi₁_succ : i₁ + 1 = j_min := by omega
  have hlam_i₁ : lam i₁ = ((M : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2)) := by
    have hne : c (i₁ + 1) ≠ c i₁ := by rw [hi₁_succ, hc_min]; exact hc_i₁_lt.ne'
    rw [hlam_jump i₁ (by omega) hne, hi₁_succ, hc_min,
      max_eq_right (Subtype.coe_le_coe.mpr hc_i₁_lt.le)]
  have hlam_i₂ : lam i₂ = ((M : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2)) := by
    have hne : c (i₂ + 1) ≠ c i₂ := by rw [show c i₂ = M from hc_max]; exact hc_i₂_succ_lt.ne
    rw [hlam_jump i₂ hj_max_lt_k hne, show c i₂ = M from hc_max,
      max_eq_left (Subtype.coe_le_coe.mpr hc_i₂_succ_lt.le)]
  let R : Finset ℕ := ((Finset.range k).erase i₁).erase i₂
  have hi₂_mem_erase : i₂ ∈ (Finset.range k).erase i₁ :=
    Finset.mem_erase.mpr ⟨hi₁_lt_i₂.ne', hi₂_mem⟩
  have hprod_split : ∏ i ∈ Finset.range k, lam i = (∏ i ∈ R, lam i) * (lam i₂ * lam i₁) := by
    rw [← Finset.prod_erase_mul (Finset.range k) lam hi₁_mem,
      ← Finset.prod_erase_mul ((Finset.range k).erase i₁) lam hi₂_mem_erase, mul_assoc]
  have hcard_R : R.card = k - 2 := by
    rw [Finset.card_erase_of_mem hi₂_mem_erase, Finset.card_erase_of_mem hi₁_mem,
      Finset.card_range]; omega
  have hR_le : ∏ i ∈ R, lam i ≤ ((M : ℕ) : ℝ) ^ (k - 2) := by
    calc
      ∏ i ∈ R, lam i ≤ ∏ _i ∈ R, ((M : ℕ) : ℝ) :=
        Finset.prod_le_prod₀
          (fun i hi ↦ hlam_nn i
            (Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))))
          (fun i hi ↦ by
            have hir := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
            exact (hlam_le i hir).trans (by exact_mod_cast hc_le_M i hir.le))
      _ = ((M : ℕ) : ℝ) ^ (k - 2) := by rw [Finset.prod_const, hcard_R]
  have hM_pos : (0 : ℝ) < ((M : ℕ) : ℝ) := Nat.cast_pos.mpr M.2
  have hpair_prod : lam i₂ * lam i₁ = ((M : ℕ) : ℝ) ^ (-((k - 2 : ℕ) : ℝ)) := by
    rw [hlam_i₁, hlam_i₂, ← Real.rpow_add hM_pos]; congr 1; rw [Nat.cast_sub hk]; norm_num; ring
  calc
    ∏ i ∈ Finset.range k, lam i = (∏ i ∈ R, lam i) * (lam i₂ * lam i₁) := hprod_split
    _ ≤ ((M : ℕ) : ℝ) ^ (k - 2) * (lam i₂ * lam i₁) :=
      mul_le_mul_of_nonneg_right hR_le
        (mul_nonneg (hlam_nn i₂ hj_max_lt_k) (hlam_nn i₁ (by omega)))
    _ = ((M : ℕ) : ℝ) ^ ((k - 2 : ℕ) : ℝ) * ((M : ℕ) : ℝ) ^ (-((k - 2 : ℕ) : ℝ)) := by
      rw [hpair_prod, Real.rpow_natCast]
    _ = 1 := by rw [← Real.rpow_add hM_pos, add_neg_cancel, Real.rpow_zero]

private lemma equicontinuous_familyPow_baseExampleFamily {k : ℕ} (hk : 2 ≤ k) :
    @Set.Equicontinuous (Set.Ioi (0 : ℕ) × ℝ) (Set.Ioi (0 : ℕ) × ℝ)
      _ verticalCutMetricSpace.toUniformSpace (familyPow (baseExampleFamily k) k) := by
  rw [equicontinuous_iff_ediam verticalCutMetricSpace]
  rintro ⟨a, b⟩ ε hε
  let N : ℕ := max (a : ℕ) (⌈1 / ε⌉₊ + 1)
  have hN_pos : 0 < N := lt_of_lt_of_le a.2 (le_max_left _ _)
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hinv_N_le : 1 / (N : ℝ) ≤ ε := by
    have h2 : (⌈1 / ε⌉₊ : ℝ) < (N : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    rw [div_le_iff₀ hN_real_pos]
    linarith [(div_lt_iff₀ hε).mp ((Nat.le_ceil (1 / ε)).trans_lt h2)]
  have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos hN_real_pos k
  have hNk_ge_one : (1 : ℝ) ≤ (N : ℝ) ^ k :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt hN_pos)
  let δ : ℝ := ε / (2 * (N : ℝ) ^ k)
  have h2δ_le_ε : 2 * δ ≤ ε := by
    have h1 : 2 * δ * (N : ℝ) ^ k = ε := by dsimp only [δ]; field_simp
    nlinarith
  let U : Set (Set.Ioi (0 : ℕ) × ℝ) := {a} ×ˢ Metric.ball b δ
  refine ⟨U, prod_mem_nhds ((isOpen_discrete _).mem_nhds rfl)
    (Metric.ball_mem_nhds b (by positivity)), fun f hf ↦ ?_⟩
  refine @Metric.ediam_le _ (f '' U) verticalCutMetricSpace.toUniformSpace.toTopologicalSpace
    verticalCutMetricSpace.toPseudoEMetricSpace.toWeakPseudoEMetricSpace
    (ENNReal.ofReal ε) fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rcases hy₁ with ⟨⟨p₁, q₁⟩, ⟨hp₁a, hq₁⟩, rfl⟩
  rcases hy₂ with ⟨⟨p₂, q₂⟩, ⟨hp₂a, hq₂⟩, rfl⟩
  have hp₁_eq : p₁ = a := mem_singleton_iff.mp hp₁a
  have hp₂_eq : p₂ = a := mem_singleton_iff.mp hp₂a
  rw [hp₁_eq, hp₂_eq]
  have hq_diff : |q₁ - q₂| ≤ 2 * δ := by
    change q₁ ∈ Metric.ball b δ at hq₁; change q₂ ∈ Metric.ball b δ at hq₂
    rw [Metric.mem_ball, Real.dist_eq] at hq₁ hq₂
    have hsub := abs_sub_le q₁ b q₂; rw [abs_sub_comm b q₂] at hsub; linarith
  rcases exists_trajectory_of_mem_familyPow_base hk k hf a with
    ⟨c, lam, hc0, hfy, hlam_nn, hlam_le, hlam_jump⟩
  rw [@edist_dist _ verticalCutMetricSpace.toPseudoMetricSpace]
  refine ENNReal.ofReal_le_ofReal ?_
  change verticalCutDist (f (a, q₁)) (f (a, q₂)) ≤ ε
  rw [hfy q₁, hfy q₂, verticalCutDist_apply, ite_eq_left rfl]
  by_cases hck_ge : N ≤ (c k : ℕ)
  · exact (min_le_left _ _).trans ((one_div_le_one_div_of_le hN_real_pos
      (by exact_mod_cast hck_ge)).trans hinv_N_le)
  · push Not at hck_ge
    set Λ : ℝ := ∏ i ∈ Finset.range k, lam i
    have hΛ_nn : 0 ≤ Λ := Finset.prod_nonneg fun i hi ↦ hlam_nn i (Finset.mem_range.mp hi)
    have habs_eq : |Λ * q₁ - Λ * q₂| = Λ * |q₁ - q₂| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hΛ_nn]
    by_cases hex : ∃ j ≤ k, N < (c j : ℕ)
    · have hc0_le : (c 0 : ℕ) ≤ N := by rw [hc0]; exact le_max_left _ _
      have hΛ_le_one : Λ ≤ 1 :=
        prod_trajectory_le_one_of_peak hk hc0_le hck_ge hlam_nn hlam_le hlam_jump hex
      exact (min_le_right _ _).trans (habs_eq.le.trans
        ((mul_le_mul hΛ_le_one hq_diff (abs_nonneg _) zero_le_one).trans (by linarith)))
    · push Not at hex
      have hΛ_le_Nk : Λ ≤ (N : ℝ) ^ k := by
        rw [← Finset.card_range k, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i hi ↦ hlam_nn i (Finset.mem_range.mp hi)) fun i hi ↦
          (hlam_le i (Finset.mem_range.mp hi)).trans
            (by exact_mod_cast hex i (Finset.mem_range.mp hi).le)
      have h2δNk : (N : ℝ) ^ k * (2 * δ) = ε := by dsimp only [δ]; field_simp
      exact (min_le_right _ _).trans (habs_eq.le.trans
        ((mul_le_mul hΛ_le_Nk hq_diff (abs_nonneg _) hNk_pos.le).trans h2δNk.le))

/-- For every `k ∈ ℕ`, the `k`-fold composition power `(exampleFamily k)^k` is equicontinuous with
respect to `verticalCutMetricSpace`. -/
theorem equicontinuous_familyPow_exampleFamily (k : ℕ) :
    @Set.Equicontinuous (Set.Ioi (0 : ℕ) × ℝ) (Set.Ioi (0 : ℕ) × ℝ)
      _ verticalCutMetricSpace.toUniformSpace (familyPow (exampleFamily k) k) := by
  rcases k with _ | _ | j
  · have hsub : familyPow (exampleFamily 0) 0 ⊆ familyPow (baseExampleFamily 2) 2 := by
      rw [familyPow_zero, singleton_subset_iff]
      have hid := id_mem_baseExampleFamily 2
      exact familyPow_subset_succ_of_id_mem hid 1 ((familyPow_one _).symm ▸ hid)
    exact @Set.Equicontinuous.mono _ _ _ verticalCutMetricSpace.toUniformSpace _ _
      (equicontinuous_familyPow_baseExampleFamily (le_refl 2)) hsub
  · rw [exampleFamily_one, familyPow_one]
    exact equicontinuous_familyPow_baseExampleFamily (le_refl 2)
  · rw [exampleFamily_add_two]
    exact equicontinuous_familyPow_baseExampleFamily (Nat.le_add_left 2 j)

/-- For every `k ∈ ℕ`, `(exampleFamily k)^k` is equicontinuous with respect to a compatible metric
on `ℕ₁ × ℝ`, while `(exampleFamily k)^{k + 1}` is not equicontinuous with respect to any compatible
metric on `ℕ₁ × ℝ`. -/
theorem exists_compatible_equicontinuous_familyPow_and_not_succ (k : ℕ) :
    (∃ d : MetricSpace (Set.Ioi (0 : ℕ) × ℝ), IsCompatibleMetric d ∧
        @Set.Equicontinuous (Set.Ioi (0 : ℕ) × ℝ) (Set.Ioi (0 : ℕ) × ℝ)
          _ d.toUniformSpace (familyPow (exampleFamily k) k)) ∧
      ∀ ρ : MetricSpace (Set.Ioi (0 : ℕ) × ℝ), IsCompatibleMetric ρ →
        ¬ @Set.Equicontinuous (Set.Ioi (0 : ℕ) × ℝ) (Set.Ioi (0 : ℕ) × ℝ)
            _ ρ.toUniformSpace (familyPow (exampleFamily k) (k + 1)) :=
  ⟨⟨verticalCutMetricSpace, isCompatibleMetric_verticalCutMetricSpace,
    equicontinuous_familyPow_exampleFamily k⟩,
    not_equicontinuous_familyPow_succ_exampleFamily k⟩

/-! ### Powerwise compatible equicontinuity, compact resolution, and the open problem -/

/-- A family `𝓕 ⊆ X^X` has *powerwise compatible equicontinuity* if for every `n > 0` there exists
a compatible metric `d_n` on `X` with respect to which `𝓕^n` is equicontinuous. -/
def HasPowerwiseCompatibleEquicontinuity {X : Type*} [TopologicalSpace X]
    (F : Set (X → X)) : Prop :=
  ∀ n > 0, ∃ d : MetricSpace X, IsCompatibleMetric d ∧
    @Set.Equicontinuous X X ‹TopologicalSpace X› d.toUniformSpace (familyPow F n)

theorem hasPowerwiseCompatibleEquicontinuity_def {X : Type*} [TopologicalSpace X]
    (F : Set (X → X)) :
    HasPowerwiseCompatibleEquicontinuity F =
      (∀ n > 0, ∃ d : MetricSpace X, IsCompatibleMetric d ∧
        @Set.Equicontinuous X X ‹TopologicalSpace X› d.toUniformSpace (familyPow F n)) := by rfl

@[simp, grind =]
theorem hasPowerwiseCompatibleEquicontinuity_iff {X : Type*} [TopologicalSpace X]
    {F : Set (X → X)} :
    HasPowerwiseCompatibleEquicontinuity F ↔
      ∀ n > 0, ∃ d : MetricSpace X, IsCompatibleMetric d ∧
        @Set.Equicontinuous X X ‹TopologicalSpace X› d.toUniformSpace (familyPow F n) := by rfl

/-- A family `𝓕 ⊆ X^X` admits a *finitely equicontinuous compatible metric* if there exists a
single compatible metric `d` on `X` with respect to which `𝓕^n` is equicontinuous for every
`n > 0`. -/
def HasFinitelyEquicontinuousMetric {X : Type*} [TopologicalSpace X]
    (F : Set (X → X)) : Prop :=
  ∃ d : MetricSpace X, IsCompatibleMetric d ∧ IsFinitelyEquicontinuous d F

theorem hasFinitelyEquicontinuousMetric_def {X : Type*} [TopologicalSpace X]
    (F : Set (X → X)) :
    HasFinitelyEquicontinuousMetric F =
      (∃ d : MetricSpace X, IsCompatibleMetric d ∧ IsFinitelyEquicontinuous d F) := by rfl

@[simp, grind =]
theorem hasFinitelyEquicontinuousMetric_iff {X : Type*} [TopologicalSpace X]
    {F : Set (X → X)} :
    HasFinitelyEquicontinuousMetric F ↔
      ∃ d : MetricSpace X, IsCompatibleMetric d ∧ IsFinitelyEquicontinuous d F := by rfl

/-- Existence of a single finitely equicontinuous compatible metric implies powerwise compatible
equicontinuity. -/
theorem HasFinitelyEquicontinuousMetric.hasPowerwiseCompatibleEquicontinuity {X : Type*}
    [TopologicalSpace X] {F : Set (X → X)} (h : HasFinitelyEquicontinuousMetric F) :
    HasPowerwiseCompatibleEquicontinuity F := by
  rcases h with ⟨d, hd, hfin⟩
  exact fun n hn ↦ ⟨d, hd, isFinitelyEquicontinuous_iff.mp hfin n hn⟩

universe u

/-- Open problem asking whether on every metrizable space `X`, powerwise compatible equicontinuity
of `𝓕^n` (`n > 0`) in possibly `n`-dependent compatible metrics `d_n` implies the existence of a
single compatible metric `d` on `X` for which `𝓕` is finitely equicontinuous. -/
def PowerwiseEquicontinuityProblem : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] (F : Set (X → X)),
    HasPowerwiseCompatibleEquicontinuity F → HasFinitelyEquicontinuousMetric F

theorem powerwiseEquicontinuityProblem_def :
    PowerwiseEquicontinuityProblem.{u} =
      (∀ (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] (F : Set (X → X)),
        HasPowerwiseCompatibleEquicontinuity F → HasFinitelyEquicontinuousMetric F) := by rfl

@[simp, grind =]
theorem powerwiseEquicontinuityProblem_iff :
    PowerwiseEquicontinuityProblem.{u} ↔
      ∀ (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] (F : Set (X → X)),
        HasPowerwiseCompatibleEquicontinuity F → HasFinitelyEquicontinuousMetric F := by rfl

/-- On any compact metrizable space, powerwise compatible equicontinuity is unconditionally
equivalent to the existence of a single compatible metric for which `𝓕` is finitely
equicontinuous. -/
theorem hasPowerwiseCompatibleEquicontinuity_iff_of_compactSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] (F : Set (X → X)) :
    HasPowerwiseCompatibleEquicontinuity F ↔ HasFinitelyEquicontinuousMetric F := by
  refine ⟨fun hpow ↦ ?_, HasFinitelyEquicontinuousMetric.hasPowerwiseCompatibleEquicontinuity⟩
  let d : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hd : IsCompatibleMetric d := isCompatibleMetric_metrizableSpaceMetric X
  refine ⟨d, hd, isFinitelyEquicontinuous_iff.mpr fun n hn ↦ ?_⟩
  rcases hpow n hn with ⟨d_n, hd_n, heq_n⟩
  have hcont_id : @Continuous X X d_n.toUniformSpace.toTopologicalSpace
      d.toUniformSpace.toTopologicalSpace id := by
    rw [(isCompatibleMetric_iff d_n).mp hd_n, (isCompatibleMetric_iff d).mp hd]
    exact continuous_id
  have hcomp : @CompactSpace X d_n.toUniformSpace.toTopologicalSpace := by
    rw [(isCompatibleMetric_iff d_n).mp hd_n]; infer_instance
  exact equicontinuous_of_uniformContinuous_id d_n d
    (@CompactSpace.uniformContinuous_of_continuous X X d_n.toUniformSpace d.toUniformSpace
      hcomp id hcont_id) heq_n

end Papers.arxiv_2412_03711
