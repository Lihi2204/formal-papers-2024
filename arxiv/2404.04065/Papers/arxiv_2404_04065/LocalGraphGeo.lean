module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Tsuri Farhana, Matthew J.
   Katz, Indu Ramesh, "Discrete Fréchet Distance Oracles", arXiv:2404.04065v1,
   https://arxiv.org/abs/2404.04065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Geometry.Euclidean.EnclosedDelaunay
public import Papers.arxiv_2404_04065.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometry of Local Graphs: Spanners, Koch Curve, and Delaunay Triangulations (Section 3)

Formalizes the structural geometric results of Section 3 of Aronov–Farhana–Katz–Ramesh
(arXiv:2404.04065) unconditionally under standard Lean axioms:

* `obs_spanner_implies_local`: Observation `obs:spanner_implies_local` (line 497): every geometric
  `t`-spanner in `ℝ^d` is `2t`-local (in fact `(t + 1)`-local).
* `thm_local_not_spanner`: Theorem `thm:local-not-spanner` (line 520): explicit Koch curve
  sequence `F_n` proved `33`-local for all `n` (via self-similar invariant triangle `K`,
  endpoint bound `C_end = 3`, and bounded turning `c₀ = 16`), yet not a `t'`-spanner for large `n`.
* `obs_delaunay_one_local`: Section 3 Observation (line 555): (i) `DT(P)` is `1`-local for planar
  point sets in general position (proved via homothetic circle shrinking and
  `PaperLib.Geometry.Euclidean.EnclosedDelaunay.IsDelaunayTriangle.isDelaunayEdge`), and (ii) every
  `1`-local graph over `P` contains `DT(P)`.
-/

public section

namespace Papers.arxiv_2404_04065

/-! ### Section 1: Geometric Spanners Imply Locality (Observation `obs:spanner_implies_local`) -/

/-- **Observation `obs:spanner_implies_local`** (Section 3, line 497): Every geometric `t`-spanner
in `ℝ^d` is `2t`-local (in fact `(t + 1)`-local, since `t + 1 ≤ 2 * t` for `t ≥ 1`). -/
theorem obs_spanner_implies_local {V : Type*} {d : ℕ} (G : SimpleGraph V) (pos : V → Point d)
    {t : ℝ} (hsp : IsGeometricTSpanner G pos t) :
    IsTLocal G pos (2 * t) := by
  obtain ⟨ht, hwalk⟩ := hsp
  refine ⟨by linarith, fun c r hr u v hu hv ↦ ?_⟩
  obtain ⟨w, hlen⟩ := hwalk u v
  refine ⟨w, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall] at hu hv ⊢
  classical
  have hspec : (w.takeUntil x hx).append (w.dropUntil x hx) = w := w.take_spec hx
  have hsum_len : walkEuclideanLength pos (w.takeUntil x hx) +
      walkEuclideanLength pos (w.dropUntil x hx) = walkEuclideanLength pos w := by
    rw [← walkEuclideanLength_append, hspec]
  have hux : dist (pos u) (pos x) ≤ walkEuclideanLength pos (w.takeUntil x hx) :=
    dist_le_walkEuclideanLength pos (w.takeUntil x hx)
  have hxv : dist (pos x) (pos v) ≤ walkEuclideanLength pos (w.dropUntil x hx) :=
    dist_le_walkEuclideanLength pos (w.dropUntil x hx)
  have huv : dist (pos u) (pos v) ≤ 2 * r := by
    calc dist (pos u) (pos v) ≤ dist (pos u) c + dist c (pos v) := dist_triangle _ _ _
      _ = dist (pos u) c + dist (pos v) c := by rw [dist_comm c (pos v)]
      _ ≤ r + r := add_le_add hu hv
      _ = 2 * r := by ring
  have h1 : dist (pos x) c ≤ dist (pos x) (pos u) + dist (pos u) c := dist_triangle _ _ _
  have h2 : dist (pos x) c ≤ dist (pos x) (pos v) + dist (pos v) c := dist_triangle _ _ _
  rw [dist_comm (pos x) (pos u)] at h1
  nlinarith

/-! ### Section 2: Koch Curve Counterexample (`thm:local-not-spanner`, Line 520) -/

/-- Helper 2D point constructor. -/
private noncomputable def pt2 (x y : ℝ) : Point2 :=
  WithLp.toLp 2 ![x, y]

private lemma pt2_zero (x y : ℝ) : (pt2 x y) 0 = x := rfl
private lemma pt2_one (x y : ℝ) : (pt2 x y) 1 = y := rfl

private lemma dist_pt2_sq (p q : Point2) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma dist_pt2_ge_abs_x (p q : Point2) : |p 0 - q 0| ≤ dist p q := by
  have h1 : (p 0 - q 0) ^ 2 ≤ dist p q ^ 2 := by
    rw [dist_pt2_sq]; nlinarith [sq_nonneg (p 1 - q 1)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq dist_nonneg]
  exact Real.sqrt_le_sqrt h1

private lemma dist_pt2_le_of_sq {p q : Point2} {r : ℝ} (hr : 0 ≤ r)
    (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ r ^ 2) : dist p q ≤ r := by
  have hsq : dist p q ^ 2 ≤ r ^ 2 := by rw [dist_pt2_sq]; exact h
  nlinarith [dist_nonneg (x := p) (y := q)]

/-- The 4 contractive affine similarities (`scale = 1/3`) defining the Koch curve `F_n`. -/
private noncomputable def kochSim (i : Fin 4) (p : Point2) : Point2 :=
  match i with
  | ⟨0, _⟩ => pt2 (p 0 / 3) (p 1 / 3)
  | ⟨1, _⟩ => pt2 (1 / 3 + (p 0 - Real.sqrt 3 * p 1) / 6) ((Real.sqrt 3 * p 0 + p 1) / 6)
  | ⟨2, _⟩ => pt2 (1 / 2 + (p 0 + Real.sqrt 3 * p 1) / 6)
      (Real.sqrt 3 / 6 + (-Real.sqrt 3 * p 0 + p 1) / 6)
  | ⟨3, _⟩ => pt2 (2 / 3 + p 0 / 3) (p 1 / 3)

private lemma kochSim_dist (i : Fin 4) (p q : Point2) :
    dist (kochSim i p) (kochSim i q) = (1 / 3 : ℝ) * dist p q := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : dist (kochSim i p) (kochSim i q) ^ 2 = ((1 / 3 : ℝ) * dist p q) ^ 2 := by
    rw [dist_pt2_sq, mul_pow, dist_pt2_sq]
    fin_cases i <;> simp only [kochSim, pt2_zero, pt2_one] <;> ring_nf <;> rw [hsq3] <;> ring
  have h1 : 0 ≤ dist (kochSim i p) (kochSim i q) := dist_nonneg
  have h2 : 0 ≤ (1 / 3 : ℝ) * dist p q := by positivity
  nlinarith

/-- Reflection across the vertical symmetry axis `x = 1 / 2`. -/
private noncomputable def reflectHalf (p : Point2) : Point2 :=
  pt2 (1 - p 0) (p 1)

private lemma reflectHalf_dist (p q : Point2) :
    dist (reflectHalf p) (reflectHalf q) = dist p q := by
  have hsq : dist (reflectHalf p) (reflectHalf q) ^ 2 = dist p q ^ 2 := by
    rw [dist_pt2_sq, dist_pt2_sq]; simp only [reflectHalf, pt2_zero, pt2_one]; ring
  nlinarith [dist_nonneg (x := reflectHalf p) (y := reflectHalf q), dist_nonneg (x := p) (y := q)]

private lemma reflectHalf_kochSim (i : Fin 4) (p : Point2) :
    reflectHalf (kochSim i p) = kochSim ⟨3 - i.val, by omega⟩ (reflectHalf p) := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [reflectHalf, kochSim, pt2_zero, pt2_one] <;> ring

/-- Recursive vertices of the `n`-th Koch curve `F_n` (for indices `0 ≤ k ≤ 4^n`). -/
noncomputable def kochPt : ℕ → ℕ → Point2
  | 0, k => if k = 0 then pt2 0 0 else pt2 1 0
  | n + 1, k =>
      let B := 4 ^ n
      if k < B then kochSim 0 (kochPt n k)
      else if k < 2 * B then kochSim 1 (kochPt n (k - B))
      else if k < 3 * B then kochSim 2 (kochPt n (k - 2 * B))
      else if k ≤ 4 * B then kochSim 3 (kochPt n (k - 3 * B))
      else pt2 1 0

private lemma kochPt_zero (n : ℕ) : kochPt n 0 = pt2 0 0 := by
  induction n with
  | zero => simp [kochPt]
  | succ n ih =>
    have hpos : 0 < 4 ^ n := pow_pos (by norm_num) n
    simp only [kochPt, hpos, ↓reduceIte, ih]
    ext j; fin_cases j <;> simp [kochSim, pt2_zero, pt2_one]

private lemma kochPt_end (n : ℕ) : kochPt n (4 ^ n) = pt2 1 0 := by
  induction n with
  | zero => simp [kochPt]
  | succ n ih =>
    have hB : 0 < 4 ^ n := pow_pos (by norm_num) n
    have h1 : ¬ 4 ^ (n + 1) < 4 ^ n := by rw [pow_succ]; omega
    have h2 : ¬ 4 ^ (n + 1) < 2 * 4 ^ n := by rw [pow_succ]; omega
    have h3 : ¬ 4 ^ (n + 1) < 3 * 4 ^ n := by rw [pow_succ]; omega
    have h4 : 4 ^ (n + 1) ≤ 4 * 4 ^ n := by rw [pow_succ]; omega
    have hsub : 4 ^ (n + 1) - 3 * 4 ^ n = 4 ^ n := by rw [pow_succ]; omega
    simp only [kochPt, h1, h2, h3, h4, ↓reduceIte, hsub, ih]
    ext j; fin_cases j <;> simp [kochSim, pt2_zero, pt2_one]; norm_num

private lemma kochPt_reflect (n : ℕ) :
    ∀ k, k ≤ 4 ^ n → reflectHalf (kochPt n k) = kochPt n (4 ^ n - k) := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> (ext j; fin_cases j <;> simp [kochPt, reflectHalf, pt2_zero,
      pt2_one])
  | succ n ih =>
    intro k hk
    have hB : 0 < 4 ^ n := pow_pos (by norm_num) n
    have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [pow_succ]; ring
    by_cases hk0 : k = 0
    · subst hk0; rw [Nat.sub_zero, kochPt_zero, kochPt_end]
      ext j; fin_cases j <;> simp [reflectHalf, pt2_zero, pt2_one]
    · by_cases hk1 : k < 4 ^ n
      · have h1 : ¬ 4 ^ (n + 1) - k < 4 ^ n := by omega
        have h2 : ¬ 4 ^ (n + 1) - k < 2 * 4 ^ n := by omega
        have h3 : ¬ 4 ^ (n + 1) - k < 3 * 4 ^ n := by omega
        have h4' : 4 ^ (n + 1) - k ≤ 4 * 4 ^ n := by omega
        simp only [kochPt, hk1, h1, h2, h3, h4', ↓reduceIte]
        rw [reflectHalf_kochSim 0, ih k (by omega)]
        congr 2; omega
      · by_cases hk2 : k < 2 * 4 ^ n
        · by_cases hkeq : k = 4 ^ n
          · subst hkeq
            have h1 : ¬ 4 ^ n < 4 ^ n := by omega
            have h2 : 4 ^ n < 2 * 4 ^ n := by omega
            have h3 : ¬ 4 ^ (n + 1) - 4 ^ n < 4 ^ n := by omega
            have h4a : ¬ 4 ^ (n + 1) - 4 ^ n < 2 * 4 ^ n := by omega
            have h4b : ¬ 4 ^ (n + 1) - 4 ^ n < 3 * 4 ^ n := by omega
            have h4c : 4 ^ (n + 1) - 4 ^ n ≤ 4 * 4 ^ n := by omega
            simp only [kochPt, h1, h2, h3, h4a, h4b, h4c, ↓reduceIte, Nat.sub_self,
              show 4 ^ (n + 1) - 4 ^ n - 3 * 4 ^ n = 0 by omega, kochPt_zero]
            ext j; fin_cases j <;> simp [reflectHalf, kochSim, pt2_zero, pt2_one]; ring
          · have h1 : ¬ 4 ^ (n + 1) - k < 4 ^ n := by omega
            have h2 : ¬ 4 ^ (n + 1) - k < 2 * 4 ^ n := by omega
            have h3 : 4 ^ (n + 1) - k < 3 * 4 ^ n := by omega
            simp only [kochPt, hk1, hk2, h1, h2, h3, ↓reduceIte]
            rw [reflectHalf_kochSim 1, ih (k - 4 ^ n) (by omega)]
            congr 2; omega
        · by_cases hk3 : k < 3 * 4 ^ n
          · by_cases hkeq : k = 2 * 4 ^ n
            · subst hkeq
              have h1 : ¬ 2 * 4 ^ n < 4 ^ n := by omega
              have h2 : ¬ 2 * 4 ^ n < 2 * 4 ^ n := by omega
              have h3 : 2 * 4 ^ n < 3 * 4 ^ n := by omega
              have hsub : 4 ^ (n + 1) - 2 * 4 ^ n = 2 * 4 ^ n := by omega
              simp only [kochPt, hsub, h1, h2, h3, ↓reduceIte, Nat.sub_self, kochPt_zero]
              ext j; fin_cases j <;> simp [reflectHalf, kochSim, pt2_zero, pt2_one]; ring
            · have h1 : ¬ 4 ^ (n + 1) - k < 4 ^ n := by omega
              have h2 : 4 ^ (n + 1) - k < 2 * 4 ^ n := by omega
              simp only [kochPt, hk1, hk2, hk3, h1, h2, ↓reduceIte]
              rw [reflectHalf_kochSim 2, ih (k - 2 * 4 ^ n) (by omega)]
              congr 2; omega
          · by_cases hkeq : k = 3 * 4 ^ n
            · subst hkeq
              have h1 : ¬ 3 * 4 ^ n < 4 ^ n := by omega
              have h2 : ¬ 3 * 4 ^ n < 2 * 4 ^ n := by omega
              have h3 : ¬ 3 * 4 ^ n < 3 * 4 ^ n := by omega
              have h4' : 3 * 4 ^ n ≤ 4 * 4 ^ n := by omega
              have hsub : 4 ^ (n + 1) - 3 * 4 ^ n = 4 ^ n := by omega
              have h1' : ¬ 4 ^ n < 4 ^ n := by omega
              have h2' : 4 ^ n < 2 * 4 ^ n := by omega
              simp only [kochPt, hsub, h1, h2, h3, h4', h1', h2', ↓reduceIte, Nat.sub_self,
                kochPt_zero]
              ext j; fin_cases j <;> simp [reflectHalf, kochSim, pt2_zero, pt2_one]; ring
            · by_cases hkend : k = 4 ^ (n + 1)
              · subst hkend; rw [Nat.sub_self, kochPt_end, kochPt_zero]
                ext j; fin_cases j <;> simp [reflectHalf, pt2_zero, pt2_one]
              · have h1 : 4 ^ (n + 1) - k < 4 ^ n := by omega
                have h4' : k ≤ 4 * 4 ^ n := by omega
                simp only [kochPt, hk1, hk2, hk3, h4', h1, ↓reduceIte]
                rw [reflectHalf_kochSim 3, ih (k - 3 * 4 ^ n) (by omega)]
                congr 2; omega

private lemma kochPt_step_dist (n : ℕ) :
    ∀ k, k < 4 ^ n → dist (kochPt n k) (kochPt n (k + 1)) = (1 / 3 : ℝ) ^ n := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this; simp only [kochPt, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      pow_zero]
    have hsq : dist (pt2 0 0) (pt2 1 0) ^ 2 = 1 ^ 2 := by
      rw [dist_pt2_sq]; simp [pt2_zero, pt2_one]
    nlinarith [dist_nonneg (x := pt2 0 0) (y := pt2 1 0)]
  | succ n ih =>
    intro k hk
    have hB : 0 < 4 ^ n := pow_pos (by norm_num) n
    have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [pow_succ]; ring
    have hjoint01 : kochSim 0 (pt2 1 0) = kochSim 1 (pt2 0 0) := by
      ext j; fin_cases j <;> simp [kochSim, pt2_zero, pt2_one]
    have hjoint12 : kochSim 1 (pt2 1 0) = kochSim 2 (pt2 0 0) := by
      ext j; fin_cases j <;> simp [kochSim, pt2_zero, pt2_one]; ring
    have hjoint23 : kochSim 2 (pt2 1 0) = kochSim 3 (pt2 0 0) := by
      ext j; fin_cases j <;> simp [kochSim, pt2_zero, pt2_one] <;> ring
    by_cases hk1 : k + 1 < 4 ^ n
    · have hk1' : k < 4 ^ n := by omega
      simp only [kochPt, hk1, hk1', ↓reduceIte]
      rw [kochSim_dist, ih k hk1', pow_succ']
    · by_cases hkeq1 : k + 1 = 4 ^ n
      · have hk1' : k < 4 ^ n := by omega
        have h1 : ¬ 4 ^ n < 4 ^ n := by omega
        have h2 : 4 ^ n < 2 * 4 ^ n := by omega
        rw [hkeq1]
        simp only [kochPt, hk1', h1, h2, ↓reduceIte, Nat.sub_self, kochPt_zero]
        rw [← hjoint01, ← kochPt_end n, kochSim_dist, ← hkeq1, ih k hk1', pow_succ']
      · by_cases hk2 : k + 1 < 2 * 4 ^ n
        · have h1a : ¬ k < 4 ^ n := by omega
          have h2a : k < 2 * 4 ^ n := by omega
          have h1b : ¬ k + 1 < 4 ^ n := by omega
          simp only [kochPt, h1a, h2a, h1b, hk2, ↓reduceIte]
          have hsub : k + 1 - 4 ^ n = (k - 4 ^ n) + 1 := by omega
          rw [hsub, kochSim_dist, ih (k - 4 ^ n) (by omega), pow_succ']
        · by_cases hkeq2 : k + 1 = 2 * 4 ^ n
          · have h1a : ¬ k < 4 ^ n := by omega
            have h2a : k < 2 * 4 ^ n := by omega
            have h1b : ¬ 2 * 4 ^ n < 4 ^ n := by omega
            have h2b : ¬ 2 * 4 ^ n < 2 * 4 ^ n := by omega
            have h3b : 2 * 4 ^ n < 3 * 4 ^ n := by omega
            rw [hkeq2]
            simp only [kochPt, h1a, h2a, h1b, h2b, h3b, ↓reduceIte, Nat.sub_self, kochPt_zero]
            have hsub : (k - 4 ^ n) + 1 = 4 ^ n := by omega
            have hih := ih (k - 4 ^ n) (by omega)
            rw [hsub] at hih
            rw [← hjoint12, ← kochPt_end n, kochSim_dist, hih, pow_succ']
          · by_cases hk3 : k + 1 < 3 * 4 ^ n
            · have h1a : ¬ k < 4 ^ n := by omega
              have h2a : ¬ k < 2 * 4 ^ n := by omega
              have h3a : k < 3 * 4 ^ n := by omega
              have h1b : ¬ k + 1 < 4 ^ n := by omega
              have h2b : ¬ k + 1 < 2 * 4 ^ n := by omega
              simp only [kochPt, h1a, h2a, h3a, h1b, h2b, hk3, ↓reduceIte]
              have hsub : k + 1 - 2 * 4 ^ n = (k - 2 * 4 ^ n) + 1 := by omega
              rw [hsub, kochSim_dist, ih (k - 2 * 4 ^ n) (by omega), pow_succ']
            · by_cases hkeq3 : k + 1 = 3 * 4 ^ n
              · have h1a : ¬ k < 4 ^ n := by omega
                have h2a : ¬ k < 2 * 4 ^ n := by omega
                have h3a : k < 3 * 4 ^ n := by omega
                have h1b : ¬ 3 * 4 ^ n < 4 ^ n := by omega
                have h2b : ¬ 3 * 4 ^ n < 2 * 4 ^ n := by omega
                have h3b : ¬ 3 * 4 ^ n < 3 * 4 ^ n := by omega
                have h4b : 3 * 4 ^ n ≤ 4 * 4 ^ n := by omega
                rw [hkeq3]
                simp only [kochPt, h1a, h2a, h3a, h1b, h2b, h3b, h4b, ↓reduceIte,
                  Nat.sub_self, kochPt_zero]
                have hsub : (k - 2 * 4 ^ n) + 1 = 4 ^ n := by omega
                have hih := ih (k - 2 * 4 ^ n) (by omega)
                rw [hsub] at hih
                rw [← hjoint23, ← kochPt_end n, kochSim_dist, hih, pow_succ']
              · have h1a : ¬ k < 4 ^ n := by omega
                have h2a : ¬ k < 2 * 4 ^ n := by omega
                have h3a : ¬ k < 3 * 4 ^ n := by omega
                have h4a : k ≤ 4 * 4 ^ n := by omega
                have h1b : ¬ k + 1 < 4 ^ n := by omega
                have h2b : ¬ k + 1 < 2 * 4 ^ n := by omega
                have h3b : ¬ k + 1 < 3 * 4 ^ n := by omega
                have h4b : k + 1 ≤ 4 * 4 ^ n := by omega
                simp only [kochPt, h1a, h2a, h3a, h4a, h1b, h2b, h3b, h4b, ↓reduceIte]
                have hsub : k + 1 - 3 * 4 ^ n = (k - 3 * 4 ^ n) + 1 := by omega
                rw [hsub, kochSim_dist, ih (k - 3 * 4 ^ n) (by omega), pow_succ']

/-- Invariant convex hull triangle `K` of the Koch curve:
`0 ≤ y`, `√3 * y ≤ x`, and `√3 * y ≤ 1 - x`. -/
private def InKochTri (p : Point2) : Prop :=
  0 ≤ p 1 ∧ Real.sqrt 3 * p 1 ≤ p 0 ∧ Real.sqrt 3 * p 1 ≤ 1 - p 0

private lemma kochSim_inKochTri (i : Fin 4) {p : Point2} (hp : InKochTri p) :
    InKochTri (kochSim i p) := by
  obtain ⟨hy, h1, h2⟩ := hp
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp only [kochSim, pt2_zero, pt2_one] <;> nlinarith

private lemma kochPt_inKochTri (n : ℕ) : ∀ k, k ≤ 4 ^ n → InKochTri (kochPt n k) := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;>
      refine ⟨?_, ?_, ?_⟩ <;> simp [kochPt, pt2_zero, pt2_one]
  | succ n ih =>
    intro k hk
    have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [pow_succ]; ring
    dsimp only [kochPt]
    split_ifs with h1 h2 h3 h4'
    · exact kochSim_inKochTri 0 (ih k (by omega))
    · exact kochSim_inKochTri 1 (ih (k - 4 ^ n) (by omega))
    · exact kochSim_inKochTri 2 (ih (k - 2 * 4 ^ n) (by omega))
    · exact kochSim_inKochTri 3 (ih (k - 3 * 4 ^ n) (by omega))
    · omega

private lemma inKochTri_diam {p q : Point2} (hp : InKochTri p) (hq : InKochTri q) :
    dist p q ≤ 1 := by
  obtain ⟨hp0, hp1, hp2⟩ := hp
  obtain ⟨hq0, hq1, hq2⟩ := hq
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpx0 : 0 ≤ p 0 := by nlinarith
  have hpx1 : p 0 ≤ 1 := by nlinarith
  have hqx0 : 0 ≤ q 0 := by nlinarith
  have hqx1 : q 0 ≤ 1 := by nlinarith
  -- Direct check: `(p0 - q0)^2 + (p1 - q1)^2 ≤ 1`.
  have hpy : 2 * Real.sqrt 3 * p 1 ≤ 1 := by linarith
  have hqy : 2 * Real.sqrt 3 * q 1 ≤ 1 := by linarith
  have hbound : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ 1 := by
    have hdiff1 : p 0 - q 0 ≤ 1 - Real.sqrt 3 * (p 1 + q 1) := by linarith
    have hdiff2 : q 0 - p 0 ≤ 1 - Real.sqrt 3 * (p 1 + q 1) := by linarith
    have hA : 0 ≤ 1 - Real.sqrt 3 * (p 1 + q 1) := by nlinarith
    have hdx : (p 0 - q 0) ^ 2 ≤ (1 - Real.sqrt 3 * (p 1 + q 1)) ^ 2 := by nlinarith
    have hsq_expand : (1 - Real.sqrt 3 * (p 1 + q 1)) ^ 2 + (p 1 - q 1) ^ 2 =
        1 - 2 * Real.sqrt 3 * p 1 - 2 * Real.sqrt 3 * q 1 +
          4 * p 1 ^ 2 + 4 * p 1 * q 1 + 4 * q 1 ^ 2 := by
      ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    have h4p : 4 * p 1 ^ 2 ≤ 2 / 3 * Real.sqrt 3 * p 1 := by nlinarith
    have h4q : 4 * q 1 ^ 2 ≤ 2 / 3 * Real.sqrt 3 * q 1 := by nlinarith
    have h4pq : 4 * p 1 * q 1 ≤ 2 / 3 * Real.sqrt 3 * p 1 + 2 / 3 * Real.sqrt 3 * q 1 := by
      nlinarith
    linarith [mul_nonneg hs3.le hp0, mul_nonneg hs3.le hq0]
  exact dist_pt2_le_of_sq zero_le_one (by simpa using hbound)

/-- Endpoint turning bound for the Koch curve: for all `0 ≤ a ≤ c ≤ 4^n`,
`dist (kochPt n c) (1, 0) ≤ 3 * dist (kochPt n a) (1, 0)`. -/
private lemma kochPt_endpoint_right (n : ℕ) :
    ∀ a c, a ≤ c → c ≤ 4 ^ n →
      dist (kochPt n c) (pt2 1 0) ≤ 3 * dist (kochPt n a) (pt2 1 0) := by
  induction n with
  | zero =>
    intro a c hac hc
    have h_cases : (a = 0 ∧ (c = 0 ∨ c = 1)) ∨ (a = 1 ∧ c = 1) := by omega
    rcases h_cases with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · linarith [dist_nonneg (x := kochPt 0 0) (y := pt2 1 0)]
    · simp only [kochPt, ↓reduceIte, one_ne_zero, dist_self]
      linarith [dist_nonneg (x := pt2 0 0) (y := pt2 1 0)]
    · linarith [dist_nonneg (x := kochPt 0 1) (y := pt2 1 0)]
  | succ n ih =>
    intro a c hac hc
    have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [pow_succ]; ring
    by_cases ha3 : 3 * 4 ^ n ≤ a
    · have h1a : ¬ a < 4 ^ n := by omega
      have h2a : ¬ a < 2 * 4 ^ n := by omega
      have h3a : ¬ a < 3 * 4 ^ n := by omega
      have h4a : a ≤ 4 * 4 ^ n := by omega
      have h1c : ¬ c < 4 ^ n := by omega
      have h2c : ¬ c < 2 * 4 ^ n := by omega
      have h3c : ¬ c < 3 * 4 ^ n := by omega
      have h4c : c ≤ 4 * 4 ^ n := by omega
      simp only [kochPt, h1a, h2a, h3a, h4a, h1c, h2c, h3c, h4c, ↓reduceIte]
      have he : pt2 1 0 = kochSim 3 (pt2 1 0) := by
        ext j; fin_cases j <;> simp [kochSim, pt2_zero, pt2_one]; norm_num
      rw [he, kochSim_dist, kochSim_dist]
      have := ih (a - 3 * 4 ^ n) (c - 3 * 4 ^ n) (by omega) (by omega)
      linarith
    · have hc_le : dist (kochPt (n + 1) c) (pt2 1 0) ≤ 1 := by
        have h10 : InKochTri (pt2 1 0) := ⟨by simp [pt2_one], by simp [pt2_zero, pt2_one],
          by simp [pt2_zero, pt2_one]⟩
        exact inKochTri_diam (kochPt_inKochTri (n + 1) c hc) h10
      have hax : (kochPt (n + 1) a) 0 ≤ 2 / 3 := by
        have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        dsimp only [kochPt]
        split_ifs with h1 h2 h3 h4'
        · obtain ⟨hp0, hp1, hp2⟩ := kochPt_inKochTri n a (by omega)
          simp only [kochSim, pt2_zero]; nlinarith
        · obtain ⟨hp0, hp1, hp2⟩ := kochPt_inKochTri n (a - 4 ^ n) (by omega)
          simp only [kochSim, pt2_zero]; nlinarith
        · obtain ⟨hp0, hp1, hp2⟩ := kochPt_inKochTri n (a - 2 * 4 ^ n) (by omega)
          simp only [kochSim, pt2_zero]; nlinarith
        · omega
        · omega
      have hda : (1 / 3 : ℝ) ≤ dist (kochPt (n + 1) a) (pt2 1 0) := by
        have h := dist_pt2_ge_abs_x (kochPt (n + 1) a) (pt2 1 0)
        rw [pt2_zero] at h
        have habs : (1 / 3 : ℝ) ≤ |(kochPt (n + 1) a) 0 - 1| := by
          rw [abs_of_nonpos (by linarith)]; linarith
        linarith
      linarith

/-- Symmetric left-endpoint turning bound: for `0 ≤ c ≤ b ≤ 4^n`,
`dist (kochPt n c) (0, 0) ≤ 3 * dist (kochPt n b) (0, 0)`. -/
private lemma kochPt_endpoint_left (n : ℕ) (c b : ℕ) (hcb : c ≤ b) (hb : b ≤ 4 ^ n) :
    dist (kochPt n c) (pt2 0 0) ≤ 3 * dist (kochPt n b) (pt2 0 0) := by
  have hr0 : reflectHalf (pt2 0 0) = pt2 1 0 := by
    ext j; fin_cases j <;> simp [reflectHalf, pt2_zero, pt2_one]
  rw [← reflectHalf_dist (kochPt n c) (pt2 0 0), ← reflectHalf_dist (kochPt n b) (pt2 0 0),
    hr0, kochPt_reflect n c (by omega), kochPt_reflect n b hb]
  exact kochPt_endpoint_right n (4 ^ n - b) (4 ^ n - c) (by omega) (by omega)

/-- Angle-cone separation between adjacent sub-pieces `S_0(K)` and `S_1(K)`. -/
private lemma koch_sep_01 {p q : Point2} (hp : InKochTri p) (hq : InKochTri q) :
    dist (kochSim 0 p) (pt2 (1 / 3) 0) + dist (pt2 (1 / 3) 0) (kochSim 1 q) ≤
      4 * dist (kochSim 0 p) (kochSim 1 q) := by
  obtain ⟨hp0, hp1, hp2⟩ := hp
  obtain ⟨hq0, hq1, hq2⟩ := hq
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set A := kochSim 0 p
  set B := kochSim 1 q
  set M := pt2 (1 / 3) 0
  set ux := A 0 - M 0; set uy := A 1 - M 1
  set vx := B 0 - M 0; set vy := B 1 - M 1
  have hux : ux ≤ 0 := by simp only [ux, A, M, kochSim, pt2_zero]; nlinarith
  have huy_nn : 0 ≤ uy := by simp only [uy, A, M, kochSim, pt2_one]; nlinarith
  have huy_le : Real.sqrt 3 * uy ≤ -ux := by
    simp only [ux, uy, A, M, kochSim, pt2_zero, pt2_one]; nlinarith
  have hvx : 0 ≤ vx := by simp only [vx, B, M, kochSim, pt2_zero]; nlinarith
  have hvy : 0 ≤ vy := by simp only [vy, B, M, kochSim, pt2_one]; nlinarith
  have hu2 : dist A M ^ 2 = ux ^ 2 + uy ^ 2 := by rw [dist_pt2_sq]
  have hv2 : dist M B ^ 2 = vx ^ 2 + vy ^ 2 := by rw [dist_comm M B, dist_pt2_sq]
  have hab2 : dist A B ^ 2 = (ux - vx) ^ 2 + (uy - vy) ^ 2 := by
    rw [dist_pt2_sq]; congr 1 <;> [simp only [ux, vx]; simp only [uy, vy]] <;> ring
  have hlaw : dist A B ^ 2 = dist A M ^ 2 + dist M B ^ 2 - 2 * (ux * vx + uy * vy) := by
    rw [hu2, hv2, hab2]; ring
  have huy_half : 2 * uy ≤ dist A M := by
    have h3 : 3 * uy ^ 2 ≤ ux ^ 2 := by
      have h := mul_self_le_mul_self (by positivity) huy_le
      nlinarith
    have : (2 * uy) ^ 2 ≤ dist A M ^ 2 := by rw [hu2]; linarith
    nlinarith [dist_nonneg (x := A) (y := M)]
  have hvy_le : vy ≤ dist M B := by
    have : vy ^ 2 ≤ dist M B ^ 2 := by rw [hv2]; nlinarith
    nlinarith [dist_nonneg (x := M) (y := B)]
  have huxvx : ux * vx ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hux hvx
  have hdot : ux * vx + uy * vy ≤ (1 / 2 : ℝ) * (dist A M * dist M B) := by
    have h1 : 2 * uy * vy ≤ dist A M * dist M B :=
      mul_le_mul huy_half hvy_le hvy dist_nonneg
    linarith
  have hsq_ge : (dist A M + dist M B) ^ 2 ≤ (4 * dist A B) ^ 2 := by
    have hdiff : (dist A M - dist M B) ^ 2 =
        dist A M ^ 2 - 2 * (dist A M * dist M B) + dist M B ^ 2 := by ring
    have hsum : (dist A M + dist M B) ^ 2 =
        dist A M ^ 2 + 2 * (dist A M * dist M B) + dist M B ^ 2 := by ring
    have h4sq : (4 * dist A B) ^ 2 = 16 * dist A B ^ 2 := by ring
    have h2ab : 2 * (dist A M * dist M B) ≤ dist A M ^ 2 + dist M B ^ 2 := by
      linarith [sq_nonneg (dist A M - dist M B)]
    linarith [sq_nonneg (dist A M), sq_nonneg (dist M B)]
  exact le_of_sq_le_sq hsq_ge (by positivity)

/-- Angle-cone separation between adjacent sub-pieces `S_1(K)` and `S_2(K)`. -/
private lemma koch_sep_12 {p q : Point2} (hp : InKochTri p) (hq : InKochTri q) :
    dist (kochSim 1 p) (pt2 (1 / 2) (Real.sqrt 3 / 6)) +
      dist (pt2 (1 / 2) (Real.sqrt 3 / 6)) (kochSim 2 q) ≤
      4 * dist (kochSim 1 p) (kochSim 2 q) := by
  obtain ⟨hp0, hp1, hp2⟩ := hp
  obtain ⟨hq0, hq1, hq2⟩ := hq
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set A := kochSim 1 p
  set B := kochSim 2 q
  set M := pt2 (1 / 2) (Real.sqrt 3 / 6)
  set ux := A 0 - M 0; set uy := A 1 - M 1
  set vx := B 0 - M 0; set vy := B 1 - M 1
  have hux : ux ≤ 0 := by simp only [ux, A, M, kochSim, pt2_zero]; nlinarith
  have huy : uy ≤ 0 := by simp only [uy, A, M, kochSim, pt2_one]; nlinarith
  have hvx : 0 ≤ vx := by simp only [vx, B, M, kochSim, pt2_zero]; nlinarith
  have hvy : vy ≤ 0 := by simp only [vy, B, M, kochSim, pt2_one]; nlinarith
  have huy_bound : -uy ≤ Real.sqrt 3 * (-ux) := by
    simp only [ux, uy, A, M, kochSim, pt2_zero, pt2_one]; nlinarith
  have hvy_bound : -vy ≤ Real.sqrt 3 * vx := by
    simp only [vx, vy, B, M, kochSim, pt2_zero, pt2_one]; nlinarith
  have hu2 : dist A M ^ 2 = ux ^ 2 + uy ^ 2 := by rw [dist_pt2_sq]
  have hv2 : dist M B ^ 2 = vx ^ 2 + vy ^ 2 := by rw [dist_comm M B, dist_pt2_sq]
  have hab2 : dist A B ^ 2 = (ux - vx) ^ 2 + (uy - vy) ^ 2 := by
    rw [dist_pt2_sq]; congr 1 <;> [simp only [ux, vx]; simp only [uy, vy]] <;> ring
  have hlaw : dist A B ^ 2 = dist A M ^ 2 + dist M B ^ 2 - 2 * (ux * vx + uy * vy) := by
    rw [hu2, hv2, hab2]; ring
  have huy_sq : 4 * uy ^ 2 ≤ 3 * dist A M ^ 2 := by
    have h := mul_self_le_mul_self (by linarith) huy_bound
    rw [hu2]; nlinarith
  have hvy_sq : 4 * vy ^ 2 ≤ 3 * dist M B ^ 2 := by
    have h := mul_self_le_mul_self (by linarith) hvy_bound
    rw [hv2]; nlinarith
  have hprod_sq : (4 * (uy * vy)) ^ 2 ≤ (3 * dist A M * dist M B) ^ 2 := by
    have h1 : (4 * uy ^ 2) * (4 * vy ^ 2) ≤ (3 * dist A M ^ 2) * (3 * dist M B ^ 2) :=
      mul_le_mul huy_sq hvy_sq (by positivity) (by positivity)
    linarith [show (4 * (uy * vy)) ^ 2 = (4 * uy ^ 2) * (4 * vy ^ 2) by ring,
      show (3 * dist A M * dist M B) ^ 2 = (3 * dist A M ^ 2) * (3 * dist M B ^ 2) by ring]
  have huyvy : 0 ≤ uy * vy := mul_nonneg_of_nonpos_of_nonpos huy hvy
  have huv_y : 4 * (uy * vy) ≤ 3 * dist A M * dist M B :=
    le_of_sq_le_sq hprod_sq (by positivity)
  have huxvx : ux * vx ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hux hvx
  have hdot : ux * vx + uy * vy ≤ (3 / 4 : ℝ) * dist A M * dist M B := by linarith
  have hsq_ge : (dist A M + dist M B) ^ 2 ≤ (4 * dist A B) ^ 2 := by
    have hdiff : (dist A M - dist M B) ^ 2 =
        dist A M ^ 2 - 2 * (dist A M * dist M B) + dist M B ^ 2 := by ring
    have hsum : (dist A M + dist M B) ^ 2 =
        dist A M ^ 2 + 2 * (dist A M * dist M B) + dist M B ^ 2 := by ring
    have h4sq : (4 * dist A B) ^ 2 = 16 * dist A B ^ 2 := by ring
    have h2ab : 2 * (dist A M * dist M B) ≤ dist A M ^ 2 + dist M B ^ 2 := by
      linarith [sq_nonneg (dist A M - dist M B)]
    linarith [sq_nonneg (dist A M), sq_nonneg (dist M B)]
  exact le_of_sq_le_sq hsq_ge (by positivity)

/-- **Uniform Bounded-Turning Theorem for the Koch Curve** (`c₀ = 16`):
For every `n ≥ 0` and every `0 ≤ a ≤ c ≤ b ≤ 4^n`,
`dist (kochPt n a) (kochPt n c) ≤ 16 * dist (kochPt n a) (kochPt n b)`. -/
theorem kochPt_bounded_turning (n : ℕ) :
    ∀ a c b, a ≤ c → c ≤ b → b ≤ 4 ^ n →
      dist (kochPt n a) (kochPt n c) ≤ 16 * dist (kochPt n a) (kochPt n b) := by
  induction n with
  | zero =>
    intro a c b hac hcb hb
    have h_cases : a = c ∨ c = b := by omega
    rcases h_cases with rfl | rfl
    · rw [dist_self]; linarith [dist_nonneg (x := kochPt 0 a) (y := kochPt 0 b)]
    · linarith [dist_nonneg (x := kochPt 0 a) (y := kochPt 0 c)]
  | succ n ih =>
    intro a c b hac hcb hb
    have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [pow_succ]; ring
    have hB : 0 < 4 ^ n := pow_pos (by norm_num) n
    -- Express every vertex in piece `i ∈ {0, 1, 2, 3}` via `kochSim i`.
    have hpiece0 : ∀ k, k ≤ 4 ^ n → kochPt (n + 1) k = kochSim 0 (kochPt n k) := by
      intro k hk
      by_cases hlt : k < 4 ^ n
      · simp [kochPt, hlt]
      · have hkeq : k = 4 ^ n := by omega
        subst hkeq
        have h1 : ¬ 4 ^ n < 4 ^ n := by omega
        have h2 : 4 ^ n < 2 * 4 ^ n := by omega
        simp only [kochPt, h1, h2, ↓reduceIte, Nat.sub_self, kochPt_zero, kochPt_end]
        ext j; fin_cases j <;> simp [kochSim, pt2_zero, pt2_one]
    have hpiece1 : ∀ k, 4 ^ n ≤ k → k ≤ 2 * 4 ^ n →
        kochPt (n + 1) k = kochSim 1 (kochPt n (k - 4 ^ n)) := by
      intro k h1 h2
      by_cases hlt : k < 2 * 4 ^ n
      · have h1' : ¬ k < 4 ^ n := by omega
        simp [kochPt, h1', hlt]
      · have hkeq : k = 2 * 4 ^ n := by omega
        subst hkeq
        have h1' : ¬ 2 * 4 ^ n < 4 ^ n := by omega
        have h2' : ¬ 2 * 4 ^ n < 2 * 4 ^ n := by omega
        have h3' : 2 * 4 ^ n < 3 * 4 ^ n := by omega
        have hsub : 2 * 4 ^ n - 4 ^ n = 4 ^ n := by omega
        simp only [kochPt, h1', h2', h3', ↓reduceIte, Nat.sub_self, hsub, kochPt_zero, kochPt_end]
        ext j; fin_cases j <;> simp [kochSim, pt2_zero, pt2_one]; ring
    have hpiece2 : ∀ k, 2 * 4 ^ n ≤ k → k ≤ 3 * 4 ^ n →
        kochPt (n + 1) k = kochSim 2 (kochPt n (k - 2 * 4 ^ n)) := by
      intro k h1 h2
      by_cases hlt : k < 3 * 4 ^ n
      · have h1' : ¬ k < 4 ^ n := by omega
        have h2' : ¬ k < 2 * 4 ^ n := by omega
        simp [kochPt, h1', h2', hlt]
      · have hkeq : k = 3 * 4 ^ n := by omega
        subst hkeq
        have h1' : ¬ 3 * 4 ^ n < 4 ^ n := by omega
        have h2' : ¬ 3 * 4 ^ n < 2 * 4 ^ n := by omega
        have h3' : ¬ 3 * 4 ^ n < 3 * 4 ^ n := by omega
        have h4' : 3 * 4 ^ n ≤ 4 * 4 ^ n := by omega
        have hsub : 3 * 4 ^ n - 2 * 4 ^ n = 4 ^ n := by omega
        simp only [kochPt, h1', h2', h3', h4', ↓reduceIte, Nat.sub_self, hsub, kochPt_zero,
          kochPt_end]
        ext j; fin_cases j <;> simp [kochSim, pt2_zero, pt2_one] <;> ring
    have hpiece3 : ∀ k, 3 * 4 ^ n ≤ k → k ≤ 4 * 4 ^ n →
        kochPt (n + 1) k = kochSim 3 (kochPt n (k - 3 * 4 ^ n)) := by
      intro k h1 h2
      have h1' : ¬ k < 4 ^ n := by omega
      have h2' : ¬ k < 2 * 4 ^ n := by omega
      have h3' : ¬ k < 3 * 4 ^ n := by omega
      simp [kochPt, h1', h2', h3', h2]
    have hdiam : dist (kochPt (n + 1) a) (kochPt (n + 1) c) ≤ 1 :=
      inKochTri_diam (kochPt_inKochTri (n + 1) a (by omega)) (kochPt_inKochTri (n + 1) c (by omega))
    have hx_le_13 : ∀ k, k ≤ 4 ^ n → (kochPt (n + 1) k) 0 ≤ 1 / 3 := by
      intro k hk; rw [hpiece0 k hk]
      obtain ⟨h0, h1, h2⟩ := kochPt_inKochTri n k hk
      simp only [kochSim, pt2_zero]; nlinarith [Real.sqrt_nonneg 3]
    have hx_le_12 : ∀ k, 4 ^ n ≤ k → k ≤ 2 * 4 ^ n → (kochPt (n + 1) k) 0 ≤ 1 / 2 := by
      intro k h1 h2; rw [hpiece1 k h1 h2]
      obtain ⟨hp0, hp1, hp2⟩ := kochPt_inKochTri n (k - 4 ^ n) (by omega)
      simp only [kochSim, pt2_zero]; nlinarith [Real.sqrt_nonneg 3]
    have hx_ge_12 : ∀ k, 2 * 4 ^ n ≤ k → k ≤ 3 * 4 ^ n → 1 / 2 ≤ (kochPt (n + 1) k) 0 := by
      intro k h1 h2; rw [hpiece2 k h1 h2]
      obtain ⟨hp0, hp1, hp2⟩ := kochPt_inKochTri n (k - 2 * 4 ^ n) (by omega)
      simp only [kochSim, pt2_zero]; nlinarith [Real.sqrt_nonneg 3]
    have hx_ge_23 : ∀ k, 3 * 4 ^ n ≤ k → k ≤ 4 * 4 ^ n → 2 / 3 ≤ (kochPt (n + 1) k) 0 := by
      intro k h1 h2; rw [hpiece3 k h1 h2]
      obtain ⟨hp0, hp1, hp2⟩ := kochPt_inKochTri n (k - 3 * 4 ^ n) (by omega)
      simp only [kochSim, pt2_zero]; nlinarith [Real.sqrt_nonneg 3]
    -- Case split on the sub-pieces of `a` and `b`.
    by_cases hb0 : b ≤ 4 ^ n
    · rw [hpiece0 a (by omega), hpiece0 c (by omega), hpiece0 b hb0, kochSim_dist, kochSim_dist]
      linarith [ih a c b hac hcb hb0]
    · by_cases ha1 : 4 ^ n ≤ a
      · by_cases hb1 : b ≤ 2 * 4 ^ n
        · rw [hpiece1 a ha1 (by omega), hpiece1 c (by omega) (by omega), hpiece1 b (by omega) hb1,
            kochSim_dist, kochSim_dist]
          linarith [ih (a - 4 ^ n) (c - 4 ^ n) (b - 4 ^ n) (by omega) (by omega) (by omega)]
        · by_cases ha2 : 2 * 4 ^ n ≤ a
          · by_cases hb2 : b ≤ 3 * 4 ^ n
            · rw [hpiece2 a ha2 (by omega), hpiece2 c (by omega) (by omega),
                hpiece2 b (by omega) hb2, kochSim_dist, kochSim_dist]
              linarith [ih (a - 2 * 4 ^ n) (c - 2 * 4 ^ n) (b - 2 * 4 ^ n)
                (by omega) (by omega) (by omega)]
            · by_cases ha3 : 3 * 4 ^ n ≤ a
              · rw [hpiece3 a ha3 (by omega), hpiece3 c (by omega) (by omega),
                  hpiece3 b (by omega) (by omega), kochSim_dist, kochSim_dist]
                linarith [ih (a - 3 * 4 ^ n) (c - 3 * 4 ^ n) (b - 3 * 4 ^ n)
                  (by omega) (by omega) (by omega)]
              · -- `a ∈ piece 2`, `b ∈ piece 3` (reflection of `(0, 1)`!)
                set M := pt2 (2 / 3) 0
                have hM : M = kochPt (n + 1) (3 * 4 ^ n) := by
                  rw [hpiece3 (3 * 4 ^ n) le_rfl (by omega), Nat.sub_self, kochPt_zero]
                  ext j; fin_cases j <;> simp [M, kochSim, pt2_zero, pt2_one]
                have hsep : dist (kochPt (n + 1) a) M + dist M (kochPt (n + 1) b) ≤
                    4 * dist (kochPt (n + 1) a) (kochPt (n + 1) b) := by
                  have hrM : reflectHalf M = pt2 (1 / 3) 0 := by
                    ext j; fin_cases j <;> simp [M, reflectHalf, pt2_zero, pt2_one]; norm_num
                  rw [← reflectHalf_dist (kochPt (n + 1) a) M,
                      ← reflectHalf_dist M (kochPt (n + 1) b),
                      ← reflectHalf_dist (kochPt (n + 1) a) (kochPt (n + 1) b),
                      hrM, kochPt_reflect (n + 1) a (by omega), kochPt_reflect (n + 1) b hb,
                      hpiece0 (4 ^ (n + 1) - b) (by omega),
                      hpiece1 (4 ^ (n + 1) - a) (by omega) (by omega),
                      dist_comm (kochSim 1 _) (pt2 (1 / 3) 0),
                      dist_comm (pt2 (1 / 3) 0) (kochSim 0 _),
                      dist_comm (kochSim 1 _) (kochSim 0 _), add_comm]
                  exact koch_sep_01 (kochPt_inKochTri n _ (by omega))
                    (kochPt_inKochTri n _ (by omega))
                by_cases hc2 : c ≤ 3 * 4 ^ n
                · have hw : dist (kochPt (n + 1) c) M ≤ 3 * dist (kochPt (n + 1) a) M := by
                    rw [hM, hpiece2 c (by omega) hc2, hpiece2 a ha2 (by omega),
                        hpiece2 (3 * 4 ^ n) (by omega) le_rfl,
                        show 3 * 4 ^ n - 2 * 4 ^ n = 4 ^ n by omega, kochPt_end,
                        kochSim_dist, kochSim_dist]
                    linarith [kochPt_endpoint_right n (a - 2 * 4 ^ n) (c - 2 * 4 ^ n)
                      (by omega) (by omega)]
                  have htri : dist (kochPt (n + 1) a) (kochPt (n + 1) c) ≤
                      dist (kochPt (n + 1) a) M + dist M (kochPt (n + 1) c) := dist_triangle _ _ _
                  rw [dist_comm M (kochPt (n + 1) c)] at htri
                  nlinarith [dist_nonneg (x := M) (y := kochPt (n + 1) b)]
                · have hw : dist M (kochPt (n + 1) c) ≤ 3 * dist M (kochPt (n + 1) b) := by
                    rw [hM, hpiece3 c (by omega) (by omega), hpiece3 b (by omega) (by omega),
                        hpiece3 (3 * 4 ^ n) le_rfl (by omega), Nat.sub_self, kochPt_zero,
                        dist_comm (kochSim 3 (pt2 0 0)), dist_comm (kochSim 3 (pt2 0 0)),
                        kochSim_dist, kochSim_dist]
                    linarith [kochPt_endpoint_left n (c - 3 * 4 ^ n) (b - 3 * 4 ^ n)
                      (by omega) (by omega)]
                  have htri : dist (kochPt (n + 1) a) (kochPt (n + 1) c) ≤
                      dist (kochPt (n + 1) a) M + dist M (kochPt (n + 1) c) := dist_triangle _ _ _
                  linarith [dist_nonneg (x := kochPt (n + 1) a) (y := M),
                    dist_nonneg (x := kochPt (n + 1) a) (y := kochPt (n + 1) b)]
          · -- `a ∈ piece 1`, `b ∈ piece 2` or `piece 3`
            by_cases hb2 : b ≤ 3 * 4 ^ n
            · -- `a ∈ piece 1`, `b ∈ piece 2`
              set M := pt2 (1 / 2) (Real.sqrt 3 / 6)
              have hM : M = kochPt (n + 1) (2 * 4 ^ n) := by
                rw [hpiece2 (2 * 4 ^ n) le_rfl (by omega), Nat.sub_self, kochPt_zero]
                ext j; fin_cases j <;> simp [M, kochSim, pt2_zero, pt2_one]
              have hsep : dist (kochPt (n + 1) a) M + dist M (kochPt (n + 1) b) ≤
                  4 * dist (kochPt (n + 1) a) (kochPt (n + 1) b) := by
                rw [hpiece1 a ha1 (by omega), hpiece2 b (by omega) hb2]
                exact koch_sep_12 (kochPt_inKochTri n _ (by omega))
                  (kochPt_inKochTri n _ (by omega))
              by_cases hc1 : c ≤ 2 * 4 ^ n
              · have hw : dist (kochPt (n + 1) c) M ≤ 3 * dist (kochPt (n + 1) a) M := by
                  rw [hM, hpiece1 c (by omega) hc1, hpiece1 a ha1 (by omega),
                      hpiece1 (2 * 4 ^ n) (by omega) le_rfl,
                      show 2 * 4 ^ n - 4 ^ n = 4 ^ n by omega, kochPt_end,
                      kochSim_dist, kochSim_dist]
                  linarith [kochPt_endpoint_right n (a - 4 ^ n) (c - 4 ^ n) (by omega) (by omega)]
                have htri : dist (kochPt (n + 1) a) (kochPt (n + 1) c) ≤
                    dist (kochPt (n + 1) a) M + dist M (kochPt (n + 1) c) := dist_triangle _ _ _
                rw [dist_comm M (kochPt (n + 1) c)] at htri
                nlinarith [dist_nonneg (x := M) (y := kochPt (n + 1) b)]
              · have hw : dist M (kochPt (n + 1) c) ≤ 3 * dist M (kochPt (n + 1) b) := by
                  rw [hM, hpiece2 c (by omega) (by omega), hpiece2 b (by omega) hb2,
                      hpiece2 (2 * 4 ^ n) le_rfl (by omega), Nat.sub_self, kochPt_zero,
                      dist_comm (kochSim 2 (pt2 0 0)), dist_comm (kochSim 2 (pt2 0 0)),
                      kochSim_dist, kochSim_dist]
                  linarith [kochPt_endpoint_left n (c - 2 * 4 ^ n) (b - 2 * 4 ^ n)
                    (by omega) (by omega)]
                have htri : dist (kochPt (n + 1) a) (kochPt (n + 1) c) ≤
                    dist (kochPt (n + 1) a) M + dist M (kochPt (n + 1) c) := dist_triangle _ _ _
                linarith [dist_nonneg (x := kochPt (n + 1) a) (y := M),
                  dist_nonneg (x := kochPt (n + 1) a) (y := kochPt (n + 1) b)]
            · -- `a ∈ piece 1`, `b ∈ piece 3`: `x_b - x_a ≥ 1/6`!
              have hax := hx_le_12 a ha1 (by omega)
              have hbx := hx_ge_23 b (by omega) (by omega)
              have hdx := dist_pt2_ge_abs_x (kochPt (n + 1) a) (kochPt (n + 1) b)
              have habs : (1 / 6 : ℝ) ≤ |(kochPt (n + 1) a) 0 - (kochPt (n + 1) b) 0| := by
                rw [abs_of_nonpos (by linarith)]; linarith
              linarith
      · -- `a ∈ piece 0`, `b ∈ piece 1, 2, or 3`
        by_cases hb1 : b ≤ 2 * 4 ^ n
        · -- `a ∈ piece 0`, `b ∈ piece 1`
          set M := pt2 (1 / 3) 0
          have hM : M = kochPt (n + 1) (4 ^ n) := by
            rw [hpiece1 (4 ^ n) le_rfl (by omega), Nat.sub_self, kochPt_zero]
            ext j; fin_cases j <;> simp [M, kochSim, pt2_zero, pt2_one]
          have hsep : dist (kochPt (n + 1) a) M + dist M (kochPt (n + 1) b) ≤
              4 * dist (kochPt (n + 1) a) (kochPt (n + 1) b) := by
            rw [hpiece0 a (by omega), hpiece1 b (by omega) hb1]
            exact koch_sep_01 (kochPt_inKochTri n _ (by omega)) (kochPt_inKochTri n _ (by omega))
          by_cases hc0 : c ≤ 4 ^ n
          · have hw : dist (kochPt (n + 1) c) M ≤ 3 * dist (kochPt (n + 1) a) M := by
              rw [hM, hpiece0 c hc0, hpiece0 a (by omega), hpiece0 (4 ^ n) le_rfl, kochPt_end,
                  kochSim_dist, kochSim_dist]
              linarith [kochPt_endpoint_right n a c hac hc0]
            have htri : dist (kochPt (n + 1) a) (kochPt (n + 1) c) ≤
                dist (kochPt (n + 1) a) M + dist M (kochPt (n + 1) c) := dist_triangle _ _ _
            rw [dist_comm M (kochPt (n + 1) c)] at htri
            nlinarith [dist_nonneg (x := M) (y := kochPt (n + 1) b)]
          · have hw : dist M (kochPt (n + 1) c) ≤ 3 * dist M (kochPt (n + 1) b) := by
              rw [hM, hpiece1 c (by omega) (by omega), hpiece1 b (by omega) hb1,
                  hpiece1 (4 ^ n) le_rfl (by omega), Nat.sub_self, kochPt_zero,
                  dist_comm (kochSim 1 (pt2 0 0)), dist_comm (kochSim 1 (pt2 0 0)),
                  kochSim_dist, kochSim_dist]
              linarith [kochPt_endpoint_left n (c - 4 ^ n) (b - 4 ^ n) (by omega) (by omega)]
            have htri : dist (kochPt (n + 1) a) (kochPt (n + 1) c) ≤
                dist (kochPt (n + 1) a) M + dist M (kochPt (n + 1) c) := dist_triangle _ _ _
            linarith [dist_nonneg (x := kochPt (n + 1) a) (y := M),
              dist_nonneg (x := kochPt (n + 1) a) (y := kochPt (n + 1) b)]
        · -- `a ∈ piece 0`, `b ∈ piece 2` or `piece 3`: `x_b - x_a ≥ 1/6`!
          have hax := hx_le_13 a (by omega)
          have hbx : 1 / 2 ≤ (kochPt (n + 1) b) 0 := by
            by_cases hb2 : b ≤ 3 * 4 ^ n
            · exact hx_ge_12 b (by omega) hb2
            · linarith [hx_ge_23 b (by omega) (by omega)]
          have hdx := dist_pt2_ge_abs_x (kochPt (n + 1) a) (kochPt (n + 1) b)
          have habs : (1 / 6 : ℝ) ≤ |(kochPt (n + 1) a) 0 - (kochPt (n + 1) b) 0| := by
            rw [abs_of_nonpos (by linarith)]; linarith
          linarith

/-- Lower bound on any walk length in `pathGraph (N + 1)` with uniform step length `δ`. -/
private lemma walkEuclideanLength_pathGraph_ge {N : ℕ} (pos : Fin (N + 1) → Point2) (δ : ℝ)
    (hstep : ∀ k : ℕ, (hk : k < N) → dist (pos ⟨k, by omega⟩) (pos ⟨k + 1, by omega⟩) = δ)
    {u v : Fin (N + 1)} (w : (SimpleGraph.pathGraph (N + 1)).Walk u v) :
    ((v.val : ℝ) - (u.val : ℝ)) * δ ≤ walkEuclideanLength pos w := by
  induction w with
  | nil => simp [walkEuclideanLength_nil]
  | @cons a b c hab p ih =>
    rw [walkEuclideanLength_cons]
    rw [SimpleGraph.pathGraph_adj] at hab
    have hd : dist (pos a) (pos b) = δ := by
      rcases hab with h | h
      · have h1 : a = ⟨a.val, by omega⟩ := rfl
        have h2 : b = ⟨a.val + 1, by omega⟩ := Fin.ext h.symm
        rw [h2]; exact hstep a.val (by omega)
      · rw [dist_comm]
        have h2 : a = ⟨b.val + 1, by omega⟩ := Fin.ext h.symm
        rw [h2]; exact hstep b.val (by omega)
    have hδ : 0 ≤ δ := by rw [← hd]; exact dist_nonneg
    rcases hab with h | h
    · have hba : (b.val : ℝ) = (a.val : ℝ) + 1 := by exact_mod_cast h.symm
      rw [hd]; nlinarith
    · have hab' : (a.val : ℝ) = (b.val : ℝ) + 1 := by exact_mod_cast h.symm
      rw [hd]; nlinarith

/-- Constructive path in `pathGraph (N + 1)` between any `u ≤ v` staying within `[u, v]`. -/
private lemma pathGraphWalkLe {N : ℕ} (u v : Fin (N + 1)) (huv : u.val ≤ v.val) :
    ∃ w : (SimpleGraph.pathGraph (N + 1)).Walk u v,
      ∀ x ∈ w.support, u.val ≤ x.val ∧ x.val ≤ v.val := by
  have hmain : ∀ d : ℕ, ∀ (u v : Fin (N + 1)), u.val ≤ v.val → v.val - u.val = d →
      ∃ w : (SimpleGraph.pathGraph (N + 1)).Walk u v,
        ∀ x ∈ w.support, u.val ≤ x.val ∧ x.val ≤ v.val := by
    intro d
    induction d with
    | zero =>
      intro u v huv hd
      have heq : u = v := Fin.ext (by omega)
      subst heq; exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | succ d ih =>
      intro u v huv hd
      let u1 : Fin (N + 1) := ⟨u.val + 1, by omega⟩
      have hadj : (SimpleGraph.pathGraph (N + 1)).Adj u u1 :=
        SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
      obtain ⟨rest, hrest⟩ := ih u1 v (by dsimp [u1]; omega) (by dsimp [u1]; omega)
      refine ⟨SimpleGraph.Walk.cons hadj rest, fun x hx ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨le_rfl, huv⟩
      · have := hrest x hx'; dsimp [u1] at this; omega
  exact hmain (v.val - u.val) u v huv rfl

/-- **Theorem `thm:local-not-spanner`** (Section 3, line 520): There exists an absolute constant
`t > 1` (specifically `t = 33`) such that for EVERY `t' ≥ 1`, there exists a finite planar
geometric graph `(G, pos)` (the Koch curve path graph `F_n` for sufficiently large `n`) that is
`t`-local, yet NOT a `t'`-spanner. -/
theorem thm_local_not_spanner :
    ∃ t : ℝ, 1 < t ∧ ∀ t' : ℝ, 1 ≤ t' →
      ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (pos : Fin N → Point2),
        IsTLocal G pos t ∧ ¬ IsGeometricTSpanner G pos t' := by
  refine ⟨33, by norm_num, fun t' ht' ↦ ?_⟩
  let n : ℕ := Nat.ceil (3 * t') + 1
  have hn : t' < (4 / 3 : ℝ) ^ n := by
    have hbern : (1 : ℝ) + (n : ℝ) * (1 / 3 : ℝ) ≤ (1 + (1 / 3 : ℝ)) ^ n :=
      one_add_mul_le_pow (by norm_num) n
    have hceil : 3 * t' ≤ (Nat.ceil (3 * t') : ℝ) := Nat.le_ceil _
    have hn_eq : (n : ℝ) = (Nat.ceil (3 * t') : ℝ) + 1 := by simp [n]
    have h43 : (1 + (1 / 3 : ℝ)) = (4 / 3 : ℝ) := by norm_num
    rw [h43] at hbern
    linarith
  refine ⟨4 ^ n + 1, SimpleGraph.pathGraph (4 ^ n + 1), fun i ↦ kochPt n i.val, ?_, ?_⟩
  · -- Prove `F_n` is `33`-local (`1 + 2 * 16 = 33`).
    refine ⟨by norm_num, fun c r hr u v hu hv ↦ ?_⟩
    rw [Metric.mem_closedBall] at hu hv
    have huv_r : dist (kochPt n u.val) (kochPt n v.val) ≤ 2 * r := by
      calc dist (kochPt n u.val) (kochPt n v.val)
          ≤ dist (kochPt n u.val) c + dist c (kochPt n v.val) := dist_triangle _ _ _
        _ = dist (kochPt n u.val) c + dist (kochPt n v.val) c := by rw [dist_comm c _]
        _ ≤ r + r := add_le_add hu hv
        _ = 2 * r := by ring
    by_cases huv : u.val ≤ v.val
    · obtain ⟨w, hw⟩ := pathGraphWalkLe u v huv
      refine ⟨w, fun x hx ↦ ?_⟩
      rw [Metric.mem_closedBall]
      obtain ⟨h1, h2⟩ := hw x hx
      have hturn := kochPt_bounded_turning n u.val x.val v.val h1 h2 (by omega)
      calc dist (kochPt n x.val) c
          ≤ dist (kochPt n x.val) (kochPt n u.val) + dist (kochPt n u.val) c := dist_triangle _ _ _
        _ = dist (kochPt n u.val) (kochPt n x.val) + dist (kochPt n u.val) c := by rw [dist_comm]
        _ ≤ 16 * dist (kochPt n u.val) (kochPt n v.val) + r := add_le_add hturn hu
        _ ≤ 33 * r := by linarith
    · obtain ⟨w, hw⟩ := pathGraphWalkLe v u (by omega)
      refine ⟨w.reverse, fun x hx ↦ ?_⟩
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
      rw [Metric.mem_closedBall]
      obtain ⟨h1, h2⟩ := hw x hx
      have hturn := kochPt_bounded_turning n v.val x.val u.val h1 h2 (by omega)
      rw [dist_comm (kochPt n v.val) (kochPt n u.val)] at hturn
      calc dist (kochPt n x.val) c
          ≤ dist (kochPt n x.val) (kochPt n v.val) + dist (kochPt n v.val) c := dist_triangle _ _ _
        _ = dist (kochPt n v.val) (kochPt n x.val) + dist (kochPt n v.val) c := by rw [dist_comm]
        _ ≤ 16 * dist (kochPt n u.val) (kochPt n v.val) + r := add_le_add hturn hv
        _ ≤ 33 * r := by linarith
  · -- Prove `F_n` is NOT a `t'`-spanner (endpoints `(0, 0)` and `(1, 0)` have length `(4/3)^n`).
    rintro ⟨_, hsp⟩
    obtain ⟨w, hlen⟩ := hsp ⟨0, Nat.succ_pos _⟩ ⟨4 ^ n, Nat.lt_succ_self _⟩
    have hge := walkEuclideanLength_pathGraph_ge (fun i : Fin (4 ^ n + 1) ↦ kochPt n i.val)
      ((1 / 3 : ℝ) ^ n) (fun k hk ↦ kochPt_step_dist n k hk) w
    have hdist01 : dist (kochPt n 0) (kochPt n (4 ^ n)) = 1 := by
      rw [kochPt_zero, kochPt_end]
      have hsq : dist (pt2 0 0) (pt2 1 0) ^ 2 = 1 ^ 2 := by
        rw [dist_pt2_sq]; simp [pt2_zero, pt2_one]
      nlinarith [dist_nonneg (x := pt2 0 0) (y := pt2 1 0)]
    have hpow : (((4 ^ n : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * (1 / 3 : ℝ) ^ n = (4 / 3 : ℝ) ^ n := by
      simp only [Nat.cast_zero, sub_zero, Nat.cast_pow, ← mul_pow]; norm_num
    dsimp only at hge hlen
    rw [hpow] at hge
    rw [hdist01, mul_one] at hlen
    linarith

/-! ### Section 3: Delaunay Triangulation and `1`-Local Graphs (Section 3 Observation, Line 555) -/

/-- Any non-minimizer of `dist · c` in a general-position planar set `P` has a Delaunay neighbor
strictly closer to `c` (proved via homothetic circle shrinking and `IsDelaunayTriangle`). -/
private lemma exists_closer_delaunay_neighbor {P : Finset Point2} (hgp : InGeneralPosition P)
    (c : Point2) {u : Point2} (hu : u ∈ P)
    (hnotmin : ∃ w ∈ P, dist w c < dist u c) :
    ∃ w ∈ P, dist w c < dist u c ∧ IsDelaunayEdge P u w := by
  classical
  set ru := dist u c
  have hru_pos : 0 < ru := by
    obtain ⟨w, _, hw⟩ := hnotmin
    exact lt_of_le_of_lt dist_nonneg hw
  let inner : Finset Point2 := P.filter fun p ↦ dist p c < ru
  have hinner_ne : inner.Nonempty := by
    obtain ⟨w, hwP, hwc⟩ := hnotmin
    exact ⟨w, Finset.mem_filter.mpr ⟨hwP, hwc⟩⟩
  -- For any `p ∈ inner`, `t(p) = ‖p - u‖² / (2 * ⟪p - u, c - u⟫) ∈ (0, 1)`.
  let tval (p : Point2) : ℝ :=
    dist p u ^ 2 / (2 * ((p 0 - u 0) * (c 0 - u 0) + (p 1 - u 1) * (c 1 - u 1)))
  have hinner_denom : ∀ p ∈ inner,
      0 < dist p u ^ 2 ∧
      dist p u ^ 2 < 2 * ((p 0 - u 0) * (c 0 - u 0) + (p 1 - u 1) * (c 1 - u 1)) := by
    intro p hp
    have hpc : dist p c < ru := (Finset.mem_filter.mp hp).2
    have hpu_ne : p ≠ u := by intro h; subst h; linarith
    have hpu_pos : 0 < dist p u := dist_pos.mpr hpu_ne
    have hsq_lt : dist p c ^ 2 < dist u c ^ 2 := by nlinarith [dist_nonneg (x := p) (y := c)]
    rw [dist_pt2_sq p c, dist_pt2_sq u c] at hsq_lt
    rw [dist_pt2_sq p u]
    refine ⟨by rw [← dist_pt2_sq]; positivity, by linarith⟩
  obtain ⟨w, hw_in, hw_min⟩ := Finset.exists_min_image inner tval hinner_ne
  set t := tval w
  have hwd := hinner_denom w hw_in
  have ht_pos : 0 < t := div_pos hwd.1 (by linarith)
  have ht_lt1 : t < 1 := (div_lt_one (by linarith)).mpr hwd.2
  let ct : Point2 := pt2 ((1 - t) * u 0 + t * c 0) ((1 - t) * u 1 + t * c 1)
  set rt := t * ru
  have hrt_pos : 0 < rt := mul_pos ht_pos hru_pos
  have hct_dist_sq : ∀ p : Point2,
      dist ct p ^ 2 - rt ^ 2 =
        dist p u ^ 2 - 2 * t * ((p 0 - u 0) * (c 0 - u 0) + (p 1 - u 1) * (c 1 - u 1)) := by
    intro p
    rw [dist_pt2_sq ct p, dist_pt2_sq p u]
    have hru2 : ru ^ 2 = (u 0 - c 0) ^ 2 + (u 1 - c 1) ^ 2 := dist_pt2_sq u c
    have hrt2 : rt ^ 2 = t ^ 2 * ((u 0 - c 0) ^ 2 + (u 1 - c 1) ^ 2) := by
      dsimp only [rt]; rw [mul_pow, hru2]
    rw [hrt2]; simp only [ct, pt2_zero, pt2_one]; ring
  have hdu : dist ct u = rt := by
    have h := hct_dist_sq u
    simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self,
      zero_mul, add_zero, mul_zero] at h
    have hsq : dist ct u ^ 2 = rt ^ 2 := by linarith
    nlinarith [dist_nonneg (x := ct) (y := u)]
  have hdw : dist ct w = rt := by
    have h := hct_dist_sq w
    have hcancel : 2 * t * ((w 0 - u 0) * (c 0 - u 0) + (w 1 - u 1) * (c 1 - u 1)) =
        dist w u ^ 2 := by
      dsimp only [t, tval]
      set D : ℝ := 2 * ((w 0 - u 0) * (c 0 - u 0) + (w 1 - u 1) * (c 1 - u 1))
      have hne : D ≠ 0 := by dsimp only [D]; linarith
      have heq : 2 * (dist w u ^ 2 / D) *
          ((w 0 - u 0) * (c 0 - u 0) + (w 1 - u 1) * (c 1 - u 1)) =
          dist w u ^ 2 / D * D := by dsimp only [D]; ring
      rw [heq, div_mul_cancel₀ _ hne]
    have hsq : dist ct w ^ 2 = rt ^ 2 := by linarith
    nlinarith [dist_nonneg (x := ct) (y := w)]
  have hge_all : ∀ p ∈ P, rt ≤ dist ct p := by
    intro p hpP
    by_cases hpu : p = u
    · subst hpu; exact hdu.ge
    · by_cases hpc : dist p c < ru
      · have hp_in : p ∈ inner := Finset.mem_filter.mpr ⟨hpP, hpc⟩
        have hpd := hinner_denom p hp_in
        have htle : t ≤ tval p := hw_min p hp_in
        have hmul : 2 * t * ((p 0 - u 0) * (c 0 - u 0) + (p 1 - u 1) * (c 1 - u 1)) ≤
            dist p u ^ 2 := by
          have := (le_div_iff₀ (show (0 : ℝ) <
            2 * ((p 0 - u 0) * (c 0 - u 0) + (p 1 - u 1) * (c 1 - u 1)) by linarith)).mp htle
          linarith
        have hsq : rt ^ 2 ≤ dist ct p ^ 2 := by linarith [hct_dist_sq p]
        nlinarith [dist_nonneg (x := ct) (y := p)]
      · -- `ru ≤ dist p c`, so `dist p u ^ 2 - 2 * ⟪p - u, c - u⟫ ≥ 0`, hence `≥ 0` for `t < 1`!
        push Not at hpc
        have hsq_ge : dist u c ^ 2 ≤ dist p c ^ 2 := by nlinarith
        rw [dist_pt2_sq u c, dist_pt2_sq p c] at hsq_ge
        have hpu_sq : 2 * ((p 0 - u 0) * (c 0 - u 0) + (p 1 - u 1) * (c 1 - u 1)) ≤
          dist p u ^ 2 := by
          rw [dist_pt2_sq p u]; linarith
        have hpos : 0 < dist p u ^ 2 := by positivity [dist_pos.mpr hpu]
        have hdiff : 0 ≤ dist p u ^ 2 -
            2 * t * ((p 0 - u 0) * (c 0 - u 0) + (p 1 - u 1) * (c 1 - u 1)) := by
          by_cases hdot : 0 ≤ (p 0 - u 0) * (c 0 - u 0) + (p 1 - u 1) * (c 1 - u 1)
          · nlinarith
          · nlinarith
        have hsq : rt ^ 2 ≤ dist ct p ^ 2 := by linarith [hct_dist_sq p]
        nlinarith [dist_nonneg (x := ct) (y := p)]
  have hwP : w ∈ P := (Finset.mem_filter.mp hw_in).1
  have hwc : dist w c < ru := (Finset.mem_filter.mp hw_in).2
  have huw : u ≠ w := by intro h; subst h; linarith
  refine ⟨w, hwP, hwc, ?_⟩
  let onCirc : Finset Point2 := P.filter fun p ↦ dist ct p = rt
  have hcard_le3 : onCirc.card ≤ 3 := hgp.2 ct rt hrt_pos
  have hu_on : u ∈ onCirc := Finset.mem_filter.mpr ⟨hu, hdu⟩
  have hw_on : w ∈ onCirc := Finset.mem_filter.mpr ⟨hwP, hdw⟩
  by_cases h3 : onCirc.card = 3
  · have htri : PaperLib.EuclideanGeometry.IsDelaunayTriangle P onCirc := by
      rw [PaperLib.EuclideanGeometry.isDelaunayTriangle_iff]
      refine ⟨Finset.filter_subset _ P, h3, ct, rt, hrt_pos,
        fun x hx ↦ (Finset.mem_filter.mp hx).2, fun y hyP hynot ↦ ?_⟩
      have hge := hge_all y hyP
      have hne : dist ct y ≠ rt := fun heq ↦ hynot (Finset.mem_filter.mpr ⟨hyP, heq⟩)
      exact lt_of_le_of_ne hge hne.symm
    exact htri.isDelaunayEdge hu_on hw_on huw
  · -- At most 2 points of `P` lie on `∂B_t`, so `{u, w}` is strictly empty-circle!
    have hsub2 : ({u, w} : Finset Point2) ⊆ onCirc := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard2 : ({u, w} : Finset Point2).card = 2 := Finset.card_pair huw
    have hcard_ge2 : 2 ≤ onCirc.card := hcard2 ▸ Finset.card_le_card hsub2
    have hcard_eq2 : onCirc.card = 2 := by omega
    have hon_eq : onCirc = {u, w} :=
      (Finset.eq_of_subset_of_card_le hsub2 (by omega)).symm
    rw [isDelaunayEdge_iff]
    refine ⟨hu, hwP, huw, ct, rt, hrt_pos, hdu, hdw, fun y hyP hyu hyw ↦ ?_⟩
    have hge := hge_all y hyP
    have hne : dist ct y ≠ rt := fun heq ↦ by
      have : y ∈ onCirc := Finset.mem_filter.mpr ⟨hyP, heq⟩
      rw [hon_eq, Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim hyu hyw
    exact lt_of_le_of_ne hge hne.symm

/-- **Section 3 Observation** (line 555): For any finite planar point set `P` in general position:
(i) The Delaunay graph `DT(P)` (`delaunaySimpleGraph P`) is `1`-local.
(ii) Every `1`-local graph `(G, Subtype.val)` over `P` contains `DT(P)` as a subgraph. -/
theorem obs_delaunay_one_local {P : Finset Point2} (hgp : InGeneralPosition P) :
    IsTLocal (delaunaySimpleGraph P) Subtype.val 1 ∧
    (∀ G : SimpleGraph P, IsTLocal G Subtype.val 1 → delaunaySimpleGraph P ≤ G) := by
  classical
  constructor
  · -- (i) `DT(P)` is `1`-local.
    refine ⟨le_rfl, fun c R hR u v hu hv ↦ ?_⟩
    rw [Metric.mem_closedBall] at hu hv
    have hPne : P.Nonempty := ⟨u.1, u.2⟩
    obtain ⟨pMin, hpMinP, hpMin_le⟩ := Finset.exists_min_image P (fun p ↦ dist p c) hPne
    set rMin := dist pMin c
    -- First show every `x ∈ P` with `dist x c ≤ R` has a Delaunay walk to SOME minimizer `m`
    -- staying in `closedBall c (dist x c) ⊆ closedBall c R`.
    have hdesc : ∀ k : ℕ, ∀ x : P, (P.filter fun p ↦ dist p c < dist x.1 c).card = k →
        ∃ m : P, dist m.1 c = rMin ∧
          ∃ w : (delaunaySimpleGraph P).Walk x m, ∀ z ∈ w.support, dist z.1 c ≤ dist x.1 c := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro x hcard
        by_cases hmin : dist x.1 c = rMin
        · exact ⟨x, hmin, SimpleGraph.Walk.nil, by simp⟩
        · have hnotmin : ∃ w ∈ P, dist w c < dist x.1 c :=
            ⟨pMin, hpMinP, lt_of_le_of_ne (hpMin_le x.1 x.2) (Ne.symm hmin)⟩
          obtain ⟨y, hyP, hyc, hedge⟩ := exists_closer_delaunay_neighbor hgp c x.2 hnotmin
          let y' : P := ⟨y, hyP⟩
          have hsub : (P.filter fun p ↦ dist p c < dist y c) ⊂
              (P.filter fun p ↦ dist p c < dist x.1 c) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun p hp ↦ Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.trans hyc⟩, ?_⟩
            intro heq
            have hy_in : y ∈ P.filter fun p ↦ dist p c < dist x.1 c :=
              Finset.mem_filter.mpr ⟨hyP, hyc⟩
            rw [← heq] at hy_in
            exact lt_irrefl _ (Finset.mem_filter.mp hy_in).2
          have hlt_k : (P.filter fun p ↦ dist p c < dist y c).card < k := by
            rw [← hcard]; exact Finset.card_lt_card hsub
          obtain ⟨m, hm_min, w, hw⟩ := ih _ hlt_k y' rfl
          have hedge' : (delaunaySimpleGraph P).Adj x y' := hedge
          refine ⟨m, hm_min, SimpleGraph.Walk.cons hedge' w, fun z hz ↦ ?_⟩
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact le_rfl
          · exact (hw z hz').trans hyc.le
    obtain ⟨m₁, hm1, w₁, hw1⟩ := hdesc _ u rfl
    obtain ⟨m₂, hm2, w₂, hw2⟩ := hdesc _ v rfl
    -- Connect the two minimizers `m₁, m₂` directly by a `0`- or `1`-step walk in `DT(P)`!
    have hm_conn : ∃ wm : (delaunaySimpleGraph P).Walk m₁ m₂,
        ∀ z ∈ wm.support, dist z.1 c ≤ R := by
      by_cases heq : m₁ = m₂
      · subst heq
        exact ⟨SimpleGraph.Walk.nil, fun z hz ↦ by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz
          exact (hpMin_le u.1 u.2).trans' hm1.le |>.trans hu⟩
      · have hrMin_pos : 0 < rMin := by
          by_contra h0; push Not at h0
          have hr0 : rMin = 0 := le_antisymm h0 dist_nonneg
          have h1 : m₁.1 = c := dist_eq_zero.mp (hm1.trans hr0)
          have h2 : m₂.1 = c := dist_eq_zero.mp (hm2.trans hr0)
          exact heq (Subtype.ext (h1.trans h2.symm))
        let mins : Finset Point2 := P.filter fun p ↦ dist c p = rMin
        have hm1_in : m₁.1 ∈ mins := Finset.mem_filter.mpr ⟨m₁.2, by rw [dist_comm]; exact hm1⟩
        have hm2_in : m₂.1 ∈ mins := Finset.mem_filter.mpr ⟨m₂.2, by rw [dist_comm]; exact hm2⟩
        have hcard_le3 : mins.card ≤ 3 := hgp.2 c rMin hrMin_pos
        have hedge : IsDelaunayEdge P m₁.1 m₂.1 := by
          by_cases h3 : mins.card = 3
          · have htri : PaperLib.EuclideanGeometry.IsDelaunayTriangle P mins := by
              rw [PaperLib.EuclideanGeometry.isDelaunayTriangle_iff]
              refine ⟨Finset.filter_subset _ P, h3, c, rMin, hrMin_pos,
                fun x hx ↦ (Finset.mem_filter.mp hx).2, fun y hyP hynot ↦ ?_⟩
              have hge : rMin ≤ dist c y := by rw [dist_comm]; exact hpMin_le y hyP
              have hne : dist c y ≠ rMin := fun h ↦ hynot (Finset.mem_filter.mpr ⟨hyP, h⟩)
              exact lt_of_le_of_ne hge hne.symm
            exact htri.isDelaunayEdge hm1_in hm2_in (Subtype.coe_ne_coe.mpr heq)
          · have hsub2 : ({m₁.1, m₂.1} : Finset Point2) ⊆ mins := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hne' : m₁.1 ≠ m₂.1 := Subtype.coe_ne_coe.mpr heq
            have hcard2 : ({m₁.1, m₂.1} : Finset Point2).card = 2 := Finset.card_pair hne'
            have hcard_ge2 : 2 ≤ mins.card := hcard2 ▸ Finset.card_le_card hsub2
            have hmins_eq : mins = {m₁.1, m₂.1} :=
              (Finset.eq_of_subset_of_card_le hsub2 (by omega)).symm
            rw [isDelaunayEdge_iff]
            refine ⟨m₁.2, m₂.2, hne', c, rMin, hrMin_pos, by rw [dist_comm]; exact hm1,
              by rw [dist_comm]; exact hm2, fun y hyP hy1 hy2 ↦ ?_⟩
            have hge : rMin ≤ dist c y := by rw [dist_comm]; exact hpMin_le y hyP
            have hne : dist c y ≠ rMin := fun h ↦ by
              have : y ∈ mins := Finset.mem_filter.mpr ⟨hyP, h⟩
              rw [hmins_eq, Finset.mem_insert, Finset.mem_singleton] at this
              exact this.elim hy1 hy2
            exact lt_of_le_of_ne hge hne.symm
        have hedge' : (delaunaySimpleGraph P).Adj m₁ m₂ := hedge
        refine ⟨SimpleGraph.Walk.cons hedge' SimpleGraph.Walk.nil, fun z hz ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · linarith [hpMin_le u.1 u.2]
        · linarith [hpMin_le v.1 v.2]
    obtain ⟨wm, hwm⟩ := hm_conn
    have hmem_app : ∀ {x y z : P} (p : (delaunaySimpleGraph P).Walk x y)
        (q : (delaunaySimpleGraph P).Walk y z) (a : P),
        a ∈ (p.append q).support → a ∈ p.support ∨ a ∈ q.support := by
      intro x y z p q a ha
      rw [SimpleGraph.Walk.support_append, List.mem_append] at ha
      exact ha.imp id (fun h ↦ List.mem_of_mem_tail h)
    refine ⟨w₁.append (wm.append w₂.reverse), fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, one_mul]
    rcases hmem_app w₁ (wm.append w₂.reverse) z hz with hz1 | hzm2
    · exact (hw1 z hz1).trans hu
    · rcases hmem_app wm w₂.reverse z hzm2 with hzm | hz2
      · exact hwm z hzm
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz2
        exact (hw2 z hz2).trans hv
  · -- (ii) Every `1`-local graph over `P` contains `DT(P)`.
    intro G hG u v huv
    rw [delaunaySimpleGraph_adj] at huv
    obtain ⟨_, _, hne, c, R, hR_pos, hdu, hdv, hstr⟩ := isDelaunayEdge_iff.mp huv
    obtain ⟨w, hw⟩ := hG.2 c R hR_pos.le u v
      (by rw [Metric.mem_closedBall, dist_comm]; exact hdu.le)
      (by rw [Metric.mem_closedBall, dist_comm]; exact hdv.le)
    -- Every vertex of `w` is either `u` or `v`, so the walk must traverse edge `(u, v)`.
    have hall : ∀ x ∈ w.support, x = u ∨ x = v := by
      intro x hx
      have hxb := hw x hx
      rw [Metric.mem_closedBall, one_mul, dist_comm] at hxb
      by_contra hnot
      push Not at hnot
      have hgt := hstr x.1 x.2 (Subtype.coe_ne_coe.mpr hnot.1) (Subtype.coe_ne_coe.mpr hnot.2)
      linarith
    have hstep_adj : ∀ {a : P} (p : G.Walk a v), a = u → (∀ x ∈ p.support, x = u ∨ x = v) →
        G.Adj u v := by
      intro a p
      induction p with
      | nil => intro ha _; exact absurd (ha.symm) (Subtype.coe_ne_coe.mp hne)
      | @cons a b c hab p' ih =>
        intro ha hall'
        subst ha
        have hb_mem : b ∈ (SimpleGraph.Walk.cons hab p').support := by simp
        rcases hall' b hb_mem with rfl | rfl
        · exact absurd rfl hab.ne
        · exact hab
    exact hstep_adj w rfl hall


end Papers.arxiv_2404_04065
