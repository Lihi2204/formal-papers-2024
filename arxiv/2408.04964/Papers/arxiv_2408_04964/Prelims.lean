module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Cabello, Panos Giannopoulos,
   "Searching in Euclidean Spaces with Predictions", arXiv:2408.04964,
   https://arxiv.org/abs/2408.04964. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04964.Defs

import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Searching in Euclidean Spaces with Predictions — Preliminaries and Path Constructions

Formalization of Section 2 (`main.tex:314-432`) of Sergio Cabello and Panos Giannopoulos,
"Searching in Euclidean Spaces with Predictions" (`arXiv:2408.04964`), together with piecewise
linear polygonal paths and infinite dyadic path concatenations used by the search strategies.

## Main results

* `Papers.arxiv_2408_04964.path_endpoint_eq_of_eventually_closedBall`: Lemma `le:continuous`
  (`main.tex:364-371`).
* `Papers.arxiv_2408_04964.exists_epsNet_closedBall_tight`: sharp volumetric packing/covering
  bound `(r / ε)^d ≤ |N| ≤ (1 + 2 * r / ε)^d` for an `ε`-net of `B(p, r)`.
* `Papers.arxiv_2408_04964.exists_epsNet_closedBall`: Lemma `lem:dense` (`main.tex:388-393`),
  proving existence of an `ε`-net of `B(p, r)` with `(r / ε)^d ≤ |N| ≤ (3 * r / ε)^d`.
* `Papers.arxiv_2408_04964.polygonalPath`: uniform-grid piecewise linear continuous path through
  `m + 1` vertices with arc-length and prefix-causality API.
* `Papers.arxiv_2408_04964.dyadicConcat`: infinite concatenation of continuous paths on dyadic
  subintervals `[1 - 2^{-n}, 1 - 2^{-(n+1)}]` with continuous endpoint extension and countable
  subadditivity of `pathLength`.
-/

public section

namespace Papers.arxiv_2408_04964

open scoped ENNReal unitInterval NNReal Topology
open Filter Set MeasureTheory

/-! ### Lemma `le:continuous` (`main.tex:364-371`) -/

/-- **Lemma `le:continuous`** (`main.tex:364-371`): if a continuous path `π : [0, 1] → ℝ^d` has
the property that for every `ε > 0` there is `δ ∈ (0, 1]` such that `π([1 - δ, 1]) ⊆ B(p, ε)`,
then `π(1) = p`. -/
theorem path_endpoint_eq_of_eventually_closedBall {d : ℕ}
    (π : C(I, EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d))
    (h : ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ t : I, 1 - δ ≤ (t : ℝ) → π t ∈ Metric.closedBall p ε) :
    π 1 = p := by
  refine dist_le_zero.mp ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδpos, _, hball⟩ := h ε hε
  have h1 : (1 : ℝ) - δ ≤ ((1 : I) : ℝ) := by
    simp only [Set.Icc.coe_one]
    linarith
  have hmem := hball 1 h1
  rw [Metric.mem_closedBall] at hmem
  linarith

/-! ### Lemma `lem:dense` (`main.tex:388-393`) -/

/-- Tight volumetric `ε`-net existence on a closed Euclidean ball `B(p, r)` in `ℝ^d`: for
`0 < ε ≤ r`, there exists an `ε`-net `N` with `(r / ε)^d ≤ |N| ≤ (1 + 2 * r / ε)^d`.
Reuses `Cslib.Metric.card_le_of_separated_closedBall` from `CslibFrontier`. -/
theorem exists_epsNet_closedBall_tight {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    {r ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      IsEpsNet p r ε N ∧
      (r / ε) ^ d ≤ (N.card : ℝ) ∧
      (N.card : ℝ) ≤ (1 + 2 * r / ε) ^ d := by
  classical
  have hr : 0 ≤ r := hε.le.trans hεr
  let M : ℕ := ⌊(1 + 2 * r / ε) ^ d⌋₊
  let HasSep : ℕ → Prop := fun n =>
    ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
      P.card = n ∧ (∀ x ∈ P, x ∈ Metric.closedBall p r) ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ε < dist x y
  have hcard_le (P : Finset (EuclideanSpace ℝ (Fin d)))
      (hP : ∀ x ∈ P, x ∈ Metric.closedBall p r)
      (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ε < dist x y) : P.card ≤ M := by
    have h := Cslib.Metric.card_le_of_separated_closedBall hr hε hP hsep
    rw [finrank_euclideanSpace_fin] at h
    exact Nat.le_floor h
  let S : Finset ℕ := (Finset.range (M + 1)).filter HasSep
  have hS0 : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ M, ∅, rfl, by simp, by simp⟩
  let nMax : ℕ := S.max' ⟨0, hS0⟩
  have hnMax_mem : nMax ∈ S := Finset.max'_mem S ⟨0, hS0⟩
  obtain ⟨N, hNcard, hNsub, hNsep⟩ := (Finset.mem_filter.mp hnMax_mem).2
  have hNcov : ∀ x ∈ Metric.closedBall p r, ∃ q ∈ N, dist x q ≤ ε := by
    intro x hx
    by_contra! hfar
    have hxN : x ∉ N := fun hm => (hfar x hm).not_ge ((dist_self x).trans_le hε.le)
    have hsub' : ∀ y ∈ insert x N, y ∈ Metric.closedBall p r :=
      fun y hy => (Finset.mem_insert.mp hy).elim (· ▸ hx) (hNsub y)
    have hsep' : ∀ y ∈ insert x N, ∀ z ∈ insert x N, y ≠ z → ε < dist y z := by
      intro y hy z hz hyz
      rcases Finset.mem_insert.mp hy with rfl | hy' <;>
        rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (hyz rfl).elim
      · exact hfar z hz'
      · exact (hfar y hy').trans_eq (dist_comm _ _)
      · exact hNsep y hy' z hz' hyz
    have hM' : (insert x N).card ≤ M := hcard_le (insert x N) hsub' hsep'
    have hmem' : (insert x N).card ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hM', insert x N, rfl, hsub', hsep'⟩
    have hle : (insert x N).card ≤ nMax := Finset.le_max' S _ hmem'
    rw [Finset.card_insert_of_notMem hxN, hNcard] at hle
    exact (Nat.lt_succ_self nMax).not_ge hle
  have hNet : IsEpsNet p r ε N :=
    isEpsNet_iff.mpr ⟨hNsub, hNcov, fun q₁ hq₁ q₂ hq₂ hne => (hNsep q₁ hq₁ q₂ hq₂ hne).le⟩
  have hUpper : (N.card : ℝ) ≤ (1 + 2 * r / ε) ^ d := by
    have h := Cslib.Metric.card_le_of_separated_closedBall hr hε hNsub hNsep
    simpa only [finrank_euclideanSpace_fin] using h
  have hLower : (r / ε) ^ d ≤ (N.card : ℝ) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [pow_zero]
      obtain ⟨q, hq, _⟩ := hNcov p (Metric.mem_closedBall_self hr)
      have hpos : 1 ≤ N.card := Finset.one_le_card.mpr ⟨q, hq⟩
      exact_mod_cast hpos
    · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
      have hsub : Metric.closedBall p r ⊆ ⋃ q ∈ N, Metric.closedBall q ε := by
        intro x hx
        obtain ⟨q, hq, hxq⟩ := hNcov x hx
        exact Set.mem_biUnion hq (Metric.mem_closedBall.mpr hxq)
      set Vd : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) with hVd_def
      have hVd_pos : 0 < Vd := by
        rw [hVd_def]
        exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
          (Real.Gamma_pos_of_pos (by positivity))
      have hvol_le :
          volume (Metric.closedBall p r) ≤ ∑ q ∈ N, volume (Metric.closedBall q ε) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le N _)
      have hvol_ball (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
          volume (Metric.closedBall x s) = ENNReal.ofReal s ^ d * ENNReal.ofReal Vd := by
        simpa only [Fintype.card_fin, hVd_def] using
          EuclideanSpace.volume_closedBall (Fin d) x s
      rw [hvol_ball p r] at hvol_le
      have hsum_eq :
          ∑ q ∈ N, volume (Metric.closedBall q ε) =
            ((N.card : ℝ≥0∞) * ENNReal.ofReal ε ^ d) * ENNReal.ofReal Vd := by
        calc ∑ q ∈ N, volume (Metric.closedBall q ε)
            = ∑ _q ∈ N, ENNReal.ofReal ε ^ d * ENNReal.ofReal Vd :=
              Finset.sum_congr rfl fun q _ => hvol_ball q ε
          _ = (N.card : ℝ≥0∞) * (ENNReal.ofReal ε ^ d * ENNReal.ofReal Vd) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((N.card : ℝ≥0∞) * ENNReal.ofReal ε ^ d) * ENNReal.ofReal Vd := by
              rw [mul_assoc]
      rw [hsum_eq] at hvol_le
      have hcancel : ENNReal.ofReal r ^ d ≤ (N.card : ℝ≥0∞) * ENNReal.ofReal ε ^ d :=
        (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hVd_pos).ne'
          ENNReal.ofReal_ne_top).mp hvol_le
      have hreal : r ^ d ≤ (N.card : ℝ) * ε ^ d := by
        rwa [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_pow hε.le, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcancel
      rw [div_pow, div_le_iff₀ (pow_pos hε d)]
      exact hreal
  exact ⟨N, hNet, hLower, hUpper⟩

/-- **Lemma `lem:dense`** (`main.tex:388-393`): in `ℝ^d`, for `0 < ε ≤ r`, any closed ball
`B(p, r)` admits an `ε`-net `N` with `(r / ε)^d ≤ |N| ≤ (3 * r / ε)^d`. -/
theorem exists_epsNet_closedBall {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    {r ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      IsEpsNet p r ε N ∧
      (r / ε) ^ d ≤ (N.card : ℝ) ∧
      (N.card : ℝ) ≤ (3 * r / ε) ^ d := by
  have hr : 0 ≤ r := hε.le.trans hεr
  obtain ⟨N, hNet, hLo, hHi⟩ := exists_epsNet_closedBall_tight p hε hεr
  refine ⟨N, hNet, hLo, hHi.trans ?_⟩
  refine pow_le_pow_left₀ (by positivity) ?_ d
  have h1 : 1 ≤ r / ε := (one_le_div hε).mpr hεr
  linarith [show 3 * r / ε = 3 * (r / ε) by ring, show 2 * r / ε = 2 * (r / ε) by ring]

/-! ### Uniform-grid polygonal paths on `[0, 1]` -/

/-- Raw piecewise-linear interpolation through `m + 1` vertices `v : Fin (m + 1) → ℝ^d` on
uniform subintervals `[k / m, (k + 1) / m]`. -/
private noncomputable def polyFun {d m : ℕ} (hm : 0 < m)
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let k := min ⌊t * (m : ℝ)⌋₊ (m - 1)
  let α := t * (m : ℝ) - (k : ℝ)
  (1 - α) • v ⟨k, by omega⟩ + α • v ⟨k + 1, by omega⟩

private theorem polyFun_eq_on_segment {d m : ℕ} (hm : 0 < m)
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < m)
    {t : ℝ} (ht₁ : (k : ℝ) / m ≤ t) (ht₂ : t ≤ ((k + 1 : ℕ) : ℝ) / m) :
    polyFun hm v t =
      (1 - (t * (m : ℝ) - (k : ℝ))) • v ⟨k, by omega⟩ +
        (t * (m : ℝ) - (k : ℝ)) • v ⟨k + 1, by omega⟩ := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hkm₁ : (k : ℝ) ≤ t * (m : ℝ) := (div_le_iff₀ hmpos).mp ht₁
  have hkm₂ : t * (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := (le_div_iff₀ hmpos).mp ht₂
  have htm0 : 0 ≤ t * (m : ℝ) := (Nat.cast_nonneg k).trans hkm₁
  rcases hkm₂.lt_or_eq with hlt | heq
  · have hlt' : t * (m : ℝ) < (k : ℝ) + 1 := by push_cast at hlt; exact hlt
    have hfl : ⌊t * (m : ℝ)⌋₊ = k := (Nat.floor_eq_iff htm0).mpr ⟨hkm₁, hlt'⟩
    have hmin : min ⌊t * (m : ℝ)⌋₊ (m - 1) = k := by rw [hfl]; omega
    simp only [polyFun, hmin]
  · have hfl : ⌊t * (m : ℝ)⌋₊ = k + 1 := by
      rw [heq, Nat.floor_natCast]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hk1 | hk1
    · have hmin : min ⌊t * (m : ℝ)⌋₊ (m - 1) = k + 1 := by rw [hfl]; omega
      have h1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      simp only [polyFun, hmin]
      simp only [heq, h1, sub_self, sub_zero, one_smul, zero_smul, add_zero, zero_add]
    · have hmin : min ⌊t * (m : ℝ)⌋₊ (m - 1) = k := by rw [hfl]; omega
      simp only [polyFun, hmin]

private theorem polyFun_at_grid {d m : ℕ} (hm : 0 < m)
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (m + 1)) :
    polyFun hm v ((k : ℝ) / m) = v k := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with hk | hk
  · have h := polyFun_eq_on_segment hm v hk (t := (k : ℝ) / m) (le_refl _) (by
      gcongr
      exact_mod_cast Nat.le_succ k.val)
    rw [h, div_mul_cancel₀ _ hmpos.ne', sub_self, sub_zero, one_smul, zero_smul, add_zero]
  · have hk' : m - 1 < m := by omega
    have hlo : ((m - 1 : ℕ) : ℝ) / m ≤ (k : ℝ) / m := by
      rw [hk]
      gcongr
    have hhi : (k : ℝ) / m ≤ ((m - 1 + 1 : ℕ) : ℝ) / m := by
      rw [hk, Nat.sub_add_cancel hm]
    have h := polyFun_eq_on_segment hm v hk' hlo hhi
    rw [h, hk, div_mul_cancel₀ _ hmpos.ne']
    have hsub : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
      have : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel hm).symm
      linarith
    rw [hsub, sub_self, zero_smul, zero_add, one_smul]
    congr 1
    ext
    change m - 1 + 1 = k.val
    omega

private theorem continuousOn_polyFun_Icc_prefix {d m : ℕ} (hm : 0 < m)
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    ∀ n ≤ m, ContinuousOn (polyFun hm v) (Icc 0 ((n : ℝ) / m)) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_div, Icc_self]
    exact continuousOn_singleton _ _
  | succ n ih =>
    intro hn
    have hprev := ih (by omega)
    have hseg : ContinuousOn (polyFun hm v) (Icc ((n : ℝ) / m) (((n + 1 : ℕ) : ℝ) / m)) := by
      have haff : Continuous (fun t : ℝ =>
          (1 - (t * (m : ℝ) - (n : ℝ))) • v ⟨n, by omega⟩ +
            (t * (m : ℝ) - (n : ℝ)) • v ⟨n + 1, by omega⟩) := by
        fun_prop
      exact haff.continuousOn.congr fun t ht => polyFun_eq_on_segment hm v (by omega) ht.1 ht.2
    have h0n : (0 : ℝ) ≤ (n : ℝ) / m := by positivity
    have hnn1 : (n : ℝ) / m ≤ ((n + 1 : ℕ) : ℝ) / m := by
      gcongr
      exact_mod_cast Nat.le_succ n
    have hunion : Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) / m) =
        Icc (0 : ℝ) ((n : ℝ) / m) ∪ Icc ((n : ℝ) / m) (((n + 1 : ℕ) : ℝ) / m) :=
      (Icc_union_Icc_eq_Icc h0n hnn1).symm
    rw [hunion]
    exact hprev.union_of_isClosed hseg isClosed_Icc isClosed_Icc

/-- A uniform-grid piecewise linear continuous path on `[0, 1]` visiting `m + 1` vertices
`v 0, v 1, ..., v m` at equally spaced times `k / m` (`0 < m`). -/
noncomputable def polygonalPath {d m : ℕ} (hm : 0 < m)
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : C(I, EuclideanSpace ℝ (Fin d)) where
  toFun t := polyFun hm v t
  continuous_toFun := by
    have hmpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have h := continuousOn_polyFun_Icc_prefix hm v m le_rfl
    rw [div_self hmpos] at h
    exact h.comp_continuous continuous_subtype_val fun t => t.2

/-- `polygonalPath` hits vertex `v k` at grid time `k / m`. -/
theorem polygonalPath_at_grid {d m : ℕ} (hm : 0 < m)
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (m + 1)) :
    polygonalPath hm v ⟨(k : ℝ) / m, by
      refine ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hm)).mpr ?_⟩
      exact_mod_cast Nat.le_of_lt_succ k.isLt⟩ = v k :=
  polyFun_at_grid hm v k

/-- `polygonalPath` starts at `v 0`. -/
@[simp]
theorem polygonalPath_zero {d m : ℕ} (hm : 0 < m)
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    polygonalPath hm v 0 = v 0 := by
  have h := polygonalPath_at_grid hm v 0
  convert h using 2
  ext
  simp

/-- `polygonalPath` ends at `v ⟨m, _⟩`. -/
@[simp]
theorem polygonalPath_one {d m : ℕ} (hm : 0 < m)
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    polygonalPath hm v 1 = v ⟨m, Nat.lt_succ_self m⟩ := by
  have h := polygonalPath_at_grid hm v ⟨m, Nat.lt_succ_self m⟩
  convert h using 2
  ext
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp [div_self hmne]

/-- Every point on `polygonalPath` lies in any convex set containing all vertices. -/
theorem polygonalPath_mem_convex {d m : ℕ} (hm : 0 < m)
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C)
    (hv : ∀ k, v k ∈ C) (t : I) :
    polygonalPath hm v t ∈ C := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have htm : 0 ≤ (t : ℝ) * m := by positivity
  have htmle : (t : ℝ) * m ≤ m := by nlinarith
  set k := min ⌊(t : ℝ) * m⌋₊ (m - 1)
  have hk : k < m := by omega
  have hlo : (k : ℝ) / m ≤ (t : ℝ) := by
    rw [div_le_iff₀ hmpos]
    exact (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (Nat.floor_le htm)
  have hhi : (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / m := by
    rw [le_div_iff₀ hmpos]
    rcases le_or_gt ⌊(t : ℝ) * m⌋₊ (m - 1) with hle | hgt
    · have hk_eq : k = ⌊(t : ℝ) * m⌋₊ := Nat.min_eq_left hle
      rw [hk_eq]
      push_cast
      exact (Nat.lt_floor_add_one ((t : ℝ) * m)).le
    · have hk_eq : k = m - 1 := Nat.min_eq_right hgt.le
      rw [hk_eq, Nat.sub_add_cancel hm]
      exact htmle
  change polyFun hm v t ∈ C
  rw [polyFun_eq_on_segment hm v hk hlo hhi]
  have hα0 : 0 ≤ (t : ℝ) * m - k := by
    have := (div_le_iff₀ hmpos).mp hlo
    linarith
  have hα1 : (t : ℝ) * m - k ≤ 1 := by
    have := (le_div_iff₀ hmpos).mp hhi
    push_cast at this
    linarith
  exact hC (hv ⟨k, by omega⟩) (hv ⟨k + 1, by omega⟩) (by linarith) hα0 (by ring)

/-- Prefix dependence of `polygonalPath`: for `t ≤ k / m`, `polygonalPath hm v t` depends only on
the vertices `v 0, ..., v k`. -/
theorem polygonalPath_eq_of_eq_le {d m : ℕ} (hm : 0 < m)
    {v w : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk : k ≤ m)
    (hvw : ∀ j : Fin (m + 1), j.val ≤ k → v j = w j)
    {t : I} (ht : (t : ℝ) ≤ (k : ℝ) / m) :
    polygonalPath hm v t = polygonalPath hm w t := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have htm : (t : ℝ) * m ≤ k := (le_div_iff₀ hmpos).mp ht
  rcases htm.lt_or_eq with hlt | heq
  · have hfl : ⌊(t : ℝ) * m⌋₊ < k := (Nat.floor_lt (by have := t.2.1; positivity)).mpr hlt
    set j := min ⌊(t : ℝ) * m⌋₊ (m - 1)
    have hj1 : j ≤ k := (Nat.min_le_left _ _).trans hfl.le
    have hj2 : j + 1 ≤ k := by omega
    change polyFun hm v t = polyFun hm w t
    simp only [polyFun]
    rw [hvw ⟨j, by omega⟩ hj1, hvw ⟨j + 1, by omega⟩ hj2]
  · have ht_eq : (t : ℝ) = (k : ℝ) / m := by
      field_simp [hmpos.ne']
      exact heq
    change polyFun hm v t = polyFun hm w t
    rw [ht_eq, polyFun_at_grid hm v ⟨k, by omega⟩, polyFun_at_grid hm w ⟨k, by omega⟩]
    exact hvw ⟨k, by omega⟩ le_rfl

/-- Arc-length upper bound for a uniform-grid polygonal path: its total variation is at most the
sum of the Euclidean lengths of its `m` segments. -/
theorem pathLength_polygonalPath_le {d m : ℕ} (hm : 0 < m)
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    pathLength (polygonalPath hm v) ≤ ∑ k : Fin m, edist (v k.castSucc) (v k.succ) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlen_eq : pathLength (polygonalPath hm v) = eVariationOn (polyFun hm v) (Icc 0 1) := by
    rw [pathLength_eq_eVariationOn]
    have hcomp := eVariationOn.comp_eq_of_monotoneOn (polyFun hm v) (Subtype.val : I → ℝ)
      (fun _ _ _ _ h => h) (t := Set.univ)
    rw [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq] at hcomp
    exact hcomp
  rw [hlen_eq]
  let E : ℕ → ℝ := fun k => (k : ℝ) / m
  have hEmono : Monotone E := fun a b hab => by
    dsimp [E]
    gcongr
  have hsum := eVariationOn.sum' (polyFun hm v) hEmono (n := m)
  have hE0 : E 0 = 0 := by simp [E]
  have hEm : E m = 1 := by simp [E, div_self hmpos.ne']
  rw [hE0, hEm] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun k _ => ?_
  have hcongr : eVariationOn (polyFun hm v) (Icc (E k.val) (E (k.val + 1))) =
      eVariationOn (fun t : ℝ =>
        (1 - (t * (m : ℝ) - (k.val : ℝ))) • v k.castSucc +
          (t * (m : ℝ) - (k.val : ℝ)) • v k.succ)
        (Icc (E k.val) (E (k.val + 1))) :=
    eVariationOn.eq_of_eqOn fun t ht => polyFun_eq_on_segment hm v k.isLt ht.1 ht.2
  rw [hcongr]
  set a := v k.castSucc
  set b := v k.succ
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ => ?_
  have hstep (i : ℕ) :
      edist ((1 - (u (i + 1) * (m : ℝ) - (k.val : ℝ))) • a +
          (u (i + 1) * (m : ℝ) - (k.val : ℝ)) • b)
        ((1 - (u i * (m : ℝ) - (k.val : ℝ))) • a +
          (u i * (m : ℝ) - (k.val : ℝ)) • b) =
        ENNReal.ofReal (((u (i + 1) - u i) * (m : ℝ)) * dist a b) := by
    rw [edist_dist, dist_eq_norm, dist_eq_norm]
    have heq :
        ((1 - (u (i + 1) * (m : ℝ) - (k.val : ℝ))) • a +
          (u (i + 1) * (m : ℝ) - (k.val : ℝ)) • b) -
          ((1 - (u i * (m : ℝ) - (k.val : ℝ))) • a +
          (u i * (m : ℝ) - (k.val : ℝ)) • b) =
          ((u (i + 1) - u i) * (m : ℝ)) • (b - a) := by
      module
    have hnonneg : 0 ≤ (u (i + 1) - u i) * (m : ℝ) := by
      have : u i ≤ u (i + 1) := hu_mono (Nat.le_succ i)
      have : 0 ≤ u (i + 1) - u i := by linarith
      positivity
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg, norm_sub_rev]
  calc ∑ i ∈ Finset.range n,
        edist ((1 - (u (i + 1) * (m : ℝ) - (k.val : ℝ))) • a +
            (u (i + 1) * (m : ℝ) - (k.val : ℝ)) • b)
          ((1 - (u i * (m : ℝ) - (k.val : ℝ))) • a +
            (u i * (m : ℝ) - (k.val : ℝ)) • b)
      = ∑ i ∈ Finset.range n, ENNReal.ofReal (((u (i + 1) - u i) * (m : ℝ)) * dist a b) :=
        Finset.sum_congr rfl fun i _ => hstep i
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, ((u (i + 1) - u i) * (m : ℝ)) * dist a b) := by
        symm
        refine ENNReal.ofReal_sum_of_nonneg fun i _ => ?_
        have h1 : 0 ≤ u (i + 1) - u i := by linarith [hu_mono (Nat.le_succ i)]
        positivity
    _ = ENNReal.ofReal (((u n - u 0) * (m : ℝ)) * dist a b) := by
        congr 1
        rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_range_sub u n]
    _ ≤ ENNReal.ofReal (dist a b) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hdiff : u n - u 0 ≤ E (k.val + 1) - E k.val := by
          linarith [(hu_mem n).2, (hu_mem 0).1]
        have hEsub : (E (k.val + 1) - E k.val) * (m : ℝ) = 1 := by
          dsimp [E]
          push_cast
          field_simp [hmpos.ne']
          ring
        have hle1 : (u n - u 0) * (m : ℝ) ≤ 1 := by nlinarith
        nlinarith [dist_nonneg (x := a) (y := b)]
    _ = edist a b := (edist_dist a b).symm

/-! ### Infinite dyadic concatenation of paths -/

/-- The dyadic grid point `1 - 2^{-n} ∈ [0, 1)`. -/
noncomputable def dyadicPt (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ n

/-- `dyadicPt 0 = 0`. -/
@[simp]
theorem dyadicPt_zero : dyadicPt 0 = 0 := by
  simp [dyadicPt]

/-- `dyadicPt n` lies in `[0, 1)`. -/
theorem dyadicPt_mem (n : ℕ) : 0 ≤ dyadicPt n ∧ dyadicPt n < 1 := by
  refine ⟨?_, ?_⟩
  · unfold dyadicPt
    have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · unfold dyadicPt
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    linarith

/-- `dyadicPt` is strictly increasing. -/
theorem dyadicPt_strictMono : StrictMono dyadicPt := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  unfold dyadicPt
  have h : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  rw [pow_succ]
  linarith

/-- Step size `dyadicPt (n + 1) - dyadicPt n = (1 / 2) ^ (n + 1)`. -/
theorem dyadicPt_succ_sub (n : ℕ) :
    dyadicPt (n + 1) - dyadicPt n = (1 / 2 : ℝ) ^ (n + 1) := by
  unfold dyadicPt
  rw [pow_succ]
  ring

/-- Every `t ∈ [0, 1)` falls into a unique dyadic slot `[dyadicPt n, dyadicPt (n + 1))`. -/
theorem exists_dyadic_slot {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ n : ℕ, dyadicPt n ≤ t ∧ t < dyadicPt (n + 1) := by
  have hex : ∃ n : ℕ, t < dyadicPt n := by
    have hpos : 0 < 1 - t := by linarith
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 2 : ℝ) < 1 by norm_num)
    exact ⟨n, by unfold dyadicPt; linarith⟩
  classical
  let k := Nat.find hex
  have hk_lt : t < dyadicPt k := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, dyadicPt_zero] at hk_lt
    linarith
  refine ⟨k - 1, ?_, ?_⟩
  · have hmin := Nat.find_min hex (Nat.sub_lt hk_pos Nat.zero_lt_one)
    exact le_of_not_gt hmin
  · rwa [Nat.sub_add_cancel hk_pos]

private theorem exists_dyadic_lt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ n : ℕ, t < dyadicPt (n + 1) :=
  let ⟨n, _, hn⟩ := exists_dyadic_slot ht0 ht1
  ⟨n, hn⟩

/-- The stage index `n` such that `t ∈ [dyadicPt n, dyadicPt (n + 1))` for `t ∈ [0, 1)`. -/
private noncomputable def dyadicStage {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : ℕ :=
  Nat.find (exists_dyadic_lt ht0 ht1)

private theorem dyadicStage_spec {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    dyadicPt (dyadicStage ht0 ht1) ≤ t ∧ t < dyadicPt (dyadicStage ht0 ht1 + 1) := by
  have hlt : t < dyadicPt (dyadicStage ht0 ht1 + 1) := Nat.find_spec (exists_dyadic_lt ht0 ht1)
  refine ⟨?_, hlt⟩
  rcases Nat.eq_zero_or_pos (dyadicStage ht0 ht1) with h0 | hpos
  · rw [h0, dyadicPt_zero]; exact ht0
  · have hmin := Nat.find_min (exists_dyadic_lt ht0 ht1) (Nat.sub_lt hpos Nat.zero_lt_one)
    change ¬ t < dyadicPt (dyadicStage ht0 ht1 - 1 + 1) at hmin
    rw [Nat.sub_add_cancel hpos] at hmin
    exact le_of_not_gt hmin

private theorem dyadicStage_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {n : ℕ}
    (hlo : dyadicPt n ≤ t) (hhi : t < dyadicPt (n + 1)) :
    dyadicStage ht0 ht1 = n := by
  have hs := dyadicStage_spec ht0 ht1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : dyadicStage ht0 ht1 + 1 ≤ n := hlt
    have h2 : dyadicPt (dyadicStage ht0 ht1 + 1) ≤ dyadicPt n :=
      dyadicPt_strictMono.monotone h1
    linarith [hs.2]
  · have h1 : n + 1 ≤ dyadicStage ht0 ht1 := hgt
    have h2 : dyadicPt (n + 1) ≤ dyadicPt (dyadicStage ht0 ht1) :=
      dyadicPt_strictMono.monotone h1
    linarith [hs.1]

/-- Certifies that `(t - dyadicPt n) * 2 ^ (n + 1) ∈ I` when `t` lies in the `n`-th dyadic
subinterval `[dyadicPt n, dyadicPt (n + 1)]`. -/
theorem dyadicRescale_mem {n : ℕ} {t : ℝ}
    (ht₁ : dyadicPt n ≤ t) (ht₂ : t ≤ dyadicPt (n + 1)) :
    (t - dyadicPt n) * 2 ^ (n + 1) ∈ I := by
  refine ⟨?_, ?_⟩
  · have h0 : 0 ≤ t - dyadicPt n := by linarith
    positivity
  · have hsub := dyadicPt_succ_sub n
    have h1 : t - dyadicPt n ≤ (1 / 2 : ℝ) ^ (n + 1) := by linarith
    have h2 : (1 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) = 1 := by
      rw [← mul_pow]; norm_num
    nlinarith [show (0 : ℝ) < 2 ^ (n + 1) by positivity]

/-- Raw evaluation of an infinite dyadic concatenation of paths `γ : ℕ → C(I, ℝ^d)` with limit
endpoint `tLim` at `t = 1`. -/
private noncomputable def dyadicConcatFun {d : ℕ}
    (γ : ℕ → C(I, EuclideanSpace ℝ (Fin d))) (tLim : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  if h : 0 ≤ t ∧ t < 1 then
    let n := dyadicStage h.1 h.2
    let hs := dyadicStage_spec h.1 h.2
    γ n ⟨(t - dyadicPt n) * 2 ^ (n + 1), dyadicRescale_mem hs.1 hs.2.le⟩
  else
    tLim

private theorem dyadicConcatFun_eq_on_slot {d : ℕ}
    (γ : ℕ → C(I, EuclideanSpace ℝ (Fin d)))
    (hmatch : ∀ n, γ n 1 = γ (n + 1) 0)
    (tLim : EuclideanSpace ℝ (Fin d)) (n : ℕ) {t : ℝ}
    (ht₁ : dyadicPt n ≤ t) (ht₂ : t ≤ dyadicPt (n + 1)) :
    dyadicConcatFun γ tLim t =
      γ n ⟨(t - dyadicPt n) * 2 ^ (n + 1), dyadicRescale_mem ht₁ ht₂⟩ := by
  have ht0 : 0 ≤ t := (dyadicPt_mem n).1.trans ht₁
  have ht1 : t < 1 := ht₂.trans_lt (dyadicPt_mem (n + 1)).2
  have hcond : 0 ≤ t ∧ t < 1 := ⟨ht0, ht1⟩
  unfold dyadicConcatFun
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  rcases ht₂.lt_or_eq with hlt | rfl
  · have hst : dyadicStage ht0 ht1 = n := dyadicStage_eq ht0 ht1 ht₁ hlt
    have hgen : ∀ (m : ℕ) (hm : m = n) (hp : (t - dyadicPt m) * 2 ^ (m + 1) ∈ I),
        γ m ⟨(t - dyadicPt m) * 2 ^ (m + 1), hp⟩ =
          γ n ⟨(t - dyadicPt n) * 2 ^ (n + 1), dyadicRescale_mem ht₁ ht₂⟩ := by
      rintro _ rfl _; rfl
    exact hgen _ hst _
  · have hlt' : dyadicPt (n + 1) < dyadicPt (n + 1 + 1) :=
      dyadicPt_strictMono (Nat.lt_succ_self (n + 1))
    have hst : dyadicStage ht0 ht1 = n + 1 := dyadicStage_eq ht0 ht1 le_rfl hlt'
    have harg1 :
        (⟨(dyadicPt (n + 1) - dyadicPt n) * 2 ^ (n + 1), dyadicRescale_mem ht₁ le_rfl⟩ : I) =
          1 := by
      ext
      change (dyadicPt (n + 1) - dyadicPt n) * 2 ^ (n + 1) = 1
      rw [dyadicPt_succ_sub, ← mul_pow]
      norm_num
    rw [harg1, hmatch n]
    have hgen : ∀ (m : ℕ) (hm : m = n + 1)
        (hp : (dyadicPt (n + 1) - dyadicPt m) * 2 ^ (m + 1) ∈ I),
        γ m ⟨(dyadicPt (n + 1) - dyadicPt m) * 2 ^ (m + 1), hp⟩ = γ (n + 1) 0 := by
      rintro _ rfl hp
      congr 1
      ext
      simp
    exact hgen _ hst _

private theorem continuousOn_dyadicConcatFun_prefix {d : ℕ}
    (γ : ℕ → C(I, EuclideanSpace ℝ (Fin d)))
    (hmatch : ∀ n, γ n 1 = γ (n + 1) 0)
    (tLim : EuclideanSpace ℝ (Fin d)) :
    ∀ N : ℕ, ContinuousOn (dyadicConcatFun γ tLim) (Icc 0 (dyadicPt N)) := by
  intro N
  induction N with
  | zero =>
    rw [dyadicPt_zero, Icc_self]
    exact continuousOn_singleton _ _
  | succ N ih =>
    have hslot : ContinuousOn (dyadicConcatFun γ tLim) (Icc (dyadicPt N) (dyadicPt (N + 1))) := by
      let φ : ℝ → I := fun t =>
        Set.projIcc (0 : ℝ) 1 zero_le_one ((t - dyadicPt N) * 2 ^ (N + 1))
      have hφ : Continuous (fun t => γ N (φ t)) :=
        (γ N).continuous.comp (continuous_projIcc.comp (by fun_prop))
      refine hφ.continuousOn.congr fun t ht => ?_
      rw [dyadicConcatFun_eq_on_slot γ hmatch tLim N ht.1 ht.2]
      congr 1
      ext
      have hmem := dyadicRescale_mem ht.1 ht.2
      simp [φ, Set.projIcc_of_mem zero_le_one hmem]
    have hunion : Icc 0 (dyadicPt (N + 1)) =
        Icc 0 (dyadicPt N) ∪ Icc (dyadicPt N) (dyadicPt (N + 1)) :=
      (Icc_union_Icc_eq_Icc (dyadicPt_mem N).1
        (dyadicPt_strictMono (Nat.lt_succ_self N)).le).symm
    rw [hunion]
    exact ih.union_of_isClosed hslot isClosed_Icc isClosed_Icc

/-- Infinite dyadic concatenation of a sequence of continuous paths `γ : ℕ → C(I, ℝ^d)` whose
endpoints match (`γ n 1 = γ (n + 1) 0`) and whose tails converge uniformly to `tLim`. -/
noncomputable def dyadicConcat {d : ℕ}
    (γ : ℕ → C(I, EuclideanSpace ℝ (Fin d)))
    (hmatch : ∀ n, γ n 1 = γ (n + 1) 0)
    (tLim : EuclideanSpace ℝ (Fin d))
    (hlim : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ s : I, dist (γ n s) tLim ≤ ε) :
    C(I, EuclideanSpace ℝ (Fin d)) where
  toFun t := dyadicConcatFun γ tLim t
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases (t.2.2).lt_or_eq with htlt | hteq
    · obtain ⟨N, _, hN⟩ := exists_dyadic_slot t.2.1 htlt
      have hcont := continuousOn_dyadicConcatFun_prefix γ hmatch tLim (N + 1)
      have hcontI : ContinuousOn (fun u : I => dyadicConcatFun γ tLim u)
          { u : I | (u : ℝ) ≤ dyadicPt (N + 1) } :=
        hcont.comp continuous_subtype_val.continuousOn fun u hu => ⟨u.2.1, hu⟩
      refine hcontI.continuousAt ?_
      refine Filter.mem_of_superset (IsOpen.mem_nhds
        (isOpen_lt continuous_subtype_val continuous_const) hN) ?_
      intro u hu
      exact le_of_lt hu
    · have ht1 : t = 1 := Subtype.ext hteq
      subst ht1
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hlim (ε / 2) (half_pos hε)
      refine ⟨1 - dyadicPt N, by linarith [(dyadicPt_mem N).2], fun u hu => ?_⟩
      have hval1 : dyadicConcatFun γ tLim (1 : I) = tLim := by
        simp [dyadicConcatFun]
      rw [hval1]
      rcases (u.2.2).lt_or_eq with hult | hueq
      · have hdist : (1 : ℝ) - (u : ℝ) < 1 - dyadicPt N := by
          have : dist (u : ℝ) (1 : ℝ) < 1 - dyadicPt N := hu
          rw [Real.dist_eq, abs_of_neg (by linarith)] at this
          linarith
        have hgt : dyadicPt N < (u : ℝ) := by linarith
        set n := dyadicStage u.2.1 hult
        have hs := dyadicStage_spec u.2.1 hult
        have hnN : N ≤ n := by
          by_contra hltN
          have hle : n + 1 ≤ N := by omega
          have hmono := dyadicPt_strictMono.monotone hle
          linarith [hs.2]
        have heq := dyadicConcatFun_eq_on_slot γ hmatch tLim n hs.1 hs.2.le
        rw [heq]
        exact (hN n hnN _).trans_lt (half_lt_self hε)
      · have hu1 : u = 1 := Subtype.ext hueq
        rw [hu1, hval1, dist_self]
        exact hε

/-- `dyadicConcat` starts at `γ 0 0`. -/
@[simp]
theorem dyadicConcat_zero {d : ℕ}
    (γ : ℕ → C(I, EuclideanSpace ℝ (Fin d)))
    (hmatch : ∀ n, γ n 1 = γ (n + 1) 0)
    (tLim : EuclideanSpace ℝ (Fin d))
    (hlim : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ s : I, dist (γ n s) tLim ≤ ε) :
    dyadicConcat γ hmatch tLim hlim 0 = γ 0 0 := by
  change dyadicConcatFun γ tLim 0 = γ 0 0
  have h := dyadicConcatFun_eq_on_slot γ hmatch tLim 0
    (le_refl (dyadicPt 0)) (dyadicPt_strictMono Nat.zero_lt_one).le
  rw [← dyadicPt_zero, h]
  congr 1
  ext
  simp

/-- `dyadicConcat` ends at `tLim`. -/
@[simp]
theorem dyadicConcat_one {d : ℕ}
    (γ : ℕ → C(I, EuclideanSpace ℝ (Fin d)))
    (hmatch : ∀ n, γ n 1 = γ (n + 1) 0)
    (tLim : EuclideanSpace ℝ (Fin d))
    (hlim : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ s : I, dist (γ n s) tLim ≤ ε) :
    dyadicConcat γ hmatch tLim hlim 1 = tLim := by
  change dyadicConcatFun γ tLim 1 = tLim
  simp [dyadicConcatFun]

/-- Evaluation of `dyadicConcat` inside slot `[dyadicPt n, dyadicPt (n + 1)]`. -/
theorem dyadicConcat_eq_on_slot {d : ℕ}
    (γ : ℕ → C(I, EuclideanSpace ℝ (Fin d)))
    (hmatch : ∀ n, γ n 1 = γ (n + 1) 0)
    (tLim : EuclideanSpace ℝ (Fin d))
    (hlim : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ s : I, dist (γ n s) tLim ≤ ε)
    (n : ℕ) {t : I} (ht₁ : dyadicPt n ≤ (t : ℝ)) (ht₂ : (t : ℝ) ≤ dyadicPt (n + 1)) :
    dyadicConcat γ hmatch tLim hlim t =
      γ n ⟨((t : ℝ) - dyadicPt n) * 2 ^ (n + 1), dyadicRescale_mem ht₁ ht₂⟩ :=
  dyadicConcatFun_eq_on_slot γ hmatch tLim n ht₁ ht₂

/-- Countable subadditivity of `pathLength` under `dyadicConcat`: the total variation of the
infinite concatenation is at most `∑' n, pathLength (γ n)`. -/
theorem pathLength_dyadicConcat_le {d : ℕ}
    (γ : ℕ → C(I, EuclideanSpace ℝ (Fin d)))
    (hmatch : ∀ n, γ n 1 = γ (n + 1) 0)
    (tLim : EuclideanSpace ℝ (Fin d))
    (hlim : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ s : I, dist (γ n s) tLim ≤ ε) :
    pathLength (dyadicConcat γ hmatch tLim hlim) ≤ ∑' n, pathLength (γ n) := by
  let π := dyadicConcat γ hmatch tLim hlim
  have hlen_eq : pathLength π = eVariationOn (dyadicConcatFun γ tLim) (Icc 0 1) := by
    rw [pathLength_eq_eVariationOn]
    have hcomp := eVariationOn.comp_eq_of_monotoneOn (dyadicConcatFun γ tLim) (Subtype.val : I → ℝ)
      (fun _ _ _ _ h => h) (t := Set.univ)
    rw [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq] at hcomp
    exact hcomp
  rw [hlen_eq]
  have hIcc_eq : Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 ∩ Iic 1 := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Iic]; exact ⟨fun h => ⟨h, h.2⟩, fun h => h.1⟩
  have hIco_eq : Icc (0 : ℝ) 1 ∩ Iio 1 = Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
    exact ⟨fun ⟨⟨h0, _⟩, h1⟩ => ⟨h0, h1⟩, fun ⟨h0, h1⟩ => ⟨⟨h0, h1.le⟩, h1⟩⟩
  have hneBot : (𝓝[Icc (0 : ℝ) 1 ∩ Iio 1] (1 : ℝ)).NeBot := by
    rw [hIco_eq, nhdsWithin_Ico_eq_nhdsLT zero_lt_one]
    exact nhdsLT_neBot 1
  have htend : Tendsto (dyadicConcatFun γ tLim) (𝓝[Icc (0 : ℝ) 1 ∩ Iio 1] 1)
      (𝓝 (dyadicConcatFun γ tLim 1)) := by
    have hcont : ContinuousAt π 1 := π.continuous.continuousAt
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hball⟩ := hcont ε hε
    refine ⟨δ, hδ, fun x hx hxd => ?_⟩
    have hxI : x ∈ I := ⟨hx.1.1, hx.1.2⟩
    exact hball (x := ⟨x, hxI⟩) (show dist (⟨x, hxI⟩ : I) 1 < δ from hxd)
  rw [hIcc_eq, eVariationOn.eVariationOn_on_inter_Iic_eq_Iio_add_edist hneBot
    (right_mem_Icc.mpr zero_le_one) htend, edist_self, add_zero, hIco_eq]
  refine iSup_le fun ⟨k, u, hu_mono, hu_mem⟩ => ?_
  obtain ⟨N, _, hN⟩ := exists_dyadic_slot (hu_mem k).1 (hu_mem k).2
  have hu_le : ∀ i ≤ k, u i ∈ Icc 0 (dyadicPt (N + 1)) := fun i hi =>
    ⟨(hu_mem i).1, (hu_mono hi).trans hN.le⟩
  have hpart : (∑ i ∈ Finset.range k,
      edist (dyadicConcatFun γ tLim (u (i + 1))) (dyadicConcatFun γ tLim (u i))) ≤
      eVariationOn (dyadicConcatFun γ tLim) (Icc 0 (dyadicPt (N + 1))) :=
    eVariationOn.sum_le_of_monotoneOn_Iic (hu_mono.monotoneOn _) hu_le
  refine hpart.trans ?_
  have hsum := eVariationOn.sum' (dyadicConcatFun γ tLim) dyadicPt_strictMono.monotone (n := N + 1)
  rw [dyadicPt_zero] at hsum
  rw [← hsum]
  calc ∑ n ∈ Finset.range (N + 1),
          eVariationOn (dyadicConcatFun γ tLim) (Icc (dyadicPt n) (dyadicPt (n + 1)))
      = ∑ n ∈ Finset.range (N + 1), pathLength (γ n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        let φ : I → ℝ := fun s => dyadicPt n + (s : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
        have hφmono : MonotoneOn φ Set.univ := fun s _ t _ hst => by
          dsimp [φ]
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
          have hst' : (s : ℝ) ≤ (t : ℝ) := hst
          nlinarith
        have hφimg : φ '' Set.univ = Icc (dyadicPt n) (dyadicPt (n + 1)) := by
          ext x
          simp only [Set.mem_image, Set.mem_univ, true_and, mem_Icc, φ]
          constructor
          · rintro ⟨s, rfl⟩
            have hsub := dyadicPt_succ_sub n
            have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
            constructor
            · nlinarith [s.2.1]
            · nlinarith [s.2.2]
          · rintro ⟨h1, h2⟩
            have hsub := dyadicPt_succ_sub n
            have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
            have hmul : (1 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) = 1 := by
              rw [← mul_pow]; norm_num
            refine ⟨⟨(x - dyadicPt n) * 2 ^ (n + 1), dyadicRescale_mem h1 h2⟩, ?_⟩
            dsimp
            have : (x - dyadicPt n) * 2 ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) = x - dyadicPt n := by
              rw [mul_assoc, mul_comm (2 ^ (n + 1) : ℝ), hmul, mul_one]
            linarith
        rw [pathLength_eq_eVariationOn, ← hφimg,
          ← eVariationOn.comp_eq_of_monotoneOn (dyadicConcatFun γ tLim) φ hφmono]
        refine eVariationOn.eq_of_eqOn fun s _ => ?_
        have hmem : φ s ∈ Icc (dyadicPt n) (dyadicPt (n + 1)) :=
          hφimg ▸ Set.mem_image_of_mem φ (Set.mem_univ s)
        change dyadicConcatFun γ tLim (φ s) = γ n s
        rw [dyadicConcatFun_eq_on_slot γ hmatch tLim n hmem.1 hmem.2]
        congr 1
        ext
        dsimp [φ]
        have hmul : (1 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) = 1 := by
          rw [← mul_pow]; norm_num
        calc (dyadicPt n + (s : ℝ) * (1 / 2 : ℝ) ^ (n + 1) - dyadicPt n) * 2 ^ (n + 1)
            = (s : ℝ) * ((1 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1)) := by ring
          _ = (s : ℝ) := by rw [hmul, mul_one]
    _ ≤ ∑' n, pathLength (γ n) := sum_le_tsum _

end Papers.arxiv_2408_04964
