module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Nascimento, R. Sanchis, D. Ungaretti,
   "Percolation with random one-dimensional reinforcements", arXiv:2406.08614,
   https://arxiv.org/abs/2406.08614, DOI: https://doi.org/10.1016/j.spa.2025.104704. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.PNat.Basic
public import TauCeti.Probability.Independence.InfinitePi
import PaperLib.Combinatorics.GraphMinor.PlanarAccessReduce
import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.Percolation.CorrelationInequality
/-!
# Foundations for Percolation with Random One-Dimensional Reinforcements (`arxiv-2406.08614`)
Ambient product graph `G □ SimpleGraph.hasse ℤ`, real-radius metric balls and boxes,
inhomogeneous Bernoulli bond percolation, i.i.d. environment product measures, and the Overlap
and Stack reinforcement regions for A. Nascimento, R. Sanchis, and D. Ungaretti,
*Percolation with random one-dimensional reinforcements*
(`main.tex`, Sections 1–2).
## Main declarations
- **Ambient product graph**: `connected_hasse_int`, `edist_hasse_int`,
  `verticalProd`, `verticalShiftIso`, `edist_verticalProd`,
  `verticalProd_edist_ge_vertical_dist`.
- **Metric balls, boxes, and growth**:
  `realMetricBall`, `box`, `finite_realMetricBall`, `finite_box`, `finite_incidentEdges_of_finite`,
  `finite_incidentEdges_box`, `ncard_metricBall_le_exp`, `exists_exp_growth_of_isQuasiTransitive`.
- **Inhomogeneous percolation**: `edgeInRegion`, `inhomBondProfile`,
  `inhomBondMeasure`, `inhomBondTheta`, `inhomCritProbCurve`,
  `inhomBondMeasure_real_eq_bondMeasure_of_outside_region`, `inhomBondMeasure_real_closed_set_ge`,
  `inhomBondMeasure_real_closed_set_ge_of_le`, `inhomBondMeasure_real_disconn_inter_closed_ge`.
- **Environment measure & regions** (`\label{eq:overlapBndef}`,
  `\label{eq:centerzn}`–`\label{eq:stackR-}`): `instMeasurableSpacePNat`,
  `instDiscreteMeasurableSpacePNat`, `envMeasure`,
  `integrable_pnat_iff_summable_tail`, `overlapBox`, `overlapRegion`, `stackCenter`, `stackBox`,
  `stackRegion`, `stackUpperRegion`, `stackLowerRegion`,
  `disjoint_stackUpperRegion_stackLowerRegion`, `not_adj_stackUpperRegion_stackLowerRegion`.
## Source correspondence
- `main.tex`: `\label{def:gtimesz}` (`verticalProd`,
  `verticalShiftIso`, `edist_verticalProd`); `\label{eq:Bndef}`, `\label{eq:expgrowth}`
  (`realMetricBall`, `box`, `ncard_metricBall_le_exp`, `exists_exp_growth_of_isQuasiTransitive`);
  `\label{eq:pcqcurve}` (`inhomBondMeasure`, `inhomBondTheta`, `inhomCritProbCurve`);
  `\label{eq:overlapBndef}`, `\label{eq:Roverlap}` (`overlapBox`, `overlapRegion`);
  `\label{eq:centerzn}`–`\label{eq:stackR-}` (`stackCenter`, `stackBox`, `stackRegion`,
  `stackUpperRegion`, `stackLowerRegion`).
## Formalization Notes
- Lines 189–191: $|B_G^x(n)| \le \Delta_G^n$ fails at $n = 1$ (e.g. on
  `hasse ℤ`, $\Delta_G = 2$ while $|B_{\mathbb{Z}}^0(1)| = 3 > 2$). Sharp bound:
  $(\Delta_G + 1)^n \le e^{c_G n}$ with $c_G = \log(\Delta_G + 2) > 0$.
-/
@[expose] public section
namespace Papers.arxiv_2406_08614
open MeasureTheory ProbabilityTheory Filter SimpleGraph
open scoped ENNReal Topology
/-! ### 1. Ambient Product Graph `G □ SimpleGraph.hasse ℤ` -/
section AmbientProductGraph
/-- The bi-infinite integer line `SimpleGraph.hasse ℤ` is connected. -/
theorem connected_hasse_int : (hasse ℤ).Connected := isTree_hasse_int.connected
theorem edist_hasse_int (a b : ℤ) : (hasse ℤ).edist a b = ((a - b).natAbs : ℕ∞) := by
  rw [← (connected_hasse_int a b).coe_dist_eq_edist, dist_hasse_int]
/-- Ambient vertical product graph `G □ SimpleGraph.hasse ℤ`. -/
abbrev verticalProd {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × ℤ) :=
  G □ SimpleGraph.hasse ℤ
/-- Vertical translation automorphism `(v, n) ↦ (v, n + k)` of `G □ SimpleGraph.hasse ℤ`. -/
def verticalShiftIso {V : Type*} (G : SimpleGraph V) (k : ℤ) : G □ hasse ℤ ≃g G □ hasse ℤ where
  toFun p := (p.1, p.2 + k)
  invFun p := (p.1, p.2 - k)
  left_inv p := Prod.ext rfl (add_sub_cancel_right p.2 k)
  right_inv p := Prod.ext rfl (sub_add_cancel p.2 k)
  map_rel_iff' := fun {x y} ↦ by
    simp only [Equiv.coe_fn_mk, boxProd_adj, adj_hasse_int_iff, add_left_inj]
    rw [show x.2 + k + 1 = y.2 + k ↔ x.2 + 1 = y.2 by omega,
      show y.2 + k + 1 = x.2 + k ↔ y.2 + 1 = x.2 by omega]
theorem verticalShiftIso_def {V : Type*} (G : SimpleGraph V) (k : ℤ) :
    (verticalShiftIso G k : V × ℤ → V × ℤ) = fun p ↦ (p.1, p.2 + k) := rfl
@[simp, grind =] theorem verticalShiftIso_apply {V : Type*} (G : SimpleGraph V) (k : ℤ)
    (v : V) (n : ℤ) : verticalShiftIso G k (v, n) = (v, n + k) := rfl
@[simp, grind =] theorem verticalShiftIso_symm_apply {V : Type*} (G : SimpleGraph V) (k : ℤ)
    (v : V) (n : ℤ) : (verticalShiftIso G k).symm (v, n) = (v, n - k) := rfl
@[simp] theorem verticalShiftIso_zero {V : Type*} (G : SimpleGraph V) :
    verticalShiftIso G 0 = Iso.refl := by ext ⟨v, n⟩ <;> simp
@[simp] theorem verticalShiftIso_add {V : Type*} (G : SimpleGraph V) (k₁ k₂ : ℤ) :
    (verticalShiftIso G k₁).trans (verticalShiftIso G k₂) = verticalShiftIso G (k₁ + k₂) := by
  ext ⟨v, n⟩
  · rfl
  · simp [add_assoc]
@[simp] theorem verticalShiftIso_symm {V : Type*} (G : SimpleGraph V) (k : ℤ) :
    (verticalShiftIso G k).symm = verticalShiftIso G (-k) := by
  ext ⟨v, n⟩
  · rfl
  · simp [sub_eq_add_neg]
/-- Exact extended graph distance on `G □ SimpleGraph.hasse ℤ`. -/
theorem edist_verticalProd {V : Type*} (G : SimpleGraph V) (x y : V × ℤ) :
    (G □ hasse ℤ).edist x y = G.edist x.1 y.1 + ((x.2 - y.2).natAbs : ℕ∞) := by
  rw [edist_boxProd, edist_hasse_int]
/-- Graph distance in `G □ SimpleGraph.hasse ℤ` dominates the vertical integer distance. -/
theorem verticalProd_edist_ge_vertical_dist {V : Type*} (G : SimpleGraph V) (u v : V) (m n : ℤ) :
    ((m - n).natAbs : ℕ∞) ≤ (G □ hasse ℤ).edist (u, m) (v, n) := by
  rw [edist_verticalProd]; exact le_add_self
end AmbientProductGraph
/-! ### 2. Real-Radius Metric Balls, Boxes, and Exponential Growth -/
section MetricBallsAndBoxes
variable {V : Type*} (G : SimpleGraph V)
/-- Closed metric ball `B_G^x(r)` with real radius `r`. -/
def realMetricBall (x : V) (r : ℝ) : Set V := {v : V | ∃ k : ℕ, (k : ℝ) ≤ r ∧ G.edist x v ≤ k}
theorem realMetricBall_def (x : V) (r : ℝ) :
    realMetricBall G x r = {v : V | ∃ k : ℕ, (k : ℝ) ≤ r ∧ G.edist x v ≤ k} := rfl
@[simp, grind =] theorem mem_realMetricBall {x v : V} {r : ℝ} :
    v ∈ realMetricBall G x r ↔ ∃ k : ℕ, (k : ℝ) ≤ r ∧ G.edist x v ≤ k := Iff.rfl
theorem mem_realMetricBall_iff_dist {x v : V} {r : ℝ} :
    v ∈ realMetricBall G x r ↔ G.Reachable x v ∧ (G.dist x v : ℝ) ≤ r := by
  refine ⟨fun ⟨k, hkr, hdist⟩ ↦ ?_,
    fun ⟨hr, hle⟩ ↦ ⟨G.dist x v, hle, hr.coe_dist_eq_edist.symm ▸ le_rfl⟩⟩
  have hr := edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hdist)
  rw [← hr.coe_dist_eq_edist, Nat.cast_le] at hdist
  exact ⟨hr, le_trans (Nat.cast_le.mpr hdist) hkr⟩
@[simp] theorem realMetricBall_natCast (x : V) (k : ℕ) :
    realMetricBall G x (k : ℝ) = G.metricBall x k := by
  ext v; simp only [mem_realMetricBall, mem_metricBall_iff]
  exact ⟨fun ⟨m, hmk, hdm⟩ ↦ hdm.trans (Nat.cast_le.mpr (Nat.cast_le.mp hmk)),
    fun hd ↦ ⟨k, le_rfl, hd⟩⟩
theorem realMetricBall_eq_metricBall_floor (x : V) {r : ℝ} (hr : 0 ≤ r) :
    realMetricBall G x r = G.metricBall x ⌊r⌋₊ := by
  ext v; simp only [mem_realMetricBall, mem_metricBall_iff]
  exact ⟨fun ⟨k, hkr, hdk⟩ ↦ hdk.trans (Nat.cast_le.mpr (Nat.le_floor hkr)),
    fun hd ↦ ⟨⌊r⌋₊, Nat.floor_le hr, hd⟩⟩
theorem realMetricBall_of_neg (x : V) {r : ℝ} (hr : r < 0) : realMetricBall G x r = ∅ := by
  ext v; simp only [mem_realMetricBall, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro k _; linarith [Nat.cast_nonneg (α := ℝ) k]
theorem realMetricBall_mono {x : V} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    realMetricBall G x r₁ ⊆ realMetricBall G x r₂ := fun _ ⟨k, hk, hd⟩ ↦ ⟨k, hk.trans hr, hd⟩
theorem self_mem_realMetricBall (x : V) {r : ℝ} (hr : 0 ≤ r) : x ∈ realMetricBall G x r :=
  ⟨0, by simpa using hr, by simp⟩
/-- In a locally finite graph, every `realMetricBall` is finite. -/
theorem finite_realMetricBall [G.LocallyFinite] (x : V) (r : ℝ) :
    (realMetricBall G x r).Finite := by
  by_cases hr : 0 ≤ r
  · rw [realMetricBall_eq_metricBall_floor G x hr]; exact G.finite_metricBall x ⌊r⌋₊
  · rw [realMetricBall_of_neg G x (lt_of_not_ge hr)]; exact Set.finite_empty
/-- Box `B^x(a, r) = B_G^x(r) × ([a - r, a + r] ∩ ℤ)` in `G □ hasse ℤ`. -/
def box (x : V) (a : ℤ) (r : ℝ) : Set (V × ℤ) :=
  realMetricBall G x r ×ˢ {z : ℤ | (a : ℝ) - r ≤ (z : ℝ) ∧ (z : ℝ) ≤ (a : ℝ) + r}
theorem box_def (x : V) (a : ℤ) (r : ℝ) :
    box G x a r = realMetricBall G x r ×ˢ {z : ℤ | (a : ℝ) - r ≤ (z : ℝ) ∧ (z : ℝ) ≤ (a : ℝ) + r} :=
  rfl
@[simp, grind =] theorem mem_box {x : V} {a : ℤ} {r : ℝ} {u : V × ℤ} :
    u ∈ box G x a r ↔
      u.1 ∈ realMetricBall G x r ∧ (a : ℝ) - r ≤ (u.2 : ℝ) ∧ (u.2 : ℝ) ≤ (a : ℝ) + r := Iff.rfl
theorem mem_box_natCast {x : V} {a : ℤ} {k : ℕ} {v : V} {z : ℤ} :
    (v, z) ∈ box G x a (k : ℝ) ↔ v ∈ G.metricBall x k ∧ a - (k : ℤ) ≤ z ∧ z ≤ a + (k : ℤ) := by
  rw [mem_box, realMetricBall_natCast]; refine and_congr_right fun _ ↦ ?_; dsimp only; norm_cast
theorem box_mono {x : V} {a : ℤ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : box G x a r₁ ⊆ box G x a r₂ :=
  fun _ hu ↦ ⟨realMetricBall_mono G hr hu.1, by linarith [hu.2.1], by linarith [hu.2.2]⟩
theorem box_of_neg (x : V) (a : ℤ) {r : ℝ} (hr : r < 0) : box G x a r = ∅ := by
  rw [box_def, realMetricBall_of_neg G x hr, Set.empty_prod]
@[simp] theorem verticalShiftIso_image_box (k : ℤ) (x : V) (a : ℤ) (r : ℝ) :
    verticalShiftIso G k '' box G x a r = box G x (a + k) r := by
  ext ⟨v, z⟩
  simp only [Set.mem_image, mem_box, Prod.exists, verticalShiftIso_apply, Prod.mk.injEq]
  have hcast : ((a + k : ℤ) : ℝ) = (a : ℝ) + (k : ℝ) := Int.cast_add a k
  constructor
  · rintro ⟨w, m, hw, rfl, rfl⟩
    refine ⟨hw.1, ?_, ?_⟩ <;> rw [hcast] <;> push_cast <;> linarith [hw.2.1, hw.2.2]
  · intro hvz; rw [hcast] at hvz
    refine ⟨v, z - k, ⟨hvz.1, ?_, ?_⟩, rfl, sub_add_cancel z k⟩ <;> push_cast <;>
      linarith [hvz.2.1, hvz.2.2]
/-- Every box `box G x a r` in a locally finite graph `G` is finite. -/
theorem finite_box [G.LocallyFinite] (x : V) (a : ℤ) (r : ℝ) : (box G x a r).Finite := by
  by_cases hr : 0 ≤ r
  · have hIcc : {z : ℤ | (a : ℝ) - r ≤ (z : ℝ) ∧ (z : ℝ) ≤ (a : ℝ) + r} ⊆
        ((Finset.Icc (a - (⌊r⌋₊ : ℤ)) (a + (⌊r⌋₊ : ℤ)) : Finset ℤ) : Set ℤ) := by
      intro z hz; simp only [Finset.mem_coe, Finset.mem_Icc]
      have hlt : r < ((⌊r⌋₊ : ℕ) + 1 : ℝ) := Nat.lt_floor_add_one r
      have hz1 : a - (⌊r⌋₊ : ℤ) - 1 < z := Int.cast_lt.mp (by push_cast; linarith [hz.1] :
        ((a - (⌊r⌋₊ : ℤ) - 1 : ℤ) : ℝ) < (z : ℝ))
      have hz2 : z < a + (⌊r⌋₊ : ℤ) + 1 := Int.cast_lt.mp (by push_cast; linarith [hz.2] :
        (z : ℝ) < ((a + (⌊r⌋₊ : ℤ) + 1 : ℤ) : ℝ))
      omega
    exact (finite_realMetricBall G x r).prod ((Finset.finite_toSet _).subset hIcc)
  · rw [box_of_neg G x a (lt_of_not_ge hr)]; exact Set.finite_empty
/-- In any locally finite graph, only finitely many edges meet a finite vertex set. -/
theorem finite_incidentEdges_of_finite {W : Type*} (H : SimpleGraph W) [H.LocallyFinite]
    {S : Set W} (hS : S.Finite) : {e ∈ H.edgeSet | ∃ u ∈ e, u ∈ S}.Finite := by
  classical
  let E := hS.toFinset.biUnion fun u ↦ (H.neighborFinset u).image fun v ↦ s(u, v)
  refine E.finite_toSet.subset ?_
  rintro e ⟨he, u, hue, huS⟩; obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hue
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨u, hS.mem_toFinset.mpr huS,
    Finset.mem_image.mpr ⟨v, (H.mem_neighborFinset u v).mpr he, rfl⟩⟩)
/-- Only finitely many edges of `G □ SimpleGraph.hasse ℤ` meet a box `box G x a r`. -/
theorem finite_incidentEdges_box [G.LocallyFinite] (x : V) (a : ℤ) (r : ℝ) :
    {e ∈ (G □ hasse ℤ).edgeSet | ∃ u ∈ e, u ∈ box G x a r}.Finite :=
  finite_incidentEdges_of_finite (G □ hasse ℤ) (finite_box G x a r)
/-- Exponential upper bound on metric balls in a bounded-degree locally finite graph. -/
theorem ncard_metricBall_le_exp [G.LocallyFinite] {Δ : ℕ} (hΔ : ∀ v : V, G.degree v ≤ Δ)
    (x : V) (n : ℕ) :
    ((G.metricBall x n).ncard : ℝ) ≤ Real.exp (Real.log ((Δ : ℝ) + 2) * (n : ℝ)) := by
  have hle : ((G.metricBall x n).ncard : ℝ) ≤ ((Δ : ℝ) + 1) ^ n := by
    exact_mod_cast G.ncard_metricBall_le hΔ x n
  have hpow : ((Δ : ℝ) + 1) ^ n ≤ ((Δ : ℝ) + 2) ^ (n : ℝ) := by
    rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (by positivity) (by linarith) n
  exact hle.trans (hpow.trans_eq (Real.rpow_def_of_pos (by positivity) _))
/-- Every locally finite quasi-transitive simple graph has at most exponential ball growth. -/
theorem exists_exp_growth_of_isQuasiTransitive [G.LocallyFinite] (hqt : G.IsQuasiTransitive) :
    ∃ c_G : ℝ, 0 < c_G ∧ ∀ (x : V) (r : ℝ), 0 ≤ r →
      ((realMetricBall G x r).ncard : ℝ) ≤ Real.exp (c_G * r) := by
  obtain ⟨Δ, hΔ⟩ := hqt.exists_degree_le
  have hc : 0 < Real.log ((Δ : ℝ) + 2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) Δ])
  refine ⟨Real.log ((Δ : ℝ) + 2), hc, fun x r hr ↦ ?_⟩
  rw [realMetricBall_eq_metricBall_floor G x hr]
  exact (ncard_metricBall_le_exp G hΔ x ⌊r⌋₊).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.floor_le hr) hc.le))
end MetricBallsAndBoxes
/-! ### 3. Inhomogeneous Bernoulli Bond Percolation -/
section InhomogeneousPercolation
variable {V : Type*} (G : SimpleGraph V)
/-- Predicate asserting that an edge `e : G.edgeSet` has both endpoints in `R : Set V`. -/
def edgeInRegion {G : SimpleGraph V} (R : Set V) (e : G.edgeSet) : Prop := ∀ u ∈ e.1, u ∈ R
theorem edgeInRegion_def {G : SimpleGraph V} (R : Set V) (e : G.edgeSet) :
    edgeInRegion R e = (∀ u ∈ e.1, u ∈ R) := rfl
@[simp, grind =] theorem edgeInRegion_iff {G : SimpleGraph V} {R : Set V} {e : G.edgeSet} :
    edgeInRegion R e ↔ ∀ u ∈ e.1, u ∈ R := Iff.rfl
theorem edgeInRegion_mk {G : SimpleGraph V} {R : Set V} {u v : V}
    (h : s(u, v) ∈ G.edgeSet) : edgeInRegion R ⟨s(u, v), h⟩ ↔ u ∈ R ∧ v ∈ R := by
  simp [edgeInRegion]
theorem edgeInRegion_mono {G : SimpleGraph V} {R₁ R₂ : Set V} (hR : R₁ ⊆ R₂) {e : G.edgeSet}
    (he : edgeInRegion R₁ e) : edgeInRegion R₂ e := fun _ hu ↦ hR (he _ hu)
/-- Edge-density profile assigning `q` to edges in `R` and `p` otherwise. -/
noncomputable def inhomBondProfile (R : Set V) (p q : unitInterval) : G.edgeSet → unitInterval := by
  classical exact fun e ↦ if edgeInRegion R e then q else p
theorem inhomBondProfile_def (R : Set V) (p q : unitInterval) (e : G.edgeSet) :
    inhomBondProfile G R p q e =
      @ite unitInterval (edgeInRegion R e) (Classical.propDecidable _) q p := rfl
theorem inhomBondProfile_of_mem {R : Set V} {p q : unitInterval} {e : G.edgeSet}
    (he : edgeInRegion R e) : inhomBondProfile G R p q e = q := by
  classical rw [inhomBondProfile_def]; split_ifs; rfl
theorem inhomBondProfile_of_notMem {R : Set V} {p q : unitInterval} {e : G.edgeSet}
    (he : ¬ edgeInRegion R e) : inhomBondProfile G R p q e = p := by
  classical rw [inhomBondProfile_def]; split_ifs; rfl
@[simp] theorem inhomBondProfile_empty (p q : unitInterval) :
    inhomBondProfile G ∅ p q = fun _ ↦ p := by
  funext ⟨e_val, _⟩; refine inhomBondProfile_of_notMem G fun he ↦ ?_
  induction e_val using Sym2.ind with | _ u v => exact he u (by simp)
@[simp] theorem inhomBondProfile_univ (p q : unitInterval) :
    inhomBondProfile G Set.univ p q = fun _ ↦ q := by
  funext e; exact inhomBondProfile_of_mem G fun _ _ ↦ Set.mem_univ _
@[simp] theorem inhomBondProfile_same (R : Set V) (p : unitInterval) :
    inhomBondProfile G R p p = fun _ ↦ p := by
  funext e; by_cases he : edgeInRegion R e
  exacts [inhomBondProfile_of_mem G he, inhomBondProfile_of_notMem G he]
theorem inhomBondProfile_le_of_region {R₁ R₂ : Set V} (hR : R₁ ⊆ R₂) {p q : unitInterval}
    (hpq : p ≤ q) : inhomBondProfile G R₁ p q ≤ inhomBondProfile G R₂ p q := fun e ↦ by
  by_cases h1 : edgeInRegion R₁ e
  · rw [inhomBondProfile_of_mem G h1, inhomBondProfile_of_mem G (edgeInRegion_mono hR h1)]
  · rw [inhomBondProfile_of_notMem G h1]; by_cases h2 : edgeInRegion R₂ e
    · rw [inhomBondProfile_of_mem G h2]; exact hpq
    · rw [inhomBondProfile_of_notMem G h2]
theorem inhomBondProfile_le_left (R : Set V) {p₁ p₂ : unitInterval} (hp : p₁ ≤ p₂)
    (q : unitInterval) : inhomBondProfile G R p₁ q ≤ inhomBondProfile G R p₂ q := fun e ↦ by
  by_cases he : edgeInRegion R e
  · rw [inhomBondProfile_of_mem G he, inhomBondProfile_of_mem G he]
  · rw [inhomBondProfile_of_notMem G he, inhomBondProfile_of_notMem G he]; exact hp
theorem inhomBondProfile_le_right (R : Set V) (p : unitInterval) {q₁ q₂ : unitInterval}
    (hq : q₁ ≤ q₂) : inhomBondProfile G R p q₁ ≤ inhomBondProfile G R p q₂ := fun e ↦ by
  by_cases he : edgeInRegion R e
  · rw [inhomBondProfile_of_mem G he, inhomBondProfile_of_mem G he]; exact hq
  · rw [inhomBondProfile_of_notMem G he, inhomBondProfile_of_notMem G he]
/-- Inhomogeneous Bernoulli bond measure `ℙ_{p,q}^{(R)}` on `G.edgeSet → Bool`. -/
noncomputable def inhomBondMeasure (R : Set V) (p q : unitInterval) : Measure (G.edgeSet → Bool) :=
  bernoulliProdMeasure (inhomBondProfile G R p q)
theorem inhomBondMeasure_def (R : Set V) (p q : unitInterval) :
    inhomBondMeasure G R p q = bernoulliProdMeasure (inhomBondProfile G R p q) := rfl
instance instIsProbabilityMeasureInhomBondMeasure (R : Set V) (p q : unitInterval) :
    IsProbabilityMeasure (inhomBondMeasure G R p q) := by rw [inhomBondMeasure_def]; infer_instance
@[simp] theorem inhomBondMeasure_empty (p q : unitInterval) :
    inhomBondMeasure G ∅ p q = G.bondMeasure p := by
  rw [inhomBondMeasure_def, inhomBondProfile_empty, G.bondMeasure_def, bernoulliHomMeasure_def]
@[simp] theorem inhomBondMeasure_univ (p q : unitInterval) :
    inhomBondMeasure G Set.univ p q = G.bondMeasure q := by
  rw [inhomBondMeasure_def, inhomBondProfile_univ, G.bondMeasure_def, bernoulliHomMeasure_def]
@[simp] theorem inhomBondMeasure_same (R : Set V) (p : unitInterval) :
    inhomBondMeasure G R p p = G.bondMeasure p := by
  rw [inhomBondMeasure_def, inhomBondProfile_same, G.bondMeasure_def, bernoulliHomMeasure_def]
/-- Inhomogeneous percolation probability `θ^{(R)}(p, q, v)`. -/
noncomputable def inhomBondTheta (R : Set V) (p q : unitInterval) (v : V) : ℝ :=
  (inhomBondMeasure G R p q).real (G.bondInfClusterEvent v)
theorem inhomBondTheta_def (R : Set V) (p q : unitInterval) (v : V) :
    inhomBondTheta G R p q v = (inhomBondMeasure G R p q).real (G.bondInfClusterEvent v) := rfl
@[simp] theorem inhomBondTheta_empty (p q : unitInterval) (v : V) :
    inhomBondTheta G ∅ p q v = G.bondTheta p v := by
  rw [inhomBondTheta_def, inhomBondMeasure_empty, G.bondTheta_def]
@[simp] theorem inhomBondTheta_univ (p q : unitInterval) (v : V) :
    inhomBondTheta G Set.univ p q v = G.bondTheta q v := by
  rw [inhomBondTheta_def, inhomBondMeasure_univ, G.bondTheta_def]
@[simp] theorem inhomBondTheta_same (R : Set V) (p : unitInterval) (v : V) :
    inhomBondTheta G R p p v = G.bondTheta p v := by
  rw [inhomBondTheta_def, inhomBondMeasure_same, G.bondTheta_def]
theorem inhomBondTheta_mono_region [Countable V] {R₁ R₂ : Set V} (hR : R₁ ⊆ R₂)
    {p q : unitInterval} (hpq : p ≤ q) (v : V) :
    inhomBondTheta G R₁ p q v ≤ inhomBondTheta G R₂ p q v :=
  bernoulliProdMeasure_real_mono_of_isUpperSet (inhomBondProfile_le_of_region G hR hpq)
    (G.isUpperSet_bondInfClusterEvent v) (G.measurableSet_bondInfClusterEvent v)
theorem inhomBondTheta_mono_p [Countable V] (R : Set V) {p₁ p₂ : unitInterval} (hp : p₁ ≤ p₂)
    (q : unitInterval) (v : V) : inhomBondTheta G R p₁ q v ≤ inhomBondTheta G R p₂ q v :=
  bernoulliProdMeasure_real_mono_of_isUpperSet (inhomBondProfile_le_left G R hp q)
    (G.isUpperSet_bondInfClusterEvent v) (G.measurableSet_bondInfClusterEvent v)
theorem inhomBondTheta_mono_q [Countable V] (R : Set V) (p : unitInterval) {q₁ q₂ : unitInterval}
    (hq : q₁ ≤ q₂) (v : V) : inhomBondTheta G R p q₁ v ≤ inhomBondTheta G R p q₂ v :=
  bernoulliProdMeasure_real_mono_of_isUpperSet (inhomBondProfile_le_right G R p hq)
    (G.isUpperSet_bondInfClusterEvent v) (G.measurableSet_bondInfClusterEvent v)
private lemma edgeInRegion_mapEdgeSet {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (R : Set V) (a : G.edgeSet) :
    edgeInRegion (e '' R) (e.mapEdgeSet a) ↔ edgeInRegion R a := by
  rcases a with ⟨a_val, ha_mem⟩
  induction a_val using Sym2.ind with | _ x y => simp [e.injective.eq_iff]
/-- Transport of `inhomBondMeasure` along a graph isomorphism `e : G ≃g H`. -/
theorem inhomBondMeasure_map_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (R : Set V) (p q : unitInterval) :
    (inhomBondMeasure G R p q).map (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e.mapEdgeSet) =
      inhomBondMeasure H (e '' R) p q := by
  have heq : (fun a : G.edgeSet ↦ inhomBondProfile H (e '' R) p q (e.mapEdgeSet a)) =
      inhomBondProfile G R p q := by
    funext a; by_cases ha : edgeInRegion R a
    · rw [inhomBondProfile_of_mem G ha,
        inhomBondProfile_of_mem H ((edgeInRegion_mapEdgeSet e R a).mpr ha)]
    · rw [inhomBondProfile_of_notMem G ha,
        inhomBondProfile_of_notMem H (mt (edgeInRegion_mapEdgeSet e R a).mp ha)]
  rw [inhomBondMeasure_def, inhomBondMeasure_def, ← heq]
  exact map_piCongrLeft_bernoulliProdMeasure (inhomBondProfile H (e '' R) p q) e.mapEdgeSet
/-- Invariance of `inhomBondTheta` under graph isomorphisms sending `R` to `e '' R`. -/
theorem inhomBondTheta_iso_eq {W : Type*} [Countable W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (R : Set V) (p q : unitInterval)
    (v : V) : inhomBondTheta H (e '' R) p q (e v) = inhomBondTheta G R p q v := by
  let φ := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e.mapEdgeSet
  have hpre : φ ⁻¹' H.bondInfClusterEvent (e v) = G.bondInfClusterEvent v := by
    ext ω; simp only [Set.mem_preimage, mem_bondInfClusterEvent, bondCluster_def]
    have hpi : ∀ (a b : V) (h : G.Adj a b),
        φ ω ⟨s(e a, e b), H.mem_edgeSet.mpr (e.map_rel_iff.mpr h)⟩ =
          ω ⟨s(a, b), G.mem_edgeSet.mpr h⟩ := fun a b h ↦ by
      have he : e.mapEdgeSet ⟨s(a, b), G.mem_edgeSet.mpr h⟩ =
          ⟨s(e a, e b), H.mem_edgeSet.mpr (e.map_rel_iff.mpr h)⟩ := by ext1; simp
      dsimp only [φ]; rw [← he, MeasurableEquiv.coe_piCongrLeft]
      exact Equiv.piCongrLeft_apply_apply (fun _ ↦ Bool) e.mapEdgeSet ω _
    let ψ : G.bondOpenGraph ω ≃g H.bondOpenGraph (φ ω) :=
      { toEquiv := e.toEquiv
        map_rel_iff' := fun {a b} ↦ by
          simp only [RelIso.coe_fn_toEquiv, bondOpenGraph_adj, e.map_rel_iff]
          exact ⟨fun ⟨h, hω⟩ ↦ ⟨h, by rwa [← hpi a b h]⟩,
            fun ⟨h, hω⟩ ↦ ⟨h, by rwa [hpi a b h]⟩⟩ }
    have himg : {u : W | (H.bondOpenGraph (φ ω)).Reachable (e v) u} =
        e '' {u : V | (G.bondOpenGraph ω).Reachable v u} := by
      ext w; refine ⟨fun hw ↦ ⟨e.symm w, ψ.reachable_iff.mp ?_, e.apply_symm_apply w⟩,
        fun ⟨u, hu, huw⟩ ↦ huw ▸ ψ.reachable_iff.mpr hu⟩
      have hev : (ψ v : W) = e v := rfl
      have hew : (ψ (e.symm w) : W) = w := e.apply_symm_apply w
      rwa [hev, hew]
    rw [himg, Set.infinite_image_iff e.injective.injOn]
  rw [inhomBondTheta_def, inhomBondTheta_def, ← inhomBondMeasure_map_iso e R p q,
    map_measureReal_apply φ.measurable (H.measurableSet_bondInfClusterEvent (e v)), hpre]
/-- Inhomogeneous critical curve `p_c^{(R)}(q)`. -/
noncomputable def inhomCritProbCurve (R : Set V) (v : V) (q : unitInterval) : ℝ :=
  sSup ((Subtype.val : unitInterval → ℝ) '' {p : unitInterval | inhomBondTheta G R p q v = 0})
theorem inhomCritProbCurve_def (R : Set V) (v : V) (q : unitInterval) :
    inhomCritProbCurve G R v q =
      sSup ((Subtype.val : unitInterval → ℝ) ''
        {p : unitInterval | inhomBondTheta G R p q v = 0}) := rfl
theorem inhomCritProbCurve_mem_Icc (R : Set V) (v : V) (q : unitInterval) :
    inhomCritProbCurve G R v q ∈ Set.Icc (0 : ℝ) 1 := by
  rw [inhomCritProbCurve_def]
  set I := (Subtype.val : unitInterval → ℝ) '' {p : unitInterval | inhomBondTheta G R p q v = 0}
  rcases I.eq_empty_or_nonempty with hI | ⟨y, hy⟩
  · rw [hI, Real.sSup_empty]; exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨p, hp, rfl⟩ := hy
    exact ⟨p.2.1.trans (le_csSup (bddAbove_Icc.mono (Subtype.coe_image_subset _ _)) ⟨p, hp, rfl⟩),
      csSup_le ⟨_, ⟨p, hp, rfl⟩⟩ (by rintro _ ⟨r, _, rfl⟩; exact r.2.2)⟩
/-- Events depending solely on edges outside `R` have identical probability under
`inhomBondMeasure G R p q` and `G.bondMeasure p`. -/
theorem inhomBondMeasure_real_eq_bondMeasure_of_outside_region {R : Set V}
    {S : Set G.edgeSet} (hdisj : Disjoint S {e : G.edgeSet | edgeInRegion R e})
    {B : Set (S → Bool)} (hB : MeasurableSet B) (p q : unitInterval) :
    (inhomBondMeasure G R p q).real (S.domRestrict ⁻¹' B) =
      (G.bondMeasure p).real (S.domRestrict ⁻¹' B) := by
  have hprof : (fun e : S ↦ inhomBondProfile G R p q e) = fun _ : S ↦ p :=
    funext fun ⟨e, he⟩ ↦ inhomBondProfile_of_notMem G (Set.disjoint_left.mp hdisj he)
  have h1 : (inhomBondMeasure G R p q).map S.domRestrict =
      bernoulliProdMeasure (fun _ : S ↦ p) := by
    rw [inhomBondMeasure_def, map_domRestrict_bernoulliProdMeasure, hprof]
  have h2 : (G.bondMeasure p).map S.domRestrict = bernoulliProdMeasure (fun _ : S ↦ p) := by
    rw [G.bondMeasure_def, bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure]
  rw [← map_measureReal_apply (Set.measurable_restrict S) hB, h1, ← h2,
    map_measureReal_apply (Set.measurable_restrict S) hB]
/-- Lower bound for closing all edges in a finite edge subset `E_B` under `inhomBondMeasure`. -/
theorem inhomBondMeasure_real_closed_set_ge (R : Set V) (p q : unitInterval)
    {E_B : Set G.edgeSet} (hEB : E_B.Finite) :
    (1 - max (p : ℝ) (q : ℝ)) ^ E_B.ncard ≤
      (inhomBondMeasure G R p q).real {ω | ∀ e ∈ E_B, ω e = false} := by
  have : Finite E_B := hEB.to_subtype
  classical let _ : Fintype E_B := Fintype.ofFinite E_B
  have hpre : {ω : G.edgeSet → Bool | ∀ e ∈ E_B, ω e = false} =
      E_B.domRestrict ⁻¹' ({fun _ : E_B ↦ false} : Set (E_B → Bool)) := by
    ext ω; simp [Set.domRestrict, funext_iff]
  rw [hpre, ← map_measureReal_apply (Set.measurable_restrict E_B) (measurableSet_singleton _),
    inhomBondMeasure_def, map_domRestrict_bernoulliProdMeasure, bernoulliProdMeasure_real_singleton]
  have hprod : ∏ _e : E_B, (1 - max (p : ℝ) (q : ℝ)) ≤
      ∏ e : E_B, (1 - (inhomBondProfile G R p q e : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr (max_le p.2.2 q.2.2)) fun e _ ↦ ?_
    by_cases he : edgeInRegion R e.1
    · rw [inhomBondProfile_of_mem G he]; linarith [le_max_right (p : ℝ) (q : ℝ)]
    · rw [inhomBondProfile_of_notMem G he]; linarith [le_max_left (p : ℝ) (q : ℝ)]
  have hcard : Fintype.card E_B = E_B.ncard := by
    rw [Set.ncard_def, Set.encard_eq_coe_toFinset_card, ENat.toNat_natCast, Set.toFinset_card]
  simpa [Finset.prod_const, Finset.card_univ, hcard] using hprod
/-- Lower bound `(1 - q) ^ E_B.ncard` for closing a finite edge set `E_B` when `p ≤ q`. -/
theorem inhomBondMeasure_real_closed_set_ge_of_le (R : Set V) {p q : unitInterval} (hpq : p ≤ q)
    {E_B : Set G.edgeSet} (hEB : E_B.Finite) :
    (1 - (q : ℝ)) ^ E_B.ncard ≤
      (inhomBondMeasure G R p q).real {ω | ∀ e ∈ E_B, ω e = false} := by
  have h := inhomBondMeasure_real_closed_set_ge G R p q hEB
  rwa [max_eq_right (Subtype.coe_le_coe.mpr hpq)] at h
private lemma measurableSet_reachable_graph {W : Type*} [Countable W] {Ω : Type*}
    [MeasurableSpace Ω] (H : Ω → SimpleGraph W)
    (hH : ∀ x y : W, MeasurableSet {ω : Ω | (H ω).Adj x y}) (u v : W) :
    MeasurableSet {ω : Ω | (H ω).Reachable u v} := by
  have heq : {ω : Ω | (H ω).Reachable u v} = ⋃ (k : ℕ) (w : Fin (k + 1) → W) (_ : w 0 = u)
      (_ : w (Fin.last k) = v), ⋂ j : Fin k, {ω : Ω | (H ω).Adj (w j.castSucc) (w j.succ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
    refine ⟨fun ⟨p⟩ ↦ ⟨p.length, fun i ↦ p.getVert i, p.getVert_zero, p.getVert_length,
        fun j ↦ by simpa only [Fin.val_castSucc, Fin.val_succ] using p.adj_getVert_succ j.isLt⟩,
      fun ⟨k, w, hw0, hwlast, hadj⟩ ↦ ?_⟩
    have hwalk : ∀ m : ℕ, (hm : m ≤ k) → (H ω).Reachable (w 0) (w ⟨m, Nat.lt_succ_of_le hm⟩) := by
      intro m; induction m with
      | zero => intro _; exact Reachable.refl _
      | succ m ih => intro hm; exact (ih (Nat.le_of_lt hm)).trans (Adj.reachable (hadj ⟨m, hm⟩))
    rw [← hw0, ← hwlast]; simpa [Fin.last] using hwalk k le_rfl
  rw [heq]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun _ ↦ hH _ _
private def restrictEdgeAdj {V : Type*} (G : SimpleGraph V) (S : Set G.edgeSet)
    (η : S → Bool) (u v : V) : Prop :=
  ∃ (h : G.Adj u v) (hs : ⟨s(u, v), G.mem_edgeSet.mpr h⟩ ∈ S),
    η ⟨⟨s(u, v), G.mem_edgeSet.mpr h⟩, hs⟩ = true
private lemma restrictEdgeAdj_symm {V : Type*} (G : SimpleGraph V) (S : Set G.edgeSet)
    (η : S → Bool) {u v : V} (hadj : restrictEdgeAdj G S η u v) :
    restrictEdgeAdj G S η v u := by
  rcases hadj with ⟨h, hs, hη⟩
  have hs' : ⟨s(v, u), G.mem_edgeSet.mpr h.symm⟩ ∈ S := by simpa only [Sym2.eq_swap] using hs
  have hη' : η ⟨⟨s(v, u), G.mem_edgeSet.mpr h.symm⟩, hs'⟩ = true := by
    simpa only [Sym2.eq_swap] using hη
  exact ⟨h.symm, hs', hη'⟩
private def restrictEdgeSubgraph {V : Type*} (G : SimpleGraph V) (S : Set G.edgeSet)
    (η : S → Bool) : SimpleGraph V where
  Adj := restrictEdgeAdj G S η
  symm := ⟨fun _ _ h ↦ restrictEdgeAdj_symm G S η h⟩
  loopless := ⟨fun v ⟨h, _⟩ ↦ G.loopless.irrefl v h⟩
/-- **Quenched disconnection-and-closed-box lower bound** (handling both `\label{eq:Ddecreasing}` /
`\label{lifteq}` in Overlap and `\label{eq:propconeinequality}` in Stack). -/
theorem inhomBondMeasure_real_disconn_inter_closed_ge [Countable V] {R B U W : Set V}
    (hR : R ⊆ B ∪ U ∪ W) (hdisjUW : Disjoint U W) (hnonadj : ∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u w)
    (p q : unitInterval) :
    let E_B : Set G.edgeSet := {e : G.edgeSet | ∃ x ∈ e.1, x ∈ B}
    let F : Set (G.edgeSet → Bool) := {ω | ∀ e ∈ E_B, ω e = false}
    let D : Set (G.edgeSet → Bool) :=
      {ω | ¬ ∃ u ∈ U, ∃ w ∈ W, (G.bondOpenGraph ω).Reachable u w}
    (inhomBondMeasure G R p q).real F * (G.bondMeasure p).real D ≤
      (inhomBondMeasure G R p q).real (D ∩ F) := by
  intro E_B F D
  let S : Set G.edgeSet := {e : G.edgeSet | e ∉ E_B ∧ ¬ edgeInRegion R e}
  have hSE : Disjoint S E_B := Set.disjoint_left.mpr fun _ hS hE ↦ hS.1 hE
  have hSR : Disjoint S {e : G.edgeSet | edgeInRegion R e} :=
    Set.disjoint_left.mpr fun _ hS hR' ↦ hS.2 hR'
  let H : (S → Bool) → SimpleGraph V := restrictEdgeSubgraph G S
  have hH_meas : ∀ x y : V, MeasurableSet {η : S → Bool | (H η).Adj x y} := fun x y ↦ by
    change MeasurableSet {η : S → Bool | restrictEdgeAdj G S η x y}
    by_cases hxy : G.Adj x y
    · by_cases hs : ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ ∈ S
      · rw [show {η : S → Bool | restrictEdgeAdj G S η x y} =
            {η | η ⟨⟨s(x, y), G.mem_edgeSet.mpr hxy⟩, hs⟩ = true} by
          ext η; simp [restrictEdgeAdj, hxy, hs]]
        exact (measurableSet_singleton true).preimage (measurable_pi_apply _)
      · rw [show {η : S → Bool | restrictEdgeAdj G S η x y} = ∅ by
          ext η; simp [restrictEdgeAdj, hxy, hs]]; exact MeasurableSet.empty
    · rw [show {η : S → Bool | restrictEdgeAdj G S η x y} = ∅ by
        ext η; simp [restrictEdgeAdj, hxy]]; exact MeasurableSet.empty
  let C_S : Set (S → Bool) :=
    ⋃ (u : V) (_ : u ∈ U) (w : V) (_ : w ∈ W), {η : S → Bool | (H η).Reachable u w}
  have hmC_S : MeasurableSet C_S := MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_reachable_graph H hH_meas u w
  let C' : Set (G.edgeSet → Bool) := S.domRestrict ⁻¹' C_S
  let F_EB : Set (E_B → Bool) := ⋂ e : E_B, {η : E_B → Bool | η e = false}
  have hmF_EB : MeasurableSet F_EB :=
    MeasurableSet.iInter fun e ↦ (measurableSet_singleton false).preimage (measurable_pi_apply e)
  have hF_eq : F = E_B.domRestrict ⁻¹' F_EB := by ext ω; simp [F, F_EB, Set.domRestrict]
  have hmD : MeasurableSet D := by
    rw [show D = (⋃ (u : V) (_ : u ∈ U) (w : V) (_ : w ∈ W), G.bondConnEvent u w)ᶜ by
      ext ω; simp [D, G.bondConnEvent_def]]
    exact (MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun w ↦
      MeasurableSet.iUnion fun _ ↦ G.measurableSet_bondConnEvent u w).compl
  have hC'_sub : C' ⊆ Dᶜ := fun ω hω hD ↦ by
    simp only [C', C_S, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hω
    obtain ⟨u, hu, w, hw, hr⟩ := hω; dsimp only [D, Set.mem_ofPred_eq] at hD
    have hle : H (S.domRestrict ω) ≤ G.bondOpenGraph ω := fun _ _ hadj ↦ by
      rcases hadj with ⟨hab, _, hη⟩; exact ⟨hab, hη⟩
    exact hD ⟨u, hu, w, hw, Reachable.mono hle hr⟩
  have hDF_sub : Dᶜ ∩ F ⊆ C' ∩ F := by
    rintro ω ⟨hDc, hF⟩; refine ⟨?_, hF⟩
    simp only [D, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hDc
    let L : Set ℕ :=
      {n : ℕ | ∃ u ∈ U, ∃ w ∈ W, ∃ p : (G.bondOpenGraph ω).Walk u w, p.length = n}
    have hL : ∃ n : ℕ, n ∈ L := by
      obtain ⟨u, hu, w, hw, ⟨p⟩⟩ := hDc; exact ⟨p.length, u, hu, w, hw, p, rfl⟩
    classical
    obtain ⟨u, hu, w, hw, p, hp_len⟩ := Nat.find_spec hL
    have hp_min : ∀ u' ∈ U, ∀ w' ∈ W, ∀ q : (G.bondOpenGraph ω).Walk u' w',
        p.length ≤ q.length :=
      fun u' hu' w' hw' q ↦ hp_len ▸ Nat.find_min' hL ⟨u', hu', w', hw', q, rfl⟩
    have hlen0 : p.length ≠ 0 := fun h0 ↦
      Set.disjoint_left.mp hdisjUW hu ((Walk.eq_of_length_eq_zero h0) ▸ hw)
    have hlen1 : p.length ≠ 1 := fun h1 ↦
      hnonadj u hu w hw (G.bondOpenGraph_le ω (Walk.adj_of_length_eq_one h1))
    have hlen_ge2 : 2 ≤ p.length := by omega
    have hstep_notEB : ∀ j : Fin p.length,
        ⟨s(p.getVert j, p.getVert (j + 1)), G.mem_edgeSet.mpr (p.adj_getVert_succ j.isLt).1⟩ ∉
          E_B := fun j hmem ↦ by
      have hf := hF _ hmem; rw [(p.adj_getVert_succ j.isLt).2] at hf; exact Bool.noConfusion hf
    have hinterior_no_R : ∀ k : ℕ, 0 < k → k < p.length → p.getVert k ∉ R := fun k hk0 hkp hkR ↦ by
      rcases hR hkR with (hkB | hkU) | hkW
      · exact hstep_notEB ⟨k, hkp⟩ ⟨p.getVert k, by simp, hkB⟩
      · have := hp_min (p.getVert k) hkU w hw (p.drop k); rw [Walk.drop_length] at this; omega
      · have := hp_min u hu (p.getVert k) hkW (p.take k)
        rw [Walk.take_length, min_eq_left hkp.le] at this; omega
    have hstep : ∀ j : Fin p.length,
        (H (S.domRestrict ω)).Adj (p.getVert j) (p.getVert (j + 1)) := fun j ↦ by
      have hadj := p.adj_getVert_succ j.isLt
      refine ⟨hadj.1, ⟨hstep_notEB j, fun hreg ↦ ?_⟩, hadj.2⟩
      by_cases hj1 : (j : ℕ) + 1 < p.length
      · exact hinterior_no_R (j + 1) (Nat.succ_pos _) hj1 (hreg (p.getVert (j + 1)) (by simp))
      · exact hinterior_no_R j (by omega) j.isLt (hreg (p.getVert j) (by simp))
    have hreach : (H (S.domRestrict ω)).Reachable u w := by
      have hwalk : ∀ m : ℕ, (hm : m ≤ p.length) →
          (H (S.domRestrict ω)).Reachable (p.getVert 0) (p.getVert m) := by
        intro m; induction m with
        | zero => intro _; exact Reachable.refl _
        | succ m ih => intro hm; exact (ih (Nat.le_of_lt hm)).trans (Adj.reachable (hstep ⟨m, hm⟩))
      simpa only [Walk.getVert_zero, Walk.getVert_length] using hwalk p.length le_rfl
    exact Set.mem_preimage.mpr (Set.mem_iUnion₂.mpr ⟨u, hu, Set.mem_iUnion₂.mpr ⟨w, hw, hreach⟩⟩)
  have heq_inter : Dᶜ ∩ F = C' ∩ F :=
    Set.Subset.antisymm hDF_sub (Set.inter_subset_inter_left F hC'_sub)
  have hind : IndepFun (fun ω : G.edgeSet → Bool ↦ S.domRestrict ω)
      (fun ω : G.edgeSet → Bool ↦ E_B.domRestrict ω) (inhomBondMeasure G R p q) := by
    rw [inhomBondMeasure_def]; exact indepFun_domRestrict_bernoulliProdMeasure _ hSE
  have hmul : (inhomBondMeasure G R p q).real (C' ∩ F) =
      (inhomBondMeasure G R p q).real C' * (inhomBondMeasure G R p q).real F := by
    have he := hind.measure_inter_preimage_eq_mul C_S F_EB hmC_S hmF_EB
    rw [← hF_eq] at he; rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal he
  have hDcF_le : (inhomBondMeasure G R p q).real (Dᶜ ∩ F) ≤
      (G.bondMeasure p).real Dᶜ * (inhomBondMeasure G R p q).real F := by
    rw [heq_inter, hmul, inhomBondMeasure_real_eq_bondMeasure_of_outside_region G hSR hmC_S p q]
    exact mul_le_mul_of_nonneg_right (measureReal_mono hC'_sub) measureReal_nonneg
  have hsplit : (inhomBondMeasure G R p q).real (D ∩ F) +
      (inhomBondMeasure G R p q).real (Dᶜ ∩ F) = (inhomBondMeasure G R p q).real F := by
    have hmF : MeasurableSet F := hF_eq ▸ hmF_EB.preimage (Set.measurable_restrict E_B)
    have hdisj : Disjoint (D ∩ F) (Dᶜ ∩ F) := Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ h2 h1
    have hunion : (D ∩ F) ∪ (Dᶜ ∩ F) = F := by ext ω; by_cases hω : ω ∈ D <;> simp [hω]
    rw [← measureReal_union hdisj (hmD.compl.inter hmF) (measure_ne_top _ _) (measure_ne_top _ _),
      hunion]
  have hD_compl : (G.bondMeasure p).real D + (G.bondMeasure p).real Dᶜ = 1 :=
    probReal_add_probReal_compl hmD
  calc (inhomBondMeasure G R p q).real F * (G.bondMeasure p).real D
      = (inhomBondMeasure G R p q).real F * (1 - (G.bondMeasure p).real Dᶜ) := by
        rw [← hD_compl]; ring_nf
    _ = (inhomBondMeasure G R p q).real F -
          (G.bondMeasure p).real Dᶜ * (inhomBondMeasure G R p q).real F := by ring
    _ ≤ (inhomBondMeasure G R p q).real F - (inhomBondMeasure G R p q).real (Dᶜ ∩ F) :=
        sub_le_sub_left hDcF_le _
    _ = (inhomBondMeasure G R p q).real (D ∩ F) := by linarith
end InhomogeneousPercolation
/-! ### 4. Canonical Environment Space `ℤ → ℕ+` and i.i.d. Measure `envMeasure` -/
section EnvironmentMeasure
/-- Scoped discrete measurable space on `ℕ+` inside `Papers.arxiv_2406_08614`. -/
scoped instance instMeasurableSpacePNat : MeasurableSpace ℕ+ := ⊤
scoped instance instDiscreteMeasurableSpacePNat : DiscreteMeasurableSpace ℕ+ := ⟨fun _ ↦ trivial⟩
/-- Canonical i.i.d. product probability measure `μ^{⊗ ℤ}` on `ℤ → ℕ+`. -/
noncomputable def envMeasure (μ : Measure ℕ+) : Measure (ℤ → ℕ+) :=
  Measure.infinitePi fun _ : ℤ ↦ μ
theorem envMeasure_def (μ : Measure ℕ+) :
    envMeasure μ = Measure.infinitePi fun _ : ℤ ↦ μ := rfl
instance instIsProbabilityMeasureEnvMeasure (μ : Measure ℕ+) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (envMeasure μ) := by rw [envMeasure_def]; infer_instance
/-- Layer-cake tail-sum characterization of finite first moment on `ℕ+`. -/
theorem integrable_pnat_iff_summable_tail (μ : Measure ℕ+) [IsProbabilityMeasure μ] :
    Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ ↔
      Summable (fun n : ℕ ↦ μ.real {k : ℕ+ | n ≤ (k : ℕ)}) := by
  have hmeas : AEStronglyMeasurable (fun k : ℕ+ ↦ (k : ℝ)) μ :=
    (Measurable.of_discrete).aestronglyMeasurable
  have hlint : ∫⁻ k : ℕ+, ‖(k : ℝ)‖ₑ ∂μ = ∑' n : ℕ, μ {k : ℕ+ | n + 1 ≤ (k : ℕ)} := by
    rw [lintegral_countable']
    have hnorm : ∀ k : ℕ+, ‖(k : ℝ)‖ₑ = ((k : ℕ) : ℝ≥0∞) := fun k ↦ by
      rw [Real.eNorm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simp_rw [hnorm]
    have hsplit : ∀ k : ℕ+, ((k : ℕ) : ℝ≥0∞) * μ {k} =
        ∑' n : ℕ, if n + 1 ≤ (k : ℕ) then μ {k} else 0 := fun k ↦ by
      have hfin : ∑' n : ℕ, (if n + 1 ≤ (k : ℕ) then (1 : ℝ≥0∞) else 0) = ((k : ℕ) : ℝ≥0∞) := by
        rw [tsum_eq_sum (s := Finset.range (k : ℕ)) fun n hn ↦ by
          simp [Finset.mem_range.not.mp hn]]
        have hsum1 : ∑ n ∈ Finset.range (k : ℕ),
            (if n + 1 ≤ (k : ℕ) then (1 : ℝ≥0∞) else 0) =
            ∑ _n ∈ Finset.range (k : ℕ), (1 : ℝ≥0∞) :=
          Finset.sum_congr rfl fun n hn ↦ by
            simp [Nat.succ_le_of_lt (Finset.mem_range.mp hn)]
        rw [hsum1]; simp
      rw [← hfin, ← ENNReal.tsum_mul_right]; exact tsum_congr fun n ↦ by split_ifs <;> simp
    simp_rw [hsplit]; rw [tsum_comm]; refine tsum_congr fun n ↦ ?_
    have hm : μ {k : ℕ+ | n + 1 ≤ (k : ℕ)} =
        ∫⁻ k : ℕ+, ({k : ℕ+ | n + 1 ≤ (k : ℕ)} : Set ℕ+).indicator 1 k ∂μ :=
      (lintegral_indicator_one .of_discrete).symm
    rw [hm, lintegral_countable']
    exact tsum_congr fun k ↦ by
      by_cases hk : n + 1 ≤ (k : ℕ)
      · simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, hk, ↓reduceIte, one_mul]
      · simp only [Set.indicator, Set.mem_ofPred_eq, hk, ↓reduceIte, zero_mul]
  have hiff : Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ ↔ ∫⁻ k : ℕ+, ‖(k : ℝ)‖ₑ ∂μ < ⊤ :=
    ⟨fun h ↦ h.hasFiniteIntegral, fun h ↦ ⟨hmeas, h⟩⟩
  let tail : ℕ → ℝ := fun n ↦ μ.real {k : ℕ+ | n ≤ (k : ℕ)}
  rw [hiff, hlint, lt_top_iff_ne_top, tsum_measure_ne_top_iff_summable_measureReal]
  exact summable_nat_add_iff (f := tail) 1
end EnvironmentMeasure
/-! ### 5. Overlap and Stack Model Regions -/
section ModelRegions
variable {V : Type*} (G : SimpleGraph V) (o : V) (Λ : ℤ → ℕ+)
/-- Box `B(n, Λ n)` centered at `(o, n)` in the Overlap model. -/
def overlapBox (n : ℤ) : Set (V × ℤ) := box G o n (Λ n : ℝ)
theorem overlapBox_def (n : ℤ) : overlapBox G o Λ n = box G o n (Λ n : ℝ) := rfl
@[simp, grind =] theorem mem_overlapBox {n : ℤ} {v : V} {z : ℤ} :
    (v, z) ∈ overlapBox G o Λ n ↔
      v ∈ G.metricBall o (Λ n : ℕ) ∧ n - (Λ n : ℤ) ≤ z ∧ z ≤ n + (Λ n : ℤ) := by
  rw [overlapBox_def, show (Λ n : ℝ) = ((Λ n : ℕ) : ℝ) by norm_cast, mem_box_natCast]
/-- Reinforced region `⋃ n, B(n, Λ n)` in the Overlap model. -/
def overlapRegion : Set (V × ℤ) := ⋃ n : ℤ, overlapBox G o Λ n
theorem overlapRegion_def : overlapRegion G o Λ = ⋃ n : ℤ, overlapBox G o Λ n := rfl
@[simp, grind =] theorem mem_overlapRegion {u : V × ℤ} :
    u ∈ overlapRegion G o Λ ↔ ∃ n : ℤ, u ∈ overlapBox G o Λ n := Set.mem_iUnion
theorem overlapBox_subset_overlapRegion (n : ℤ) :
    overlapBox G o Λ n ⊆ overlapRegion G o Λ := Set.subset_iUnion (overlapBox G o Λ) n
@[simp] theorem verticalShiftIso_image_overlapRegion (k : ℤ) :
    verticalShiftIso G k '' overlapRegion G o Λ = overlapRegion G o (fun n ↦ Λ (n - k)) := by
  rw [overlapRegion_def, overlapRegion_def, Set.image_iUnion]
  ext ⟨v, z⟩; simp only [Set.mem_iUnion, overlapBox_def, verticalShiftIso_image_box]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n + k, by simpa [add_sub_cancel_right] using hn⟩,
    fun ⟨n, hn⟩ ↦ ⟨n - k, by simpa [sub_add_cancel] using hn⟩⟩
/-- Center height `Z(n)` of the `n`-th box in the Stack model. -/
def stackCenter (Λ : ℤ → ℕ+) (n : ℤ) : ℤ :=
  if n = 0 then 0
  else if 0 < n then
    (Λ 0 : ℤ) + 2 * (∑ i ∈ Finset.Ico 1 n.toNat, (Λ (i : ℤ) : ℤ)) + (Λ n : ℤ)
  else
    -(Λ 0 : ℤ) - 2 * (∑ i ∈ Finset.Ico 1 (-n).toNat, (Λ (-(i : ℤ)) : ℤ)) - (Λ n : ℤ)
@[simp] theorem stackCenter_zero (Λ : ℤ → ℕ+) : stackCenter Λ 0 = 0 := by simp [stackCenter]
theorem stackCenter_pos (Λ : ℤ → ℕ+) {n : ℤ} (hn : 1 ≤ n) :
    stackCenter Λ n =
      (Λ 0 : ℤ) + 2 * (∑ i ∈ Finset.Ico 1 n.toNat, (Λ (i : ℤ) : ℤ)) + (Λ n : ℤ) := by
  simp [stackCenter, show n ≠ 0 by omega, show 0 < n by omega]
theorem stackCenter_neg (Λ : ℤ → ℕ+) {n : ℤ} (hn : n ≤ -1) :
    stackCenter Λ n =
      -(Λ 0 : ℤ) - 2 * (∑ i ∈ Finset.Ico 1 (-n).toNat, (Λ (-(i : ℤ)) : ℤ)) - (Λ n : ℤ) := by
  simp [stackCenter, show n ≠ 0 by omega, show ¬ 0 < n by omega]
theorem stackCenter_add_one (Λ : ℤ → ℕ+) (k : ℤ) :
    stackCenter Λ (k + 1) = stackCenter Λ k + (Λ k : ℤ) + (Λ (k + 1) : ℤ) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rcases eq_or_lt_of_le (show k ≤ -1 by omega) with rfl | hk2
    · rw [show (-1 : ℤ) + 1 = 0 by rfl, stackCenter_zero, stackCenter_neg Λ le_rfl]; simp
    · rw [stackCenter_neg Λ (by omega), stackCenter_neg Λ (by omega)]
      have hto : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
      rw [hto, Finset.sum_Ico_succ_top (by omega : 1 ≤ (-(k + 1)).toNat),
        show -((-(k + 1)).toNat : ℤ) = k + 1 by omega]; ring
  · rw [zero_add, stackCenter_zero, stackCenter_pos Λ le_rfl]; simp
  · rw [stackCenter_pos Λ (by omega), stackCenter_pos Λ (by omega)]
    rw [show (k + 1).toNat = k.toNat + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ k.toNat), show (k.toNat : ℤ) = k by omega]; ring
theorem strictMono_stackCenter (Λ : ℤ → ℕ+) : StrictMono (stackCenter Λ) := by
  refine strictMono_int_of_lt_succ fun k ↦ ?_; rw [stackCenter_add_one]
  have hk : (1 : ℤ) ≤ (Λ k : ℤ) := by exact_mod_cast (Λ k).pos
  have hk1 : (1 : ℤ) ≤ (Λ (k + 1) : ℤ) := by exact_mod_cast (Λ (k + 1)).pos
  omega
theorem stackCenter_sub_ge (Λ : ℤ → ℕ+) {k m : ℤ} (hkm : k ≤ m) :
    2 * (m - k) ≤ stackCenter Λ m - stackCenter Λ k := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hkm)
  have hm : m = k + d := by omega
  subst hm; induction d with
  | zero => simp
  | succ d ih =>
    have hstep := stackCenter_add_one Λ (k + d)
    have h1 : (1 : ℤ) ≤ (Λ (k + d) : ℤ) := by exact_mod_cast (Λ (k + d)).pos
    have h2 : (1 : ℤ) ≤ (Λ (k + d + 1) : ℤ) := by exact_mod_cast (Λ (k + d + 1)).pos
    rw [show k + ((d + 1 : ℕ) : ℤ) = k + (d : ℤ) + 1 by omega]; omega
theorem stackCenter_sub_ge_of_lt (Λ : ℤ → ℕ+) {k m : ℤ} (hkm : k < m) :
    (Λ k : ℤ) + (Λ m : ℤ) + 2 * (m - k - 1) ≤ stackCenter Λ m - stackCenter Λ k := by
  have hk1 := stackCenter_add_one Λ k
  rcases eq_or_lt_of_le (show k + 1 ≤ m by omega) with rfl | hlt
  · omega
  · have hm1 := stackCenter_add_one Λ (m - 1); rw [show m - 1 + 1 = m by omega] at hm1
    have hmid := stackCenter_sub_ge Λ (show k + 1 ≤ m - 1 by omega)
    have hlak1 : (1 : ℤ) ≤ (Λ (k + 1) : ℤ) := by exact_mod_cast (Λ (k + 1)).pos
    have hlam1 : (1 : ℤ) ≤ (Λ (m - 1) : ℤ) := by exact_mod_cast (Λ (m - 1)).pos
    omega
/-- Box `B(Z(n), Λ n)` in the Stack model. -/
def stackBox (n : ℤ) : Set (V × ℤ) := box G o (stackCenter Λ n) (Λ n : ℝ)
theorem stackBox_def (n : ℤ) : stackBox G o Λ n = box G o (stackCenter Λ n) (Λ n : ℝ) := rfl
@[simp, grind =] theorem mem_stackBox {n : ℤ} {v : V} {z : ℤ} :
    (v, z) ∈ stackBox G o Λ n ↔
      v ∈ G.metricBall o (Λ n : ℕ) ∧
        stackCenter Λ n - (Λ n : ℤ) ≤ z ∧ z ≤ stackCenter Λ n + (Λ n : ℤ) := by
  rw [stackBox_def, show (Λ n : ℝ) = ((Λ n : ℕ) : ℝ) by norm_cast, mem_box_natCast]
/-- Reinforced region `⋃ n, B(Z(n), Λ n)` in the Stack model. -/
def stackRegion : Set (V × ℤ) := ⋃ n : ℤ, stackBox G o Λ n
theorem stackRegion_def : stackRegion G o Λ = ⋃ n : ℤ, stackBox G o Λ n := rfl
@[simp, grind =] theorem mem_stackRegion {u : V × ℤ} :
    u ∈ stackRegion G o Λ ↔ ∃ n : ℤ, u ∈ stackBox G o Λ n := Set.mem_iUnion
/-- Upper stack region `R_k^+ = ⋃ n > k, B_n`. -/
def stackUpperRegion (k : ℤ) : Set (V × ℤ) := ⋃ n ∈ Set.Ioi k, stackBox G o Λ n
theorem stackUpperRegion_def (k : ℤ) :
    stackUpperRegion G o Λ k = ⋃ n ∈ Set.Ioi k, stackBox G o Λ n := rfl
@[simp, grind =] theorem mem_stackUpperRegion {k : ℤ} {u : V × ℤ} :
    u ∈ stackUpperRegion G o Λ k ↔ ∃ n : ℤ, k < n ∧ u ∈ stackBox G o Λ n := by
  simp [stackUpperRegion]
/-- Lower stack region `R_k^- = ⋃ n < k, B_n`. -/
def stackLowerRegion (k : ℤ) : Set (V × ℤ) := ⋃ n ∈ Set.Iio k, stackBox G o Λ n
theorem stackLowerRegion_def (k : ℤ) :
    stackLowerRegion G o Λ k = ⋃ n ∈ Set.Iio k, stackBox G o Λ n := rfl
@[simp, grind =] theorem mem_stackLowerRegion {k : ℤ} {u : V × ℤ} :
    u ∈ stackLowerRegion G o Λ k ↔ ∃ n : ℤ, n < k ∧ u ∈ stackBox G o Λ n := by
  simp [stackLowerRegion]
/-- Partition identity `R = R_k^+ ∪ B_k ∪ R_k^-` in the Stack model. -/
theorem stackRegion_eq_union (k : ℤ) :
    stackRegion G o Λ = stackUpperRegion G o Λ k ∪ stackBox G o Λ k ∪ stackLowerRegion G o Λ k := by
  ext u; simp only [mem_stackRegion, Set.mem_union, mem_stackUpperRegion, mem_stackLowerRegion]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, ?_⟩
  · rcases lt_trichotomy n k with hlt | rfl | hgt
    exacts [Or.inr ⟨n, hlt, hn⟩, Or.inl (Or.inr hn), Or.inl (Or.inl ⟨n, hgt, hn⟩)]
  · rintro ((⟨n, _, hn⟩ | hk) | ⟨n, _, hn⟩); exacts [⟨n, hn⟩, ⟨k, hk⟩, ⟨n, hn⟩]
private lemma stackUpper_lower_z_gap {k : ℤ} {v₁ v₂ : V} {z₁ z₂ : ℤ}
    (hu : (v₁, z₁) ∈ stackUpperRegion G o Λ k) (hw : (v₂, z₂) ∈ stackLowerRegion G o Λ k) :
    z₂ + 2 ≤ z₁ := by
  rw [mem_stackUpperRegion] at hu; rw [mem_stackLowerRegion] at hw
  obtain ⟨m, hkm, hm⟩ := hu; obtain ⟨n, hnk, hn⟩ := hw; rw [mem_stackBox] at hm hn
  have h1 := stackCenter_sub_ge_of_lt Λ hkm; have h2 := stackCenter_sub_ge_of_lt Λ hnk
  have hlak : (1 : ℤ) ≤ (Λ k : ℤ) := by exact_mod_cast (Λ k).pos
  omega
/-- `stackUpperRegion G o Λ k` and `stackLowerRegion G o Λ k` are disjoint. -/
theorem disjoint_stackUpperRegion_stackLowerRegion (k : ℤ) :
    Disjoint (stackUpperRegion G o Λ k) (stackLowerRegion G o Λ k) := by
  rw [Set.disjoint_left]; rintro ⟨v, z⟩ hu hw
  have := stackUpper_lower_z_gap G o Λ hu hw; omega
/-- No edge of `G □ SimpleGraph.hasse ℤ` connects `stackUpperRegion G o Λ k` to
`stackLowerRegion G o Λ k`. -/
theorem not_adj_stackUpperRegion_stackLowerRegion (k : ℤ) :
    ∀ u ∈ stackUpperRegion G o Λ k, ∀ w ∈ stackLowerRegion G o Λ k, ¬ (G □ hasse ℤ).Adj u w := by
  rintro ⟨v₁, z₁⟩ hu ⟨v₂, z₂⟩ hw hadj
  have := stackUpper_lower_z_gap G o Λ hu hw
  rw [boxProd_adj, adj_hasse_int_iff] at hadj; omega
end ModelRegions
end Papers.arxiv_2406_08614
