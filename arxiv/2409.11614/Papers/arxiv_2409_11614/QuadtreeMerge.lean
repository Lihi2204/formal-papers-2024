module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo A. Akitaya, Ahmad Biniaz, Erik D.
   Demaine, Linda Kleist, Frederick Stock, Csaba D. Tóth, "Minimum Plane Bichromatic Spanning
   Trees", arXiv:2409.11614, https://arxiv.org/abs/2409.11614. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11614.Defs

import Mathlib.Analysis.Convex.Combination
import PaperLib.Geometry.Euclidean.AnnulusTrilateration
import Papers.arxiv_2409_11614.Existence
import Papers.arxiv_2409_11614.Visibility

/-!
# Normalization, Grid Surrogate Weights, and Axis-Separated Quadtree Merges

Supporting infrastructure for Section 2.2 (`\label{algorithm-section}`, `main.tex:245-298`) and
Section 2.3 (`\label{ssec:analysis}`, `main.tex:305-373`) of Akitaya, Biniaz, Demaine, Kleist,
Stock, and Tóth, *Minimum Plane Bichromatic Spanning Trees* (`arXiv:2409.11614`).

## Main definitions

* `IsNormalizedPos`: point set contained in $[1, 2]^2$ with diameter at least $1$
  (`main.tex:246`).
* `hitsGrid1D`, `intersectsLevelGrid`, `edgeIntersectsLevelGrid`: intersection of an edge with
  level-$i$ quadtree grid lines (`main.tex:312-317`).
* `optPrimeLevel`, `optPrime`: surrogate weight measures $\mathrm{OPT}'_i$ and $\mathrm{OPT}'$
  (`main.tex:319`).

## Main results

* `exists_normalizePoints`: affine normalization of any general-position planar point set of size
  $n \ge 2$ (`main.tex:246`).
* `exists_axisSeparated_merge`: unified merge lemma implementing Cases (1)–(3) (`main.tex:291-295`)
  for two axis-separated subsets of points.
-/

public section

open SimpleGraph Set
open scoped Convex

namespace Papers.arxiv_2409_11614

/-! ### Affine Normalization to $[1, 2]^2$ -/

section Normalization

variable {V : Type*}

/-- A point configuration is normalized if every point lies in $[1, 2]^2$ and at least one pair
of points is at Euclidean distance at least $1$ (`main.tex:246`). -/
def IsNormalizedPos (pos : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ v : V, pos v 0 ∈ Set.Icc (1 : ℝ) 2 ∧ pos v 1 ∈ Set.Icc (1 : ℝ) 2) ∧
    ∃ u v : V, (1 : ℝ) ≤ dist (pos u) (pos v)

/-- Characterization of `IsNormalizedPos`. -/
theorem isNormalizedPos_iff {pos : V → EuclideanSpace ℝ (Fin 2)} :
    IsNormalizedPos pos ↔
      (∀ v : V, pos v 0 ∈ Set.Icc (1 : ℝ) 2 ∧ pos v 1 ∈ Set.Icc (1 : ℝ) 2) ∧
        ∃ u v : V, (1 : ℝ) ≤ dist (pos u) (pos v) :=
  Iff.rfl

/-- Planar general position is invariant under nondegenerate scaling and translation. -/
theorem inGeneralPosition_add_smul_iff (pos : V → EuclideanSpace ℝ (Fin 2))
    (v₀ : EuclideanSpace ℝ (Fin 2)) {a : ℝ} (ha : a ≠ 0) :
    EuclideanSpace.InGeneralPosition (fun v ↦ v₀ + a • pos v) ↔
      EuclideanSpace.InGeneralPosition pos := by
  have hinj_aff : Function.Injective (fun z : EuclideanSpace ℝ (Fin 2) ↦ v₀ + a • z) :=
    fun _ _ h ↦ smul_right_injective _ ha (add_left_cancel h)
  have hcol_iff : ∀ x y z : EuclideanSpace ℝ (Fin 2),
      Collinear ℝ ({v₀ + a • x, v₀ + a • y, v₀ + a • z} : Set _) ↔
        Collinear ℝ ({x, y, z} : Set _) := by
    intro x y z
    rw [← not_iff_not, ← EuclideanGeometry.planarCross_ne_zero_iff_not_collinear,
      ← EuclideanGeometry.planarCross_ne_zero_iff_not_collinear]
    have hsub₁ : (v₀ + a • y) - (v₀ + a • x) = a • (y - x) := by module
    have hsub₂ : (v₀ + a • z) - (v₀ + a • x) = a • (z - x) := by module
    rw [hsub₁, hsub₂, EuclideanGeometry.planarCross_smul_left,
      EuclideanGeometry.planarCross_smul_right]
    simp [ha]
  rw [inGeneralPosition_fin2_iff, inGeneralPosition_fin2_iff]
  constructor
  · rintro ⟨hinj, hnc⟩
    exact ⟨fun u v h ↦ hinj (by simp [h]),
      fun x y z hxy hxz hyz hcol ↦ hnc x y z hxy hxz hyz ((hcol_iff _ _ _).mpr hcol)⟩
  · rintro ⟨hinj, hnc⟩
    exact ⟨fun u v h ↦ hinj (hinj_aff h),
      fun x y z hxy hxz hyz hcol ↦ hnc x y z hxy hxz hyz ((hcol_iff _ _ _).mp hcol)⟩

/-- Every connected graph on a normalized point set has total weight at least $1$
(`main.tex:246`). -/
theorem one_le_graphWeight_of_isNormalizedPos [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {T : SimpleGraph V}
    (hnorm : IsNormalizedPos pos) (hconn : T.Connected) :
    (1 : ℝ) ≤ graphWeight pos T := by
  obtain ⟨u, v, huv⟩ := hnorm.2
  exact huv.trans (dist_le_graphWeight_of_connected pos hconn u v)

/-- Any finite general-position planar point set of cardinality $n \ge 2$ can be translated and
positively scaled so that it lies in $[1, 2]^2$ and has diameter at least $1$ (`main.tex:246`). -/
theorem exists_normalizePoints [Fintype V] {pos : V → EuclideanSpace ℝ (Fin 2)}
    (hn : 2 ≤ Fintype.card V) (hp : EuclideanSpace.InGeneralPosition pos) :
    ∃ (v₀ : EuclideanSpace ℝ (Fin 2)) (a : ℝ),
      0 < a ∧ IsNormalizedPos (fun v ↦ v₀ + a • pos v) := by
  have hne : (Finset.univ : Finset V).Nonempty := by
    obtain ⟨u, _, _⟩ := Fintype.one_lt_card_iff.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hn)
    exact ⟨u, Finset.mem_univ u⟩
  obtain ⟨u_xmin, _, hu_xmin⟩ := Finset.univ.exists_min_image (fun v ↦ pos v 0) hne
  obtain ⟨u_xmax, _, hu_xmax⟩ := Finset.univ.exists_max_image (fun v ↦ pos v 0) hne
  obtain ⟨u_ymin, _, hu_ymin⟩ := Finset.univ.exists_min_image (fun v ↦ pos v 1) hne
  obtain ⟨u_ymax, _, hu_ymax⟩ := Finset.univ.exists_max_image (fun v ↦ pos v 1) hne
  let xmin := pos u_xmin 0
  let xmax := pos u_xmax 0
  let ymin := pos u_ymin 1
  let ymax := pos u_ymax 1
  let side := max (xmax - xmin) (ymax - ymin)
  have hside_pos : 0 < side := by
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hn)
    have hpos_ne : pos u ≠ pos v := (inGeneralPosition_injective hp).ne huv
    by_cases hx : pos u 0 = pos v 0
    · have hy : pos u 1 ≠ pos v 1 := by
        intro hy; apply hpos_ne; ext i; fin_cases i
        · exact hx
        · exact hy
      have hymin_le : ymin ≤ min (pos u 1) (pos v 1) :=
        le_min (hu_ymin u (Finset.mem_univ u)) (hu_ymin v (Finset.mem_univ v))
      have hymax_ge : max (pos u 1) (pos v 1) ≤ ymax :=
        max_le (hu_ymax u (Finset.mem_univ u)) (hu_ymax v (Finset.mem_univ v))
      have hlt : min (pos u 1) (pos v 1) < max (pos u 1) (pos v 1) := by
        rcases lt_or_gt_of_ne hy with h | h
        · rw [min_eq_left h.le, max_eq_right h.le]; exact h
        · rw [min_eq_right h.le, max_eq_left h.le]; exact h
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · have hxmin_le : xmin ≤ min (pos u 0) (pos v 0) :=
        le_min (hu_xmin u (Finset.mem_univ u)) (hu_xmin v (Finset.mem_univ v))
      have hxmax_ge : max (pos u 0) (pos v 0) ≤ xmax :=
        max_le (hu_xmax u (Finset.mem_univ u)) (hu_xmax v (Finset.mem_univ v))
      have hlt : min (pos u 0) (pos v 0) < max (pos u 0) (pos v 0) := by
        rcases lt_or_gt_of_ne hx with h | h
        · rw [min_eq_left h.le, max_eq_right h.le]; exact h
        · rw [min_eq_right h.le, max_eq_left h.le]; exact h
      exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let a : ℝ := 1 / side
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - xmin / side, 1 - ymin / side]
  have ha_pos : 0 < a := one_div_pos.mpr hside_pos
  refine ⟨v₀, a, ha_pos, ?_, ?_⟩
  · intro v
    have hx_lo : xmin ≤ pos v 0 := hu_xmin v (Finset.mem_univ v)
    have hx_hi : pos v 0 ≤ xmax := hu_xmax v (Finset.mem_univ v)
    have hy_lo : ymin ≤ pos v 1 := hu_ymin v (Finset.mem_univ v)
    have hy_hi : pos v 1 ≤ ymax := hu_ymax v (Finset.mem_univ v)
    have hx_eq : (v₀ + a • pos v) 0 = 1 + (pos v 0 - xmin) / side := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₀, a, Matrix.cons_val_zero]; ring
    have hy_eq : (v₀ + a • pos v) 1 = 1 + (pos v 1 - ymin) / side := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₀, a,
        Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    have hx_le : (pos v 0 - xmin) / side ≤ 1 :=
      (div_le_one hside_pos).mpr (by have : xmax - xmin ≤ side := le_max_left _ _; linarith)
    have hy_le : (pos v 1 - ymin) / side ≤ 1 :=
      (div_le_one hside_pos).mpr (by have : ymax - ymin ≤ side := le_max_right _ _; linarith)
    have hx_nn : 0 ≤ (pos v 0 - xmin) / side := div_nonneg (by linarith) hside_pos.le
    have hy_nn : 0 ≤ (pos v 1 - ymin) / side := div_nonneg (by linarith) hside_pos.le
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have habs_le_dist : ∀ (p q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
        |p i - q i| ≤ dist p q := by
      intro p q i
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      refine Real.le_sqrt_of_sq_le ?_
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Real.dist_eq, sq_abs]
        linarith [sq_nonneg (p 1 - q 1)]
      · simp only [Fin.mk_one, Fin.isValue, Real.dist_eq, sq_abs]
        linarith [sq_nonneg (p 0 - q 0)]
    rcases le_total (ymax - ymin) (xmax - xmin) with hle | hle
    · have hside_eq : side = xmax - xmin := max_eq_left hle
      refine ⟨u_xmin, u_xmax, ?_⟩
      have hcoord : |(v₀ + a • pos u_xmin) 0 - (v₀ + a • pos u_xmax) 0| = 1 := by
        have hdiff : (v₀ + a • pos u_xmin) 0 - (v₀ + a • pos u_xmax) 0 =
            -(xmax - xmin) / side := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₀, a, xmin, xmax,
            Matrix.cons_val_zero]; ring
        rw [hdiff, hside_eq, neg_div, div_self (hside_eq ▸ hside_pos.ne'), abs_neg, abs_one]
      linarith [habs_le_dist (v₀ + a • pos u_xmin) (v₀ + a • pos u_xmax) 0]
    · have hside_eq : side = ymax - ymin := max_eq_right hle
      refine ⟨u_ymin, u_ymax, ?_⟩
      have hcoord : |(v₀ + a • pos u_ymin) 1 - (v₀ + a • pos u_ymax) 1| = 1 := by
        have hdiff : (v₀ + a • pos u_ymin) 1 - (v₀ + a • pos u_ymax) 1 =
            -(ymax - ymin) / side := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₀, a, ymin, ymax,
            Matrix.cons_val_one, Matrix.cons_val_zero]; ring
        rw [hdiff, hside_eq, neg_div, div_self (hside_eq ▸ hside_pos.ne'), abs_neg, abs_one]
      linarith [habs_le_dist (v₀ + a • pos u_ymin) (v₀ + a • pos u_ymax) 1]

end Normalization

/-! ### Grid Lines and Surrogate Measures $\mathrm{OPT}'_i$ and $\mathrm{OPT}'$ -/

section GridAndOptPrime

variable {V : Type*}

/-- One-dimensional grid-line hit predicate at quadtree level `i`: the closed interval between `a`
and `b` contains a point $s + j / 2^i$ for some integer $j$. -/
def hitsGrid1D (i : ℕ) (s a b : ℝ) : Prop :=
  ∃ j : ℤ, s + (j : ℝ) / (2 : ℝ) ^ i ∈ Set.Icc (min a b) (max a b)

/-- Characterization of `hitsGrid1D`. -/
theorem hitsGrid1D_iff {i : ℕ} {s a b : ℝ} :
    hitsGrid1D i s a b ↔ ∃ j : ℤ, s + (j : ℝ) / (2 : ℝ) ^ i ∈ Set.Icc (min a b) (max a b) :=
  Iff.rfl

/-- Symmetry of `hitsGrid1D` in its endpoints. -/
theorem hitsGrid1D_comm {i : ℕ} {s a b : ℝ} : hitsGrid1D i s a b ↔ hitsGrid1D i s b a := by
  simp only [hitsGrid1D_iff, min_comm, max_comm]

/-- Indicator predicate $X_i(e) = 1$ (`main.tex:314-317`): the segment `pq` intersects a vertical
or horizontal level-$i$ quadtree grid line under shift `shift`. -/
def intersectsLevelGrid (i : ℕ) (shift : ℝ × ℝ) (p q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  hitsGrid1D i shift.1 (p 0) (q 0) ∨ hitsGrid1D i shift.2 (p 1) (q 1)

/-- Characterization of `intersectsLevelGrid`. -/
theorem intersectsLevelGrid_iff {i : ℕ} {shift : ℝ × ℝ} {p q : EuclideanSpace ℝ (Fin 2)} :
    intersectsLevelGrid i shift p q ↔
      hitsGrid1D i shift.1 (p 0) (q 0) ∨ hitsGrid1D i shift.2 (p 1) (q 1) :=
  Iff.rfl

/-- Symmetry of `intersectsLevelGrid` in its endpoints. -/
theorem intersectsLevelGrid_symm {i : ℕ} {shift : ℝ × ℝ} {p q : EuclideanSpace ℝ (Fin 2)} :
    intersectsLevelGrid i shift p q ↔ intersectsLevelGrid i shift q p := by
  simp only [intersectsLevelGrid_iff, hitsGrid1D_comm]

/-- Edge-level version of `intersectsLevelGrid` lifted to unordered pairs `Sym2 V`. -/
def edgeIntersectsLevelGrid (pos : V → EuclideanSpace ℝ (Fin 2)) (i : ℕ)
    (shift : ℝ × ℝ) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v ↦ intersectsLevelGrid i shift (pos u) (pos v),
    fun _ _ ↦ propext intersectsLevelGrid_symm⟩

/-- Evaluation of `edgeIntersectsLevelGrid` on an unordered pair `s(u, v)`. -/
@[simp]
theorem edgeIntersectsLevelGrid_mk (pos : V → EuclideanSpace ℝ (Fin 2)) (i : ℕ)
    (shift : ℝ × ℝ) (u v : V) :
    edgeIntersectsLevelGrid pos i shift s(u, v) ↔
      intersectsLevelGrid i shift (pos u) (pos v) :=
  Iff.rfl

/-- Level-$i$ surrogate weight $\mathrm{OPT}'_i = \sum_{e \in E(T)} 2^{-i} X_i(e)$
(`main.tex:319`). -/
noncomputable def optPrimeLevel [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (T : SimpleGraph V) (i : ℕ) (shift : ℝ × ℝ) : ℝ := by
  classical
  exact ∑ e ∈ T.edgeFinset,
    if edgeIntersectsLevelGrid pos i shift e then (1 : ℝ) / (2 : ℝ) ^ i else 0

/-- Evaluation of `optPrimeLevel` with an explicit decidability instance. -/
theorem optPrimeLevel_eq [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (T : SimpleGraph V) [DecidableRel T.Adj] (i : ℕ) (shift : ℝ × ℝ) :
    optPrimeLevel pos T i shift =
      ∑ e ∈ T.edgeFinset,
        (by classical exact
          if edgeIntersectsLevelGrid pos i shift e then (1 : ℝ) / (2 : ℝ) ^ i else 0) := by
  classical
  unfold optPrimeLevel
  refine Finset.sum_congr ?_ (fun _ _ ↦ by split_ifs <;> rfl)
  ext e; simp

/-- `optPrimeLevel` is nonnegative. -/
theorem optPrimeLevel_nonneg [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (T : SimpleGraph V) (i : ℕ) (shift : ℝ × ℝ) :
    0 ≤ optPrimeLevel pos T i shift := by
  classical
  unfold optPrimeLevel
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- Total surrogate weight $\mathrm{OPT}' = \sum_{i = 0}^{k} \mathrm{OPT}'_i$ (`main.tex:319`). -/
noncomputable def optPrime [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (T : SimpleGraph V) (k : ℕ) (shift : ℝ × ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), optPrimeLevel pos T i shift

/-- Characterization of `optPrime`. -/
theorem optPrime_eq [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (T : SimpleGraph V) (k : ℕ) (shift : ℝ × ℝ) :
    optPrime pos T k shift = ∑ i ∈ Finset.range (k + 1), optPrimeLevel pos T i shift := by
  rfl

/-- `optPrime` is nonnegative. -/
theorem optPrime_nonneg [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (T : SimpleGraph V) (k : ℕ) (shift : ℝ × ℝ) :
    0 ≤ optPrime pos T k shift :=
  Finset.sum_nonneg fun i _ ↦ optPrimeLevel_nonneg pos T i shift

end GridAndOptPrime

/-! ### Subgraph Helpers and Axis-Separated Merge Cases (1)–(3) -/

section AxisMerge

/-- Every acyclic graph on a nonempty finite type has at most `card W - 1` edges. -/
theorem card_edgeFinset_add_one_le_of_isAcyclic {W : Type*} [Fintype W] [Nonempty W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    G.edgeFinset.card + 1 ≤ Fintype.card W := by
  classical
  let ecard : SimpleGraph W → ℕ := fun H ↦ H.edgeFinset.card
  let S : Finset (SimpleGraph W) := Finset.univ.filter fun H ↦ G ≤ H ∧ H.IsAcyclic
  have hG_mem : G ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hG⟩
  obtain ⟨T, hTm, hTmax⟩ := S.exists_max_image ecard ⟨G, hG_mem⟩
  obtain ⟨hGT, hT_acyc⟩ := (Finset.mem_filter.mp hTm).2
  have hT_conn : T.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_contra hnr
    let T' := T ⊔ SimpleGraph.edge u v
    have hT'_acyc : T'.IsAcyclic := hT_acyc.sup_edge_of_not_reachable hnr
    have hT'_mem : T' ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGT.trans le_sup_left, hT'_acyc⟩
    have huv : u ≠ v := fun h ↦ hnr (h ▸ SimpleGraph.Reachable.refl u)
    have hlt : ecard T < ecard T' := by
      dsimp only [ecard]
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro e he
        simp only [SimpleGraph.mem_edgeFinset] at he ⊢
        exact SimpleGraph.edgeSet_mono le_sup_left he
      · intro heq
        have hmemT : s(u, v) ∈ T.edgeSet := by
          have h := congrArg (fun s ↦ s(u, v) ∈ s) heq
          simp only [SimpleGraph.mem_edgeFinset] at h
          exact h.mpr (Or.inr ⟨rfl, huv⟩)
        exact hnr hmemT.reachable
    have hle : ecard T' ≤ ecard T := hTmax T' hT'_mem
    omega
  have hT_tree : T.IsTree := ⟨hT_conn, hT_acyc⟩
  have hle_card : G.edgeFinset.card ≤ T.edgeFinset.card := by
    apply Finset.card_le_card
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hGT he
  have hT_card := hT_tree.card_edgeFinset
  omega

/-- Lift a graph on a subset `A : Finset V` back to `SimpleGraph V` with edges supported on `A`. -/
def liftSubgraph {V : Type*} {A : Finset V} (H : SimpleGraph A) : SimpleGraph V where
  Adj u v := ∃ (hu : u ∈ A) (hv : v ∈ A), H.Adj ⟨u, hu⟩ ⟨v, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hu, _, h⟩ ↦ H.loopless.irrefl ⟨_, hu⟩ h⟩

/-- Characterization of adjacency in `liftSubgraph`. -/
theorem liftSubgraph_adj {V : Type*} {A : Finset V} {H : SimpleGraph A} {u v : V} :
    (liftSubgraph H).Adj u v ↔ ∃ (hu : u ∈ A) (hv : v ∈ A), H.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
  Iff.rfl

/-- Inducing a lifted subgraph back onto its support recovers the original graph. -/
theorem induce_liftSubgraph {V : Type*} {A : Finset V} (H : SimpleGraph A) :
    (liftSubgraph H).induce (A : Set V) = H := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [SimpleGraph.induce_adj, liftSubgraph]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hu, hv, h⟩⟩

/-- Restriction of a general-position point configuration to a finite subset stays in general
position. -/
theorem inGeneralPosition_subtype {V : Type*} {pos : V → EuclideanSpace ℝ (Fin 2)}
    (hp : EuclideanSpace.InGeneralPosition pos) (S : Finset V) :
    EuclideanSpace.InGeneralPosition (fun u : S ↦ pos u.1) := by
  rw [inGeneralPosition_fin2_iff] at hp ⊢
  exact ⟨fun u v h ↦ Subtype.ext (hp.1 h),
    fun a b c hab hac hbc ↦ hp.2 a.1 b.1 c.1
      (fun h ↦ hab (Subtype.ext h)) (fun h ↦ hac (Subtype.ext h)) (fun h ↦ hbc (Subtype.ext h))⟩

private lemma inGeneralPosition_option_subtype {V : Type*} {pos : V → EuclideanSpace ℝ (Fin 2)}
    (hp : EuclideanSpace.InGeneralPosition pos) {S : Finset V} {q : V} (hq : q ∉ S) :
    EuclideanSpace.InGeneralPosition (Option.elim' (pos q) (fun u : S ↦ pos u.1)) := by
  rw [inGeneralPosition_option_iff]
  refine ⟨inGeneralPosition_subtype hp S, ?_, ?_⟩
  · intro u heq
    exact hq ((inGeneralPosition_injective hp heq) ▸ u.2)
  · intro u v huv
    have hqu : q ≠ u.1 := fun h ↦ hq (h ▸ u.2)
    have hqv : q ≠ v.1 := fun h ↦ hq (h ▸ v.2)
    have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    exact inGeneralPosition_not_collinear hp hqu hqv huv'

private lemma walk_edges_map_val {V : Type*} {S : Finset V} {G : SimpleGraph S}
    {u v : S} (q : G.Walk u v) :
    q.edges.map (Sym2.map Subtype.val) =
      (q.support.map Subtype.val).zipWith (fun x y ↦ s(x, y))
        (q.support.map Subtype.val).tail := by
  induction q with
  | nil => rfl
  | @cons r s _ _ rest ih =>
    cases rest with
    | nil => rfl
    | cons _ _ => simpa using congrArg (s(r.1, s.1) :: ·) ih

private lemma no_cycle_on_side {V : Type*} [DecidableEq V] {A B : Finset V} (hdisj : Disjoint A B)
    {GA GB : SimpleGraph V}
    (hsuppA : ∀ u v, GA.Adj u v → u ∈ A ∧ v ∈ A)
    (hsuppB : ∀ u v, GB.Adj u v → u ∈ B ∧ v ∈ B)
    (hacycA : (GA.induce (A : Set V)).IsAcyclic)
    {x : ↥(A ∪ B)} (hxA : x.1 ∈ A)
    (c : ((GA ⊔ GB).induce ((A ∪ B : Finset V) : Set V)).Walk x x) (hc : c.IsCycle) : False := by
  let U : Finset V := A ∪ B
  let G₀ : SimpleGraph U := (GA ⊔ GB).induce (U : Set V)
  have hlift : ∀ {u v : U} (w : G₀.Walk u v) (hu : u.1 ∈ A) (hv : v.1 ∈ A),
      ∃ p : (GA.induce (A : Set V)).Walk ⟨u.1, hu⟩ ⟨v.1, hv⟩,
        p.support.map Subtype.val = w.support.map Subtype.val ∧
        p.length = w.length := by
    intro u v w hu hv
    induction w with
    | nil => exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
    | @cons r s _ hrs _ ih =>
      have hrs' : GA.Adj r.1 s.1 ∨ GB.Adj r.1 s.1 := hrs
      rcases hrs' with hA | hB
      · have hsA : s.1 ∈ A := (hsuppA r.1 s.1 hA).2
        obtain ⟨p, hsup, hlen⟩ := ih hsA hv
        have hA' : (GA.induce (A : Set V)).Adj ⟨r.1, hu⟩ ⟨s.1, hsA⟩ := hA
        exact ⟨SimpleGraph.Walk.cons hA' p, by
          simp only [SimpleGraph.Walk.support_cons, List.map_cons]
          exact congrArg (r.1 :: ·) hsup,
          by simp only [SimpleGraph.Walk.length_cons, hlen]⟩
      · exact (Finset.disjoint_left.mp hdisj hu (hsuppB r.1 s.1 hB).1).elim
  obtain ⟨p, hsup, hlen⟩ := hlift c hxA hxA
  have hp_cyc : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def]
      have hmap : p.edges.map (Sym2.map Subtype.val) = c.edges.map (Sym2.map Subtype.val) := by
        rw [walk_edges_map_val, walk_edges_map_val]
        exact congrArg (fun l : List V ↦ l.zipWith (fun x y ↦ s(x, y)) l.tail) hsup
      have hnd : (c.edges.map (Sym2.map Subtype.val)).Nodup :=
        hc.isTrail.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
      rw [← hmap] at hnd
      exact List.Nodup.of_map _ hnd
    · intro hnil
      subst hnil
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons _ _ => simp at hlen
    · have hnd : (c.support.tail.map Subtype.val).Nodup :=
        hc.support_nodup.map Subtype.val_injective
      have htail : p.support.tail.map Subtype.val = c.support.tail.map Subtype.val := by
        rw [List.map_tail, List.map_tail]
        exact congrArg List.tail hsup
      rw [← htail] at hnd
      exact List.Nodup.of_map _ hnd
  exact hacycA p hp_cyc

private lemma isTree_disjoint_union_bridge {V : Type*} [DecidableEq V] {A B : Finset V}
    (hdisj : Disjoint A B) {GA GB : SimpleGraph V}
    (hsuppA : ∀ u v, GA.Adj u v → u ∈ A ∧ v ∈ A)
    (hsuppB : ∀ u v, GB.Adj u v → u ∈ B ∧ v ∈ B)
    (hTA : (GA.induce (A : Set V)).IsTree) (hTB : (GB.induce (B : Set V)).IsTree)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    (((GA ⊔ GB) ⊔ SimpleGraph.edge a b).induce ((A ∪ B : Finset V) : Set V)).IsTree := by
  let U : Finset V := A ∪ B
  let G₀ : SimpleGraph U := (GA ⊔ GB).induce (U : Set V)
  let aU : U := ⟨a, Finset.mem_union_left B ha⟩
  let bU : U := ⟨b, Finset.mem_union_right A hb⟩
  have hab_ne : a ≠ b := fun heq ↦ Finset.disjoint_left.mp hdisj ha (heq ▸ hb)
  have hG_eq : (((GA ⊔ GB) ⊔ SimpleGraph.edge a b).induce (U : Set V)) =
      G₀ ⊔ SimpleGraph.edge aU bU := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj, G₀, aU, bU,
      ne_eq, Subtype.mk.injEq]
  rw [hG_eq]
  have hno_cross : ¬ G₀.Reachable aU bU := by
    rintro ⟨w⟩
    have haux : ∀ {x y : U}, G₀.Walk x y → x.1 ∈ A → y.1 ∈ A := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons u v _ huv _ ih =>
        intro huA
        rcases huv with hA | hB
        · exact ih (hsuppA u.1 v.1 hA).2
        · exact (Finset.disjoint_left.mp hdisj huA (hsuppB u.1 v.1 hB).1).elim
    exact Finset.disjoint_left.mp hdisj (haux w ha) hb
  have hG0_acyc : G₀.IsAcyclic := by
    intro x c hc
    rcases Finset.mem_union.mp x.2 with hxA | hxB
    · exact no_cycle_on_side hdisj hsuppA hsuppB hTA.isAcyclic hxA c hc
    · let e : ↥(A ∪ B) ≃ ↥(B ∪ A) :=
        Equiv.subtypeEquivRight (fun _ ↦ by simp [Finset.mem_union, or_comm])
      let iso : G₀ ≃g (GB ⊔ GA).induce ((B ∪ A : Finset V) : Set V) :=
        { toEquiv := e
          map_rel_iff' := by
            intro u v
            simp only [G₀, SimpleGraph.induce_adj, SimpleGraph.sup_adj, e,
              Equiv.subtypeEquivRight_apply_coe, or_comm] }
      have hxB' : (e x).1 ∈ B := hxB
      exact no_cycle_on_side hdisj.symm hsuppB hsuppA hTB.isAcyclic hxB'
        (c.map iso.toHom) (hc.map iso.injective)
  have hreachA : ∀ x : U, x.1 ∈ A → (G₀ ⊔ SimpleGraph.edge aU bU).Reachable x aU := by
    intro x hxA
    obtain ⟨p⟩ := hTA.connected ⟨x.1, hxA⟩ ⟨a, ha⟩
    let f : GA.induce (A : Set V) →g G₀ ⊔ SimpleGraph.edge aU bU :=
      ⟨fun t ↦ ⟨t.1, Finset.mem_union_left B t.2⟩, fun h ↦ Or.inl (Or.inl h)⟩
    exact ⟨p.map f⟩
  have hreachB : ∀ y : U, y.1 ∈ B → (G₀ ⊔ SimpleGraph.edge aU bU).Reachable y bU := by
    intro y hyB
    obtain ⟨p⟩ := hTB.connected ⟨y.1, hyB⟩ ⟨b, hb⟩
    let f : GB.induce (B : Set V) →g G₀ ⊔ SimpleGraph.edge aU bU :=
      ⟨fun t ↦ ⟨t.1, Finset.mem_union_right A t.2⟩, fun h ↦ Or.inl (Or.inr h)⟩
    exact ⟨p.map f⟩
  have hbridge : (G₀ ⊔ SimpleGraph.edge aU bU).Reachable aU bU :=
    SimpleGraph.Adj.reachable (Or.inr ⟨rfl, fun h ↦ hab_ne (congrArg Subtype.val h)⟩)
  have hconn : (G₀ ⊔ SimpleGraph.edge aU bU).Connected := by
    have : Nonempty U := ⟨aU⟩
    refine ⟨fun x y ↦ ?_⟩
    rcases Finset.mem_union.mp x.2 with hxA | hxB <;>
      rcases Finset.mem_union.mp y.2 with hyA | hyB
    · exact (hreachA x hxA).trans (hreachA y hyA).symm
    · exact (hreachA x hxA).trans (hbridge.trans (hreachB y hyB).symm)
    · exact (hreachB x hxB).trans (hbridge.symm.trans (hreachA y hyA).symm)
    · exact (hreachB x hxB).trans (hreachB y hyB).symm
  exact ⟨hconn, hG0_acyc.sup_edge_of_not_reachable hno_cross⟩

private lemma not_mem_convexHull_of_lex {V : Type*} (pos : V → EuclideanSpace ℝ (Fin 2))
    (A : Finset V) (ax : Fin 2) (dir : ℝ) (q : V)
    (hlex : ∀ u ∈ A, dir * pos u ax < dir * pos q ax ∨
      (dir * pos u ax = dir * pos q ax ∧ pos u (1 - ax) < pos q (1 - ax))) :
    pos q ∉ convexHull ℝ (Set.range fun u : A ↦ pos u.1) := by
  classical
  intro hmem
  have hrange : (Set.range fun u : A ↦ pos u.1) = ((A.image pos : Finset _) : Set _) := by
    ext x; simp
  rw [hrange, Finset.mem_convexHull'] at hmem
  obtain ⟨w, hw0, hw1, hwsum⟩ := hmem
  have hax_le : ∀ x ∈ A.image pos, dir * x ax ≤ dir * pos q ax := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    rcases hlex u hu with h | ⟨h, _⟩ <;> linarith
  have hax_eq_sum : dir * pos q ax = ∑ x ∈ A.image pos, w x * (dir * x ax) := by
    have hcoord : pos q ax = ∑ x ∈ A.image pos, w x * x ax := by
      have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p ax) hwsum.symm
      simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using h
    rw [hcoord, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hax_eq_of_pos : ∀ x ∈ A.image pos, 0 < w x → dir * x ax = dir * pos q ax := by
    intro x hx hwx
    by_contra hne
    have hlt : dir * x ax < dir * pos q ax := lt_of_le_of_ne (hax_le x hx) hne
    have hsum_lt : ∑ y ∈ A.image pos, w y * (dir * y ax) <
        ∑ y ∈ A.image pos, w y * (dir * pos q ax) := by
      apply Finset.sum_lt_sum
      · intro y hy; exact mul_le_mul_of_nonneg_left (hax_le y hy) (hw0 y hy)
      · exact ⟨x, hx, mul_lt_mul_of_pos_left hlt hwx⟩
    rw [← Finset.sum_mul, hw1, one_mul] at hsum_lt
    linarith
  have hne_pos : ∃ x ∈ A.image pos, 0 < w x := by
    by_contra hall; push Not at hall
    have hzero : ∑ x ∈ A.image pos, w x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ le_antisymm (hall x hx) (hw0 x hx)
    linarith
  have hother_lt : ∀ x ∈ A.image pos, 0 < w x → x (1 - ax) < pos q (1 - ax) := by
    intro x hx hwx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have heq := hax_eq_of_pos (pos u) hx hwx
    rcases hlex u hu with hlt | ⟨_, hlt⟩
    · linarith
    · exact hlt
  have hother_sum : pos q (1 - ax) = ∑ x ∈ A.image pos, w x * x (1 - ax) := by
    have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p (1 - ax)) hwsum.symm
    simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using h
  have hstrict : ∑ x ∈ A.image pos, w x * x (1 - ax) <
      ∑ x ∈ A.image pos, w x * pos q (1 - ax) := by
    apply Finset.sum_lt_sum
    · intro x hx
      by_cases hwx : 0 < w x
      · exact mul_le_mul_of_nonneg_left (hother_lt x hx hwx).le hwx.le
      · have hwz : w x = 0 := le_antisymm (not_lt.mp hwx) (hw0 x hx)
        simp [hwz]
    · obtain ⟨x, hx, hwx⟩ := hne_pos
      exact ⟨x, hx, mul_lt_mul_of_pos_left (hother_lt x hx hwx) hwx⟩
  rw [← Finset.sum_mul, hw1, one_mul] at hstrict
  linarith

private lemma edgesCross_val_of_subtype {V : Type*} {S : Finset V}
    {pos : V → EuclideanSpace ℝ (Fin 2)} {u₁ v₁ u₂ v₂ : S}
    (hcr : EdgesCross (fun u : S ↦ pos u.1) s(u₁, v₁) s(u₂, v₂)) :
    EdgesCross pos s(u₁.1, v₁.1) s(u₂.1, v₂.1) := by
  obtain ⟨hne, p, hp₁, hp₂⟩ := edgesCross_iff.mp hcr
  rw [edgeOpenSegment_mk] at hp₁ hp₂
  refine edgesCross_iff.mpr ⟨?_, p, by rw [edgeOpenSegment_mk]; exact hp₁,
    by rw [edgeOpenSegment_mk]; exact hp₂⟩
  intro heq; apply hne
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Subtype.ext h1, Subtype.ext h2]
  · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]

private lemma edgesCross_subtype_of_val {V : Type*} {S : Finset V}
    {pos : V → EuclideanSpace ℝ (Fin 2)} {u₁ v₁ u₂ v₂ : S}
    (hcr : EdgesCross pos s(u₁.1, v₁.1) s(u₂.1, v₂.1)) :
    EdgesCross (fun u : S ↦ pos u.1) s(u₁, v₁) s(u₂, v₂) := by
  obtain ⟨hne, p, hp₁, hp₂⟩ := edgesCross_iff.mp hcr
  rw [edgeOpenSegment_mk] at hp₁ hp₂
  refine edgesCross_iff.mpr ⟨?_, p, by rw [edgeOpenSegment_mk]; exact hp₁,
    by rw [edgeOpenSegment_mk]; exact hp₂⟩
  intro heq; apply hne
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [congrArg Subtype.val h1, congrArg Subtype.val h2]
  · rw [congrArg Subtype.val h1, congrArg Subtype.val h2, Sym2.eq_swap]

private lemma isPlaneProperSpanningTree_congr_finset {V κ : Type*}
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ} {G : SimpleGraph V}
    {S₁ S₂ : Finset V} (h : S₁ = S₂)
    (hT : IsPlaneProperSpanningTree (fun u : S₁ ↦ pos u.1) (fun u : S₁ ↦ c u.1)
      (G.induce (S₁ : Set V))) :
    IsPlaneProperSpanningTree (fun u : S₂ ↦ pos u.1) (fun u : S₂ ↦ c u.1)
      (G.induce (S₂ : Set V)) := by
  subst h; exact hT

private lemma exists_attach_monochromatic_side {V κ : Type*} [DecidableEq V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ}
    (hp : EuclideanSpace.InGeneralPosition pos)
    (ax : Fin 2) (dir : ℝ) (hdir : dir ≠ 0) (A B : Finset V) (GA : SimpleGraph V)
    (hlex : ∀ u ∈ A, ∀ v ∈ B, dir * pos u ax < dir * pos v ax ∨
      (dir * pos u ax = dir * pos v ax ∧ pos u (1 - ax) < pos v (1 - ax)))
    (hcardA : 2 ≤ A.card)
    (hsuppA : ∀ u v, GA.Adj u v → u ∈ A ∧ v ∈ A)
    (hGA : IsPlaneProperSpanningTree (fun u : A ↦ pos u.1) (fun u : A ↦ c u.1)
      (GA.induce (A : Set V))) :
    ∃ G : SimpleGraph V,
      GA ≤ G ∧
      (∀ u v, G.Adj u v → u ∈ A ∪ B ∧ v ∈ A ∪ B) ∧
      IsPlaneProperSpanningTree (fun u : ↥(A ∪ B) ↦ pos u.1) (fun u : ↥(A ∪ B) ↦ c u.1)
        (G.induce ((A ∪ B : Finset V) : Set V)) := by
  classical
  induction hBcard : B.card generalizing A B GA with
  | zero =>
    have hBe : B = ∅ := Finset.card_eq_zero.mp hBcard
    subst hBe
    exact ⟨GA, le_rfl, fun u v h ↦ by simpa using hsuppA u v h,
      isPlaneProperSpanningTree_congr_finset (Finset.union_empty A).symm hGA⟩
  | succ m ih =>
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    let lexKey : V → ℝ ×ₗ ℝ := fun v ↦ toLex (dir * pos v ax, pos v (1 - ax))
    obtain ⟨q, hqB, hq_min⟩ := B.exists_min_image lexKey hBne
    have hq_notA : q ∉ A := by
      intro hqA
      rcases hlex q hqA q hqB with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
    have hq_notHull : pos q ∉ convexHull ℝ (Set.range fun u : A ↦ pos u.1) :=
      not_mem_convexHull_of_lex pos A ax dir q (fun u hu ↦ hlex u hu q hqB)
    have hGA_parts := isPlaneProperSpanningTree_iff.mp hGA
    have hGA_pst := isProperSpanningTree_iff.mp hGA_parts.1
    obtain ⟨a, hca_ne, hno_cross⟩ := exists_noncrossing_proper_attachment (c q)
      (by simpa [Fintype.card_coe] using hcardA)
      (inGeneralPosition_option_subtype hp hq_notA)
      hGA_pst.1.connected hGA_pst.2 hGA_parts.2 hq_notHull
    let A' : Finset V := A ∪ {q}
    let B' : Finset V := B.erase q
    let G₁ : SimpleGraph V := (GA ⊔ ⊥) ⊔ SimpleGraph.edge a.1 q
    have hdisj_Aq : Disjoint A {q} := Finset.disjoint_singleton_right.mpr hq_notA
    have hG₁_supp : ∀ u v, G₁.Adj u v → u ∈ A' ∧ v ∈ A' := by
      intro u v huv
      simp only [G₁, SimpleGraph.sup_adj, SimpleGraph.bot_adj, or_false, SimpleGraph.edge_adj]
        at huv
      rcases huv with h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · exact ⟨Finset.mem_union_left _ (hsuppA u v h).1,
          Finset.mem_union_left _ (hsuppA u v h).2⟩
      · exact ⟨Finset.mem_union_left _ a.2, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
      · exact ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _), Finset.mem_union_left _ a.2⟩
    have hG₁_tree : (G₁.induce (A' : Set V)).IsTree := by
      have hbot_tree : ((⊥ : SimpleGraph V).induce (({q} : Finset V) : Set V)).IsTree := by
        have : Nonempty ({q} : Finset V) := ⟨⟨q, Finset.mem_singleton_self q⟩⟩
        refine ⟨⟨fun x y ↦ ?_⟩, fun _ c hc ↦ ?_⟩
        · have : x = y := Subtype.ext
            ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
          subst this; exact SimpleGraph.Reachable.refl _
        · cases c with
          | nil => exact hc.ne_nil rfl
          | cons h _ => exact False.elim h
      exact isTree_disjoint_union_bridge hdisj_Aq hsuppA (fun _ _ h ↦ False.elim h)
        hGA_pst.1 hbot_tree a.2 (Finset.mem_singleton_self q)
    have hG₁_proper : IsProperlyColored (fun u : A' ↦ c u.1) (G₁.induce (A' : Set V)) := by
      rw [isProperlyColored_iff]
      intro u v huv
      simp only [SimpleGraph.induce_adj, G₁, SimpleGraph.sup_adj, SimpleGraph.bot_adj, or_false,
        SimpleGraph.edge_adj] at huv
      rcases huv with h | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩
      · exact hGA_pst.2.ne_color (u := ⟨u.1, (hsuppA _ _ h).1⟩) (v := ⟨v.1, (hsuppA _ _ h).2⟩) h
      · rw [h1, h2]; exact hca_ne.symm
      · rw [h1, h2]; exact hca_ne
    have hG₁_plane : IsPlane (fun u : A' ↦ pos u.1) (G₁.induce (A' : Set V)) := by
      rw [isPlane_iff]
      intro e₁ e₂ he₁ he₂ hcr
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he₁ he₂
      simp only [G₁, SimpleGraph.sup_adj, SimpleGraph.bot_adj, or_false, SimpleGraph.edge_adj]
        at he₁ he₂
      have hcrV : EdgesCross pos s(u₁.1, v₁.1) s(u₂.1, v₂.1) := edgesCross_val_of_subtype hcr
      have hcr_opt : ∀ {x y : V} (hxA : x ∈ A) (hyA : y ∈ A), GA.Adj x y →
          EdgesCross pos s(a.1, q) s(x, y) → False := by
        intro x y hxA hyA hxy hcr_aq
        obtain ⟨_, p, hp₁, hp₂⟩ := edgesCross_iff.mp hcr_aq
        rw [edgeOpenSegment_mk] at hp₁ hp₂
        refine hno_cross ⟨x, hxA⟩ ⟨y, hyA⟩ hxy (edgesCross_iff.mpr ⟨by simp, p, ?_, ?_⟩)
        · rw [edgeOpenSegment_mk]; simpa [Option.elim', openSegment_symm] using hp₁
        · rw [edgeOpenSegment_mk]; simpa [Option.elim'] using hp₂
      rcases he₁ with h1 | ⟨⟨h1a, h1b⟩ | ⟨h1a, h1b⟩, _⟩ <;>
        rcases he₂ with h2 | ⟨⟨h2a, h2b⟩ | ⟨h2a, h2b⟩, _⟩
      · exact (isPlane_iff.mp hGA_parts.2) h1 h2
          (edgesCross_subtype_of_val (S := A)
            (u₁ := ⟨u₁.1, (hsuppA _ _ h1).1⟩) (v₁ := ⟨v₁.1, (hsuppA _ _ h1).2⟩)
            (u₂ := ⟨u₂.1, (hsuppA _ _ h2).1⟩) (v₂ := ⟨v₂.1, (hsuppA _ _ h2).2⟩) hcrV)
      · rw [h2a, h2b] at hcrV
        exact hcr_opt (hsuppA _ _ h1).1 (hsuppA _ _ h1).2 h1 hcrV.symm
      · rw [h2a, h2b, Sym2.eq_swap (a := q) (b := a.1)] at hcrV
        exact hcr_opt (hsuppA _ _ h1).1 (hsuppA _ _ h1).2 h1 hcrV.symm
      · rw [h1a, h1b] at hcrV
        exact hcr_opt (hsuppA _ _ h2).1 (hsuppA _ _ h2).2 h2 hcrV
      · rw [h1a, h1b, h2a, h2b] at hcrV
        exact edgesCross_irrefl _ _ hcrV
      · rw [h1a, h1b, h2a, h2b, Sym2.eq_swap (a := q) (b := a.1)] at hcrV
        exact edgesCross_irrefl _ _ hcrV
      · rw [h1a, h1b, Sym2.eq_swap (a := q) (b := a.1)] at hcrV
        exact hcr_opt (hsuppA _ _ h2).1 (hsuppA _ _ h2).2 h2 hcrV
      · rw [h1a, h1b, h2a, h2b, Sym2.eq_swap (a := q) (b := a.1)] at hcrV
        exact edgesCross_irrefl _ _ hcrV
      · rw [h1a, h1b, h2a, h2b] at hcrV
        exact edgesCross_irrefl _ _ hcrV
    have hlex' : ∀ u ∈ A', ∀ v ∈ B', dir * pos u ax < dir * pos v ax ∨
        (dir * pos u ax = dir * pos v ax ∧ pos u (1 - ax) < pos v (1 - ax)) := by
      intro u hu v hv
      have hvB : v ∈ B := Finset.mem_of_mem_erase hv
      have hvq : v ≠ q := (Finset.mem_erase.mp hv).1
      rcases Finset.mem_union.mp hu with huA | huq
      · exact hlex u huA v hvB
      · have hu_eq : u = q := Finset.mem_singleton.mp huq
        rw [hu_eq]
        have hle : lexKey q ≤ lexKey v := hq_min v hvB
        have hne_pos : pos q ≠ pos v := (inGeneralPosition_injective hp).ne hvq.symm
        rcases lt_or_eq_of_le (Prod.Lex.le_iff.mp hle |>.elim (fun h ↦ h.le) (fun h ↦ h.1.le))
          with hlt | heq
        · exact Or.inl hlt
        · right
          refine ⟨heq, ?_⟩
          have hle2 : pos q (1 - ax) ≤ pos v (1 - ax) := by
            rcases Prod.Lex.le_iff.mp hle with h | ⟨_, h⟩
            · linarith
            · exact h
          refine lt_of_le_of_ne hle2 fun heq2 ↦ hne_pos ?_
          have hax_eq : pos q ax = pos v ax := mul_left_cancel₀ hdir heq
          ext i
          fin_cases ax <;> fin_cases i
          · exact hax_eq
          · exact heq2
          · exact heq2
          · exact hax_eq
    have hA'B' : A' ∪ B' = A ∪ B := by
      ext x
      simp only [A', B', Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
      by_cases hxq : x = q
      · subst hxq; simp [hqB]
      · simp [hxq]
    have hcardA' : 2 ≤ A'.card := hcardA.trans (Finset.card_le_card Finset.subset_union_left)
    have hB'card : B'.card = m := by rw [Finset.card_erase_of_mem hqB, hBcard]; omega
    obtain ⟨G, hG₁G, hGsupp, hGtree⟩ := ih A' B' G₁ hlex' hcardA' hG₁_supp
      (isPlaneProperSpanningTree_iff.mpr ⟨isProperSpanningTree_iff.mpr ⟨hG₁_tree, hG₁_proper⟩,
        hG₁_plane⟩) hB'card
    exact ⟨G, (le_sup_left.trans le_sup_left).trans hG₁G,
      fun u v huv ↦ by rw [← hA'B']; exact hGsupp u v huv,
      isPlaneProperSpanningTree_congr_finset hA'B' hGtree⟩

/-- **Axis-Separated Quadtree Merge (`main.tex:290-296`)**: merges two solutions on axis-separated
subsets `A` and `B` using Cases (1), (2), and (3), preserving all existing edges and producing a
plane properly colored spanning tree on `A ∪ B`. -/
theorem exists_axisSeparated_merge {V κ : Type*} [DecidableEq V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ}
    (hp : EuclideanSpace.InGeneralPosition pos)
    (ax : Fin 2) (A B : Finset V) (GA GB : SimpleGraph V)
    (hsep : ∀ u ∈ A, ∀ v ∈ B, pos u ax < pos v ax)
    (hsuppA : ∀ u v, GA.Adj u v → u ∈ A ∧ v ∈ A)
    (hsuppB : ∀ u v, GB.Adj u v → u ∈ B ∧ v ∈ B)
    (hA_inv : (HasTwoColors (fun u : A ↦ c u.1) →
        IsPlaneProperSpanningTree (fun u : A ↦ pos u.1) (fun u : A ↦ c u.1)
          (GA.induce (A : Set V))) ∧
      (¬ HasTwoColors (fun u : A ↦ c u.1) → GA = ⊥))
    (hB_inv : (HasTwoColors (fun u : B ↦ c u.1) →
        IsPlaneProperSpanningTree (fun u : B ↦ pos u.1) (fun u : B ↦ c u.1)
          (GB.induce (B : Set V))) ∧
      (¬ HasTwoColors (fun u : B ↦ c u.1) → GB = ⊥))
    (hAB_col : HasTwoColors (fun u : ↥(A ∪ B) ↦ c u.1)) :
    ∃ G : SimpleGraph V,
      GA ⊔ GB ≤ G ∧
      (∀ u v, G.Adj u v → u ∈ A ∪ B ∧ v ∈ A ∪ B) ∧
      IsPlaneProperSpanningTree (fun u : ↥(A ∪ B) ↦ pos u.1) (fun u : ↥(A ∪ B) ↦ c u.1)
        (G.induce ((A ∪ B : Finset V) : Set V)) := by
  classical
  have hdisj : Disjoint A B :=
    Finset.disjoint_left.mpr fun u huA huB ↦ lt_irrefl _ (hsep u huA u huB)
  by_cases hAc : HasTwoColors (fun u : A ↦ c u.1) <;>
    by_cases hBc : HasTwoColors (fun u : B ↦ c u.1)
  · -- Case (2): Both A and B are multi-color (`main.tex:293`).
    have hGA_p := isPlaneProperSpanningTree_iff.mp (hA_inv.1 hAc)
    have hGB_p := isPlaneProperSpanningTree_iff.mp (hB_inv.1 hBc)
    have hGA_st := isProperSpanningTree_iff.mp hGA_p.1
    have hGB_st := isProperSpanningTree_iff.mp hGB_p.1
    have hBne : B.Nonempty := by obtain ⟨⟨u, hu⟩⟩ := hBc.nonempty; exact ⟨u, hu⟩
    obtain ⟨q, hqB, hq_min⟩ := B.exists_min_image (fun v ↦ pos v ax) hBne
    have hq_notA : q ∉ A := Finset.disjoint_right.mp hdisj hqB
    have hq_notHull : pos q ∉ convexHull ℝ (Set.range fun u : A ↦ pos u.1) :=
      not_mem_convexHull_of_lex pos A ax 1 q (fun u hu ↦ Or.inl (by simpa using hsep u hu q hqB))
    obtain ⟨a, hca_ne, hno_crossA⟩ := exists_noncrossing_proper_attachment (c q) hAc.two_le_card
      (inGeneralPosition_option_subtype hp hq_notA)
      hGA_st.1.connected hGA_st.2 hGA_p.2 hq_notHull
    let G : SimpleGraph V := (GA ⊔ GB) ⊔ SimpleGraph.edge a.1 q
    have hG_supp : ∀ u v, G.Adj u v → u ∈ A ∪ B ∧ v ∈ A ∪ B := by
      intro u v huv
      simp only [G, SimpleGraph.sup_adj, SimpleGraph.edge_adj] at huv
      rcases huv with (h | h) | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · exact ⟨Finset.mem_union_left _ (hsuppA u v h).1, Finset.mem_union_left _ (hsuppA u v h).2⟩
      · exact ⟨Finset.mem_union_right _ (hsuppB u v h).1,
          Finset.mem_union_right _ (hsuppB u v h).2⟩
      · exact ⟨Finset.mem_union_left _ a.2, Finset.mem_union_right _ hqB⟩
      · exact ⟨Finset.mem_union_right _ hqB, Finset.mem_union_left _ a.2⟩
    have hG_tree : (G.induce ((A ∪ B : Finset V) : Set V)).IsTree :=
      isTree_disjoint_union_bridge hdisj hsuppA hsuppB hGA_st.1 hGB_st.1 a.2 hqB
    have hG_proper : IsProperlyColored (fun u : ↥(A ∪ B) ↦ c u.1)
        (G.induce ((A ∪ B : Finset V) : Set V)) := by
      rw [isProperlyColored_iff]
      intro u v huv
      simp only [SimpleGraph.induce_adj, G, SimpleGraph.sup_adj, SimpleGraph.edge_adj] at huv
      rcases huv with (h | h) | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩
      · exact hGA_st.2.ne_color (u := ⟨u.1, (hsuppA _ _ h).1⟩) (v := ⟨v.1, (hsuppA _ _ h).2⟩) h
      · exact hGB_st.2.ne_color (u := ⟨u.1, (hsuppB _ _ h).1⟩) (v := ⟨v.1, (hsuppB _ _ h).2⟩) h
      · rw [h1, h2]; exact hca_ne.symm
      · rw [h1, h2]; exact hca_ne
    have hG_plane : IsPlane (fun u : ↥(A ∪ B) ↦ pos u.1)
        (G.induce ((A ∪ B : Finset V) : Set V)) := by
      have hsep_no_cross : ∀ {x₁ y₁ x₂ y₂ : V},
          pos x₁ ax ≤ pos q ax → pos y₁ ax ≤ pos q ax →
          (pos x₁ ax < pos q ax ∨ pos y₁ ax < pos q ax) →
          pos q ax ≤ pos x₂ ax → pos q ax ≤ pos y₂ ax →
          ¬ EdgesCross pos s(x₁, y₁) s(x₂, y₂) := by
        intro x₁ y₁ x₂ y₂ hx1 hy1 hlt1 hx2 hy2 hcr
        obtain ⟨_, p, hp1, hp2⟩ := edgesCross_iff.mp hcr
        rw [edgeOpenSegment_mk] at hp1 hp2
        rcases hp1 with ⟨t₁, t₂, ht₁, ht₂, hsum1, hp1_eq⟩
        rcases hp2 with ⟨s₁, s₂, hs₁, hs₂, hsum2, hp2_eq⟩
        have h1 : p ax < pos q ax := by
          have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z ax) hp1_eq
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcoord
          have hcomb : t₁ * pos q ax + t₂ * pos q ax = pos q ax := by
            rw [← add_mul, hsum1, one_mul]
          rcases hlt1 with h | h
          · have hm1 := mul_lt_mul_of_pos_left h ht₁
            have hm2 := mul_le_mul_of_nonneg_left hy1 ht₂.le
            linarith
          · have hm1 := mul_le_mul_of_nonneg_left hx1 ht₁.le
            have hm2 := mul_lt_mul_of_pos_left h ht₂
            linarith
        have h2 : pos q ax ≤ p ax := by
          have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z ax) hp2_eq
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcoord
          have hcomb : s₁ * pos q ax + s₂ * pos q ax = pos q ax := by
            rw [← add_mul, hsum2, one_mul]
          have hm1 := mul_le_mul_of_nonneg_left hx2 hs₁.le
          have hm2 := mul_le_mul_of_nonneg_left hy2 hs₂.le
          linarith
        linarith
      rw [isPlane_iff]
      intro e₁ e₂ he₁ he₂ hcr
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he₁ he₂
      simp only [G, SimpleGraph.sup_adj, SimpleGraph.edge_adj] at he₁ he₂
      have hcrV : EdgesCross pos s(u₁.1, v₁.1) s(u₂.1, v₂.1) := edgesCross_val_of_subtype hcr
      have hcr_optA : ∀ {x y : V} (hxA : x ∈ A) (hyA : y ∈ A), GA.Adj x y →
          EdgesCross pos s(a.1, q) s(x, y) → False := by
        intro x y hxA hyA hxy hcr_aq
        obtain ⟨_, p, hp₁, hp₂⟩ := edgesCross_iff.mp hcr_aq
        rw [edgeOpenSegment_mk] at hp₁ hp₂
        refine hno_crossA ⟨x, hxA⟩ ⟨y, hyA⟩ hxy (edgesCross_iff.mpr ⟨by simp, p, ?_, ?_⟩)
        · rw [edgeOpenSegment_mk]; simpa [Option.elim', openSegment_symm] using hp₁
        · rw [edgeOpenSegment_mk]; simpa [Option.elim'] using hp₂
      have hcr_B : ∀ {x y : V} (hxB : x ∈ B) (hyB : y ∈ B),
          EdgesCross pos s(a.1, q) s(x, y) → False := fun hxB hyB hcr_aq ↦
        hsep_no_cross (hsep a.1 a.2 q hqB).le le_rfl (Or.inl (hsep a.1 a.2 q hqB))
          (hq_min _ hxB) (hq_min _ hyB) hcr_aq
      have hcr_AB : ∀ {x₁ y₁ x₂ y₂ : V}, x₁ ∈ A → y₁ ∈ A → x₂ ∈ B → y₂ ∈ B →
          EdgesCross pos s(x₁, y₁) s(x₂, y₂) → False := fun {x₁ y₁ _ _} hx1 hy1 hx2 hy2 hcr_ab ↦
        hsep_no_cross (hsep x₁ hx1 q hqB).le (hsep y₁ hy1 q hqB).le
          (Or.inl (hsep x₁ hx1 q hqB)) (hq_min _ hx2) (hq_min _ hy2) hcr_ab
      rcases he₁ with (h1 | h1) | ⟨⟨h1a, h1b⟩ | ⟨h1a, h1b⟩, _⟩ <;>
        rcases he₂ with (h2 | h2) | ⟨⟨h2a, h2b⟩ | ⟨h2a, h2b⟩, _⟩
      · exact (isPlane_iff.mp hGA_p.2) h1 h2
          (edgesCross_subtype_of_val (S := A)
            (u₁ := ⟨u₁.1, (hsuppA _ _ h1).1⟩) (v₁ := ⟨v₁.1, (hsuppA _ _ h1).2⟩)
            (u₂ := ⟨u₂.1, (hsuppA _ _ h2).1⟩) (v₂ := ⟨v₂.1, (hsuppA _ _ h2).2⟩) hcrV)
      · exact hcr_AB (hsuppA _ _ h1).1 (hsuppA _ _ h1).2 (hsuppB _ _ h2).1 (hsuppB _ _ h2).2 hcrV
      · rw [h2a, h2b] at hcrV
        exact hcr_optA (hsuppA _ _ h1).1 (hsuppA _ _ h1).2 h1 hcrV.symm
      · rw [h2a, h2b, Sym2.eq_swap (a := q) (b := a.1)] at hcrV
        exact hcr_optA (hsuppA _ _ h1).1 (hsuppA _ _ h1).2 h1 hcrV.symm
      · exact hcr_AB (hsuppA _ _ h2).1 (hsuppA _ _ h2).2 (hsuppB _ _ h1).1 (hsuppB _ _ h1).2
          hcrV.symm
      · exact (isPlane_iff.mp hGB_p.2) h1 h2
          (edgesCross_subtype_of_val (S := B)
            (u₁ := ⟨u₁.1, (hsuppB _ _ h1).1⟩) (v₁ := ⟨v₁.1, (hsuppB _ _ h1).2⟩)
            (u₂ := ⟨u₂.1, (hsuppB _ _ h2).1⟩) (v₂ := ⟨v₂.1, (hsuppB _ _ h2).2⟩) hcrV)
      · rw [h2a, h2b] at hcrV
        exact hcr_B (hsuppB _ _ h1).1 (hsuppB _ _ h1).2 hcrV.symm
      · rw [h2a, h2b, Sym2.eq_swap (a := q) (b := a.1)] at hcrV
        exact hcr_B (hsuppB _ _ h1).1 (hsuppB _ _ h1).2 hcrV.symm
      · rw [h1a, h1b] at hcrV
        exact hcr_optA (hsuppA _ _ h2).1 (hsuppA _ _ h2).2 h2 hcrV
      · rw [h1a, h1b] at hcrV
        exact hcr_B (hsuppB _ _ h2).1 (hsuppB _ _ h2).2 hcrV
      · rw [h1a, h1b, h2a, h2b] at hcrV
        exact edgesCross_irrefl _ _ hcrV
      · rw [h1a, h1b, h2a, h2b, Sym2.eq_swap (a := q) (b := a.1)] at hcrV
        exact edgesCross_irrefl _ _ hcrV
      · rw [h1a, h1b, Sym2.eq_swap (a := q) (b := a.1)] at hcrV
        exact hcr_optA (hsuppA _ _ h2).1 (hsuppA _ _ h2).2 h2 hcrV
      · rw [h1a, h1b, Sym2.eq_swap (a := q) (b := a.1)] at hcrV
        exact hcr_B (hsuppB _ _ h2).1 (hsuppB _ _ h2).2 hcrV
      · rw [h1a, h1b, h2a, h2b, Sym2.eq_swap (a := q) (b := a.1)] at hcrV
        exact edgesCross_irrefl _ _ hcrV
      · rw [h1a, h1b, h2a, h2b] at hcrV
        exact edgesCross_irrefl _ _ hcrV
    exact ⟨G, le_sup_left, hG_supp,
      isPlaneProperSpanningTree_iff.mpr ⟨isProperSpanningTree_iff.mpr ⟨hG_tree, hG_proper⟩,
        hG_plane⟩⟩
  · -- Case (3a): A is multi-color, B is monochromatic (`main.tex:294`).
    have hGB_bot : GB = ⊥ := hB_inv.2 hBc
    subst hGB_bot
    have hcardA : 2 ≤ A.card := by simpa [Fintype.card_coe] using hAc.two_le_card
    obtain ⟨G, hGA_G, hG_supp, hG_tree⟩ :=
      exists_attach_monochromatic_side hp ax 1 one_ne_zero A B GA
        (fun u hu v hv ↦ Or.inl (by simpa using hsep u hu v hv))
        hcardA hsuppA (hA_inv.1 hAc)
    exact ⟨G, by simpa using hGA_G, hG_supp, hG_tree⟩
  · -- Case (3b): A is monochromatic, B is multi-color (`main.tex:294`).
    have hGA_bot : GA = ⊥ := hA_inv.2 hAc
    subst hGA_bot
    have hcardB : 2 ≤ B.card := by simpa [Fintype.card_coe] using hBc.two_le_card
    obtain ⟨G, hGB_G, hG_supp, hG_tree⟩ :=
      exists_attach_monochromatic_side hp ax (-1) (by norm_num) B A GB
        (fun u hu v hv ↦ Or.inl (by linarith [hsep v hv u hu]))
        hcardB hsuppB (hB_inv.1 hBc)
    exact ⟨G, by simpa using hGB_G,
      fun u v huv ↦ by simpa [Finset.union_comm] using hG_supp u v huv,
      isPlaneProperSpanningTree_congr_finset (Finset.union_comm B A) hG_tree⟩
  · -- Case (1): Both A and B are monochromatic, union is multi-color (`main.tex:292`).
    have hGA_bot : GA = ⊥ := hA_inv.2 hAc
    have hGB_bot : GB = ⊥ := hB_inv.2 hBc
    subst hGA_bot; subst hGB_bot
    obtain ⟨T, hT⟩ := exists_planeProperSpanningTree (inGeneralPosition_subtype hp (A ∪ B)) hAB_col
    refine ⟨liftSubgraph T, by simp, fun u v ⟨hu, hv, _⟩ ↦ ⟨hu, hv⟩, ?_⟩
    rwa [induce_liftSubgraph]

end AxisMerge

end Papers.arxiv_2409_11614
