module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sathyanarayanan Rengaswami, Theodora
   Bourni, Vasileios Maroulas, "On the Relation between Graph Ricci Curvature and Community
   Structure", arXiv:2407.06197 (v1), https://arxiv.org/abs/2407.06197. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import Papers.arxiv_2407_06197.Curvature

/-!
# Example 2.3(a): Zero Ollivier–Ricci Curvature on the Integer Lattice $\mathbb{Z}^d$

This module formalizes the integer-lattice half of Example 2.3(a) of Bourni–Maroulas–Rengaswami
(`arXiv:2407.06197v1`): every edge of the $d$-dimensional integer lattice $\mathbb{Z}^d$ has
$\alpha$-Ollivier–Ricci curvature $\kappa^\alpha(x, y) = 0$ for all $\alpha \in [0, 1]$ (and in
particular non-lazy Ollivier–Ricci curvature $\kappa(x, y) = 0$).

Because $\mathbb{Z}^d$ has an infinite vertex set, we first establish locally finite discrete
optimal-transport bounds for `lazyNeighborMeasure` and `lazyOllivierRicci` without requiring
`[Fintype V]`, using the finite support subtype `↥(insert x (G.neighborFinset x))`:

1. **Locally finite support representation**:
   - `isWeightVec_lazyNeighborWeight_support`: the lazy random walk weights restricted to
     `↥(insert x (G.neighborFinset x))` form a valid probability weight vector.
   - `lazyNeighborMeasure_eq_finiteProbMeasure`: `lazyNeighborMeasure G α x` equals
     `MeasureTheory.finiteProbMeasure` supported on `↥(insert x (G.neighborFinset x))`.
2. **Locally finite Kantorovich potential upper bound and automorphism lower bound**:
   - `sum_mul_lazyNeighborWeight_sub_le_wassersteinEDist_toReal` and
     `lazyOllivierRicci_le_of_lipschitz_locallyFinite`: 1-Lipschitz potential bounds on any
     locally finite simple graph.
   - `zero_le_lazyOllivierRicci_of_iso` and `lazyOllivierRicci_eq_zero_of_iso_lipschitz`:
     unit-shift graph automorphism transference plan giving $\kappa^\alpha(x, y) \ge 0$, and
     exact vanishing $\kappa^\alpha(x, y) = 0$ when paired with a matching 1-Lipschitz potential.
3. **Integer lattice $\mathbb{Z}^d$ (Example 2.3(a))**:
   - `example_intLatticeGraph_lazyOllivierRicci_eq_zero`: $\kappa^\alpha(x, y) = 0$ for every
     edge of `SimpleGraph.intLatticeGraph d` and every $\alpha \in [0, 1]$.
   - `example_intLatticeGraph_ollivierRicci_eq_zero`: non-lazy specialization
     `(SimpleGraph.intLatticeGraph d).ollivierRicci x y = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06197

open MeasureTheory SimpleGraph Combinatorics.Grid
open scoped BigOperators ENNReal NNReal

variable {V : Type*}

/-! ### 1. Locally Finite Support Representation of the $\alpha$-Lazy Random Walk -/

section LocallyFiniteSupport

variable (G : SimpleGraph V) [G.LocallyFinite]

private lemma not_mem_neighborFinset_self (x : V) : x ∉ G.neighborFinset x := by
  rw [G.mem_neighborFinset]
  exact G.loopless.irrefl x

private lemma sum_support_eq_add_sum_neighborFinset [DecidableEq V]
    {M : Type*} [AddCommMonoid M] (x : V) (g : V → M) :
    (∑ u : ↥(insert x (G.neighborFinset x)), g u.1) =
      g x + ∑ z ∈ G.neighborFinset x, g z := by
  rw [Finset.sum_coe_sort (insert x (G.neighborFinset x)) g,
    Finset.sum_insert (not_mem_neighborFinset_self G x)]

/-- For $\alpha \in [0, 1]$ and $d_x > 0$ on a locally finite simple graph, the weights
`lazyNeighborWeight G α x` restricted to the finite support `insert x (G.neighborFinset x)` form
a probability weight vector. -/
theorem isWeightVec_lazyNeighborWeight_support [DecidableEq V] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {x : V} (hdeg : 0 < G.degree x) :
    MeasureTheory.IsWeightVec
      (fun u : ↥(insert x (G.neighborFinset x)) ↦ lazyNeighborWeight G α x u.1) := by
  rw [MeasureTheory.isWeightVec_iff]
  refine ⟨fun u ↦ ?_, ?_⟩
  · rcases Finset.mem_insert.1 u.2 with hux | huadj
    · rw [hux, lazyNeighborWeight_self]
      exact hα₀
    · rw [lazyNeighborWeight_of_adj G α ((G.mem_neighborFinset x u.1).1 huadj)]
      exact div_nonneg (sub_nonneg.2 hα₁) (Nat.cast_nonneg _)
  · rw [sum_support_eq_add_sum_neighborFinset G x (fun z ↦ lazyNeighborWeight G α x z),
      lazyNeighborWeight_self]
    have hsum : (∑ z ∈ G.neighborFinset x, lazyNeighborWeight G α x z) =
        ∑ _z ∈ G.neighborFinset x, (1 - α) / (G.degree x : ℝ) :=
      Finset.sum_congr rfl fun z hz ↦
        lazyNeighborWeight_of_adj G α ((G.mem_neighborFinset x z).1 hz)
    rw [hsum, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hdeg.ne'), add_sub_cancel]

/-- On any locally finite simple graph with $\alpha \le 1$ and $d_x > 0$,
`lazyNeighborMeasure G α x` is the finite probability measure supported on
`↥(insert x (G.neighborFinset x))` with weights `lazyNeighborWeight G α x`. -/
theorem lazyNeighborMeasure_eq_finiteProbMeasure [DecidableEq V] {α : ℝ}
    (hα₁ : α ≤ 1) {x : V} (hdeg : 0 < G.degree x) :
    lazyNeighborMeasure G α x =
      MeasureTheory.finiteProbMeasure
        (fun u : ↥(insert x (G.neighborFinset x)) ↦ G.toGraphMetric u.1)
        (fun u ↦ lazyNeighborWeight G α x u.1) := by
  rw [MeasureTheory.finiteProbMeasure_def,
    sum_support_eq_add_sum_neighborFinset G x
      (fun z ↦ ENNReal.ofReal (lazyNeighborWeight G α x z) • Measure.dirac (G.toGraphMetric z)),
    lazyNeighborWeight_self, lazyNeighborMeasure_def]
  congr 1
  rw [G.neighborUniformMeasure_def, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [lazyNeighborWeight_of_adj G α ((G.mem_neighborFinset x z).1 hz), div_eq_mul_inv,
    ENNReal.ofReal_mul (sub_nonneg.2 hα₁),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hdeg), ENNReal.ofReal_natCast]

private lemma sum_mul_lazyNeighborWeight_support [DecidableEq V] (α : ℝ) (x : V) (f : V → ℝ) :
    (∑ u : ↥(insert x (G.neighborFinset x)), f u.1 * lazyNeighborWeight G α x u.1) =
      α * f x + ((1 - α) / (G.degree x : ℝ)) * ∑ z ∈ G.neighborFinset x, f z := by
  rw [sum_support_eq_add_sum_neighborFinset G x (fun z ↦ f z * lazyNeighborWeight G α x z),
    lazyNeighborWeight_self, mul_comm (f x) α, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [lazyNeighborWeight_of_adj G α ((G.mem_neighborFinset x z).1 hz), mul_comm]

private lemma reachable_of_mem_support [DecidableEq V] {x y u v : V} (hxy : G.Adj x y)
    (hu : u ∈ insert x (G.neighborFinset x)) (hv : v ∈ insert y (G.neighborFinset y)) :
    G.Reachable u v := by
  have hux : G.Reachable x u := by
    rcases Finset.mem_insert.1 hu with rfl | huadj
    · exact Reachable.refl _
    · exact ((G.mem_neighborFinset x u).1 huadj).reachable
  have hvy : G.Reachable y v := by
    rcases Finset.mem_insert.1 hv with rfl | hvadj
    · exact Reachable.refl _
    · exact ((G.mem_neighborFinset y v).1 hvadj).reachable
  exact hux.symm.trans (hxy.reachable.trans hvy)

end LocallyFiniteSupport

/-! ### 2. Locally Finite Potential Upper Bound and Automorphism Lower Bound -/

section LocallyFiniteBounds

variable (G : SimpleGraph V) [G.LocallyFinite]

omit [G.LocallyFinite] in
private lemma edist_toGraphMetric_of_reachable {u v : V} (h : G.Reachable u v) :
    EDist.edist (G.toGraphMetric u) (G.toGraphMetric v) =
      ENNReal.ofReal (G.dist u v : ℝ) := by
  rw [edist_withGraphMetric, ofGraphMetric_toGraphMetric, ofGraphMetric_toGraphMetric,
    ← h.coe_dist_eq_edist, ENat.toENNReal_coe, ENNReal.ofReal_natCast]

/-- **Locally finite Kantorovich lower bound**: On any locally finite simple graph `G`, for an
edge `G.Adj x y`, $\alpha \in [0, 1]$, and any `1`-Lipschitz potential `f : V → ℝ`,
$$\alpha(f(x) - f(y)) + \frac{1-\alpha}{d_x}\sum_{z \sim x} f(z)
  - \frac{1-\alpha}{d_y}\sum_{z \sim y} f(z) \le W_1(m_x^\alpha, m_y^\alpha).$$ -/
theorem sum_mul_lazyNeighborWeight_sub_le_wassersteinEDist_toReal {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {x y : V} (hxy : G.Adj x y) {f : V → ℝ}
    (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) :
    α * (f x - f y) +
        ((1 - α) / (G.degree x : ℝ)) * (∑ z ∈ G.neighborFinset x, f z) -
        ((1 - α) / (G.degree y : ℝ)) * (∑ z ∈ G.neighborFinset y, f z) ≤
      (TauCeti.wassersteinEDist 1
        (lazyNeighborMeasure G α x) (lazyNeighborMeasure G α y)).toReal := by
  classical
  let Sx := ↥(insert x (G.neighborFinset x))
  let Sy := ↥(insert y (G.neighborFinset y))
  let wx : Sx → ℝ := fun u ↦ lazyNeighborWeight G α x u.1
  let wy : Sy → ℝ := fun v ↦ lazyNeighborWeight G α y v.1
  have hwx : MeasureTheory.IsWeightVec wx :=
    isWeightVec_lazyNeighborWeight_support G hα₀ hα₁ (G.degree_pos_of_adj hxy)
  have hwy : MeasureTheory.IsWeightVec wy :=
    isWeightVec_lazyNeighborWeight_support G hα₀ hα₁ (G.degree_pos_of_adj hxy.symm)
  obtain ⟨W, hW, hWeq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
    (p := 1) one_ne_zero ENNReal.one_ne_top
    (fun u : Sx ↦ G.toGraphMetric u.1) (fun v : Sy ↦ G.toGraphMetric v.1) hwx hwy
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hWeq
  rw [← lazyNeighborMeasure_eq_finiteProbMeasure G hα₁ (G.degree_pos_of_adj hxy),
    ← lazyNeighborMeasure_eq_finiteProbMeasure G hα₁ (G.degree_pos_of_adj hxy.symm)] at hWeq
  have hcost_enn :
      (∑ u : Sx, ∑ v : Sy,
        ENNReal.ofReal (W u v) * EDist.edist (G.toGraphMetric u.1) (G.toGraphMetric v.1)) =
        ENNReal.ofReal (∑ u : Sx, ∑ v : Sy, W u v * (G.dist u.1 v.1 : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun u _ ↦
      Finset.sum_nonneg fun v _ ↦ mul_nonneg (hW.nonneg u v) (Nat.cast_nonneg _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun v _ ↦ mul_nonneg (hW.nonneg u v) (Nat.cast_nonneg _)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [edist_toGraphMetric_of_reachable G (reachable_of_mem_support G hxy u.2 v.2),
      ← ENNReal.ofReal_mul (hW.nonneg u v)]
  have hWreal :
      (TauCeti.wassersteinEDist 1
        (lazyNeighborMeasure G α x) (lazyNeighborMeasure G α y)).toReal =
        ∑ u : Sx, ∑ v : Sy, W u v * (G.dist u.1 v.1 : ℝ) := by
    rw [hWeq, hcost_enn, ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
        mul_nonneg (hW.nonneg u v) (Nat.cast_nonneg _))]
  have hmarg :
      (∑ u : Sx, f u.1 * wx u) - (∑ v : Sy, f v.1 * wy v) =
        ∑ u : Sx, ∑ v : Sy, W u v * (f u.1 - f v.1) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ u : Sx, f u.1 * wx u) = ∑ u : Sx, ∑ v : Sy, W u v * f u.1 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← hW.sum_snd u, ← Finset.sum_mul, mul_comm]
    have h2 : (∑ v : Sy, f v.1 * wy v) = ∑ u : Sx, ∑ v : Sy, W u v * f v.1 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← hW.sum_fst v, ← Finset.sum_mul, mul_comm]
    rw [h1, h2]
  have hdiff :
      α * (f x - f y) +
          ((1 - α) / (G.degree x : ℝ)) * (∑ z ∈ G.neighborFinset x, f z) -
          ((1 - α) / (G.degree y : ℝ)) * (∑ z ∈ G.neighborFinset y, f z) =
        (∑ u : Sx, f u.1 * wx u) - (∑ v : Sy, f v.1 * wy v) := by
    rw [sum_mul_lazyNeighborWeight_support G α x f, sum_mul_lazyNeighborWeight_support G α y f]
    ring
  rw [hdiff, hmarg, hWreal]
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  have hdist := (lipschitz_dist_iff_adj_bound G f).2 hf u.1 v.1
    (reachable_of_mem_support G hxy u.2 v.2)
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hdist) (hW.nonneg u v)

/-- **Locally finite potential upper bound**: On any locally finite simple graph `G`, for an
edge `G.Adj x y`, $\alpha \in [0, 1]$, and any `1`-Lipschitz potential `f : V → ℝ`,
$$\kappa^\alpha(x, y) \le 1 - \left(\alpha(f(x) - f(y))
  + \frac{1-\alpha}{d_x}\sum_{z \sim x} f(z)
  - \frac{1-\alpha}{d_y}\sum_{z \sim y} f(z)\right).$$ -/
theorem lazyOllivierRicci_le_of_lipschitz_locallyFinite {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {x y : V} (hxy : G.Adj x y) {f : V → ℝ}
    (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) :
    lazyOllivierRicci G α x y ≤
      1 - (α * (f x - f y) +
        ((1 - α) / (G.degree x : ℝ)) * (∑ z ∈ G.neighborFinset x, f z) -
        ((1 - α) / (G.degree y : ℝ)) * (∑ z ∈ G.neighborFinset y, f z)) := by
  rw [lazyOllivierRicci_of_adj G α hxy]
  linarith [sum_mul_lazyNeighborWeight_sub_le_wassersteinEDist_toReal G hα₀ hα₁ hxy hf]

private lemma neighborFinset_map_iso (φ : G ≃g G) (x : V) :
    G.neighborFinset (φ x) = (G.neighborFinset x).map φ.toEquiv.toEmbedding := by
  ext z
  simp only [G.mem_neighborFinset, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · intro hadj
    refine ⟨φ.symm z, ?_, φ.apply_symm_apply z⟩
    have h := φ.symm.map_rel_iff.2 hadj
    simpa using h
  · rintro ⟨w, hw, rfl⟩
    exact φ.map_rel_iff.2 hw

private lemma degree_iso (φ : G ≃g G) (x : V) : G.degree (φ x) = G.degree x := by
  rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
    neighborFinset_map_iso G φ x, Finset.card_map]

private lemma lazyNeighborWeight_iso (φ : G ≃g G) (α : ℝ) (x z : V) :
    lazyNeighborWeight G α (φ x) (φ z) = lazyNeighborWeight G α x z := by
  by_cases hzx : z = x
  · rw [hzx, lazyNeighborWeight_self, lazyNeighborWeight_self]
  · have hφne : φ z ≠ φ x := fun h ↦ hzx (φ.injective h)
    by_cases hadj : G.Adj x z
    · rw [lazyNeighborWeight_of_adj G α (φ.map_rel_iff.2 hadj),
        lazyNeighborWeight_of_adj G α hadj, degree_iso G φ x]
    · have hnadj : ¬ G.Adj (φ x) (φ z) := fun h ↦ hadj (φ.map_rel_iff.1 h)
      rw [lazyNeighborWeight_of_not_adj G α hφne hnadj,
        lazyNeighborWeight_of_not_adj G α hzx hadj]

/-- **Locally finite automorphism lower bound**: If a graph automorphism `φ : G ≃g G` maps
`φ x = y` and shifts every vertex along an edge (`∀ z, G.Adj z (φ z)`), then the diagonal
transport along `φ` has cost `1`, yielding `0 ≤ lazyOllivierRicci G α x y`. -/
theorem zero_le_lazyOllivierRicci_of_iso (φ : G ≃g G) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {x y : V} (hφx : φ x = y)
    (hφadj : ∀ z : V, G.Adj z (φ z)) :
    0 ≤ lazyOllivierRicci G α x y := by
  classical
  have hxy : G.Adj x y := hφx ▸ hφadj x
  let Sx := ↥(insert x (G.neighborFinset x))
  let Sy := ↥(insert y (G.neighborFinset y))
  let wx : Sx → ℝ := fun u ↦ lazyNeighborWeight G α x u.1
  let wy : Sy → ℝ := fun v ↦ lazyNeighborWeight G α y v.1
  have hwx : MeasureTheory.IsWeightVec wx :=
    isWeightVec_lazyNeighborWeight_support G hα₀ hα₁ (G.degree_pos_of_adj hxy)
  have hmem_map : ∀ u : V, u ∈ insert x (G.neighborFinset x) ↔
      φ u ∈ insert y (G.neighborFinset y) := fun u ↦ by
    subst hφx
    simp only [Finset.mem_insert, G.mem_neighborFinset, φ.injective.eq_iff, φ.map_rel_iff]
  let e : Sx ≃ Sy :=
    { toFun := fun u ↦ ⟨φ u.1, (hmem_map u.1).1 u.2⟩
      invFun := fun v ↦ ⟨φ.symm v.1, (hmem_map (φ.symm v.1)).2 (by simp [v.2])⟩
      left_inv := fun u ↦ Subtype.ext (φ.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (φ.apply_symm_apply v.1) }
  let W : Sx → Sy → ℝ := fun u v ↦ if v = e u then wx u else 0
  have hW : MeasureTheory.IsDiscreteCoupling wx wy W := by
    refine ⟨fun u v ↦ ?_, fun u ↦ by simp [W], fun v ↦ ?_⟩
    · dsimp only [W]
      split_ifs
      · exact hwx.nonneg u
      · exact le_rfl
    · have hrew : ∀ u : Sx, W u v = if u = e.symm v then wx u else 0 := fun u ↦ by
        dsimp only [W]
        by_cases h : v = e u
        · rw [h]; simp
        · have h' : u ≠ e.symm v := fun heq ↦ h (by simp [heq])
          simp [h, h']
      simp only [hrew, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hv : (e.symm v).1 = φ.symm v.1 := rfl
      dsimp only [wx, wy]
      rw [hv, ← lazyNeighborWeight_iso G φ α x (φ.symm v.1), hφx, φ.apply_symm_apply]
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    (p := 1) one_ne_zero ENNReal.one_ne_top
    (fun u : Sx ↦ G.toGraphMetric u.1) (fun v : Sy ↦ G.toGraphMetric v.1) hW
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
  rw [← lazyNeighborMeasure_eq_finiteProbMeasure G hα₁ (G.degree_pos_of_adj hxy),
    ← lazyNeighborMeasure_eq_finiteProbMeasure G hα₁ (G.degree_pos_of_adj hxy.symm)] at hle
  have hcost :
      (∑ u : Sx, ∑ v : Sy,
        ENNReal.ofReal (W u v) * EDist.edist (G.toGraphMetric u.1) (G.toGraphMetric v.1)) = 1 := by
    have hrow : ∀ u : Sx,
        (∑ v : Sy,
          ENNReal.ofReal (W u v) * EDist.edist (G.toGraphMetric u.1) (G.toGraphMetric v.1)) =
          ENNReal.ofReal (wx u) := fun u ↦ by
      rw [Finset.sum_eq_single (e u)]
      · have hdist1 : EDist.edist (G.toGraphMetric u.1) (G.toGraphMetric (e u).1) = 1 := by
          have hadj : G.Adj u.1 (e u).1 := hφadj u.1
          rw [edist_toGraphMetric_of_reachable G hadj.reachable,
            SimpleGraph.dist_eq_one_iff_adj.2 hadj, Nat.cast_one, ENNReal.ofReal_one]
        simp [W, hdist1]
      · intro v _ hve
        simp [W, hve]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ (e u)))
    simp_rw [hrow]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ hwx.nonneg u), hwx.sum_eq_one,
      ENNReal.ofReal_one]
  rw [hcost] at hle
  have hreal :
      (TauCeti.wassersteinEDist 1
        (lazyNeighborMeasure G α x) (lazyNeighborMeasure G α y)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
  rw [lazyOllivierRicci_of_adj G α hxy]
  linarith

/-- **Locally finite zero-curvature criterion**: If a graph automorphism `φ : G ≃g G` maps
`φ x = y` with `∀ z, G.Adj z (φ z)` and `f : V → ℝ` is a `1`-Lipschitz potential with constant
unit drop `f z - f (φ z) = 1`, then `lazyOllivierRicci G α x y = 0`. -/
theorem lazyOllivierRicci_eq_zero_of_iso_lipschitz (φ : G ≃g G) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {x y : V} (hφx : φ x = y)
    (hφadj : ∀ z : V, G.Adj z (φ z)) {f : V → ℝ}
    (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) (hdrop : ∀ z : V, f z - f (φ z) = 1) :
    lazyOllivierRicci G α x y = 0 := by
  have hxy : G.Adj x y := hφx ▸ hφadj x
  refine lazyOllivierRicci_eq_of_le_of_ge G α x y ?_
    (zero_le_lazyOllivierRicci_of_iso G φ hα₀ hα₁ hφx hφadj)
  have hub := lazyOllivierRicci_le_of_lipschitz_locallyFinite G hα₀ hα₁ hxy hf
  have hdeg_pos : 0 < G.degree x := G.degree_pos_of_adj hxy
  have hdeg_eq : G.degree y = G.degree x := hφx ▸ degree_iso G φ x
  have hsum_y : (∑ z ∈ G.neighborFinset y, f z) = ∑ z ∈ G.neighborFinset x, f (φ z) := by
    rw [← hφx, neighborFinset_map_iso G φ x, Finset.sum_map]
    rfl
  have hval :
      α * (f x - f y) +
          ((1 - α) / (G.degree x : ℝ)) * (∑ z ∈ G.neighborFinset x, f z) -
          ((1 - α) / (G.degree y : ℝ)) * (∑ z ∈ G.neighborFinset y, f z) = 1 := by
    rw [← hφx, hdrop x, mul_one, hφx, hdeg_eq, hsum_y, add_sub_assoc, ← mul_sub,
      ← Finset.sum_sub_distrib]
    have hones : (∑ z ∈ G.neighborFinset x, (f z - f (φ z))) = (G.degree x : ℝ) := by
      simp_rw [hdrop]
      rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
    rw [hones, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hdeg_pos.ne'), add_sub_cancel]
  linarith

end LocallyFiniteBounds

/-! ### 3. Example 2.3(a): The Integer Lattice $\mathbb{Z}^d$ -/

section IntegerLattice

/-- **Example 2.3(a) ($\alpha$-Ollivier–Ricci curvature on $\mathbb{Z}^d$)**: Every edge of the
$d$-dimensional integer lattice `SimpleGraph.intLatticeGraph d` has $\alpha$-Ollivier–Ricci
curvature $\kappa^\alpha(x, y) = 0$ for every $\alpha \in [0, 1]$. -/
theorem example_intLatticeGraph_lazyOllivierRicci_eq_zero {d : ℕ} {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {x y : Fin d → ℤ}
    (hxy : (SimpleGraph.intLatticeGraph d).Adj x y) :
    lazyOllivierRicci (SimpleGraph.intLatticeGraph d) α x y = 0 := by
  let φ : SimpleGraph.intLatticeGraph d ≃g SimpleGraph.intLatticeGraph d :=
    SimpleGraph.intLatticeTranslateIso (y - x)
  have hφx : φ x = y := by
    simp [φ, add_sub_cancel]
  have hφadj : ∀ z : Fin d → ℤ, (SimpleGraph.intLatticeGraph d).Adj z (φ z) := fun z ↦ by
    rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one] at hxy ⊢
    have hsub : z - (z + (y - x)) = x - y := by abel
    simpa [φ, intL1Dist_def, hsub] using hxy
  obtain ⟨i, _, habs⟩ := SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord.1 hxy
  let s : ℝ := ((x i - y i : ℤ) : ℝ)
  let f : (Fin d → ℤ) → ℝ := fun z ↦ s * (z i : ℝ)
  have hs_abs : |s| = 1 := by
    dsimp only [s]
    exact_mod_cast habs
  have hlip : ∀ a b : Fin d → ℤ, (SimpleGraph.intLatticeGraph d).Adj a b → |f a - f b| ≤ 1 := by
    intro a b hab
    have hcoord : |a i - b i| ≤ 1 := by
      rw [SimpleGraph.intLatticeGraph_adj] at hab
      calc
        |a i - b i| ≤ ∑ j : Fin d, |a j - b j| :=
          Finset.single_le_sum (f := fun j : Fin d ↦ |a j - b j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        _ = 1 := hab
    have hcoord_real : |(a i : ℝ) - (b i : ℝ)| ≤ 1 := by
      exact_mod_cast hcoord
    calc
      |f a - f b| = |s * ((a i : ℝ) - (b i : ℝ))| := by
        dsimp only [f]; rw [← mul_sub]
      _ = |s| * |(a i : ℝ) - (b i : ℝ)| := abs_mul s _
      _ = |(a i : ℝ) - (b i : ℝ)| := by rw [hs_abs, one_mul]
      _ ≤ 1 := hcoord_real
  have hdrop : ∀ z : Fin d → ℤ, f z - f (φ z) = 1 := fun z ↦ by
    have hsq_int : (x i - y i) ^ 2 = 1 := by
      rw [← sq_abs, habs, one_pow]
    have hsq : s ^ 2 = 1 := by
      dsimp only [s]
      exact_mod_cast hsq_int
    have hdiff : (z i : ℝ) - ((φ z) i : ℝ) = s := by
      dsimp only [φ, s]
      simp only [SimpleGraph.intLatticeTranslateIso_apply, Pi.add_apply, Pi.sub_apply,
        Int.cast_add, Int.cast_sub]
      ring
    dsimp only [f]
    rw [← mul_sub, hdiff, ← sq, hsq]
  exact lazyOllivierRicci_eq_zero_of_iso_lipschitz (SimpleGraph.intLatticeGraph d) φ hα₀ hα₁
    hφx hφadj hlip hdrop

/-- **Example 2.3(a) (Non-lazy Ollivier–Ricci curvature on $\mathbb{Z}^d$)**: Every edge of the
$d$-dimensional integer lattice `SimpleGraph.intLatticeGraph d` has Ollivier–Ricci curvature
$\kappa(x, y) = 0$. -/
theorem example_intLatticeGraph_ollivierRicci_eq_zero {d : ℕ} {x y : Fin d → ℤ}
    (hxy : (SimpleGraph.intLatticeGraph d).Adj x y) :
    (SimpleGraph.intLatticeGraph d).ollivierRicci x y = 0 := by
  rw [← lazyOllivierRicci_zero]
  exact example_intLatticeGraph_lazyOllivierRicci_eq_zero le_rfl zero_le_one hxy

end IntegerLattice

end Papers.arxiv_2407_06197
