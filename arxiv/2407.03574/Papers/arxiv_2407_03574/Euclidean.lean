module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ery Arias-Castro, Elizabeth Coda, "An
   Axiomatic Definition of Hierarchical Clustering", arXiv:2407.03574 (v1),
   https://arxiv.org/abs/2407.03574v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03574.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Internally Connected Partition Property of Euclidean Spaces

Formalization of the internally connected partition property (Section 4.1) and
Appendix B (Proposition 5) of Ery Arias-Castro and Elizabeth Coda,
*An Axiomatic Definition of Hierarchical Clustering* (`arXiv:2407.03574v1`):

- `HasInternallyConnectedPartitionProperty`: existence at every scale $r > 0$ of a locally finite
  partition into regular connected cells with connected interior, diameter at most $r$, and the
  internally connected property;
- `shiftGridOrigin` and `shiftGridCell`: the shifted brick-wall lattice partition of
  $\mathbb{R}^d$ (using dyadic shifts $1 / 2^d$ at inductive step $d + 1$, coinciding with $1 / 2$
  in $\mathbb{R}^2$, so adjacent layers always share full-dimensional facets);
- `hasInternallyConnectedProperty_shiftGridCell`: inductive proof that the shifted brick-wall
  grid has the internally connected property in every dimension $d \in \mathbb{N}$;
- `hasInternallyConnectedPartitionProperty_euclideanSpace`: scaling the shifted grid to diameter
  at most $r$ establishes that every Euclidean space $\mathbb{R}^d$ has the internally connected
  partition property.

## Main declarations

- `Papers.arxiv_2407_03574.HasInternallyConnectedPartitionProperty`
- `Papers.arxiv_2407_03574.shiftGridOrigin`, `Papers.arxiv_2407_03574.shiftGridCell`
- `Papers.arxiv_2407_03574.pairwiseDisjoint_shiftGridCell`,
  `Papers.arxiv_2407_03574.iUnion_shiftGridCell`,
  `Papers.arxiv_2407_03574.locallyFinite_shiftGridCell`
- `Papers.arxiv_2407_03574.isConnected_shiftGridCell`,
  `Papers.arxiv_2407_03574.interior_shiftGridCell`,
  `Papers.arxiv_2407_03574.isConnected_interior_shiftGridCell`,
  `Papers.arxiv_2407_03574.closure_shiftGridCell`,
  `Papers.arxiv_2407_03574.shiftGridCell_subset_closure_interior`
- `Papers.arxiv_2407_03574.isBounded_shiftGridCell`,
  `Papers.arxiv_2407_03574.diam_shiftGridCell_le`
- `Papers.arxiv_2407_03574.hasInternallyConnectedProperty_shiftGridCell`
- `Papers.arxiv_2407_03574.hasInternallyConnectedPartitionProperty_euclideanSpace`
-/

public section

namespace Papers.arxiv_2407_03574

open Function

/-! ### Internally Connected Partition Property -/

section PartitionProperty

universe u

/-- A metric space $\Omega$ has the internally connected partition property if it is connected and
for every $r > 0$ there exists a locally finite partition $\{A_i\}$ of $\Omega$ having the
internally connected property such that each cell $A_i$ is connected with connected interior,
satisfies $A_i \subseteq \overline{\mathrm{int}(A_i)}$, and is bounded with diameter at most
$r$. -/
def HasInternallyConnectedPartitionProperty (Ω : Type u) [MetricSpace Ω] : Prop :=
  ConnectedSpace Ω ∧
    ∀ r > (0 : ℝ), ∃ (ι : Type u) (A : ι → Set Ω),
      Pairwise (Disjoint on A) ∧ (⋃ i, A i) = Set.univ ∧ LocallyFinite A ∧
      HasInternallyConnectedProperty (Set.range A) ∧
      (∀ i, IsConnected (A i)) ∧ (∀ i, IsConnected (interior (A i))) ∧
      (∀ i, A i ⊆ closure (interior (A i))) ∧
      (∀ i, Bornology.IsBounded (A i) ∧ Metric.diam (A i) ≤ r)

lemma hasInternallyConnectedPartitionProperty_def (Ω : Type u) [MetricSpace Ω] :
    HasInternallyConnectedPartitionProperty Ω =
      (ConnectedSpace Ω ∧
        ∀ r > (0 : ℝ), ∃ (ι : Type u) (A : ι → Set Ω),
          Pairwise (Disjoint on A) ∧ (⋃ i, A i) = Set.univ ∧ LocallyFinite A ∧
          HasInternallyConnectedProperty (Set.range A) ∧
          (∀ i, IsConnected (A i)) ∧ (∀ i, IsConnected (interior (A i))) ∧
          (∀ i, A i ⊆ closure (interior (A i))) ∧
          (∀ i, Bornology.IsBounded (A i) ∧ Metric.diam (A i) ≤ r)) := by rfl

lemma hasInternallyConnectedPartitionProperty_iff {Ω : Type u} [MetricSpace Ω] :
    HasInternallyConnectedPartitionProperty Ω ↔
      ConnectedSpace Ω ∧
        ∀ r > (0 : ℝ), ∃ (ι : Type u) (A : ι → Set Ω),
          Pairwise (Disjoint on A) ∧ (⋃ i, A i) = Set.univ ∧ LocallyFinite A ∧
          HasInternallyConnectedProperty (Set.range A) ∧
          (∀ i, IsConnected (A i)) ∧ (∀ i, IsConnected (interior (A i))) ∧
          (∀ i, A i ⊆ closure (interior (A i))) ∧
          (∀ i, Bornology.IsBounded (A i) ∧ Metric.diam (A i) ≤ r) := Iff.rfl

end PartitionProperty

/-! ### Shifted Brick-Wall Grid in $\mathbb{R}^d$ -/

section ShiftedGrid

/-- The shifted lattice origin in $\mathbb{R}^d$ indexed by $k \in \mathbb{Z}^d$, defined
recursively by setting the origin to $0$ in dimension $0$ and, in dimension $d + 1$, shifting the
first $d$ coordinates by $-1 / 2^d$ precisely when the last integer coordinate $k_d$ is odd. -/
noncomputable def shiftGridOrigin : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℝ)
  | 0, _ => fun _ => 0
  | d + 1, k =>
      let kd := k (Fin.last d)
      let k' := Fin.init k
      Fin.lastCases (kd : ℝ) fun j =>
        if Even kd then shiftGridOrigin d k' j else shiftGridOrigin d k' j - 1 / 2 ^ d

@[simp] lemma shiftGridOrigin_zero (k : Fin 0 → ℤ) (i : Fin 0) :
    shiftGridOrigin 0 k i = 0 := by rfl

@[simp] lemma shiftGridOrigin_succ_last (d : ℕ) (k : Fin (d + 1) → ℤ) :
    shiftGridOrigin (d + 1) k (Fin.last d) = (k (Fin.last d) : ℝ) := by simp [shiftGridOrigin]

@[simp] lemma shiftGridOrigin_succ_castSucc (d : ℕ) (k : Fin (d + 1) → ℤ) (j : Fin d) :
    shiftGridOrigin (d + 1) k (Fin.castSucc j) =
      if Even (k (Fin.last d)) then shiftGridOrigin d (Fin.init k) j
      else shiftGridOrigin d (Fin.init k) j - 1 / 2 ^ d := by simp [shiftGridOrigin]

/-- The half-open unit hypercube $[o_k, o_k + 1)$ in $\mathbb{R}^d$ anchored at
`shiftGridOrigin d k`. -/
def shiftGridCell (d : ℕ) (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, shiftGridOrigin d k i ≤ x i ∧ x i < shiftGridOrigin d k i + 1}

lemma shiftGridCell_def (d : ℕ) (k : Fin d → ℤ) :
    shiftGridCell d k =
      {x | ∀ i, shiftGridOrigin d k i ≤ x i ∧ x i < shiftGridOrigin d k i + 1} := by
  rfl

@[simp, grind =] lemma mem_shiftGridCell {d : ℕ} {k : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ shiftGridCell d k ↔
      ∀ i, shiftGridOrigin d k i ≤ x i ∧ x i < shiftGridOrigin d k i + 1 := Iff.rfl

private lemma continuous_coord {d : ℕ} (i : Fin d) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) => x i :=
  PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i

private lemma dist_le_of_coord_bound {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} {C : ℝ}
    (hC : 0 ≤ C) (hcoord : ∀ i, |x i - y i| ≤ C) :
    dist x y ≤ C * Real.sqrt d := by
  rw [EuclideanSpace.dist_eq]
  have hsum : (∑ i : Fin d, dist (x i) (y i) ^ 2) ≤ (d : ℝ) * C ^ 2 := by
    calc (∑ i : Fin d, dist (x i) (y i) ^ 2) ≤ ∑ _ : Fin d, C ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [Real.dist_eq]
            exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hC]; exact hcoord i)
      _ = (d : ℝ) * C ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, dist (x i) (y i) ^ 2) ≤ Real.sqrt ((d : ℝ) * C ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = C * Real.sqrt d := by rw [mul_comm, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

private lemma continuous_toLp2 {d : ℕ} :
    Continuous (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by
  rw [Metric.continuous_iff]
  intro f ε hε
  refine ⟨ε / (Real.sqrt d + 1), div_pos hε (by positivity), fun g hg => ?_⟩
  have hb := dist_le_of_coord_bound (x := WithLp.toLp 2 g) (y := WithLp.toLp 2 f)
    (C := dist g f) dist_nonneg fun i => by rw [← Real.dist_eq]; exact dist_le_pi_dist g f i
  calc dist (WithLp.toLp 2 g) (WithLp.toLp 2 f) ≤ dist g f * Real.sqrt d := hb
    _ ≤ (ε / (Real.sqrt d + 1)) * Real.sqrt d :=
        mul_le_mul_of_nonneg_right hg.le (Real.sqrt_nonneg d)
    _ < (ε / (Real.sqrt d + 1)) * (Real.sqrt d + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma dist_update_coord {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (δ : ℝ) :
    dist (WithLp.toLp 2 (update (WithLp.ofLp x) i (x i + δ))) x = |δ| := by
  rw [EuclideanSpace.dist_eq]
  have hsum :
      (∑ j : Fin d, dist ((WithLp.toLp 2 (update (WithLp.ofLp x) i (x i + δ))) j) (x j) ^ 2) =
        dist (x i + δ) (x i) ^ 2 := by
    rw [Fintype.sum_eq_single i]
    · dsimp only [WithLp.ofLp_toLp]; rw [update_self]
    · intro j hji; dsimp only [WithLp.ofLp_toLp]; rw [update_of_ne hji, dist_self, sq, zero_mul]
  rw [hsum, Real.dist_eq, add_sub_cancel_left, sq_abs, Real.sqrt_sq_eq_abs]

private lemma dist_update_two_coords {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂) (δ₁ δ₂ : ℝ) :
    dist (WithLp.toLp 2 (update (update (WithLp.ofLp x) i₁ (x i₁ + δ₁)) i₂ (x i₂ + δ₂))) x ≤
      |δ₁| + |δ₂| := by
  let z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (update (WithLp.ofLp x) i₁ (x i₁ + δ₁))
  have hz_eq :
      WithLp.toLp 2 (update (update (WithLp.ofLp x) i₁ (x i₁ + δ₁)) i₂ (x i₂ + δ₂)) =
        WithLp.toLp 2 (update (WithLp.ofLp z) i₂ (z i₂ + δ₂)) := by
    ext j; simp [z, update_of_ne hne.symm]
  calc dist (WithLp.toLp 2 (update (update (WithLp.ofLp x) i₁ (x i₁ + δ₁)) i₂ (x i₂ + δ₂))) x
      ≤ dist (WithLp.toLp 2 (update (update (WithLp.ofLp x) i₁ (x i₁ + δ₁)) i₂ (x i₂ + δ₂))) z +
          dist z x := dist_triangle _ z x
    _ = |δ₂| + |δ₁| := by rw [hz_eq, dist_update_coord, dist_update_coord]
    _ = |δ₁| + |δ₂| := add_comm _ _

private lemma pert_coord_mem {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hball : Metric.ball x ε ⊆ S)
    (i : Fin d) {δ : ℝ} (hδ : |δ| < ε) :
    WithLp.toLp 2 (update (WithLp.ofLp x) i (x i + δ)) ∈ S :=
  hball (by rw [Metric.mem_ball, dist_update_coord]; exact hδ)

private lemma isOpen_openBox {d : ℕ} (lo hi : Fin d → ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin d) | ∀ i, lo i < x i ∧ x i < hi i} := by
  have heq :
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, lo i < x i ∧ x i < hi i} =
        ⋂ i : Fin d, ((fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' Set.Ioo (lo i) (hi i)) := by
    ext x; simp
  rw [heq]; exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_coord i)

private lemma isConnected_coordBox {d : ℕ} (I : Fin d → Set ℝ)
    (hconvI : ∀ i, Convex ℝ (I i)) (hneI : ∀ i, (I i).Nonempty) :
    IsConnected {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I i} := by
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I i} :=
    fun x hx y hy a b ha hb hab i => hconvI i (hx i) (hy i) ha hb hab
  exact hconv.isConnected ⟨WithLp.toLp 2 fun i => (hneI i).choose, fun i => (hneI i).choose_spec⟩

private lemma isConnected_openBox {d : ℕ} (lo hi : Fin d → ℝ) (h : ∀ i, lo i < hi i) :
    IsConnected {x : EuclideanSpace ℝ (Fin d) | ∀ i, lo i < x i ∧ x i < hi i} :=
  isConnected_coordBox (fun i => Set.Ioo (lo i) (hi i)) (fun _ => convex_Ioo _ _)
    (fun i => Set.nonempty_Ioo.mpr (h i))

/-- Distinct lattice indices produce disjoint shifted grid cells. -/
theorem pairwiseDisjoint_shiftGridCell (d : ℕ) :
    Pairwise (Disjoint on shiftGridCell d) := by
  induction d with
  | zero => intro k k' hne; exact absurd (Subsingleton.elim k k') hne
  | succ d ih =>
      intro k k' hne; rw [onFun, Set.disjoint_left]; intro x hxk hxk'
      have hlast_k := hxk (Fin.last d); have hlast_k' := hxk' (Fin.last d)
      simp only [shiftGridOrigin_succ_last] at hlast_k hlast_k'
      have hlt₁ : k (Fin.last d) < k' (Fin.last d) + 1 := by
        exact_mod_cast hlast_k.1.trans_lt hlast_k'.2
      have hlt₂ : k' (Fin.last d) < k (Fin.last d) + 1 := by
        exact_mod_cast hlast_k'.1.trans_lt hlast_k.2
      have hlast_eq : k (Fin.last d) = k' (Fin.last d) := by omega
      have hinit_ne : Fin.init k ≠ Fin.init k' := fun hinit =>
        hne (by ext i; exact Fin.lastCases hlast_eq (fun j => congrFun hinit j) i)
      let shift : ℝ := if Even (k (Fin.last d)) then 0 else 1 / 2 ^ d
      let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j => x (Fin.castSucc j) + shift)
      have hmem : ∀ m : Fin (d + 1) → ℤ,
          m (Fin.last d) = k (Fin.last d) → x ∈ shiftGridCell (d + 1) m →
          y ∈ shiftGridCell d (Fin.init m) := by
        intro m hm hxm j; have hj := hxm (Fin.castSucc j)
        simp only [shiftGridOrigin_succ_castSucc, hm] at hj; dsimp [y, shift]
        by_cases hev : Even (k (Fin.last d)) <;> simp only [hev, ↓reduceIte] at hj ⊢ <;>
          constructor <;> linarith
      exact Set.disjoint_left.mp (ih hinit_ne) (hmem k rfl hxk) (hmem k' hlast_eq.symm hxk')

/-- The shifted grid cells cover all of $\mathbb{R}^d$. -/
theorem iUnion_shiftGridCell (d : ℕ) :
    (⋃ k, shiftGridCell d k) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  induction d with
  | zero => exact ⟨fun _ => 0, fun i => Fin.elim0 i⟩
  | succ d ih =>
      let kd : ℤ := ⌊x (Fin.last d)⌋
      let shift : ℝ := if Even kd then 0 else 1 / 2 ^ d
      let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j => x (Fin.castSucc j) + shift)
      rcases ih y with ⟨k', hyk'⟩
      refine ⟨Fin.snoc k' kd, fun i => Fin.lastCases ?_ ?_ i⟩
      · simp only [shiftGridOrigin_succ_last, Fin.snoc_last]
        exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
      · intro j; simp only [shiftGridOrigin_succ_castSucc, Fin.snoc_last, Fin.init_snoc]
        have hj := hyk' j; dsimp [y, shift] at hj
        by_cases hev : Even kd <;> simp only [hev, ↓reduceIte] at hj ⊢ <;> constructor <;> linarith

/-- Every shifted grid cell is convex and hence connected. -/
theorem isConnected_shiftGridCell (d : ℕ) (k : Fin d → ℤ) :
    IsConnected (shiftGridCell d k) :=
  isConnected_coordBox (fun i => Set.Ico (shiftGridOrigin d k i) (shiftGridOrigin d k i + 1))
    (fun _ => convex_Ico _ _) (fun i => Set.nonempty_Ico.mpr (by linarith))

/-- The interior of a shifted grid cell is the corresponding open unit hypercube. -/
theorem interior_shiftGridCell (d : ℕ) (k : Fin d → ℤ) :
    interior (shiftGridCell d k) =
      {x | ∀ i, shiftGridOrigin d k i < x i ∧ x i < shiftGridOrigin d k i + 1} := by
  apply Set.Subset.antisymm
  · intro x hx; rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    rcases hx with ⟨ε, hε, hball⟩; intro i
    refine ⟨?_, (hball (Metric.mem_ball_self hε) i).2⟩
    have hy := (pert_coord_mem hball i (δ := -ε / 2)
      (by rw [abs_of_neg (by linarith)]; linarith) i).1
    simp only [update_self] at hy; linarith
  · exact interior_maximal (fun _ hx i => ⟨(hx i).1.le, (hx i).2⟩)
      (isOpen_openBox (shiftGridOrigin d k) (fun i => shiftGridOrigin d k i + 1))

/-- The interior of every shifted grid cell is connected. -/
theorem isConnected_interior_shiftGridCell (d : ℕ) (k : Fin d → ℤ) :
    IsConnected (interior (shiftGridCell d k)) := by
  rw [interior_shiftGridCell]
  exact isConnected_openBox (d := d) (shiftGridOrigin d k) (fun i => shiftGridOrigin d k i + 1)
    (fun i => by linarith)

private lemma closedBox_subset_closure_openBox {d : ℕ} (o : Fin d → ℝ) :
    {x : EuclideanSpace ℝ (Fin d) | ∀ i, o i ≤ x i ∧ x i ≤ o i + 1} ⊆
      closure {x : EuclideanSpace ℝ (Fin d) | ∀ i, o i < x i ∧ x i < o i + 1} := by
  intro x hx
  let m : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => o i + 1 / 2)
  refine mem_closure_of_tendsto (b := Filter.atTop)
      (f := fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • x + (1 / ((n : ℝ) + 2)) • m) ?_ ?_
  · have ht : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat 1) using 2 with n
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have hlim :=
      (Filter.Tendsto.smul ((tendsto_const_nhds (x := (1 : ℝ))).sub ht)
        (tendsto_const_nhds (x := x))).add
      (Filter.Tendsto.smul ht (tendsto_const_nhds (x := m)))
    rwa [sub_zero, one_smul, zero_smul, add_zero] at hlim
  · filter_upwards with n i
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have ht_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hn_pos
    have ht_lt : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hn_pos]; linarith
    have h1t_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := sub_pos.mpr ht_lt
    have hxi := hx i
    change o i < (1 - 1 / ((n : ℝ) + 2)) * x i + (1 / ((n : ℝ) + 2)) * (o i + 1 / 2) ∧
      (1 - 1 / ((n : ℝ) + 2)) * x i + (1 / ((n : ℝ) + 2)) * (o i + 1 / 2) < o i + 1
    exact ⟨by nlinarith, by nlinarith⟩

/-- The closure of a shifted grid cell is the corresponding closed unit hypercube. -/
theorem closure_shiftGridCell (d : ℕ) (k : Fin d → ℤ) :
    closure (shiftGridCell d k) =
      {x | ∀ i, shiftGridOrigin d k i ≤ x i ∧ x i ≤ shiftGridOrigin d k i + 1} := by
  apply Set.Subset.antisymm
  · refine closure_minimal (fun _ hx i => ⟨(hx i).1, (hx i).2.le⟩) ?_
    have heq :
        {x : EuclideanSpace ℝ (Fin d) |
            ∀ i, shiftGridOrigin d k i ≤ x i ∧ x i ≤ shiftGridOrigin d k i + 1} =
          ⋂ i : Fin d, ((fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹'
            Set.Icc (shiftGridOrigin d k i) (shiftGridOrigin d k i + 1)) := by ext x; simp
    rw [heq]; exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_coord i)
  · calc {x : EuclideanSpace ℝ (Fin d) |
            ∀ i, shiftGridOrigin d k i ≤ x i ∧ x i ≤ shiftGridOrigin d k i + 1}
        ⊆ closure {x | ∀ i, shiftGridOrigin d k i < x i ∧ x i < shiftGridOrigin d k i + 1} :=
          closedBox_subset_closure_openBox (shiftGridOrigin d k)
      _ = closure (interior (shiftGridCell d k)) := by rw [interior_shiftGridCell]
      _ ⊆ closure (shiftGridCell d k) := closure_mono interior_subset

/-- Every shifted grid cell is regular, i.e., contained in the closure of its interior. -/
theorem shiftGridCell_subset_closure_interior (d : ℕ) (k : Fin d → ℤ) :
    shiftGridCell d k ⊆ closure (interior (shiftGridCell d k)) := by
  rw [interior_shiftGridCell]
  intro x hx
  exact closedBox_subset_closure_openBox (shiftGridOrigin d k) fun i => ⟨(hx i).1, (hx i).2.le⟩

/-- Every shifted grid cell is bounded. -/
theorem isBounded_shiftGridCell (d : ℕ) (k : Fin d → ℤ) :
    Bornology.IsBounded (shiftGridCell d k) := by
  let m : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => shiftGridOrigin d k i + 1 / 2)
  refine (Metric.isBounded_closedBall (x := m) (r := Real.sqrt d)).subset fun x hx => ?_
  rw [Metric.mem_closedBall]
  simpa using dist_le_of_coord_bound zero_le_one fun i => by
    have hxi := hx i; dsimp [m]; rw [abs_le]; constructor <;> linarith

/-- Every shifted grid cell in $\mathbb{R}^d$ has diameter at most $\sqrt{d}$. -/
theorem diam_shiftGridCell_le (d : ℕ) (k : Fin d → ℤ) :
    Metric.diam (shiftGridCell d k) ≤ Real.sqrt d := by
  refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg d) fun x hx y hy => ?_
  simpa using dist_le_of_coord_bound zero_le_one fun i => by
    have hxi := hx i; have hyi := hy i; rw [abs_le]; constructor <;> linarith

private lemma shiftGridOrigin_bounds :
    ∀ (d : ℕ) (k : Fin d → ℤ) (i : Fin d),
      (k i : ℝ) - (d : ℝ) ≤ shiftGridOrigin d k i ∧ shiftGridOrigin d k i ≤ (k i : ℝ)
  | 0, _, i => Fin.elim0 i
  | d + 1, k, i => by
      refine Fin.lastCases ?_ ?_ i
      · simp only [shiftGridOrigin_succ_last, Nat.cast_add, Nat.cast_one]; constructor <;> linarith
      · intro j; simp only [shiftGridOrigin_succ_castSucc, Nat.cast_add, Nat.cast_one]
        have ih := shiftGridOrigin_bounds d (Fin.init k) j
        dsimp [Fin.init] at ih
        have hpow : (0 : ℝ) < 1 / 2 ^ d := by positivity
        have hpow_le : (1 : ℝ) / 2 ^ d ≤ 1 := by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
        by_cases hev : Even (k (Fin.last d)) <;> simp only [hev, ↓reduceIte] <;>
          constructor <;> linarith

/-- The shifted grid partition is locally finite in $\mathbb{R}^d$. -/
theorem locallyFinite_shiftGridCell (d : ℕ) :
    LocallyFinite (shiftGridCell d) := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
  refine (Set.Finite.pi (t := fun i => Set.Icc ⌊x i - 2⌋ ⌈x i + 1 + (d : ℝ)⌉)
      fun i => Set.finite_Icc _ _).subset ?_
  rintro k ⟨y, hyk, hyball⟩ i _; rw [Metric.mem_ball] at hyball
  have hyi : |y i - x i| < 1 := by
    rw [← Real.dist_eq]; exact (PiLp.dist_apply_le y x i).trans_lt hyball
  rw [abs_lt] at hyi; have hcell := hyk i; have hbnd := shiftGridOrigin_bounds d k i
  rw [Set.mem_Icc]
  refine ⟨Int.floor_le_iff.mpr ?_, Int.le_ceil_iff.mpr ?_⟩ <;> (push_cast; linarith)

private lemma two_pow_pred_mul_shiftGridOrigin_sub_int :
    ∀ (n : ℕ) (a b : Fin n → ℤ) (r : Fin n),
      ∃ c : ℤ, (2 : ℝ) ^ (n - 1) * (shiftGridOrigin n a r - shiftGridOrigin n b r) = (c : ℝ)
  | 0, _, _, r => Fin.elim0 r
  | 1, a, b, r => by
      refine Fin.lastCases ?_ (fun s => Fin.elim0 s) r
      refine ⟨a (Fin.last 0) - b (Fin.last 0), ?_⟩
      change (2 : ℝ) ^ 0 *
          (shiftGridOrigin (0 + 1) a (Fin.last 0) - shiftGridOrigin (0 + 1) b (Fin.last 0)) = _
      rw [shiftGridOrigin_succ_last, shiftGridOrigin_succ_last]; push_cast; ring
  | n + 2, a, b, r => by
      refine Fin.lastCases ?_ ?_ r
      · refine ⟨(2 : ℤ) ^ (n + 1) * (a (Fin.last (n + 1)) - b (Fin.last (n + 1))), ?_⟩
        change (2 : ℝ) ^ (n + 1) *
            (shiftGridOrigin (n + 2) a (Fin.last (n + 1)) -
              shiftGridOrigin (n + 2) b (Fin.last (n + 1))) = _
        rw [shiftGridOrigin_succ_last, shiftGridOrigin_succ_last]; push_cast; ring
      · intro s
        rcases two_pow_pred_mul_shiftGridOrigin_sub_int (n + 1) (Fin.init a) (Fin.init b) s with
          ⟨c, hc⟩
        simp only [Nat.add_sub_cancel] at hc ⊢; simp only [shiftGridOrigin_succ_castSucc]
        have h2 : (2 : ℝ) ^ (n + 1) * (1 / 2 ^ (n + 1)) = 1 := by field_simp
        have hmul : (2 : ℝ) ^ (n + 1) *
            (shiftGridOrigin (n + 1) (Fin.init a) s - shiftGridOrigin (n + 1) (Fin.init b) s) =
            2 * (c : ℝ) := by rw [pow_succ', mul_assoc, hc]
        by_cases ha : Even (a (Fin.last (n + 1))) <;> by_cases hb : Even (b (Fin.last (n + 1)))
        · simp only [ha, hb, ↓reduceIte]; exact ⟨2 * c, by push_cast; exact hmul⟩
        · simp only [ha, hb, ↓reduceIte]
          exact ⟨2 * c + 1, by push_cast; linear_combination hmul + h2⟩
        · simp only [ha, hb, ↓reduceIte]
          exact ⟨2 * c - 1, by push_cast; linear_combination hmul - h2⟩
        · simp only [ha, hb, ↓reduceIte]; exact ⟨2 * c, by push_cast; linear_combination hmul⟩

private lemma shiftGridOrigin_sub_ne_one_of_succ {d : ℕ} {k k' : Fin (d + 1) → ℤ}
    (hk' : k' (Fin.last d) = k (Fin.last d) + 1) (j : Fin d) :
    shiftGridOrigin (d + 1) k (Fin.castSucc j) -
        shiftGridOrigin (d + 1) k' (Fin.castSucc j) ≠ 1 ∧
      shiftGridOrigin (d + 1) k' (Fin.castSucc j) -
        shiftGridOrigin (d + 1) k (Fin.castSucc j) ≠ 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Fin.pos j).ne' with ⟨m, rfl⟩
  rcases two_pow_pred_mul_shiftGridOrigin_sub_int (m + 1) (Fin.init k) (Fin.init k') j with ⟨c, hc⟩
  simp only [Nat.add_sub_cancel] at hc
  have h2 : (2 : ℝ) ^ (m + 1) * (1 / 2 ^ (m + 1)) = 1 := by field_simp
  have hmul : (2 : ℝ) ^ (m + 1) *
      (shiftGridOrigin (m + 1) (Fin.init k) j - shiftGridOrigin (m + 1) (Fin.init k') j) =
      2 * (c : ℝ) := by rw [pow_succ', mul_assoc, hc]
  have hpar : Even (k' (Fin.last (m + 1))) ↔ ¬Even (k (Fin.last (m + 1))) := by
    rw [hk', Int.even_add_one]
  have hodd : ∃ q : ℤ,
      (2 : ℝ) ^ (m + 1) *
          (shiftGridOrigin (m + 2) k (Fin.castSucc j) -
            shiftGridOrigin (m + 2) k' (Fin.castSucc j)) = ((2 * q + 1 : ℤ) : ℝ) := by
    simp only [shiftGridOrigin_succ_castSucc]
    by_cases hev : Even (k (Fin.last (m + 1)))
    · have hev' : ¬Even (k' (Fin.last (m + 1))) := fun h => hpar.mp h hev
      simp only [hev, hev', ↓reduceIte]; exact ⟨c, by push_cast; linear_combination hmul + h2⟩
    · have hev' : Even (k' (Fin.last (m + 1))) := hpar.mpr hev
      simp only [hev, hev', ↓reduceIte]; exact ⟨c - 1, by push_cast; linear_combination hmul - h2⟩
  rcases hodd with ⟨q, hq⟩
  have h2pow : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ']
  refine ⟨fun heq => ?_, fun heq => ?_⟩
  · rw [heq, mul_one] at hq; have hint : (2 : ℤ) ^ (m + 1) = 2 * q + 1 := by exact_mod_cast hq
    omega
  · have hneg : shiftGridOrigin (m + 2) k (Fin.castSucc j) -
        shiftGridOrigin (m + 2) k' (Fin.castSucc j) = -1 := by linarith
    rw [hneg, mul_neg_one] at hq
    have hint : -((2 : ℤ) ^ (m + 1)) = 2 * q + 1 := by exact_mod_cast hq
    omega

private lemma nonempty_closure_inter_of_isConnected_union {α : Type*} [TopologicalSpace α]
    {A B : Set α} (hA : A.Nonempty) (hB : B.Nonempty)
    (hconn : IsConnected (closure A ∪ closure B)) :
    (closure A ∩ closure B).Nonempty := by
  by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hdisj : Disjoint (closure A) (closure B) := Set.disjoint_iff_inter_eq_empty.mpr hempty
  rcases hA.mono subset_closure with ⟨a, ha⟩; rcases hB.mono subset_closure with ⟨b, hb⟩
  rcases hconn.isPreconnected (closure B)ᶜ (closure A)ᶜ
      (isOpen_compl_iff.mpr isClosed_closure) (isOpen_compl_iff.mpr isClosed_closure)
      (fun x _ => by_cases (fun hxB : x ∈ closure B => Or.inr fun hxA =>
        Set.disjoint_left.mp hdisj hxA hxB) Or.inl)
      ⟨a, Or.inl ha, Set.disjoint_left.mp hdisj ha⟩
      ⟨b, Or.inr hb, Set.disjoint_right.mp hdisj hb⟩ with ⟨x, hxAB, hxnotB, hxnotA⟩
  rcases hxAB with hxA | hxB
  · exact hxnotA hxA
  · exact hxnotB hxB

private lemma areNeighbors_shiftGridCell_same_last {d : ℕ}
    (ih : HasInternallyConnectedProperty (Set.range (shiftGridCell d)))
    {k k' : Fin (d + 1) → ℤ} (hlast : k (Fin.last d) = k' (Fin.last d))
    (hconn : IsConnected (closure (shiftGridCell (d + 1) k) ∪ closure (shiftGridCell (d + 1) k'))) :
    AreNeighbors (shiftGridCell (d + 1) k) (shiftGridCell (d + 1) k') := by
  let kd := k (Fin.last d)
  let σ : ℝ := if Even kd then 0 else -1 / 2 ^ d
  have hσ_k : ∀ j : Fin d,
      shiftGridOrigin (d + 1) k (Fin.castSucc j) = shiftGridOrigin d (Fin.init k) j + σ := by
    intro j; simp only [shiftGridOrigin_succ_castSucc, σ, kd]
    by_cases hev : Even (k (Fin.last d)) <;> simp [hev, sub_eq_add_neg, neg_div]
  have hσ_k' : ∀ j : Fin d,
      shiftGridOrigin (d + 1) k' (Fin.castSucc j) = shiftGridOrigin d (Fin.init k') j + σ := by
    intro j; simp only [shiftGridOrigin_succ_castSucc, σ, kd, ← hlast]
    by_cases hev : Even (k (Fin.last d)) <;> simp [hev, sub_eq_add_neg, neg_div]
  let π : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) :=
    fun x => WithLp.toLp 2 (fun j => x (Fin.castSucc j) - σ)
  have hπ_cont : Continuous π := continuous_toLp2.comp
    (continuous_pi fun j => (continuous_coord (Fin.castSucc j)).sub continuous_const)
  let A₀ := shiftGridCell d (Fin.init k); let B₀ := shiftGridCell d (Fin.init k')
  have hmem_iff : ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
      x ∈ closure (shiftGridCell (d + 1) k) ∪ closure (shiftGridCell (d + 1) k') ↔
        π x ∈ closure A₀ ∪ closure B₀ ∧
          (kd : ℝ) ≤ x (Fin.last d) ∧ x (Fin.last d) ≤ (kd : ℝ) + 1 := by
    intro x; dsimp only [A₀, B₀]
    simp only [closure_shiftGridCell, Set.mem_union, Set.mem_ofPred_eq, Fin.forall_fin_succ']
    constructor
    · rintro (⟨hj_x, hlast_x⟩ | ⟨hj_x, hlast_x⟩)
      · refine ⟨Or.inl fun j => ?_, by simpa [kd] using hlast_x⟩
        have hj := hj_x j; rw [hσ_k] at hj; dsimp [π]; constructor <;> linarith
      · refine ⟨Or.inr fun j => ?_, by simpa [kd, hlast] using hlast_x⟩
        have hj := hj_x j; rw [hσ_k'] at hj; dsimp [π]; constructor <;> linarith
    · rintro ⟨(hj_x | hj_x), hlast_x⟩
      · left; refine ⟨fun j => ?_, by simpa [kd] using hlast_x⟩
        have hj := hj_x j; dsimp [π] at hj; rw [hσ_k]; constructor <;> linarith
      · right; refine ⟨fun j => ?_, by simpa [kd, hlast] using hlast_x⟩
        have hj := hj_x j; dsimp [π] at hj; rw [hσ_k']; constructor <;> linarith
  have hproj_conn : IsConnected (closure A₀ ∪ closure B₀) := by
    have himg : π '' (closure (shiftGridCell (d + 1) k) ∪ closure (shiftGridCell (d + 1) k')) =
        closure A₀ ∪ closure B₀ := by
      ext u; simp only [Set.mem_image]
      refine ⟨by rintro ⟨x, hx, rfl⟩; exact ((hmem_iff x).mp hx).1, fun hu => ?_⟩
      let x : EuclideanSpace ℝ (Fin (d + 1)) :=
        WithLp.toLp 2 (Fin.lastCases (kd : ℝ) (fun j => u j + σ))
      have hπx : π x = u := by ext j; simp [π, x]
      exact ⟨x, (hmem_iff x).mpr ⟨hπx.symm ▸ hu, by simp [x]⟩, hπx⟩
    rw [← himg]; exact hconn.image π hπ_cont.continuousOn
  have hint₀ : IsConnected (interior (closure A₀ ∪ closure B₀)) :=
    areNeighbors_iff.mp
      (hasInternallyConnectedProperty_iff.mp ih A₀ ⟨Fin.init k, rfl⟩ B₀ ⟨Fin.init k', rfl⟩
        hproj_conn)
  have hint_eq :
      interior (closure (shiftGridCell (d + 1) k) ∪ closure (shiftGridCell (d + 1) k')) =
        {x | π x ∈ interior (closure A₀ ∪ closure B₀) ∧
          (kd : ℝ) < x (Fin.last d) ∧ x (Fin.last d) < (kd : ℝ) + 1} := by
    apply Set.Subset.antisymm
    · intro x hx; rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
      rcases hx with ⟨ε, hε, hball⟩; refine ⟨?_, ?_, ?_⟩
      · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
        refine ⟨ε, hε, fun u hu => ?_⟩; rw [Metric.mem_ball] at hu
        let y : EuclideanSpace ℝ (Fin (d + 1)) :=
          WithLp.toLp 2 (Fin.lastCases (x (Fin.last d)) (fun j => u j + σ))
        have hyx : dist y x < ε := by
          rw [EuclideanSpace.dist_eq] at hu ⊢
          have hsum : (∑ i : Fin (d + 1), dist (y i) (x i) ^ 2) =
              ∑ j : Fin d, dist (u j) ((π x) j) ^ 2 := by
            rw [Fin.sum_univ_castSucc, show dist (y (Fin.last d)) (x (Fin.last d)) ^ 2 = 0 by
              simp [y], add_zero]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hce : dist (y (Fin.castSucc j)) (x (Fin.castSucc j)) = dist (u j) ((π x) j) := by
              simp only [y, π, Fin.lastCases_castSucc, Real.dist_eq]; ring_nf
            rw [hce]
          rw [hsum]; exact hu
        have hπy : π y = u := by ext j; simp [π, y]
        rw [← hπy]; exact ((hmem_iff y).mp (hball hyx)).1
      · have hy := ((hmem_iff _).mp (pert_coord_mem hball (Fin.last d) (δ := -ε / 2)
          (by rw [abs_of_neg (by linarith)]; linarith))).2.1
        simp only [update_self] at hy; linarith
      · have hy := ((hmem_iff _).mp (pert_coord_mem hball (Fin.last d) (δ := ε / 2)
          (by rw [abs_of_pos (by linarith)]; linarith))).2.2
        simp only [update_self] at hy; linarith
    · refine interior_maximal (fun x hx => (hmem_iff x).mpr
          ⟨interior_subset hx.1, hx.2.1.le, hx.2.2.le⟩) ?_
      have heq : {x : EuclideanSpace ℝ (Fin (d + 1)) |
          π x ∈ interior (closure A₀ ∪ closure B₀) ∧
            (kd : ℝ) < x (Fin.last d) ∧ x (Fin.last d) < (kd : ℝ) + 1} =
          (π ⁻¹' interior (closure A₀ ∪ closure B₀)) ∩
            ((fun x : EuclideanSpace ℝ (Fin (d + 1)) => x (Fin.last d)) ⁻¹'
              Set.Ioo (kd : ℝ) ((kd : ℝ) + 1)) := by ext x; simp
      rw [heq]; exact (isOpen_interior.preimage hπ_cont).inter
        (isOpen_Ioo.preimage (continuous_coord (Fin.last d)))
  rw [areNeighbors_def, hint_eq]
  let embed : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun p => WithLp.toLp 2 (Fin.lastCases p.2 (fun j => p.1 j + σ))
  have hembed_cont : Continuous embed := by
    refine continuous_toLp2.comp (continuous_pi fun i => ?_)
    induction i using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact continuous_snd
    | cast j => simp only [Fin.lastCases_castSucc]
                exact ((continuous_coord j).comp continuous_fst).add continuous_const
  have himg2 :
      embed '' (interior (closure A₀ ∪ closure B₀) ×ˢ Set.Ioo (kd : ℝ) ((kd : ℝ) + 1)) =
        {x | π x ∈ interior (closure A₀ ∪ closure B₀) ∧
          (kd : ℝ) < x (Fin.last d) ∧ x (Fin.last d) < (kd : ℝ) + 1} := by
    ext x; simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioo, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      have hπe : π (embed (u, t)) = u := by ext j; simp [π, embed]
      rw [hπe]; exact ⟨hu, by simpa [embed] using ht⟩
    · rintro ⟨hu, ht⟩; refine ⟨(π x, x (Fin.last d)), ⟨hu, ht⟩, ?_⟩
      ext i; refine Fin.lastCases (by simp [embed]) (fun j => by simp [embed, π]) i
  rw [← himg2]
  exact (hint₀.prod (isConnected_Ioo (by linarith))).image embed hembed_cont.continuousOn

private lemma areNeighbors_shiftGridCell_succ_last {d : ℕ} {k k' : Fin (d + 1) → ℤ}
    (hk' : k' (Fin.last d) = k (Fin.last d) + 1)
    (hconn : IsConnected (closure (shiftGridCell (d + 1) k) ∪ closure (shiftGridCell (d + 1) k'))) :
    AreNeighbors (shiftGridCell (d + 1) k) (shiftGridCell (d + 1) k') := by
  let kd := k (Fin.last d)
  let o₁ : Fin d → ℝ := fun j => shiftGridOrigin (d + 1) k (Fin.castSucc j)
  let o₂ : Fin d → ℝ := fun j => shiftGridOrigin (d + 1) k' (Fin.castSucc j)
  let l : Fin d → ℝ := fun j => max (o₁ j) (o₂ j)
  let u : Fin d → ℝ := fun j => min (o₁ j + 1) (o₂ j + 1)
  rcases nonempty_closure_inter_of_isConnected_union
      (isConnected_shiftGridCell (d + 1) k).nonempty
      (isConnected_shiftGridCell (d + 1) k').nonempty hconn with ⟨z, hzk, hzk'⟩
  rw [closure_shiftGridCell] at hzk hzk'
  have hlu : ∀ j : Fin d, l j < u j := by
    intro j; have hzj₁ := hzk (Fin.castSucc j); have hzj₂ := hzk' (Fin.castSucc j)
    have hne := shiftGridOrigin_sub_ne_one_of_succ hk' j
    have h12 : o₁ j < o₂ j + 1 := lt_of_le_of_ne (by linarith) fun h => hne.1 (by linarith)
    have h21 : o₂ j < o₁ j + 1 := lt_of_le_of_ne (by linarith) fun h => hne.2 (by linarith)
    simp only [l, u, lt_min_iff, max_lt_iff]; exact ⟨⟨by linarith, h21⟩, ⟨h12, by linarith⟩⟩
  let loB : Fin (d + 1) → ℝ := Fin.lastCases (kd : ℝ) l
  let hiB : Fin (d + 1) → ℝ := Fin.lastCases ((kd : ℝ) + 2) u
  let bridge : Set (EuclideanSpace ℝ (Fin (d + 1))) := {x | ∀ i, loB i < x i ∧ x i < hiB i}
  have hbridge_sub :
      bridge ⊆ closure (shiftGridCell (d + 1) k) ∪ closure (shiftGridCell (d + 1) k') := by
    intro x hx; have hxlast := hx (Fin.last d); simp only [loB, hiB, Fin.lastCases_last] at hxlast
    by_cases hmid : x (Fin.last d) ≤ (kd : ℝ) + 1
    · left; rw [closure_shiftGridCell]
      refine Fin.lastCases
        (by simp only [shiftGridOrigin_succ_last]; exact ⟨hxlast.1.le, hmid⟩) fun j => ?_
      have hj := hx (Fin.castSucc j)
      simp only [loB, hiB, l, u, Fin.lastCases_castSucc, max_lt_iff, lt_min_iff] at hj
      exact ⟨hj.1.1.le, hj.2.1.le⟩
    · right; rw [closure_shiftGridCell]
      refine Fin.lastCases (by
        simp only [shiftGridOrigin_succ_last, hk', Int.cast_add, Int.cast_one]
        constructor <;> linarith) fun j => ?_
      have hj := hx (Fin.castSucc j)
      simp only [loB, hiB, l, u, Fin.lastCases_castSucc, max_lt_iff, lt_min_iff] at hj
      exact ⟨hj.1.2.le, hj.2.2.le⟩
  have hint_eq :
      interior (closure (shiftGridCell (d + 1) k) ∪ closure (shiftGridCell (d + 1) k')) =
        (interior (shiftGridCell (d + 1) k) ∪ bridge) ∪ interior (shiftGridCell (d + 1) k') := by
    apply Set.Subset.antisymm
    · intro x hx; rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
      rcases hx with ⟨ε, hε, hball⟩
      rcases lt_trichotomy (x (Fin.last d)) ((kd : ℝ) + 1) with hlt | heq | hgt
      · left; left; rw [interior_shiftGridCell]; refine Fin.lastCases ?_ fun j => ?_
        · simp only [shiftGridOrigin_succ_last]; refine ⟨?_, hlt⟩
          rcases pert_coord_mem hball (Fin.last d) (δ := -ε / 2)
              (by rw [abs_of_neg (by linarith)]; linarith) with hyA | hyB
          · rw [closure_shiftGridCell] at hyA; have h := hyA (Fin.last d)
            simp only [shiftGridOrigin_succ_last, update_self] at h; linarith
          · rw [closure_shiftGridCell] at hyB; have h := hyB (Fin.last d)
            simp only [shiftGridOrigin_succ_last, hk', Int.cast_add, Int.cast_one,
              update_self] at h; linarith
        · let δ : ℝ := min (ε / 2) (((kd : ℝ) + 1 - x (Fin.last d)) / 2)
          have hδ : 0 < δ := lt_min (by linarith) (by linarith)
          have hpert : ∀ s ∈ ({-δ, δ} : Set ℝ),
              o₁ j ≤ x (Fin.castSucc j) + s ∧ x (Fin.castSucc j) + s ≤ o₁ j + 1 := by
            intro s hs; have hs_abs : |s| = δ := by
              rcases hs with rfl | h
              · rw [abs_neg, abs_of_pos hδ]
              · rw [Set.mem_singleton_iff.mp h, abs_of_pos hδ]
            rcases pert_coord_mem hball (Fin.castSucc j) (δ := s)
                (by rw [hs_abs]; exact (min_le_left _ _).trans_lt (by linarith)) with hyA | hyB
            · rw [closure_shiftGridCell] at hyA; simpa [o₁] using hyA (Fin.castSucc j)
            · rw [closure_shiftGridCell] at hyB; have h := hyB (Fin.last d)
              simp only [shiftGridOrigin_succ_last, hk', Int.cast_add, Int.cast_one,
                update_of_ne (Fin.castSucc_ne_last j).symm] at h; linarith
          have hm := hpert (-δ) (by simp); have hp := hpert δ (by simp); constructor <;> linarith
      · left; right
        refine Fin.lastCases (by simp only [loB, hiB, Fin.lastCases_last]; constructor <;> linarith)
          fun j => ?_
        simp only [loB, hiB, Fin.lastCases_castSucc]
        let δ : ℝ := min (ε / 4) (1 / 4)
        have hδ : 0 < δ := lt_min (by linarith) (by linarith)
        have hboth : ∀ s ∈ ({-δ, δ} : Set ℝ),
            l j ≤ x (Fin.castSucc j) + s ∧ x (Fin.castSucc j) + s ≤ u j := by
          intro s hs; have hs_abs : |s| = δ := by
            rcases hs with rfl | h
            · rw [abs_neg, abs_of_pos hδ]
            · rw [Set.mem_singleton_iff.mp h, abs_of_pos hδ]
          let y (t : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
            WithLp.toLp 2 (update (update (WithLp.ofLp x) (Fin.castSucc j)
              (x (Fin.castSucc j) + s)) (Fin.last d) (x (Fin.last d) + t))
          have hy_ball : ∀ t : ℝ, |t| = δ → y t ∈ Metric.ball x ε := by
            intro t ht; rw [Metric.mem_ball]
            calc dist (y t) x ≤ |s| + |t| := dist_update_two_coords x (Fin.castSucc_ne_last j) s t
              _ = δ + δ := by rw [hs_abs, ht]
              _ ≤ ε / 4 + ε / 4 := add_le_add (min_le_left _ _) (min_le_left _ _)
              _ < ε := by linarith
          have hy₁A : y (-δ) ∈ closure (shiftGridCell (d + 1) k) := by
            rcases hball (hy_ball (-δ) (by rw [abs_neg, abs_of_pos hδ])) with hyA | hyB
            · exact hyA
            · rw [closure_shiftGridCell] at hyB; have h := hyB (Fin.last d)
              simp only [shiftGridOrigin_succ_last, hk', Int.cast_add, Int.cast_one, y,
                update_self, heq] at h; linarith
          have hy₂B : y δ ∈ closure (shiftGridCell (d + 1) k') := by
            rcases hball (hy_ball δ (abs_of_pos hδ)) with hyA | hyB
            · rw [closure_shiftGridCell] at hyA; have h := hyA (Fin.last d)
              simp only [shiftGridOrigin_succ_last, y, update_self, heq] at h; linarith
            · exact hyB
          rw [closure_shiftGridCell] at hy₁A hy₂B
          have h1 := hy₁A (Fin.castSucc j); have h2 := hy₂B (Fin.castSucc j)
          simp only [y, update_of_ne (Fin.castSucc_ne_last j), update_self] at h1 h2
          simp only [l, u, max_le_iff, le_min_iff]; exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
        have hm := hboth (-δ) (by simp); have hp := hboth δ (by simp); constructor <;> linarith
      · right; rw [interior_shiftGridCell]; refine Fin.lastCases ?_ fun j => ?_
        · simp only [shiftGridOrigin_succ_last, hk', Int.cast_add, Int.cast_one]; refine ⟨hgt, ?_⟩
          rcases pert_coord_mem hball (Fin.last d) (δ := ε / 2)
              (by rw [abs_of_pos (by linarith)]; linarith) with hyA | hyB
          · rw [closure_shiftGridCell] at hyA; have h := hyA (Fin.last d)
            simp only [shiftGridOrigin_succ_last, update_self] at h; linarith
          · rw [closure_shiftGridCell] at hyB; have h := hyB (Fin.last d)
            simp only [shiftGridOrigin_succ_last, hk', Int.cast_add, Int.cast_one,
              update_self] at h; linarith
        · let δ : ℝ := min (ε / 2) ((x (Fin.last d) - ((kd : ℝ) + 1)) / 2)
          have hδ : 0 < δ := lt_min (by linarith) (by linarith)
          have hpert : ∀ s ∈ ({-δ, δ} : Set ℝ),
              o₂ j ≤ x (Fin.castSucc j) + s ∧ x (Fin.castSucc j) + s ≤ o₂ j + 1 := by
            intro s hs; have hs_abs : |s| = δ := by
              rcases hs with rfl | h
              · rw [abs_neg, abs_of_pos hδ]
              · rw [Set.mem_singleton_iff.mp h, abs_of_pos hδ]
            rcases pert_coord_mem hball (Fin.castSucc j) (δ := s)
                (by rw [hs_abs]; exact (min_le_left _ _).trans_lt (by linarith)) with hyA | hyB
            · rw [closure_shiftGridCell] at hyA; have h := hyA (Fin.last d)
              simp only [shiftGridOrigin_succ_last,
                update_of_ne (Fin.castSucc_ne_last j).symm] at h; linarith
            · rw [closure_shiftGridCell] at hyB; simpa [o₂] using hyB (Fin.castSucc j)
          have hm := hpert (-δ) (by simp); have hp := hpert δ (by simp); constructor <;> linarith
    · exact Set.union_subset (Set.union_subset (interior_mono (subset_closure.trans
        Set.subset_union_left)) (interior_maximal hbridge_sub (isOpen_openBox loB hiB)))
        (interior_mono (subset_closure.trans Set.subset_union_right))
  have hbridge_conn : IsConnected bridge := isConnected_openBox loB hiB fun i =>
    Fin.lastCases (by simp only [loB, hiB, Fin.lastCases_last]; linarith)
      (fun j => by simp only [loB, hiB, Fin.lastCases_castSucc]; exact hlu j) i
  have hAB_inter : (interior (shiftGridCell (d + 1) k) ∩ bridge).Nonempty := by
    let pA : EuclideanSpace ℝ (Fin (d + 1)) :=
      WithLp.toLp 2 (Fin.lastCases ((kd : ℝ) + 1 / 2) (fun j => (l j + u j) / 2))
    refine ⟨pA, ?_, ?_⟩
    · rw [interior_shiftGridCell]
      refine Fin.lastCases
        (by simp only [shiftGridOrigin_succ_last, pA, Fin.lastCases_last]; constructor <;> linarith)
        fun j => ?_
      have hj := hlu j; have hlo := le_max_left (o₁ j) (o₂ j)
      have hhi := min_le_left (o₁ j + 1) (o₂ j + 1)
      simp only [pA, Fin.lastCases_castSucc]; constructor <;> linarith
    · refine Fin.lastCases
        (by simp only [loB, hiB, pA, Fin.lastCases_last]; constructor <;> linarith) fun j => ?_
      have hj := hlu j; simp only [loB, hiB, pA, Fin.lastCases_castSucc]; constructor <;> linarith
  have hB_inter :
      ((interior (shiftGridCell (d + 1) k) ∪ bridge) ∩
        interior (shiftGridCell (d + 1) k')).Nonempty := by
    let pB : EuclideanSpace ℝ (Fin (d + 1)) :=
      WithLp.toLp 2 (Fin.lastCases ((kd : ℝ) + 3 / 2) (fun j => (l j + u j) / 2))
    refine ⟨pB, Or.inr ?_, ?_⟩
    · refine Fin.lastCases
        (by simp only [loB, hiB, pB, Fin.lastCases_last]; constructor <;> linarith) fun j => ?_
      have hj := hlu j; simp only [loB, hiB, pB, Fin.lastCases_castSucc]; constructor <;> linarith
    · rw [interior_shiftGridCell]
      refine Fin.lastCases (by
        simp only [shiftGridOrigin_succ_last, hk', Int.cast_add, Int.cast_one, pB,
          Fin.lastCases_last]
        constructor <;> linarith) fun j => ?_
      have hj := hlu j; have hlo := le_max_right (o₁ j) (o₂ j)
      have hhi := min_le_right (o₁ j + 1) (o₂ j + 1)
      simp only [pB, Fin.lastCases_castSucc]; constructor <;> linarith
  rw [areNeighbors_def, hint_eq]
  exact ((isConnected_interior_shiftGridCell (d + 1) k).union hAB_inter hbridge_conn).union
    hB_inter (isConnected_interior_shiftGridCell (d + 1) k')

/-- The shifted brick-wall grid has the internally connected property in every dimension. -/
theorem hasInternallyConnectedProperty_shiftGridCell (d : ℕ) :
    HasInternallyConnectedProperty (Set.range (shiftGridCell d)) := by
  rw [hasInternallyConnectedProperty_iff]
  induction d with
  | zero =>
      rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ _; rw [Subsingleton.elim k k']
      exact areNeighbors_self_of_isConnected_interior
        (isConnected_interior_shiftGridCell 0 k') (shiftGridCell_subset_closure_interior 0 k')
  | succ d ih =>
      have ih' : HasInternallyConnectedProperty (Set.range (shiftGridCell d)) :=
        hasInternallyConnectedProperty_iff.mpr ih
      rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ hconn
      rcases nonempty_closure_inter_of_isConnected_union
          (isConnected_shiftGridCell (d + 1) k).nonempty
          (isConnected_shiftGridCell (d + 1) k').nonempty hconn with ⟨z, hzk, hzk'⟩
      rw [closure_shiftGridCell] at hzk hzk'
      have hlast_k := hzk (Fin.last d); have hlast_k' := hzk' (Fin.last d)
      simp only [shiftGridOrigin_succ_last] at hlast_k hlast_k'
      have hle₁ : k (Fin.last d) ≤ k' (Fin.last d) + 1 := by
        exact_mod_cast hlast_k.1.trans hlast_k'.2
      have hle₂ : k' (Fin.last d) ≤ k (Fin.last d) + 1 := by
        exact_mod_cast hlast_k'.1.trans hlast_k.2
      rcases (by omega : k (Fin.last d) = k' (Fin.last d) ∨ k' (Fin.last d) = k (Fin.last d) + 1 ∨
          k (Fin.last d) = k' (Fin.last d) + 1) with hlast | hk' | hk
      · exact areNeighbors_shiftGridCell_same_last ih' hlast hconn
      · exact areNeighbors_shiftGridCell_succ_last hk' hconn
      · exact (areNeighbors_shiftGridCell_succ_last hk (by simpa [Set.union_comm] using hconn)).symm

/-- Every Euclidean space $\mathbb{R}^d$ has the internally connected partition property. -/
theorem hasInternallyConnectedPartitionProperty_euclideanSpace (d : ℕ) :
    HasInternallyConnectedPartitionProperty (EuclideanSpace ℝ (Fin d)) := by
  rw [hasInternallyConnectedPartitionProperty_iff]
  refine ⟨inferInstance, fun r hr => ?_⟩
  let s : ℝ := r / (2 * Real.sqrt ((d : ℝ) + 1))
  have hs : 0 < s := div_pos hr (by positivity)
  let φ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) := Homeomorph.smulOfNeZero s hs.ne'
  let A : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) := fun k => φ '' shiftGridCell d k
  refine ⟨Fin d → ℤ, A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun k k' hne =>
      (Set.disjoint_image_iff φ.injective).mpr (pairwiseDisjoint_shiftGridCell d hne)
  · simp only [A, ← Set.image_iUnion, iUnion_shiftGridCell,
      Set.image_univ_of_surjective φ.surjective]
  · intro x; rcases locallyFinite_shiftGridCell d (φ.symm x) with ⟨U, hU, hfin⟩
    refine ⟨φ '' U, by simpa using φ.isOpenMap.image_mem_nhds hU, hfin.subset ?_⟩
    rintro k ⟨y, ⟨z, hzk, rfl⟩, w, hwU, hzw⟩; rw [← φ.injective hzw] at hzk; exact ⟨w, hzk, hwU⟩
  · rw [hasInternallyConnectedProperty_iff]
    rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ hconn
    have hconn' : IsConnected (closure (shiftGridCell d k) ∪ closure (shiftGridCell d k')) := by
      have himg : φ '' (closure (shiftGridCell d k) ∪ closure (shiftGridCell d k')) =
          closure (A k) ∪ closure (A k') := by simp [A, Set.image_union, Homeomorph.image_closure]
      rw [← himg] at hconn; exact φ.isConnected_image.mp hconn
    have hnb := hasInternallyConnectedProperty_iff.mp
      (hasInternallyConnectedProperty_shiftGridCell d) _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ hconn'
    rw [areNeighbors_def] at hnb ⊢
    have himg : φ '' interior (closure (shiftGridCell d k) ∪ closure (shiftGridCell d k')) =
        interior (closure (A k) ∪ closure (A k')) := by
      simp [A, Homeomorph.image_interior, Set.image_union, Homeomorph.image_closure]
    rw [← himg]; exact φ.isConnected_image.mpr hnb
  · exact fun k => φ.isConnected_image.mpr (isConnected_shiftGridCell d k)
  · intro k; dsimp only [A]; rw [← Homeomorph.image_interior]
    exact φ.isConnected_image.mpr (isConnected_interior_shiftGridCell d k)
  · intro k; dsimp only [A]; rw [← Homeomorph.image_interior, ← Homeomorph.image_closure]
    exact Set.image_mono (shiftGridCell_subset_closure_interior d k)
  · intro k
    have hdist_le : ∀ y₁ ∈ A k, ∀ y₂ ∈ A k, dist y₁ y₂ ≤ r := by
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
      have hstep : dist (φ x₁) (φ x₂) = s * dist x₁ x₂ := by
        change dist (s • x₁) (s • x₂) = s * dist x₁ x₂
        rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hs]
      have hx_dist : dist x₁ x₂ ≤ Real.sqrt d :=
        (Metric.dist_le_diam_of_mem (isBounded_shiftGridCell d k) hx₁ hx₂).trans
          (diam_shiftGridCell_le d k)
      calc dist (φ x₁) (φ x₂) = s * dist x₁ x₂ := hstep
        _ ≤ s * Real.sqrt ((d : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (hx_dist.trans (Real.sqrt_le_sqrt (by linarith))) hs.le
        _ = r / 2 := by
            dsimp [s]; have hpos : (0 : ℝ) < Real.sqrt ((d : ℝ) + 1) := by positivity
            field_simp [hpos.ne']
        _ ≤ r := by linarith
    refine ⟨?_, Metric.diam_le_of_forall_dist_le hr.le hdist_le⟩
    rcases (isConnected_shiftGridCell d k).nonempty with ⟨x₀, hx₀⟩
    refine (Metric.isBounded_closedBall (x := φ x₀) (r := r)).subset fun y hy => ?_
    rw [Metric.mem_closedBall]; exact hdist_le y hy (φ x₀) ⟨x₀, hx₀, rfl⟩

end ShiftedGrid

end Papers.arxiv_2407_03574
