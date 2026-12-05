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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2407_06197.Curvature

/-!
# Section 2.3 Examples (a) and (c): Cycle Graphs and Dumbbell Graphs

This module formalizes the cycle-graph and dumbbell-graph examples of Subsection 2.3 of
Bourni–Maroulas–Rengaswami (`arXiv:2407.06197v1`), together with the reusable unit-step
equivalence certificate for zero curvature:

1. **Reusable Zero-Curvature Certificate (`lazyOllivierRicci_eq_zero_of_equiv_step`)**:
   - Whenever an equivalence `τ : V ≃ V` transports $m_x^\alpha$ to $m_y^\alpha$ along edges of `G`
     on each of which a `1`-Lipschitz potential `f` drops by `1`, the $\alpha$-Ollivier–Ricci
     curvature is $\kappa^\alpha(x, y) = 0$.
2. **Subsection 2.3, Example (a) (`example_cycleGraph_lazyOllivierRicci_eq_zero`)**:
   - Every edge of the cycle graph $C_n$ (`SimpleGraph.cycleGraph n`) for $n \ge 6$ has curvature
     $\kappa^\alpha = 0$ for all $\alpha \in [0, 1]$.
3. **Subsection 2.3, Example (c) (`example_dumbbellGraph_lazyOllivierRicci`)**:
   - On the dumbbell graph `dumbbellGraph m n` consisting of two complete communities of sizes
     $m, n \ge 2$ joined by a single intercommunity edge $e = (\mathrm{inl}\,0, \mathrm{inr}\,0)$,
     $$\kappa^\alpha(e) = 2(1-\alpha)\left(\frac{1}{m} + \frac{1}{n} - 1\right),$$
     which is strictly negative for all $m, n \ge 3$ and $\alpha \in [0, 1)$
     (`example_dumbbellGraph_lazyOllivierRicci_neg`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_06197

open MeasureTheory SimpleGraph Set
open scoped BigOperators ENNReal NNReal Sym2

variable {V : Type*}

/-! ### 1. Reusable Zero-Curvature Certificate via Unit-Step Equivalence -/

/-- If an equivalence `τ : V ≃ V` pushes $m_x^\alpha$ to $m_y^\alpha$ (`∀ z, m_y(τ z) = m_x(z)`)
and every vertex `z` in the support of $m_x^\alpha$ is adjacent to `τ z` with `f z - f (τ z) = 1`
for a `1`-Lipschitz potential `f : V → ℝ`, then $\kappa^\alpha(x, y) = 0$. -/
theorem lazyOllivierRicci_eq_zero_of_equiv_step [Finite V] (G : SimpleGraph V) [G.LocallyFinite]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {x y : V} (hxy : G.Adj x y)
    {f : V → ℝ} (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1)
    (τ : V ≃ V) (hτ_weight : ∀ z, lazyNeighborWeight G α y (τ z) = lazyNeighborWeight G α x z)
    (hτ_adj : ∀ z, lazyNeighborWeight G α x z ≠ 0 → G.Adj z (τ z))
    (hτ_pot : ∀ z, lazyNeighborWeight G α x z ≠ 0 → f z - f (τ z) = 1) :
    lazyOllivierRicci G α x y = 0 := by
  cases nonempty_fintype V
  classical
  have hμ := isWeightVec_lazyNeighborWeight G hα₀ hα₁ (G.degree_pos_of_adj hxy)
  have hW := isDiscreteCoupling_equivCoupling τ
    (lazyNeighborWeight G α x) (lazyNeighborWeight G α y) hμ.nonneg hτ_weight
  have hdist : ∀ u v, equivCoupling τ (lazyNeighborWeight G α x) u v ≠ 0 →
      (G.dist u v : ℝ) ≤ f u - f v := by
    intro u v hne
    have hv : v = τ u := by
      by_contra h
      exact hne (equivCoupling_apply_of_ne τ (lazyNeighborWeight G α x) h)
    subst hv
    have hμu : lazyNeighborWeight G α x u ≠ 0 := fun h0 ↦
      hne (by rw [equivCoupling_apply_self, h0])
    rw [SimpleGraph.dist_eq_one_iff_adj.2 (hτ_adj u hμu), Nat.cast_one, hτ_pot u hμu]
  rw [lazyOllivierRicci_eq_of_lipschitz_and_coupling G hα₀ hα₁ hxy hf hW hdist,
    sum_mul_sub_eq_sum_coupling hW f]
  have hsum : (∑ u : V, ∑ v : V,
      equivCoupling τ (lazyNeighborWeight G α x) u v * (f u - f v)) = 1 := by
    have hrow : ∀ u : V,
        (∑ v : V, equivCoupling τ (lazyNeighborWeight G α x) u v * (f u - f v)) =
          lazyNeighborWeight G α x u := fun u ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (τ u))]
      have hz : ∑ v ∈ Finset.univ.erase (τ u),
          equivCoupling τ (lazyNeighborWeight G α x) u v * (f u - f v) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have hne : v ≠ τ u := (Finset.mem_erase.1 hv).1
          rw [equivCoupling_apply_of_ne τ (lazyNeighborWeight G α x) hne, zero_mul]
      rw [hz, add_zero]
      rw [equivCoupling_apply_self]
      by_cases h0 : lazyNeighborWeight G α x u = 0
      · simp [h0]
      · rw [hτ_pot u h0, mul_one]
    rw [Finset.sum_congr rfl fun u _ ↦ hrow u, hμ.sum_eq_one]
  rw [hsum, sub_self]

/-! ### 2. Subsection 2.3, Example (a): Cycle Graph $C_n$ for $n \ge 6$ -/

/-- Cyclic displacement from `u` to `z` in `Fin n` valued in `{0, …, n - 1}`. -/
def cycleShift (n : ℕ) (u z : Fin n) : ℕ :=
  if u.val ≤ z.val then z.val - u.val else z.val + n - u.val

/-- Kantorovich potential on the cycle graph $C_n$ ($n \ge 6$) along the directed edge
$(u, u + 1)$. -/
def cycleEdgePotential (n : ℕ) (u z : Fin n) : ℝ :=
  let k := cycleShift n u z
  if k = n - 1 then 0
  else if k = 0 then -1
  else if k = 1 then -2
  else if k = 2 then -3
  else if k = 3 then -2
  else -1

private lemma val_add_one_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) (z : Fin n) :
    (z + 1).val = if z.val + 1 = n then 0 else z.val + 1 := by
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  have hz : z.val < n := z.isLt
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma cycleShift_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (u z : Fin n) :
    (cycleShift n u (z + 1) = cycleShift n u z + 1 ∧ cycleShift n u z + 1 < n) ∨
      (cycleShift n u z = n - 1 ∧ cycleShift n u (z + 1) = 0) := by
  dsimp only [cycleShift]
  rw [val_add_one_eq hn z]
  have hu := u.isLt
  have hz := z.isLt
  split_ifs <;> omega

private lemma cycleGraph_adj_iff_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a b : Fin n) :
    (SimpleGraph.cycleGraph n).Adj a b ↔ a = b + 1 ∨ b = a + 1 := by
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [SimpleGraph.cycleGraph_adj']
  have hsub : ∀ x y : Fin n, (x - y).val = 1 ↔ x = y + 1 := fun x y ↦ by
    constructor
    · intro h
      have hxy : x - y = 1 := Fin.ext (by rw [h, h1])
      rw [sub_eq_iff_eq_add.1 hxy, add_comm]
    · rintro rfl
      rw [add_sub_cancel_left, h1]
  rw [hsub a b, hsub b a]

@[simp]
private lemma cycleShift_self {n : ℕ} (u : Fin n) : cycleShift n u u = 0 := by
  simp [cycleShift]

/-- `cycleEdgePotential n u` is `1`-Lipschitz on `SimpleGraph.cycleGraph n` for $n \ge 6$. -/
theorem lipschitz_cycleEdgePotential {n : ℕ} [NeZero n] (hn : 6 ≤ n) (u : Fin n) :
    ∀ a b : Fin n, (SimpleGraph.cycleGraph n).Adj a b →
      |cycleEdgePotential n u a - cycleEdgePotential n u b| ≤ 1 := by
  have hstep : ∀ z : Fin n,
      |cycleEdgePotential n u (z + 1) - cycleEdgePotential n u z| ≤ 1 := fun z ↦ by
    dsimp only [cycleEdgePotential]
    rcases cycleShift_add_one (by omega) u z with ⟨h1, hlt⟩ | ⟨h1, h2⟩
    · rw [h1]
      split_ifs <;> norm_num <;> omega
    · rw [h1, h2]
      split_ifs <;> norm_num <;> omega
  intro a b hab
  rcases (cycleGraph_adj_iff_add_one (by omega) a b).1 hab with rfl | rfl
  · exact hstep b
  · rw [abs_sub_comm]
    exact hstep a

/-- **Example 2.3(a) (p. 5)**: For $n \ge 6$ and any $\alpha \in [0, 1]$, every edge of the cycle
graph $C_n$ (`SimpleGraph.cycleGraph n`) has $\alpha$-Ollivier–Ricci curvature $\kappa^\alpha = 0$.
-/
theorem example_cycleGraph_lazyOllivierRicci_eq_zero {n : ℕ} (hn : 6 ≤ n) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {u v : Fin n}
    (huv : (SimpleGraph.cycleGraph n).Adj u v) :
    lazyOllivierRicci (SimpleGraph.cycleGraph n) α u v = 0 := by
  have : NeZero n := ⟨by omega⟩
  have hcore : ∀ w : Fin n,
      lazyOllivierRicci (SimpleGraph.cycleGraph n) α w (w + 1) = 0 := fun w ↦ by
    have hadj : (SimpleGraph.cycleGraph n).Adj w (w + 1) :=
      (cycleGraph_adj_iff_add_one (by omega) w (w + 1)).2 (Or.inr rfl)
    have hdeg : ∀ z : Fin n, ((SimpleGraph.cycleGraph n).degree z : ℝ) = 2 := fun z ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      exact_mod_cast SimpleGraph.cycleGraph_degree_three_le (v := z)
    let τ : Fin n ≃ Fin n := Equiv.addRight 1
    have hτ_adj : ∀ z : Fin n, (SimpleGraph.cycleGraph n).Adj z (τ z) := fun z ↦
      (cycleGraph_adj_iff_add_one (by omega) z (z + 1)).2 (Or.inr rfl)
    have hτ_weight : ∀ z : Fin n,
        lazyNeighborWeight (SimpleGraph.cycleGraph n) α (w + 1) (τ z) =
          lazyNeighborWeight (SimpleGraph.cycleGraph n) α w z := fun z ↦ by
      by_cases hzw : z = w
      · rw [hzw]
        change lazyNeighborWeight (SimpleGraph.cycleGraph n) α (w + 1) (w + 1) =
          lazyNeighborWeight (SimpleGraph.cycleGraph n) α w w
        rw [lazyNeighborWeight_self, lazyNeighborWeight_self]
      · have hτne : τ z ≠ w + 1 := fun h ↦ hzw ((add_left_inj 1).1 h)
        by_cases hadj_z : (SimpleGraph.cycleGraph n).Adj w z
        · have hadj_τ : (SimpleGraph.cycleGraph n).Adj (w + 1) (τ z) := by
            change (SimpleGraph.cycleGraph n).Adj (w + 1) (z + 1)
            rw [cycleGraph_adj_iff_add_one (by omega) (w + 1) (z + 1),
              add_left_inj 1, add_left_inj 1, ← cycleGraph_adj_iff_add_one (by omega) w z]
            exact hadj_z
          rw [lazyNeighborWeight_of_adj _ α hadj_τ, lazyNeighborWeight_of_adj _ α hadj_z,
            hdeg (w + 1), hdeg w]
        · have hnadj_τ : ¬ (SimpleGraph.cycleGraph n).Adj (w + 1) (τ z) := by
            intro h
            apply hadj_z
            change (SimpleGraph.cycleGraph n).Adj (w + 1) (z + 1) at h
            rw [cycleGraph_adj_iff_add_one (by omega) (w + 1) (z + 1),
              add_left_inj 1, add_left_inj 1, ← cycleGraph_adj_iff_add_one (by omega) w z] at h
            exact h
          rw [lazyNeighborWeight_of_not_adj _ α hτne hnadj_τ,
            lazyNeighborWeight_of_not_adj _ α hzw hadj_z]
    have hτ_pot : ∀ z : Fin n,
        lazyNeighborWeight (SimpleGraph.cycleGraph n) α w z ≠ 0 →
          cycleEdgePotential n w z - cycleEdgePotential n w (τ z) = 1 := fun z hnz ↦ by
      change cycleEdgePotential n w z - cycleEdgePotential n w (z + 1) = 1
      have hw := w.isLt
      have hz := z.isLt
      have hk1 : cycleShift n w (w + 1) = 1 := by
        rcases cycleShift_add_one (by omega) w w with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          simp only [cycleShift_self] at h1 <;> omega
      by_cases h0 : z = w
      · rw [h0]
        dsimp only [cycleEdgePotential]
        rw [cycleShift_self, hk1]
        split_ifs <;> norm_num <;> omega
      · by_cases hadjz : (SimpleGraph.cycleGraph n).Adj w z
        · rcases (cycleGraph_adj_iff_add_one (by omega) w z).1 hadjz with hwz | hzw
          · have hkn1 : cycleShift n w z = n - 1 := by
              have hval := congrArg Fin.val hwz
              rw [val_add_one_eq (by omega) z] at hval
              dsimp [cycleShift]
              split_ifs at hval ⊢ <;> omega
            have hk0 : cycleShift n w (z + 1) = 0 := by
              rw [← hwz, cycleShift_self]
            dsimp only [cycleEdgePotential]
            rw [hkn1, hk0]
            split_ifs <;> norm_num <;> omega
          · rw [hzw]
            have hk2 : cycleShift n w (w + 1 + 1) = 2 := by
              rcases cycleShift_add_one (by omega) w (w + 1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
            dsimp only [cycleEdgePotential]
            rw [hk1, hk2]
            split_ifs <;> norm_num <;> omega
        · exact absurd (lazyNeighborWeight_of_not_adj (SimpleGraph.cycleGraph n) α h0 hadjz) hnz
    exact lazyOllivierRicci_eq_zero_of_equiv_step (SimpleGraph.cycleGraph n) hα₀ hα₁ hadj
      (lipschitz_cycleEdgePotential hn w) τ hτ_weight (fun z _ ↦ hτ_adj z) hτ_pot
  rcases (cycleGraph_adj_iff_add_one (by omega) u v).1 huv with rfl | rfl
  · rw [lazyOllivierRicci_comm_of_adj (SimpleGraph.cycleGraph n) hα₀ hα₁ huv]
    exact hcore v
  · exact hcore u

/-! ### 3. Subsection 2.3, Example (c): Dumbbell Graph of Two Communities of Sizes $m, n$ -/

/-- Adjacency relation of the dumbbell graph on `Fin m ⊕ Fin n`. -/
def dumbbellAdj (m n : ℕ) [NeZero m] [NeZero n] : (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → Prop
  | Sum.inl i, Sum.inl j => i ≠ j
  | Sum.inr i, Sum.inr j => i ≠ j
  | Sum.inl i, Sum.inr j => i = 0 ∧ j = 0
  | Sum.inr i, Sum.inl j => i = 0 ∧ j = 0

/-- Decidability of `dumbbellAdj m n`. -/
instance instDecidableRelDumbbellAdj (m n : ℕ) [NeZero m] [NeZero n] :
    DecidableRel (dumbbellAdj m n)
  | Sum.inl i, Sum.inl j => inferInstanceAs (Decidable (i ≠ j))
  | Sum.inr i, Sum.inr j => inferInstanceAs (Decidable (i ≠ j))
  | Sum.inl i, Sum.inr j => inferInstanceAs (Decidable (i = 0 ∧ j = 0))
  | Sum.inr i, Sum.inl j => inferInstanceAs (Decidable (i = 0 ∧ j = 0))

/-- The **dumbbell graph** on `Fin m ⊕ Fin n` consisting of two complete communities of sizes $m$
and $n$ joined by the single intercommunity bridge `s(Sum.inl 0, Sum.inr 0)`
(Subsection 2.3, Example (c), p. 5). -/
def dumbbellGraph (m n : ℕ) [NeZero m] [NeZero n] : SimpleGraph (Fin m ⊕ Fin n) where
  Adj := dumbbellAdj m n
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp_all [dumbbellAdj, ne_comm, and_comm]⟩
  loopless := ⟨fun u ↦ by cases u <;> simp [dumbbellAdj]⟩

/-- Decidability of `(dumbbellGraph m n).Adj`. -/
instance instDecidableRelDumbbellGraphAdj (m n : ℕ) [NeZero m] [NeZero n] :
    DecidableRel (dumbbellGraph m n).Adj :=
  instDecidableRelDumbbellAdj m n

@[simp]
theorem dumbbellGraph_adj_inl_inl (m n : ℕ) [NeZero m] [NeZero n] (i j : Fin m) :
    (dumbbellGraph m n).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := Iff.rfl

@[simp]
theorem dumbbellGraph_adj_inr_inr (m n : ℕ) [NeZero m] [NeZero n] (i j : Fin n) :
    (dumbbellGraph m n).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j := Iff.rfl

@[simp]
theorem dumbbellGraph_adj_inl_inr (m n : ℕ) [NeZero m] [NeZero n] (i : Fin m) (j : Fin n) :
    (dumbbellGraph m n).Adj (Sum.inl i) (Sum.inr j) ↔ i = 0 ∧ j = 0 := Iff.rfl

@[simp]
theorem dumbbellGraph_adj_inr_inl (m n : ℕ) [NeZero m] [NeZero n] (i : Fin n) (j : Fin m) :
    (dumbbellGraph m n).Adj (Sum.inr i) (Sum.inl j) ↔ i = 0 ∧ j = 0 := Iff.rfl

/-- The single intercommunity bridge `(Sum.inl 0, Sum.inr 0)` in `dumbbellGraph m n` is an edge. -/
theorem dumbbellGraph_adj_bridge (m n : ℕ) [NeZero m] [NeZero n] :
    (dumbbellGraph m n).Adj (Sum.inl 0) (Sum.inr 0) :=
  ⟨rfl, rfl⟩

/-- The degree of `Sum.inl 0` in `dumbbellGraph m n` is $m$. -/
theorem dumbbellGraph_degree_inl_zero (m n : ℕ) [NeZero m] [NeZero n] :
    (dumbbellGraph m n).degree (Sum.inl 0) = m := by
  classical
  have hne : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [← (dumbbellGraph m n).card_neighborFinset_eq_degree]
  have hset : (dumbbellGraph m n).neighborFinset (Sum.inl 0) =
      (Finset.univ.erase (0 : Fin m)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        {Sum.inr (0 : Fin n)} := by
    ext z
    rw [SimpleGraph.mem_neighborFinset]
    cases z with
    | inl i => simp [ne_comm]
    | inr j => simp [eq_comm]
  rw [hset, Finset.card_union_of_disjoint (by simp), Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_singleton, Nat.sub_add_cancel hne]

/-- The degree of `Sum.inr 0` in `dumbbellGraph m n` is $n$. -/
theorem dumbbellGraph_degree_inr_zero (m n : ℕ) [NeZero m] [NeZero n] :
    (dumbbellGraph m n).degree (Sum.inr 0) = n := by
  classical
  have hne : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [← (dumbbellGraph m n).card_neighborFinset_eq_degree]
  have hset : (dumbbellGraph m n).neighborFinset (Sum.inr 0) =
      {Sum.inl (0 : Fin m)} ∪
        (Finset.univ.erase (0 : Fin n)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z
    rw [SimpleGraph.mem_neighborFinset]
    cases z with
    | inl i => simp [eq_comm]
    | inr j => simp [ne_comm]
  rw [hset, Finset.card_union_of_disjoint (by simp), Finset.card_singleton, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.add_comm, Nat.sub_add_cancel hne]

/-- Kantorovich potential on `dumbbellGraph m n` assigning `0` to `inl i` ($i \neq 0$), `-1` to
`inl 0`, `-2` to `inr 0`, and `-3` to `inr j` ($j \neq 0$). -/
def dumbbellPotential (m n : ℕ) [NeZero m] [NeZero n] : Fin m ⊕ Fin n → ℝ
  | Sum.inl i => if i = 0 then -1 else 0
  | Sum.inr j => if j = 0 then -2 else -3

/-- `dumbbellPotential m n` is `1`-Lipschitz on `dumbbellGraph m n`. -/
theorem lipschitz_dumbbellPotential (m n : ℕ) [NeZero m] [NeZero n] :
    ∀ a b : Fin m ⊕ Fin n, (dumbbellGraph m n).Adj a b →
      |dumbbellPotential m n a - dumbbellPotential m n b| ≤ 1 := by
  intro a b hab
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      dsimp only [dumbbellPotential]; split_ifs <;> norm_num
    | inr j =>
      rcases (dumbbellGraph_adj_inl_inr m n i j).1 hab with ⟨rfl, rfl⟩
      norm_num [dumbbellPotential]
  | inr i =>
    cases b with
    | inl j =>
      rcases (dumbbellGraph_adj_inr_inl m n i j).1 hab with ⟨rfl, rfl⟩
      norm_num [dumbbellPotential]
    | inr j =>
      dsimp only [dumbbellPotential]; split_ifs <;> norm_num

/-- Optimal 4-entry transference plan on `dumbbellGraph m n` ($m, n \ge 2$) across the bridge
`(Sum.inl 0, Sum.inr 0)`. -/
def dumbbellCoupling (m n : ℕ) [NeZero m] [NeZero n] (α : ℝ) :
    (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → ℝ
  | Sum.inl i, Sum.inl j =>
      if i ≠ 0 ∧ j = 0 then (1 - α) / (((m : ℝ) - 1) * (n : ℝ)) else 0
  | Sum.inl i, Sum.inr j =>
      if i = 0 ∧ j = 0 then α
      else if i ≠ 0 ∧ j ≠ 0 then
        (1 - α) * ((m : ℝ) * (n : ℝ) - (m : ℝ) - (n : ℝ)) /
          ((m : ℝ) * ((m : ℝ) - 1) * (n : ℝ) * ((n : ℝ) - 1))
      else 0
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr i, Sum.inr j =>
      if i = 0 ∧ j ≠ 0 then (1 - α) / ((m : ℝ) * ((n : ℝ) - 1)) else 0

/-- **Example 2.3(c) (p. 5)**: For two communities of sizes $m, n \ge 2$ joined by a single
intercommunity edge $e = (\mathrm{inl}\,0, \mathrm{inr}\,0)$ in `dumbbellGraph m n`, the
$\alpha$-Ollivier–Ricci curvature of $e$ for any $\alpha \in [0, 1]$ is
$$\kappa^\alpha(e) = 2(1-\alpha)\left(\frac{1}{m} + \frac{1}{n} - 1\right).$$ -/
theorem example_dumbbellGraph_lazyOllivierRicci {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 2 ≤ m) (hn : 2 ≤ n) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    lazyOllivierRicci (dumbbellGraph m n) α (Sum.inl 0) (Sum.inr 0) =
      2 * (1 - α) * (1 / (m : ℝ) + 1 / (n : ℝ) - 1) := by
  classical
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hmn : 0 ≤ (m : ℝ) * (n : ℝ) - (m : ℝ) - (n : ℝ) := by
    have : ((m : ℝ) - 1) * ((n : ℝ) - 1) - 1 = (m : ℝ) * (n : ℝ) - (m : ℝ) - (n : ℝ) := by ring
    rw [← this]
    nlinarith
  have hadj := dumbbellGraph_adj_bridge m n
  have hdegx : ((dumbbellGraph m n).degree (Sum.inl 0) : ℝ) = m := by
    exact_mod_cast dumbbellGraph_degree_inl_zero m n
  have hdegy : ((dumbbellGraph m n).degree (Sum.inr 0) : ℝ) = n := by
    exact_mod_cast dumbbellGraph_degree_inr_zero m n
  have hcard_m : ((Finset.univ.erase (0 : Fin m)).card : ℝ) = (m : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hcard_n : ((Finset.univ.erase (0 : Fin n)).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hW : MeasureTheory.IsDiscreteCoupling
      (lazyNeighborWeight (dumbbellGraph m n) α (Sum.inl 0))
      (lazyNeighborWeight (dumbbellGraph m n) α (Sum.inr 0))
      (dumbbellCoupling m n α) := by
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
    · cases u <;> cases v <;> dsimp only [dumbbellCoupling] <;> (try split_ifs) <;>
        first | exact hα₀ | positivity
    · rw [Fintype.sum_sum_type]
      cases u with
      | inl i =>
        by_cases hi : i = 0
        · rw [hi]
          simp [dumbbellCoupling]
        · have h1 : (∑ j : Fin m, dumbbellCoupling m n α (Sum.inl i) (Sum.inl j)) =
              (1 - α) / (((m : ℝ) - 1) * (n : ℝ)) := by
            simp [dumbbellCoupling, hi]
          have h2 : (∑ j : Fin n, dumbbellCoupling m n α (Sum.inl i) (Sum.inr j)) =
              ((n : ℝ) - 1) * ((1 - α) * ((m : ℝ) * (n : ℝ) - (m : ℝ) - (n : ℝ)) /
                ((m : ℝ) * ((m : ℝ) - 1) * (n : ℝ) * ((n : ℝ) - 1))) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
            have h0 : dumbbellCoupling m n α (Sum.inl i) (Sum.inr 0) = 0 := by
              simp [dumbbellCoupling, hi]
            have hrest : ∀ j ∈ Finset.univ.erase (0 : Fin n),
                dumbbellCoupling m n α (Sum.inl i) (Sum.inr j) =
                  (1 - α) * ((m : ℝ) * (n : ℝ) - (m : ℝ) - (n : ℝ)) /
                    ((m : ℝ) * ((m : ℝ) - 1) * (n : ℝ) * ((n : ℝ) - 1)) := fun j hj ↦ by
              have hj0 : j ≠ 0 := (Finset.mem_erase.1 hj).1
              simp [dumbbellCoupling, hi, hj0]
            rw [h0, zero_add, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hcard_n]
          have hw : lazyNeighborWeight (dumbbellGraph m n) α (Sum.inl 0) (Sum.inl i) =
              (1 - α) / (m : ℝ) := by
            have hadji : (dumbbellGraph m n).Adj (Sum.inl 0) (Sum.inl i) :=
              (dumbbellGraph_adj_inl_inl m n 0 i).2 (Ne.symm hi)
            rw [lazyNeighborWeight_of_adj (dumbbellGraph m n) α hadji, hdegx]
          rw [h1, h2, hw]
          field_simp [hm0.ne', hn0.ne', hm1.ne', hn1.ne']
          ring
      | inr i =>
        by_cases hi : i = 0
        · rw [hi]
          have h1 : (∑ j : Fin m, dumbbellCoupling m n α (Sum.inr 0) (Sum.inl j)) = 0 := by
            simp [dumbbellCoupling]
          have h2 : (∑ j : Fin n, dumbbellCoupling m n α (Sum.inr 0) (Sum.inr j)) =
              ((n : ℝ) - 1) * ((1 - α) / ((m : ℝ) * ((n : ℝ) - 1))) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
            have h0 : dumbbellCoupling m n α (Sum.inr 0) (Sum.inr 0) = 0 := by
              simp [dumbbellCoupling]
            have hrest : ∀ j ∈ Finset.univ.erase (0 : Fin n),
                dumbbellCoupling m n α (Sum.inr 0) (Sum.inr j) =
                  (1 - α) / ((m : ℝ) * ((n : ℝ) - 1)) := fun j hj ↦ by
              have hj0 : j ≠ 0 := (Finset.mem_erase.1 hj).1
              simp [dumbbellCoupling, hj0]
            rw [h0, zero_add, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hcard_n]
          have hw : lazyNeighborWeight (dumbbellGraph m n) α (Sum.inl 0) (Sum.inr 0) =
              (1 - α) / (m : ℝ) := by
            rw [lazyNeighborWeight_of_adj (dumbbellGraph m n) α hadj, hdegx]
          rw [h1, zero_add, h2, hw]
          field_simp [hm0.ne', hn1.ne']
        · have hw : lazyNeighborWeight (dumbbellGraph m n) α (Sum.inl 0) (Sum.inr i) = 0 :=
            lazyNeighborWeight_of_not_adj (dumbbellGraph m n) α (by simp)
              (by simp [hi])
          rw [hw]
          simp [dumbbellCoupling, hi]
    · rw [Fintype.sum_sum_type]
      cases v with
      | inl j =>
        by_cases hj : j = 0
        · rw [hj]
          have h1 : (∑ i : Fin m, dumbbellCoupling m n α (Sum.inl i) (Sum.inl 0)) =
              ((m : ℝ) - 1) * ((1 - α) / (((m : ℝ) - 1) * (n : ℝ))) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))]
            have h0 : dumbbellCoupling m n α (Sum.inl 0) (Sum.inl 0) = 0 := by
              simp [dumbbellCoupling]
            have hrest : ∀ i ∈ Finset.univ.erase (0 : Fin m),
                dumbbellCoupling m n α (Sum.inl i) (Sum.inl 0) =
                  (1 - α) / (((m : ℝ) - 1) * (n : ℝ)) := fun i hi ↦ by
              have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
              simp [dumbbellCoupling, hi0]
            rw [h0, zero_add, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hcard_m]
          have h2 : (∑ i : Fin n, dumbbellCoupling m n α (Sum.inr i) (Sum.inl 0)) = 0 := by
            simp [dumbbellCoupling]
          have hw : lazyNeighborWeight (dumbbellGraph m n) α (Sum.inr 0) (Sum.inl 0) =
              (1 - α) / (n : ℝ) := by
            rw [lazyNeighborWeight_of_adj (dumbbellGraph m n) α hadj.symm, hdegy]
          rw [h1, h2, add_zero, hw]
          field_simp [hm1.ne', hn0.ne']
        · have hw : lazyNeighborWeight (dumbbellGraph m n) α (Sum.inr 0) (Sum.inl j) = 0 :=
            lazyNeighborWeight_of_not_adj (dumbbellGraph m n) α (by simp)
              (by simp [hj])
          rw [hw]
          simp [dumbbellCoupling, hj]
      | inr j =>
        by_cases hj : j = 0
        · rw [hj]
          simp [dumbbellCoupling]
        · have h1 : (∑ i : Fin m, dumbbellCoupling m n α (Sum.inl i) (Sum.inr j)) =
              ((m : ℝ) - 1) * ((1 - α) * ((m : ℝ) * (n : ℝ) - (m : ℝ) - (n : ℝ)) /
                ((m : ℝ) * ((m : ℝ) - 1) * (n : ℝ) * ((n : ℝ) - 1))) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))]
            have h0 : dumbbellCoupling m n α (Sum.inl 0) (Sum.inr j) = 0 := by
              simp [dumbbellCoupling, hj]
            have hrest : ∀ i ∈ Finset.univ.erase (0 : Fin m),
                dumbbellCoupling m n α (Sum.inl i) (Sum.inr j) =
                  (1 - α) * ((m : ℝ) * (n : ℝ) - (m : ℝ) - (n : ℝ)) /
                    ((m : ℝ) * ((m : ℝ) - 1) * (n : ℝ) * ((n : ℝ) - 1)) := fun i hi ↦ by
              have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
              simp [dumbbellCoupling, hi0, hj]
            rw [h0, zero_add, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hcard_m]
          have h2 : (∑ i : Fin n, dumbbellCoupling m n α (Sum.inr i) (Sum.inr j)) =
              (1 - α) / ((m : ℝ) * ((n : ℝ) - 1)) := by
            simp [dumbbellCoupling, hj]
          have hw : lazyNeighborWeight (dumbbellGraph m n) α (Sum.inr 0) (Sum.inr j) =
              (1 - α) / (n : ℝ) := by
            have hadjj : (dumbbellGraph m n).Adj (Sum.inr 0) (Sum.inr j) :=
              (dumbbellGraph_adj_inr_inr m n 0 j).2 (Ne.symm hj)
            rw [lazyNeighborWeight_of_adj (dumbbellGraph m n) α hadjj, hdegy]
          rw [h1, h2, hw]
          field_simp [hm0.ne', hn0.ne', hm1.ne', hn1.ne']
          ring
  have hdist : ∀ u v : Fin m ⊕ Fin n, dumbbellCoupling m n α u v ≠ 0 →
      ((dumbbellGraph m n).dist u v : ℝ) ≤
        dumbbellPotential m n u - dumbbellPotential m n v := by
    intro u v hne0
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        by_cases h : i ≠ 0 ∧ j = 0
        · rcases h with ⟨hi, rfl⟩
          have hadji : (dumbbellGraph m n).Adj (Sum.inl i) (Sum.inl 0) :=
            (dumbbellGraph_adj_inl_inl m n i 0).2 hi
          rw [SimpleGraph.dist_eq_one_iff_adj.2 hadji]
          simp [dumbbellPotential, hi]
        · exact absurd (by simp [dumbbellCoupling, h]) hne0
      | inr j =>
        by_cases h1 : i = 0 ∧ j = 0
        · rcases h1 with ⟨rfl, rfl⟩
          rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj]
          norm_num [dumbbellPotential]
        · by_cases h2 : i ≠ 0 ∧ j ≠ 0
          · rcases h2 with ⟨hi, hj⟩
            have hadj1 : (dumbbellGraph m n).Adj (Sum.inl i) (Sum.inl 0) :=
              (dumbbellGraph_adj_inl_inl m n i 0).2 hi
            have hadj3 : (dumbbellGraph m n).Adj (Sum.inr 0) (Sum.inr j) :=
              (dumbbellGraph_adj_inr_inr m n 0 j).2 (Ne.symm hj)
            have hle : (dumbbellGraph m n).dist (Sum.inl i) (Sum.inr j) ≤ 3 :=
              (dumbbellGraph m n).dist_le_three_of_adj_of_adj hadj hadj1.symm hadj3
            have hleR : ((dumbbellGraph m n).dist (Sum.inl i) (Sum.inr j) : ℝ) ≤ 3 := by
              exact_mod_cast hle
            have hpot : dumbbellPotential m n (Sum.inl i) -
                dumbbellPotential m n (Sum.inr j) = 3 := by
              simp [dumbbellPotential, hi, hj]
            linarith
          · exact absurd (by simp [dumbbellCoupling, h1, h2]) hne0
    | inr i =>
      cases v with
      | inl j => exact absurd rfl hne0
      | inr j =>
        by_cases h : i = 0 ∧ j ≠ 0
        · rcases h with ⟨rfl, hj⟩
          have hadjj : (dumbbellGraph m n).Adj (Sum.inr 0) (Sum.inr j) :=
            (dumbbellGraph_adj_inr_inr m n 0 j).2 (Ne.symm hj)
          rw [SimpleGraph.dist_eq_one_iff_adj.2 hadjj]
          norm_num [dumbbellPotential, hj]
        · exact absurd (by simp [dumbbellCoupling, h]) hne0
  rw [lazyOllivierRicci_eq_of_lipschitz_and_coupling (dumbbellGraph m n) hα₀ hα₁ hadj
    (lipschitz_dumbbellPotential m n) hW hdist]
  rw [Fintype.sum_sum_type]
  have hsumL : (∑ i : Fin m, dumbbellPotential m n (Sum.inl i) *
      (lazyNeighborWeight (dumbbellGraph m n) α (Sum.inl 0) (Sum.inl i) -
        lazyNeighborWeight (dumbbellGraph m n) α (Sum.inr 0) (Sum.inl i))) =
      -1 * (α - (1 - α) / (n : ℝ)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))]
    have hz : ∑ i ∈ Finset.univ.erase (0 : Fin m),
        dumbbellPotential m n (Sum.inl i) *
          (lazyNeighborWeight (dumbbellGraph m n) α (Sum.inl 0) (Sum.inl i) -
            lazyNeighborWeight (dumbbellGraph m n) α (Sum.inr 0) (Sum.inl i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
        simp [dumbbellPotential, hi0]
    rw [hz, add_zero, lazyNeighborWeight_self,
      lazyNeighborWeight_of_adj (dumbbellGraph m n) α hadj.symm, hdegy]
    simp [dumbbellPotential]
  have hsumR : (∑ j : Fin n, dumbbellPotential m n (Sum.inr j) *
      (lazyNeighborWeight (dumbbellGraph m n) α (Sum.inl 0) (Sum.inr j) -
        lazyNeighborWeight (dumbbellGraph m n) α (Sum.inr 0) (Sum.inr j))) =
      -2 * ((1 - α) / (m : ℝ) - α) + ((n : ℝ) - 1) * (-3 * (0 - (1 - α) / (n : ℝ))) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
    have hrest : ∀ j ∈ Finset.univ.erase (0 : Fin n),
        dumbbellPotential m n (Sum.inr j) *
          (lazyNeighborWeight (dumbbellGraph m n) α (Sum.inl 0) (Sum.inr j) -
            lazyNeighborWeight (dumbbellGraph m n) α (Sum.inr 0) (Sum.inr j)) =
          -3 * (0 - (1 - α) / (n : ℝ)) := fun j hj ↦ by
      have hj0 : j ≠ 0 := (Finset.mem_erase.1 hj).1
      have hwx : lazyNeighborWeight (dumbbellGraph m n) α (Sum.inl 0) (Sum.inr j) = 0 :=
        lazyNeighborWeight_of_not_adj (dumbbellGraph m n) α (by simp)
          (by simp [hj0])
      have hwy : lazyNeighborWeight (dumbbellGraph m n) α (Sum.inr 0) (Sum.inr j) =
          (1 - α) / (n : ℝ) := by
        have hadjj : (dumbbellGraph m n).Adj (Sum.inr 0) (Sum.inr j) :=
          (dumbbellGraph_adj_inr_inr m n 0 j).2 (Ne.symm hj0)
        rw [lazyNeighborWeight_of_adj (dumbbellGraph m n) α hadjj, hdegy]
      rw [hwx, hwy]
      simp [dumbbellPotential, hj0]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hcard_n,
      lazyNeighborWeight_of_adj (dumbbellGraph m n) α hadj, hdegx, lazyNeighborWeight_self]
    simp [dumbbellPotential]
  rw [hsumL, hsumR]
  field_simp [hm0.ne', hn0.ne']
  ring

/-- For $m, n \ge 3$ and $\alpha \in [0, 1)$, the intercommunity edge of `dumbbellGraph m n` has
strictly negative curvature $\kappa^\alpha(e) < 0$ (Subsection 2.3, Example (c), p. 5). -/
theorem example_dumbbellGraph_lazyOllivierRicci_neg {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    lazyOllivierRicci (dumbbellGraph m n) α (Sum.inl 0) (Sum.inr 0) < 0 := by
  rw [example_dumbbellGraph_lazyOllivierRicci (by omega) (by omega) hα₀ hα₁.le]
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1m : 1 / (m : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hmR
  have h1n : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hnR
  have hneg : 1 / (m : ℝ) + 1 / (n : ℝ) - 1 < 0 := by linarith
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.2 hα₁)) hneg

end Papers.arxiv_2407_06197
