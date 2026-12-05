module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Chukhin, Alexander S. Kulikov, Ivan
   Mihajlin, "Toward Better Depth Lower Bounds: Strong Composition of XOR and a Random
   Function", arXiv:2410.10189, https://arxiv.org/abs/2410.10189. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10189.Defs
public import Papers.arxiv_2410_10189.GraphLemmas
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypercube Block Graphs, Light-Edge Pruning, and Semi-Subadditivity

Formalizes Section 3.2 (and the first part of Section 3.3) of Chukhin, Kulikov, and Mihajlin
(`arXiv:2410.10189`):

* Hypercube parity graph `hypercubeGraph`, root sets `rootX`/`rootY` (`\eqref{eq:x_0}`,
  `\eqref{eq:y_0}`), blocks `blockOf`, heavy edges `IsHeavyEdge`, adjusted graphs `IsAdjusted`
  (Definition `\eqref{eq:big_degree}`), and special graphs `IsSpecial`.
* `exists_balanced_subsets` and `block_graph_properties` (Lemma `lemma:block_graph_properties`,
  `inverse-andreev.tex:617-641`).
* `degree_changes` and `degree_changes_bob` (Lemma `lemma:degree_changes`,
  `inverse-andreev.tex:670-708`).
* `balancing_graph` (Lemma `lemma:balancing_graph`, `inverse-andreev.tex:713-725`).
* `semi_subadditivity_alice` and `semi_subadditivity_bob` (`\eqref{eq:semi_subadditivity}`,
  `inverse-andreev.tex:735-738`).
-/

public section

namespace Papers.arxiv_2410_10189

open Cslib Cslib.Circuits Cslib.Communication Finset

/-! ### Section 3.2: Hypercube graph, root sets, blocks, adjusted and special graphs -/

/-- The `m`-dimensional hypercube bipartite graph `G_{XOR_m}`: left part `parity⁻¹(true)`,
right part `parity⁻¹(false)`, edges between strings at Hamming distance `1`. -/
noncomputable def hypercubeGraph (m : ℕ) : BipartiteGraph (BitString m) (BitString m) := by
  classical
  let A : Finset (BitString m) := univ.filter fun u => parity m u = true
  let B : Finset (BitString m) := univ.filter fun v => parity m v = false
  exact
    { left := A
      right := B
      edges := (A ×ˢ B).filter fun e => hammingDist e.1 e.2 = 1
      mem_left_of_mem_edges := fun h => (mem_product.1 (mem_filter.1 h).1).1
      mem_right_of_mem_edges := fun h => (mem_product.1 (mem_filter.1 h).1).2 }

/-- Product set `(X₀ ∪ Y₀)^m` of `m × r` Boolean matrices with rows in `X₀ ∪ Y₀`. -/
noncomputable def rootMatrices {r : ℕ} (X₀ Y₀ : Finset (BitString r)) (m : ℕ) :
    Finset (Fin m → BitString r) := by
  classical
  exact Fintype.piFinset fun _ : Fin m => X₀ ∪ Y₀

/-- Root Alice input set `X_T` (`\eqref{eq:x_0}`). -/
noncomputable def rootX {r : ℕ} (f : BooleanFunction r) (X₀ Y₀ : Finset (BitString r))
    (m : ℕ) : Finset (Fin m → BitString r) := by
  classical
  exact (rootMatrices X₀ Y₀ m).filter fun X => blockCompose (parity m) f X = true

/-- Root Bob input set `Y_T` (`\eqref{eq:y_0}`). -/
noncomputable def rootY {r : ℕ} (f : BooleanFunction r) (X₀ Y₀ : Finset (BitString r))
    (m : ℕ) : Finset (Fin m → BitString r) := by
  classical
  exact (rootMatrices X₀ Y₀ m).filter fun Y => blockCompose (parity m) f Y = false

/-- Block `B_S(v) = {X ∈ S | f(X) = v}` associated to a hypercube vertex `v` inside a
side `S` of a protocol rectangle (`inverse-andreev.tex:587`). -/
noncomputable def blockOf {m r : ℕ} (f : BooleanFunction r)
    (S : Finset (Fin m → BitString r)) (v : BitString m) : Finset (Fin m → BitString r) := by
  classical
  exact S.filter fun X => rowApply f X = v

/-- An edge `(u, v)` is heavy for rectangle `X_S × Y_S` if for every coordinate `i` where
`u i ≠ v i` (the unique edge label in the hypercube), both `proj_i B_S(u)` and `proj_i B_S(v)`
are dense (`≥ (3 / 8) * m`) (`inverse-andreev.tex:588-592`). -/
@[expose] def IsHeavyEdge {m r : ℕ} (f : BooleanFunction r)
    (X_S Y_S : Finset (Fin m → BitString r)) (u v : BitString m) : Prop :=
  ∀ i : Fin m, u i ≠ v i → IsDenseProj (blockOf f X_S u) i ∧ IsDenseProj (blockOf f Y_S v) i

/-- **Definition (`inverse-andreev.tex:609-614`, `\eqref{eq:big_degree}`)**:
A bipartite graph `G` associated with rectangle `X_S × Y_S` is *adjusted* if all its edges
are heavy and every vertex degree strictly exceeds half the average degree of its part. -/
@[expose] def IsAdjusted {m r : ℕ} (f : BooleanFunction r)
    (X_S Y_S : Finset (Fin m → BitString r))
    (G : BipartiteGraph (BitString m) (BitString m)) : Prop :=
  (∀ e ∈ G.edges, IsHeavyEdge f X_S Y_S e.1 e.2) ∧
  (∀ u ∈ G.left, G.avgDegLeft / 2 < (G.degLeft u : ℝ)) ∧
  (∀ v ∈ G.right, G.avgDegRight / 2 < (G.degRight v : ℝ))

/-- A graph `G` is *special* if `min(d_A(G), d_B(G)) ≤ 12 * α * (log₂ m)²`
(`inverse-andreev.tex:600-603`). -/
@[expose] def IsSpecial (α : ℝ) (m : ℕ) (G : BipartiteGraph (BitString m) (BitString m)) : Prop :=
  min G.avgDegLeft G.avgDegRight ≤ 12 * α * (Real.logb 2 m) ^ 2

theorem isSpecial_iff {α : ℝ} {m : ℕ} {G : BipartiteGraph (BitString m) (BitString m)} :
    IsSpecial α m G ↔ min G.avgDegLeft G.avgDegRight ≤ 12 * α * (Real.logb 2 m) ^ 2 :=
  Iff.rfl

theorem mem_blockOf {m r : ℕ} {f : BooleanFunction r} {S : Finset (Fin m → BitString r)}
    {v : BitString m} {X : Fin m → BitString r} :
    X ∈ blockOf f S v ↔ X ∈ S ∧ rowApply f X = v := by
  classical
  simp only [blockOf, mem_filter]

theorem blockOf_subset {m r : ℕ} (f : BooleanFunction r) (S : Finset (Fin m → BitString r))
    (v : BitString m) : blockOf f S v ⊆ S := by
  classical
  exact filter_subset _ _

theorem blockOf_mono {m r : ℕ} (f : BooleanFunction r) {S T : Finset (Fin m → BitString r)}
    (h : S ⊆ T) (v : BitString m) : blockOf f S v ⊆ blockOf f T v := by
  classical
  exact filter_subset_filter _ h

theorem mem_rootX {r m : ℕ} {f : BooleanFunction r} {X₀ Y₀ : Finset (BitString r)}
    {X : Fin m → BitString r} :
    X ∈ rootX f X₀ Y₀ m ↔ X ∈ rootMatrices X₀ Y₀ m ∧ blockCompose (parity m) f X = true := by
  classical
  simp only [rootX, mem_filter]

theorem mem_rootY {r m : ℕ} {f : BooleanFunction r} {X₀ Y₀ : Finset (BitString r)}
    {Y : Fin m → BitString r} :
    Y ∈ rootY f X₀ Y₀ m ↔ Y ∈ rootMatrices X₀ Y₀ m ∧ blockCompose (parity m) f Y = false := by
  classical
  simp only [rootY, mem_filter]

theorem mem_hypercubeGraph_left {m : ℕ} {u : BitString m} :
    u ∈ (hypercubeGraph m).left ↔ parity m u = true := by
  classical
  simp [hypercubeGraph]

theorem mem_hypercubeGraph_right {m : ℕ} {v : BitString m} :
    v ∈ (hypercubeGraph m).right ↔ parity m v = false := by
  classical
  simp [hypercubeGraph]

theorem hammingDist_eq_one_of_mem_hypercubeGraph_edges {m : ℕ} {e : BitString m × BitString m}
    (he : e ∈ (hypercubeGraph m).edges) : hammingDist e.1 e.2 = 1 := by
  classical
  exact (mem_filter.1 he).2

theorem blockOf_rootX_eq {r m : ℕ} (f : BooleanFunction r) (X₀ Y₀ : Finset (BitString r))
    {u : BitString m} (hu : u ∈ (hypercubeGraph m).left) :
    blockOf f (rootX f X₀ Y₀ m) u = (rootMatrices X₀ Y₀ m).filter fun X => rowApply f X = u := by
  classical
  have hpar : parity m u = true := mem_hypercubeGraph_left.1 hu
  ext X
  simp only [mem_blockOf, mem_rootX, mem_filter, blockCompose_apply]
  exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3.symm ▸ hpar⟩, h3⟩⟩

theorem blockOf_rootY_eq {r m : ℕ} (f : BooleanFunction r) (X₀ Y₀ : Finset (BitString r))
    {v : BitString m} (hv : v ∈ (hypercubeGraph m).right) :
    blockOf f (rootY f X₀ Y₀ m) v = (rootMatrices X₀ Y₀ m).filter fun Y => rowApply f Y = v := by
  classical
  have hpar : parity m v = false := mem_hypercubeGraph_right.1 hv
  ext Y
  simp only [mem_blockOf, mem_rootY, mem_filter, blockCompose_apply]
  exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3.symm ▸ hpar⟩, h3⟩⟩

/-! ### Symmetry helpers for `BipartiteGraph.swap` -/

theorem isHeavyEdge_swap {m r : ℕ} (f : BooleanFunction r)
    (X_S Y_S : Finset (Fin m → BitString r)) (u v : BitString m) :
    IsHeavyEdge f Y_S X_S v u ↔ IsHeavyEdge f X_S Y_S u v :=
  ⟨fun h i hi => (h i hi.symm).symm, fun h i hi => (h i hi.symm).symm⟩

theorem isAdjusted_swap {m r : ℕ} (f : BooleanFunction r)
    (X_S Y_S : Finset (Fin m → BitString r))
    (G : BipartiteGraph (BitString m) (BitString m)) :
    IsAdjusted f Y_S X_S G.swap ↔ IsAdjusted f X_S Y_S G := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun e he => ?_, fun u hu => ?_, fun v hv => ?_⟩
    · have hswap := h1 e.swap (BipartiteGraph.mem_swap_edges.2 (by simpa using he))
      exact (isHeavyEdge_swap f X_S Y_S e.1 e.2).1 hswap
    · simpa [BipartiteGraph.swap_degRight, BipartiteGraph.swap_avgDegRight] using
        h3 u (by rwa [BipartiteGraph.swap_right])
    · simpa [BipartiteGraph.swap_degLeft, BipartiteGraph.swap_avgDegLeft] using
        h2 v (by rwa [BipartiteGraph.swap_left])
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun e he => ?_, fun v hv => ?_, fun u hu => ?_⟩
    · exact (isHeavyEdge_swap f X_S Y_S e.2 e.1).2 (h1 e.swap (BipartiteGraph.mem_swap_edges.1 he))
    · simpa [BipartiteGraph.swap_degLeft, BipartiteGraph.swap_avgDegLeft] using
        h3 v (by rwa [BipartiteGraph.swap_left] at hv)
    · simpa [BipartiteGraph.swap_degRight, BipartiteGraph.swap_avgDegRight] using
        h2 u (by rwa [BipartiteGraph.swap_right] at hu)

theorem isSpecial_swap {α : ℝ} {m : ℕ} (G : BipartiteGraph (BitString m) (BitString m)) :
    IsSpecial α m G.swap ↔ IsSpecial α m G := by
  simp only [IsSpecial, BipartiteGraph.swap_avgDegLeft, BipartiteGraph.swap_avgDegRight, min_comm]

/-! ### Balanced subset extraction and hypercube helpers -/

/-- For `r ≥ 1` and any `0.49`-balanced `f ∈ B_r`, there exist disjoint subsets
`X₀ ⊆ f⁻¹(1)` and `Y₀ ⊆ f⁻¹(0)` of exact equal size `s = ⌈0.49 * 2^r⌉` satisfying
`0.49 * 2^r ≤ s` and `2 * s ≤ 2^r`. -/
theorem exists_balanced_subsets {r : ℕ} (hr : 1 ≤ r) {f : BooleanFunction r}
    (hf : IsAlphaBalanced (49 / 100) f) :
    ∃ (s : ℕ) (X₀ Y₀ : Finset (BitString r)),
      (49 / 100 : ℝ) * (2 ^ r : ℝ) ≤ (s : ℝ) ∧
      2 * s ≤ 2 ^ r ∧
      1 ≤ s ∧
      X₀.card = s ∧ Y₀.card = s ∧
      (∀ x ∈ X₀, f x = true) ∧ (∀ y ∈ Y₀, f y = false) := by
  classical
  set m := 2 ^ r
  set s := Nat.ceil ((49 / 100 : ℝ) * (m : ℝ))
  have hs_lo : (49 / 100 : ℝ) * (m : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
  have hm_even : ∃ h : ℕ, m = 2 * h := ⟨2 ^ (r - 1), by
    simpa [m] using (Nat.two_pow_pred_mul_two (by omega : 0 < r)).symm.trans (mul_comm _ 2)⟩
  obtain ⟨h, hm_eq⟩ := hm_even
  have hs_le_h : s ≤ h := by
    refine Nat.ceil_le.2 ?_
    have : (m : ℝ) = 2 * (h : ℝ) := by exact_mod_cast hm_eq
    linarith
  have h2s : 2 * s ≤ m := by omega
  have hs_pos : 1 ≤ s := by
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by
      have : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
      exact_mod_cast this
    have hs_posR : (0 : ℝ) < (s : ℝ) := by linarith
    exact_mod_cast hs_posR
  have hmR : (m : ℝ) = (2 ^ r : ℝ) := by simp [m]
  have hs_le_true : s ≤ (univ.filter fun x => f x = true).card :=
    Nat.ceil_le.2 (by rw [hmR]; exact hf.2)
  have hs_le_false : s ≤ (univ.filter fun x => f x = false).card :=
    Nat.ceil_le.2 (by rw [hmR]; exact hf.1)
  obtain ⟨X₀, hX₀_sub, hX₀_card⟩ := exists_subset_card_eq hs_le_true
  obtain ⟨Y₀, hY₀_sub, hY₀_card⟩ := exists_subset_card_eq hs_le_false
  exact ⟨s, X₀, Y₀, by rw [← hmR]; exact hs_lo, h2s, hs_pos, hX₀_card, hY₀_card,
    fun x hx => (mem_filter.1 (hX₀_sub hx)).2,
    fun y hy => (mem_filter.1 (hY₀_sub hy)).2⟩

/-- In a subgraph of `hypercubeGraph m`, every edge `(u, v)` has a unique coordinate `i`
where `u i ≠ v i`, and `v = Function.update u i (!u i)`. -/
theorem eq_update_of_hammingDist_one {m : ℕ} {u v : BitString m}
    (h : hammingDist u v = 1) :
    ∃! i : Fin m, u i ≠ v i ∧ v = Function.update u i (!u i) := by
  obtain ⟨i, hi, hother⟩ := hammingDist_eq_one_iff.1 h
  refine ⟨i, ⟨hi, funext fun j => ?_⟩, fun j ⟨hj, _⟩ => ?_⟩
  · by_cases hji : j = i
    · subst hji; rw [Function.update_self]; cases hu : u j <;> cases hv : v j <;> simp_all
    · rw [Function.update_of_ne hji]; exact (hother j hji).symm
  · by_contra hji
    exact hj (hother j hji)

/-- **Lemma `lemma:block_graph_properties` (`inverse-andreev.tex:617-641`)**:
At the root `T`, every vertex of `G_T = hypercubeGraph m` has degree `m`, `ψ(G_T) = m²`,
every block projection has exact size `s` (where `s = |X₀| = |Y₀|`), and every block has
exact size `s^m = (2*s)^m / 2^m`. -/
theorem block_graph_properties {r s : ℕ} (hs : 1 ≤ s)
    (f : BooleanFunction r) (X₀ Y₀ : Finset (BitString r))
    (hX₀ : ∀ x ∈ X₀, f x = true) (hY₀ : ∀ y ∈ Y₀, f y = false)
    (hcardX₀ : X₀.card = s) (hcardY₀ : Y₀.card = s) :
    let m := 2 ^ r
    (∀ u ∈ (hypercubeGraph m).left, (hypercubeGraph m).degLeft u = m) ∧
    (∀ v ∈ (hypercubeGraph m).right, (hypercubeGraph m).degRight v = m) ∧
    (hypercubeGraph m).graphMeasure = (m : ℝ) ^ 2 ∧
    (∀ v : BitString m,
      let Bv := (rootMatrices X₀ Y₀ m).filter fun X => rowApply f X = v
      (∀ i : Fin m, (rowProj i Bv).card = s) ∧
      Bv.card = s ^ m ∧
      (Bv.card : ℝ) = ((2 * s : ℝ) ^ m) / (2 : ℝ) ^ m) := by
  classical
  intro m
  have hm_pos : 1 ≤ m := Nat.one_le_pow r 2 (by norm_num)
  have hdegL : ∀ u ∈ (hypercubeGraph m).left, (hypercubeGraph m).degLeft u = m := by
    intro u hu
    have hu_par : parity m u = true := (mem_filter.1 hu).2
    simp only [BipartiteGraph.degLeft_eq_card_filter, hypercubeGraph]
    have hcard : (((univ.filter fun u : BitString m => parity m u = true) ×ˢ
        (univ.filter fun v : BitString m => parity m v = false)).filter
        (fun e => hammingDist e.1 e.2 = 1)).filter (fun e => e.1 = u) =
        univ.image (fun i : Fin m => (u, Function.update u i (!u i))) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hdist⟩, rfl⟩
        obtain ⟨i, ⟨_, hb⟩, _⟩ := eq_update_of_hammingDist_one hdist
        exact ⟨i, rfl, hb.symm⟩
      · rintro ⟨i, rfl, rfl⟩
        refine ⟨⟨⟨hu_par, ?_⟩, hammingDist_update_of_ne (by simp)⟩, rfl⟩
        rw [parity_update_not, hu_par]; rfl
    rw [hcard, card_image_of_injective _ (fun i j hij => by
      have hupd := (Prod.mk.inj hij).2
      by_contra hne
      have := congrFun hupd i
      simp only [Function.update_self, Function.update_of_ne hne] at this
      cases u i <;> simp at this), card_univ, Fintype.card_fin]
  have hdegR : ∀ v ∈ (hypercubeGraph m).right, (hypercubeGraph m).degRight v = m := by
    intro v hv
    have hv_par : parity m v = false := (mem_filter.1 hv).2
    simp only [BipartiteGraph.degRight_eq_card_filter, hypercubeGraph]
    have hcard : (((univ.filter fun u : BitString m => parity m u = true) ×ˢ
        (univ.filter fun v : BitString m => parity m v = false)).filter
        (fun e => hammingDist e.1 e.2 = 1)).filter (fun e => e.2 = v) =
        univ.image (fun i : Fin m => (Function.update v i (!v i), v)) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hdist⟩, rfl⟩
        rw [hammingDist_comm] at hdist
        obtain ⟨i, ⟨_, ha⟩, _⟩ := eq_update_of_hammingDist_one hdist
        exact ⟨i, ha.symm, rfl⟩
      · rintro ⟨i, rfl, rfl⟩
        refine ⟨⟨⟨?_, hv_par⟩, ?_⟩, rfl⟩
        · rw [parity_update_not, hv_par]; rfl
        · rw [hammingDist_comm]; exact hammingDist_update_of_ne (by simp)
    rw [hcard, card_image_of_injective _ (fun i j hij => by
      have hupd := (Prod.mk.inj hij).1
      by_contra hne
      have := congrFun hupd i
      simp only [Function.update_self, Function.update_of_ne hne] at this
      cases v i <;> simp at this), card_univ, Fintype.card_fin]
  have hpsi : (hypercubeGraph m).graphMeasure = (m : ℝ) ^ 2 := by
    have hA_ne : ((hypercubeGraph m).left.card : ℝ) ≠ 0 := by
      have : (hypercubeGraph m).left.card = 2 ^ (m - 1) := card_filter_parity_eq_true hm_pos
      rw [this]; positivity
    have hB_ne : ((hypercubeGraph m).right.card : ℝ) ≠ 0 := by
      have : (hypercubeGraph m).right.card = 2 ^ (m - 1) := card_filter_parity_eq_false hm_pos
      rw [this]; positivity
    have havgL : (hypercubeGraph m).avgDegLeft = (m : ℝ) := by
      rw [BipartiteGraph.avgDegLeft_eq_sum_degLeft,
        sum_congr rfl (fun u hu => by rw [hdegL u hu]), sum_const, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hA_ne]
    have havgR : (hypercubeGraph m).avgDegRight = (m : ℝ) := by
      rw [BipartiteGraph.avgDegRight_eq_sum_degRight,
        sum_congr rfl (fun v hv => by rw [hdegR v hv]), sum_const, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hB_ne]
    rw [BipartiteGraph.graphMeasure_eq_mul, havgL, havgR, sq]
  refine ⟨hdegL, hdegR, hpsi, fun v => ?_⟩
  intro Bv
  have hBv_eq : Bv = Fintype.piFinset fun j : Fin m => if v j then X₀ else Y₀ := by
    ext X
    simp only [Bv, rootMatrices, mem_filter, Fintype.mem_piFinset, mem_union, funext_iff,
      rowApply_apply]
    constructor
    · rintro ⟨hmem, hrow⟩ j
      rcases hmem j with hX | hY
      · have h1 := hX₀ (X j) hX
        have hvj : v j = true := (hrow j).symm.trans h1
        simp [hvj, hX]
      · have h0 := hY₀ (X j) hY
        have hvj : v j = false := (hrow j).symm.trans h0
        simp [hvj, hY]
    · intro h
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have hj := h j
        cases hvj : v j <;> simp only [hvj, Bool.false_eq_true, ↓reduceIte] at hj
        · exact Or.inr hj
        · exact Or.inl hj
      · have hj := h j
        cases hvj : v j <;> simp only [hvj, Bool.false_eq_true, ↓reduceIte] at hj
        · exact hY₀ (X j) hj
        · exact hX₀ (X j) hj
  have hfiber_ne (j : Fin m) : (if v j then X₀ else Y₀).Nonempty := by
    cases v j <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact card_pos.1 (by omega)
    · exact card_pos.1 (by omega)
  have hproj (i : Fin m) : (rowProj i Bv).card = s := by
    have hpeq : rowProj i Bv = if v i then X₀ else Y₀ := by
      ext t
      rw [mem_rowProj, hBv_eq]
      constructor
      · rintro ⟨X, hX, rfl⟩
        exact (Fintype.mem_piFinset.1 hX) i
      · intro ht
        have hpick : ∀ j : Fin m, ∃ y, y ∈ (if v j then X₀ else Y₀) := fun j => hfiber_ne j
        choose g hg using hpick
        let X : Fin m → BitString r := Function.update g i t
        refine ⟨X, Fintype.mem_piFinset.2 fun j => ?_, Function.update_self i t g⟩
        by_cases hji : j = i
        · subst hji; simpa [X] using ht
        · simpa [X, Function.update_of_ne hji] using hg j
    rw [hpeq]
    cases v i <;> simp [hcardX₀, hcardY₀]
  have hcard : Bv.card = s ^ m := by
    rw [hBv_eq, Fintype.card_piFinset]
    have hterm : ∀ j : Fin m, (if v j then X₀ else Y₀).card = s := fun j => by
      cases v j <;> simp [hcardX₀, hcardY₀]
    simp [hterm]
  refine ⟨hproj, hcard, ?_⟩
  rw [hcard, mul_pow, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ m ≠ 0)]
  push_cast
  rfl

/-! ### Lemma `lemma:degree_changes`: removing light edges preserves `ψ` up to `1 - 1 / log₂ m` -/

/-- Core light-edge pruning bound for any bipartite graph whose edges lie at Hamming distance `1`.
Factored out so both Alice and Bob steps follow by `BipartiteGraph.swap`. -/
private theorem degree_changes_core {m r : ℕ} {α β : ℝ} (hm : 2 ≤ m) (hα : 0 < α)
    (hβ_lo : (49 / 100 : ℝ) ≤ β)
    (f : BooleanFunction r)
    (X_S X_C Y_S : Finset (Fin m → BitString r))
    (G_S : BipartiteGraph (BitString m) (BitString m))
    (hG_dist : ∀ e ∈ G_S.edges, hammingDist e.1 e.2 = 1)
    (hG_adj : IsAdjusted f X_S Y_S G_S)
    (hG_nonspec : ¬IsSpecial α m G_S)
    (A_C : Finset (BitString m)) (hAC_sub : A_C ⊆ G_S.left)
    (hbdd : ∀ u ∈ A_C, IsAlphaBounded β (blockOf f X_C u))
    (hsize : ∀ u ∈ A_C,
      β ^ m * (m : ℝ) ^ m / (2 : ℝ) ^ (α * Real.logb 2 m) ≤ ((blockOf f X_C u).card : ℝ)) :
    let H_C := G_S.induce A_C G_S.right
    let H_C' := H_C.filterEdges fun e => IsHeavyEdge f X_C Y_S e.1 e.2
    H_C.graphMeasure * (1 - 1 / Real.logb 2 m) ≤ H_C'.graphMeasure := by
  classical
  intro H_C H_C'
  have hm_R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_ge1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).2 (by simpa using hm_R)
  have hlogm_pos : 0 < Real.logb 2 (m : ℝ) := by linarith
  have hleft_eq : H_C.left = A_C := BipartiteGraph.induce_left_eq hAC_sub _
  have hright_eq : H_C.right = G_S.right := BipartiteGraph.induce_right_eq _ (Subset.refl _)
  rcases Nat.eq_zero_or_pos A_C.card with hAC0 | hAC_pos
  · have hAC_e : A_C = ∅ := card_eq_zero.1 hAC0
    have hHC0 : H_C.graphMeasure = 0 := by
      simp [BipartiteGraph.graphMeasure_eq_sq_div, hleft_eq, hAC_e]
    rw [hHC0, zero_mul]
    exact H_C'.graphMeasure_nonneg
  rcases Nat.eq_zero_or_pos G_S.right.card with hB0 | hB_pos
  · have hHC0 : H_C.graphMeasure = 0 := by
      simp [BipartiteGraph.graphMeasure_eq_sq_div, hright_eq, hB0]
    rw [hHC0, zero_mul]
    exact H_C'.graphMeasure_nonneg
  have hnonspec_lt : 12 * α * (Real.logb 2 m) ^ 2 < G_S.avgDegLeft :=
    (lt_min_iff.1 (not_le.1 hG_nonspec)).1
  have hdeg_HC : ∀ u ∈ A_C, 6 * α * (Real.logb 2 m) ^ 2 < (H_C.degLeft u : ℝ) := by
    intro u hu
    rw [BipartiteGraph.degLeft_induce_left hu]
    have h1 := hG_adj.2.1 u (hAC_sub hu)
    linarith
  have hdA_gt : 6 * α * (Real.logb 2 m) ^ 2 < H_C.avgDegLeft := by
    rw [BipartiteGraph.avgDegLeft_eq_sum_degLeft, hleft_eq,
      lt_div_iff₀ (Nat.cast_pos.2 hAC_pos)]
    have hlt := sum_lt_sum_of_nonempty (card_pos.1 hAC_pos) (fun u hu => hdeg_HC u hu)
    simpa [sum_const, nsmul_eq_mul, mul_comm] using hlt
  have hlight_per_u : ∀ u ∈ A_C,
      ((H_C.edges.filter fun e => e.1 = u ∧ ¬IsHeavyEdge f X_C Y_S e.1 e.2).card : ℝ) ≤
        3 * α * Real.logb 2 m := by
    intro u hu
    set lightU := H_C.edges.filter fun e => e.1 = u ∧ ¬IsHeavyEdge f X_C Y_S e.1 e.2
    have hcard_le_sparse : lightU.card ≤ sparseProjCount (blockOf f X_C u) := by
      rw [sparseProjCount_eq_card]
      have hcoord : ∀ e ∈ lightU,
          ∃ i : Fin m, e.1 i ≠ e.2 i ∧ IsSparseProj (blockOf f X_C u) i := by
        intro e he
        have he_HC : e ∈ H_C.edges := (mem_filter.1 he).1
        have he1 : e.1 = u := (mem_filter.1 he).2.1
        have hnotHeavy : ¬IsHeavyEdge f X_C Y_S e.1 e.2 := (mem_filter.1 he).2.2
        have he_GS : e ∈ G_S.edges := (G_S.induce_isSubgraph A_C G_S.right).2.2 he_HC
        have hheavy_GS : IsHeavyEdge f X_S Y_S e.1 e.2 := hG_adj.1 e he_GS
        simp only [IsHeavyEdge, not_forall] at hnotHeavy
        rcases hnotHeavy with ⟨i, hi_ne, hnot_both⟩
        have hY_dense : IsDenseProj (blockOf f Y_S e.2) i := (hheavy_GS i hi_ne).2
        have hX_notDense : ¬IsDenseProj (blockOf f X_C u) i := by
          intro hX; exact hnot_both ⟨he1 ▸ hX, hY_dense⟩
        exact ⟨i, hi_ne, not_le.1 hX_notDense⟩
      have hdist : ∀ e ∈ lightU, hammingDist e.1 e.2 = 1 := fun e he =>
        hG_dist e ((G_S.induce_isSubgraph _ _).2.2 (mem_filter.1 he).1)
      let idx (e : BitString m × BitString m) : Fin m :=
        if h : e ∈ lightU then (hcoord e h).choose else ⟨0, by omega⟩
      refine card_le_card_of_injOn idx (fun e he => ?_) (fun e₁ he₁ e₂ he₂ heq => ?_)
      · have he' : e ∈ lightU := mem_coe.1 he
        simp only [mem_coe, mem_filter, mem_univ, true_and, idx, he', ↓reduceDIte]
        exact (hcoord e he').choose_spec.2
      · simp only [mem_coe] at he₁ he₂
        simp only [idx, he₁, he₂, ↓reduceDIte] at heq
        have h1_eq : e₁.1 = u := (mem_filter.1 he₁).2.1
        have h2_eq : e₂.1 = u := (mem_filter.1 he₂).2.1
        obtain ⟨i₁, ⟨hi₁_ne, he₁_upd⟩, _⟩ := eq_update_of_hammingDist_one (hdist e₁ he₁)
        obtain ⟨i₂, ⟨hi₂_ne, he₂_upd⟩, _⟩ := eq_update_of_hammingDist_one (hdist e₂ he₂)
        have hci₁ : (hcoord e₁ he₁).choose = i₁ := by
          obtain ⟨j, _, hjother⟩ := hammingDist_eq_one_iff.1 (hdist e₁ he₁)
          have h1 : (hcoord e₁ he₁).choose = j := by
            by_contra h'; exact (hcoord e₁ he₁).choose_spec.1 (hjother _ h')
          have h2 : i₁ = j := by
            by_contra h'; exact hi₁_ne (hjother _ h')
          exact h1.trans h2.symm
        have hci₂ : (hcoord e₂ he₂).choose = i₂ := by
          obtain ⟨j, _, hjother⟩ := hammingDist_eq_one_iff.1 (hdist e₂ he₂)
          have h1 : (hcoord e₂ he₂).choose = j := by
            by_contra h'; exact (hcoord e₂ he₂).choose_spec.1 (hjother _ h')
          have h2 : i₂ = j := by
            by_contra h'; exact hi₂_ne (hjother _ h')
          exact h1.trans h2.symm
        have hi_eq : i₁ = i₂ := hci₁.symm.trans (heq.trans hci₂)
        exact Prod.ext (h1_eq.trans h2_eq.symm)
          (he₁_upd.trans (by rw [h1_eq, ← h2_eq, hi_eq]; exact he₂_upd.symm))
    have hsp := sparse_projections_bound_real (by linarith : (3 / 8 : ℝ) < β)
      (by positivity : 0 ≤ α * Real.logb 2 m) (blockOf f X_C u) (hbdd u hu) (hsize u hu)
    have hlog_mono : Real.logb 2 (8 * (49 / 100 : ℝ) / 3) ≤ Real.logb 2 (8 * β / 3) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
    have hlog49_pos : 0 < Real.logb 2 (8 * (49 / 100 : ℝ) / 3) :=
      Real.logb_pos (by norm_num) (by norm_num)
    have hdiv_le : (α * Real.logb 2 m) / Real.logb 2 (8 * β / 3) ≤
        (α * Real.logb 2 m) / Real.logb 2 (8 * (49 / 100 : ℝ) / 3) :=
      div_le_div_of_nonneg_left (by positivity) hlog49_pos hlog_mono
    have h3 : (α * Real.logb 2 m) / Real.logb 2 (8 * (49 / 100 : ℝ) / 3) ≤
        3 * α * Real.logb 2 m := by
      have hinv := inv_logb_49_lt_three
      rw [div_eq_mul_inv]
      have : 1 / Real.logb 2 (8 * (49 / 100 : ℝ) / 3) =
          (Real.logb 2 (8 * (49 / 100 : ℝ) / 3))⁻¹ := one_div _
      rw [this] at hinv
      nlinarith [show 0 ≤ α * Real.logb 2 m by positivity]
    exact ((Nat.cast_le.2 hcard_le_sparse).trans hsp).trans (hdiv_le.trans h3)
  have hlight_total :
      ((H_C.edges.filter fun e => ¬IsHeavyEdge f X_C Y_S e.1 e.2).card : ℝ) ≤
        (A_C.card : ℝ) * (3 * α * Real.logb 2 m) := by
    have hbi : H_C.edges.filter (fun e => ¬IsHeavyEdge f X_C Y_S e.1 e.2) =
        A_C.biUnion fun u =>
          H_C.edges.filter fun e => e.1 = u ∧ ¬IsHeavyEdge f X_C Y_S e.1 e.2 := by
      ext e
      simp only [mem_filter, mem_biUnion]
      constructor
      · intro ⟨he, hnl⟩
        exact ⟨e.1, hleft_eq ▸ H_C.mem_left_of_mem_edges he, he, rfl, hnl⟩
      · rintro ⟨u, _, he, _, hnl⟩
        exact ⟨he, hnl⟩
    have hcard_eq :
        (H_C.edges.filter fun e => ¬IsHeavyEdge f X_C Y_S e.1 e.2).card =
          ∑ u ∈ A_C,
            (H_C.edges.filter fun e => e.1 = u ∧ ¬IsHeavyEdge f X_C Y_S e.1 e.2).card := by
      rw [hbi, card_biUnion]
      intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h₁ h₂
      exact hne ((mem_filter.1 h₁).2.1.symm.trans (mem_filter.1 h₂).2.1)
    rw [hcard_eq, Nat.cast_sum]
    calc ∑ u ∈ A_C,
          ((H_C.edges.filter fun e => e.1 = u ∧ ¬IsHeavyEdge f X_C Y_S e.1 e.2).card : ℝ)
        ≤ ∑ _u ∈ A_C, (3 * α * Real.logb 2 m) := sum_le_sum fun u hu => hlight_per_u u hu
      _ = (A_C.card : ℝ) * (3 * α * Real.logb 2 m) := by simp [nsmul_eq_mul]
  have hHC'_edges : H_C'.edges = H_C.edges.filter fun e => IsHeavyEdge f X_C Y_S e.1 e.2 := by
    ext e; simp only [H_C', BipartiteGraph.mem_edges_filterEdges, mem_filter]
  have hE_split : H_C'.edges.card +
      (H_C.edges.filter fun e => ¬IsHeavyEdge f X_C Y_S e.1 e.2).card = H_C.edges.card := by
    rw [hHC'_edges]
    exact card_filter_add_card_filter_not (s := H_C.edges) _
  have hE'_ge : (H_C.edges.card : ℝ) - (A_C.card : ℝ) * (3 * α * Real.logb 2 m) ≤
      (H_C'.edges.card : ℝ) := by
    have hcast : (H_C'.edges.card : ℝ) +
        ((H_C.edges.filter fun e => ¬IsHeavyEdge f X_C Y_S e.1 e.2).card : ℝ) =
        (H_C.edges.card : ℝ) := by exact_mod_cast hE_split
    linarith
  have hdA_pos : 0 < H_C.avgDegLeft := by
    have : 0 < 6 * α * (Real.logb 2 m) ^ 2 := by positivity
    linarith
  have hE_eq : (H_C.edges.card : ℝ) = (A_C.card : ℝ) * H_C.avgDegLeft := by
    rw [BipartiteGraph.avgDegLeft_eq_div, hleft_eq,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hAC_pos.ne')]
  have hfrac_le : (3 * α * Real.logb 2 m) / H_C.avgDegLeft ≤ 1 / (2 * Real.logb 2 m) := by
    rw [div_le_div_iff₀ hdA_pos (by positivity : (0 : ℝ) < 2 * Real.logb 2 m)]
    have h1 : 3 * α * Real.logb 2 m * (2 * Real.logb 2 m) = 6 * α * (Real.logb 2 m) ^ 2 := by ring
    linarith
  have h1m_nonneg : 0 ≤ 1 - (3 * α * Real.logb 2 m) / H_C.avgDegLeft := by
    have : 1 / (2 * Real.logb 2 m) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hE'_mul : (H_C.edges.card : ℝ) * (1 - (3 * α * Real.logb 2 m) / H_C.avgDegLeft) ≤
      (H_C'.edges.card : ℝ) := by
    have : (H_C.edges.card : ℝ) * (1 - (3 * α * Real.logb 2 m) / H_C.avgDegLeft) =
        (H_C.edges.card : ℝ) - (A_C.card : ℝ) * (3 * α * Real.logb 2 m) := by
      rw [hE_eq]; field_simp [hdA_pos.ne']
    linarith
  have hsq_le : (H_C.edges.card : ℝ) ^ 2 * (1 - 1 / Real.logb 2 m) ≤
      (H_C'.edges.card : ℝ) ^ 2 := by
    have hstep1 : ((H_C.edges.card : ℝ) * (1 - (3 * α * Real.logb 2 m) / H_C.avgDegLeft)) ^ 2 ≤
        (H_C'.edges.card : ℝ) ^ 2 := by
      gcongr
    have hstep2 : 1 - 1 / Real.logb 2 m ≤
        (1 - (3 * α * Real.logb 2 m) / H_C.avgDegLeft) ^ 2 := by
      have hsq_nn : 0 ≤ ((3 * α * Real.logb 2 m) / H_C.avgDegLeft) ^ 2 := sq_nonneg _
      have h2 : 2 * ((3 * α * Real.logb 2 m) / H_C.avgDegLeft) ≤ 1 / Real.logb 2 m := by
        have := mul_le_mul_of_nonneg_left hfrac_le (by norm_num : (0 : ℝ) ≤ 2)
        have hsimp : 2 * (1 / (2 * Real.logb 2 m)) = 1 / Real.logb 2 m := by
          field_simp [hlogm_pos.ne']
        linarith
      nlinarith
    calc (H_C.edges.card : ℝ) ^ 2 * (1 - 1 / Real.logb 2 m)
        ≤ (H_C.edges.card : ℝ) ^ 2 * (1 - (3 * α * Real.logb 2 m) / H_C.avgDegLeft) ^ 2 :=
          mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _)
      _ = ((H_C.edges.card : ℝ) * (1 - (3 * α * Real.logb 2 m) / H_C.avgDegLeft)) ^ 2 := by ring
      _ ≤ (H_C'.edges.card : ℝ) ^ 2 := hstep1
  rw [BipartiteGraph.graphMeasure_eq_sq_div, BipartiteGraph.graphMeasure_eq_sq_div,
    BipartiteGraph.left_filterEdges, BipartiteGraph.right_filterEdges, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hsq_le (by positivity)

/-- **Lemma `lemma:degree_changes` (`inverse-andreev.tex:670-708`)**:
When Alice splits `X_S` into `X_C ⊆ X_S` (leaving `Y_S` unchanged) at a non-special adjusted
node `S` of depth `≤ α log₂ m`, removing light edges from `H_C = G_S[A_C ⊔ B_S]` yields
`H_C'` with `ψ(H_C') ≥ ψ(H_C) * (1 - 1 / log₂ m)`. -/
theorem degree_changes {m r : ℕ} {α β : ℝ} (hm : 2 ≤ m) (hα : 0 < α)
    (hβ_lo : (49 / 100 : ℝ) ≤ β)
    (f : BooleanFunction r)
    (X_S X_C Y_S : Finset (Fin m → BitString r))
    (G_S : BipartiteGraph (BitString m) (BitString m))
    (hG_sub : G_S.IsSubgraph (hypercubeGraph m))
    (hG_adj : IsAdjusted f X_S Y_S G_S)
    (hG_nonspec : ¬IsSpecial α m G_S)
    (A_C : Finset (BitString m)) (hAC_sub : A_C ⊆ G_S.left)
    (hbdd : ∀ u ∈ A_C, IsAlphaBounded β (blockOf f X_C u))
    (hsize : ∀ u ∈ A_C,
      β ^ m * (m : ℝ) ^ m / (2 : ℝ) ^ (α * Real.logb 2 m) ≤ ((blockOf f X_C u).card : ℝ)) :
    let H_C := G_S.induce A_C G_S.right
    let H_C' := H_C.filterEdges fun e => IsHeavyEdge f X_C Y_S e.1 e.2
    H_C.graphMeasure * (1 - 1 / Real.logb 2 m) ≤ H_C'.graphMeasure :=
  degree_changes_core hm hα hβ_lo f X_S X_C Y_S G_S
    (fun _ he => (mem_filter.1 (hG_sub.2.2 he)).2) hG_adj hG_nonspec A_C hAC_sub hbdd hsize

/-- Symmetric version of `degree_changes` when Bob splits `Y_S` into `Y_C ⊆ Y_S`. -/
theorem degree_changes_bob {m r : ℕ} {α β : ℝ} (hm : 2 ≤ m) (hα : 0 < α)
    (hβ_lo : (49 / 100 : ℝ) ≤ β)
    (f : BooleanFunction r)
    (X_S Y_S Y_C : Finset (Fin m → BitString r))
    (G_S : BipartiteGraph (BitString m) (BitString m))
    (hG_sub : G_S.IsSubgraph (hypercubeGraph m))
    (hG_adj : IsAdjusted f X_S Y_S G_S)
    (hG_nonspec : ¬IsSpecial α m G_S)
    (B_C : Finset (BitString m)) (hBC_sub : B_C ⊆ G_S.right)
    (hbdd : ∀ v ∈ B_C, IsAlphaBounded β (blockOf f Y_C v))
    (hsize : ∀ v ∈ B_C,
      β ^ m * (m : ℝ) ^ m / (2 : ℝ) ^ (α * Real.logb 2 m) ≤ ((blockOf f Y_C v).card : ℝ)) :
    let H_C := G_S.induce G_S.left B_C
    let H_C' := H_C.filterEdges fun e => IsHeavyEdge f X_S Y_C e.1 e.2
    H_C.graphMeasure * (1 - 1 / Real.logb 2 m) ≤ H_C'.graphMeasure := by
  intro H_C H_C'
  have hdist : ∀ e ∈ G_S.swap.edges, hammingDist e.1 e.2 = 1 := fun e he => by
    rw [hammingDist_comm]
    exact hammingDist_eq_one_of_mem_hypercubeGraph_edges
      (hG_sub.2.2 (BipartiteGraph.mem_swap_edges.1 he))
  have hcore := degree_changes_core hm hα hβ_lo f Y_S Y_C X_S G_S.swap hdist
    ((isAdjusted_swap f X_S Y_S G_S).2 hG_adj)
    (fun h => hG_nonspec ((isSpecial_swap G_S).1 h))
    B_C (by rwa [BipartiteGraph.swap_left]) hbdd hsize
  have hHC_eq : G_S.swap.induce B_C G_S.swap.right = H_C.swap := by
    rw [BipartiteGraph.swap_right]
    exact (BipartiteGraph.swap_induce G_S G_S.left B_C).symm
  have hHC'_eq : (H_C.swap.filterEdges fun e => IsHeavyEdge f Y_C X_S e.1 e.2) = H_C'.swap := by
    rw [BipartiteGraph.swap_filterEdges]
    refine BipartiteGraph.ext
      (by simp [BipartiteGraph.left_filterEdges])
      (by simp [BipartiteGraph.right_filterEdges]) ?_
    classical
    ext e
    simp only [BipartiteGraph.mem_edges_filterEdges, isHeavyEdge_swap, Prod.fst_swap, Prod.snd_swap]
  simpa only [hHC_eq, hHC'_eq, BipartiteGraph.swap_graphMeasure] using hcore

/-! ### Lemma `lemma:balancing_graph` and `\eqref{eq:semi_subadditivity}` -/

/-- **Lemma `lemma:balancing_graph` (`inverse-andreev.tex:713-725`)** (pruning step):
Every heavy-edged bipartite graph `H` contains an adjusted subgraph `G_C` with
`ψ(G_C) ≥ ψ(H)`. -/
theorem balancing_graph {m r : ℕ} (f : BooleanFunction r)
    (X_C Y_C : Finset (Fin m → BitString r))
    (H : BipartiteGraph (BitString m) (BitString m))
    (hheavy : ∀ e ∈ H.edges, IsHeavyEdge f X_C Y_C e.1 e.2) :
    ∃ G_C : BipartiteGraph (BitString m) (BitString m),
      G_C.IsSubgraph H ∧ IsAdjusted f X_C Y_C G_C ∧ H.graphMeasure ≤ G_C.graphMeasure := by
  classical
  suffices hstrong : ∀ N : ℕ, ∀ H : BipartiteGraph (BitString m) (BitString m),
      H.left.card + H.right.card ≤ N →
      (∀ e ∈ H.edges, IsHeavyEdge f X_C Y_C e.1 e.2) →
      ∃ G_C : BipartiteGraph (BitString m) (BitString m),
        G_C.IsSubgraph H ∧ IsAdjusted f X_C Y_C G_C ∧ H.graphMeasure ≤ G_C.graphMeasure from
    hstrong (H.left.card + H.right.card) H le_rfl hheavy
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro H hHN hh
    by_cases hE0 : H.edges.card = 0
    · refine ⟨BipartiteGraph.empty, BipartiteGraph.empty_isSubgraph H, ?_, ?_⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
      · simp [BipartiteGraph.graphMeasure_eq_sq_div, hE0]
    by_cases hL : ∀ u ∈ H.left, H.avgDegLeft / 2 < (H.degLeft u : ℝ)
    · by_cases hR : ∀ v ∈ H.right, H.avgDegRight / 2 < (H.degRight v : ℝ)
      · exact ⟨H, BipartiteGraph.IsSubgraph.refl H, ⟨hh, hL, hR⟩, le_rfl⟩
      · push Not at hR
        rcases hR with ⟨v, hv, hdeg⟩
        let H₁ := H.induce H.left (H.right.erase v)
        have hsub : H₁.IsSubgraph H := H.induce_isSubgraph _ _
        have hmeas : H.graphMeasure ≤ H₁.graphMeasure :=
          (minimal_degree_balancing_right H hv hdeg).1
        have hlt : H₁.left.card + H₁.right.card < N := by
          have h1 : H₁.left = H.left := BipartiteGraph.induce_left_eq (Subset.refl _) _
          have h2 : H₁.right = H.right.erase v :=
            BipartiteGraph.induce_right_eq _ (erase_subset _ _)
          have hc : (H.right.erase v).card + 1 = H.right.card := card_erase_add_one hv
          rw [h1, h2]; omega
        obtain ⟨G_C, hG_sub, hG_adj, hG_meas⟩ := ih (H₁.left.card + H₁.right.card) hlt H₁ le_rfl
          (fun e he => hh e (hsub.2.2 he))
        exact ⟨G_C, hG_sub.trans hsub, hG_adj, hmeas.trans hG_meas⟩
    · push Not at hL
      rcases hL with ⟨u, hu, hdeg⟩
      let H₁ := H.induce (H.left.erase u) H.right
      have hsub : H₁.IsSubgraph H := H.induce_isSubgraph _ _
      have hmeas : H.graphMeasure ≤ H₁.graphMeasure := (minimal_degree_balancing H hu hdeg).1
      have hlt : H₁.left.card + H₁.right.card < N := by
        have h1 : H₁.left = H.left.erase u := BipartiteGraph.induce_left_eq (erase_subset _ _) _
        have h2 : H₁.right = H.right := BipartiteGraph.induce_right_eq _ (Subset.refl _)
        have hc : (H.left.erase u).card + 1 = H.left.card := card_erase_add_one hu
        rw [h1, h2]; omega
      obtain ⟨G_C, hG_sub, hG_adj, hG_meas⟩ := ih (H₁.left.card + H₁.right.card) hlt H₁ le_rfl
        (fun e he => hh e (hsub.2.2 he))
      exact ⟨G_C, hG_sub.trans hsub, hG_adj, hmeas.trans hG_meas⟩

/-- Core semi-subadditivity step for splitting the left input set `X_S` over any Hamming-distance-1
bipartite graph `G_S`. -/
private theorem semi_subadditivity_core {m r : ℕ} {α β : ℝ} (hm : 2 ≤ m) (hα : 0 < α)
    (hβ_lo : (49 / 100 : ℝ) ≤ β)
    (f : BooleanFunction r)
    (X_S Y_S : Finset (Fin m → BitString r))
    (send : (Fin m → BitString r) → Bool)
    (G_S : BipartiteGraph (BitString m) (BitString m))
    (hG_dist : ∀ e ∈ G_S.edges, hammingDist e.1 e.2 = 1)
    (hG_adj : IsAdjusted f X_S Y_S G_S)
    (hG_nonspec : ¬IsSpecial α m G_S)
    (hbdd : ∀ u ∈ G_S.left, IsAlphaBounded β (blockOf f X_S u))
    (hsize : ∀ u ∈ G_S.left,
      β ^ m * (m : ℝ) ^ m / (2 : ℝ) ^ (α * Real.logb 2 m - 1) ≤ ((blockOf f X_S u).card : ℝ)) :
    let X_L := X_S.filter fun X => send X = false
    let X_R := X_S.filter fun X => send X = true
    ∃ G_L G_R : BipartiteGraph (BitString m) (BitString m),
      G_L.IsSubgraph G_S ∧ G_R.IsSubgraph G_S ∧
      IsAdjusted f X_L Y_S G_L ∧ IsAdjusted f X_R Y_S G_R ∧
      (∀ u ∈ G_L.left, (blockOf f X_S u).card ≤ 2 * (blockOf f X_L u).card) ∧
      (∀ u ∈ G_R.left, (blockOf f X_S u).card ≤ 2 * (blockOf f X_R u).card) ∧
      G_S.graphMeasure * (1 - 1 / Real.logb 2 m) ≤ G_L.graphMeasure + G_R.graphMeasure := by
  classical
  intro X_L X_R
  let A_L := G_S.left.filter fun u => (blockOf f X_S u).card ≤ 2 * (blockOf f X_L u).card
  let A_R := G_S.left.filter fun u => ¬((blockOf f X_S u).card ≤ 2 * (blockOf f X_L u).card)
  have hpart_block (u : BitString m) :
      (blockOf f X_L u).card + (blockOf f X_R u).card = (blockOf f X_S u).card := by
    have hL : blockOf f X_L u = (blockOf f X_S u).filter fun X => send X = false := by
      ext X; simp [blockOf, X_L, and_comm, and_left_comm]
    have hR : blockOf f X_R u = (blockOf f X_S u).filter fun X => ¬(send X = false) := by
      ext X; simp [blockOf, X_R, and_comm, and_left_comm]
    rw [hL, hR]
    exact card_filter_add_card_filter_not (s := blockOf f X_S u) _
  have hAR_half : ∀ u ∈ A_R, (blockOf f X_S u).card ≤ 2 * (blockOf f X_R u).card := by
    intro u hu
    have hnot : ¬((blockOf f X_S u).card ≤ 2 * (blockOf f X_L u).card) := (mem_filter.1 hu).2
    have hsum := hpart_block u
    omega
  have hhalf_size (X_C : Finset (Fin m → BitString r)) (A_C : Finset (BitString m))
      (hsub : A_C ⊆ G_S.left) (hXsub : X_C ⊆ X_S)
      (hhalf : ∀ u ∈ A_C, (blockOf f X_S u).card ≤ 2 * (blockOf f X_C u).card) :
      (∀ u ∈ A_C, IsAlphaBounded β (blockOf f X_C u)) ∧
      (∀ u ∈ A_C,
        β ^ m * (m : ℝ) ^ m / (2 : ℝ) ^ (α * Real.logb 2 m) ≤ ((blockOf f X_C u).card : ℝ)) := by
    refine ⟨fun u hu i => ?_, fun u hu => ?_⟩
    · have hmono : blockOf f X_C u ⊆ blockOf f X_S u := filter_subset_filter _ hXsub
      have hle : ((rowProj i (blockOf f X_C u)).card : ℝ) ≤
          ((rowProj i (blockOf f X_S u)).card : ℝ) := by
        exact_mod_cast card_le_card (rowProj_mono i hmono)
      exact hle.trans (hbdd u (hsub hu) i)
    · have hS := hsize u (hsub hu)
      have h2 : ((blockOf f X_S u).card : ℝ) ≤ 2 * ((blockOf f X_C u).card : ℝ) := by
        exact_mod_cast hhalf u hu
      have hpow : (2 : ℝ) ^ (α * Real.logb 2 m) = (2 : ℝ) ^ (α * Real.logb 2 m - 1) * 2 := by
        rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
      rw [hpow, ← div_div]
      linarith
  have hL_data := hhalf_size X_L A_L (filter_subset _ _) (filter_subset _ _)
    (fun u hu => (mem_filter.1 hu).2)
  have hR_data := hhalf_size X_R A_R (filter_subset _ _) (filter_subset _ _) hAR_half
  let H_L := G_S.induce A_L G_S.right
  let H_R := G_S.induce A_R G_S.right
  let H_L' := H_L.filterEdges fun e => IsHeavyEdge f X_L Y_S e.1 e.2
  let H_R' := H_R.filterEdges fun e => IsHeavyEdge f X_R Y_S e.1 e.2
  have hdegL := degree_changes_core hm hα hβ_lo f X_S X_L Y_S G_S hG_dist hG_adj hG_nonspec
    A_L (filter_subset _ _) hL_data.1 hL_data.2
  have hdegR := degree_changes_core hm hα hβ_lo f X_S X_R Y_S G_S hG_dist hG_adj hG_nonspec
    A_R (filter_subset _ _) hR_data.1 hR_data.2
  obtain ⟨G_L, hGL_sub, hGL_adj, hGL_meas⟩ := balancing_graph f X_L Y_S H_L'
    (fun e he => (BipartiteGraph.mem_edges_filterEdges.1 he).2)
  obtain ⟨G_R, hGR_sub, hGR_adj, hGR_meas⟩ := balancing_graph f X_R Y_S H_R'
    (fun e he => (BipartiteGraph.mem_edges_filterEdges.1 he).2)
  have hsubadd : G_S.graphMeasure ≤ H_L.graphMeasure + H_R.graphMeasure :=
    khrapchenko_subadditive G_S A_L A_R (disjoint_filter.2 fun _ _ h1 h2 => h2 h1) (by
      ext u
      simp only [A_L, A_R, mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun h => by
        by_cases hp : (blockOf f X_S u).card ≤ 2 * (blockOf f X_L u).card
        · exact Or.inl ⟨h, hp⟩
        · exact Or.inr ⟨h, hp⟩⟩)
  have hfactor_nn : 0 ≤ 1 - 1 / Real.logb 2 m := by
    have hm_R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) :=
      (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).2 (by simpa using hm_R)
    have : 1 / Real.logb 2 (m : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hlog1
    linarith
  have hGL_sub_GS : G_L.IsSubgraph G_S :=
    (hGL_sub.trans (H_L.filterEdges_isSubgraph _)).trans (G_S.induce_isSubgraph _ _)
  have hGR_sub_GS : G_R.IsSubgraph G_S :=
    (hGR_sub.trans (H_R.filterEdges_isSubgraph _)).trans (G_S.induce_isSubgraph _ _)
  refine ⟨G_L, G_R, hGL_sub_GS, hGR_sub_GS, hGL_adj, hGR_adj, ?_, ?_, ?_⟩
  · intro u hu
    have huL : u ∈ A_L := by
      have h1 : u ∈ H_L'.left := hGL_sub.1 hu
      have h2 : H_L'.left = H_L.left := BipartiteGraph.left_filterEdges _ _
      have h3 : H_L.left = A_L := BipartiteGraph.induce_left_eq (filter_subset _ _) _
      exact h3 ▸ h2 ▸ h1
    exact (mem_filter.1 huL).2
  · intro u hu
    have huR : u ∈ A_R := by
      have h1 : u ∈ H_R'.left := hGR_sub.1 hu
      have h2 : H_R'.left = H_R.left := BipartiteGraph.left_filterEdges _ _
      have h3 : H_R.left = A_R := BipartiteGraph.induce_left_eq (filter_subset _ _) _
      exact h3 ▸ h2 ▸ h1
    exact hAR_half u huR
  · calc G_S.graphMeasure * (1 - 1 / Real.logb 2 m)
        ≤ (H_L.graphMeasure + H_R.graphMeasure) * (1 - 1 / Real.logb 2 m) :=
          mul_le_mul_of_nonneg_right hsubadd hfactor_nn
      _ = H_L.graphMeasure * (1 - 1 / Real.logb 2 m) +
            H_R.graphMeasure * (1 - 1 / Real.logb 2 m) := add_mul _ _ _
      _ ≤ H_L'.graphMeasure + H_R'.graphMeasure := add_le_add hdegL hdegR
      _ ≤ G_L.graphMeasure + G_R.graphMeasure := add_le_add hGL_meas hGR_meas

/-- **Equation `\eqref{eq:semi_subadditivity}` (`inverse-andreev.tex:735-738`)** for an Alice
step: given a non-special adjusted `G_S` and an Alice partition `X_S = X_L ⊔ X_R`, there
exist adjusted subgraphs `G_L`, `G_R` preserving block-halving and satisfying
`ψ(G_S) * (1 - 1 / log₂ m) ≤ ψ(G_L) + ψ(G_R)`. -/
theorem semi_subadditivity_alice {m r : ℕ} {α β : ℝ} (hm : 2 ≤ m) (hα : 0 < α)
    (hβ_lo : (49 / 100 : ℝ) ≤ β)
    (f : BooleanFunction r)
    (X_S Y_S : Finset (Fin m → BitString r))
    (send : (Fin m → BitString r) → Bool)
    (G_S : BipartiteGraph (BitString m) (BitString m))
    (hG_sub : G_S.IsSubgraph (hypercubeGraph m))
    (hG_adj : IsAdjusted f X_S Y_S G_S)
    (hG_nonspec : ¬IsSpecial α m G_S)
    (hbdd : ∀ u ∈ G_S.left, IsAlphaBounded β (blockOf f X_S u))
    (hsize : ∀ u ∈ G_S.left,
      β ^ m * (m : ℝ) ^ m / (2 : ℝ) ^ (α * Real.logb 2 m - 1) ≤ ((blockOf f X_S u).card : ℝ)) :
    let X_L := X_S.filter fun X => send X = false
    let X_R := X_S.filter fun X => send X = true
    ∃ G_L G_R : BipartiteGraph (BitString m) (BitString m),
      G_L.IsSubgraph G_S ∧ G_R.IsSubgraph G_S ∧
      IsAdjusted f X_L Y_S G_L ∧ IsAdjusted f X_R Y_S G_R ∧
      (∀ u ∈ G_L.left, (blockOf f X_S u).card ≤ 2 * (blockOf f X_L u).card) ∧
      (∀ u ∈ G_R.left, (blockOf f X_S u).card ≤ 2 * (blockOf f X_R u).card) ∧
      G_S.graphMeasure * (1 - 1 / Real.logb 2 m) ≤ G_L.graphMeasure + G_R.graphMeasure :=
  semi_subadditivity_core hm hα hβ_lo f X_S Y_S send G_S
    (fun _ he => (mem_filter.1 (hG_sub.2.2 he)).2) hG_adj hG_nonspec hbdd hsize

/-- Bob-step counterpart of `semi_subadditivity_alice`. -/
theorem semi_subadditivity_bob {m r : ℕ} {α β : ℝ} (hm : 2 ≤ m) (hα : 0 < α)
    (hβ_lo : (49 / 100 : ℝ) ≤ β)
    (f : BooleanFunction r)
    (X_S Y_S : Finset (Fin m → BitString r))
    (send : (Fin m → BitString r) → Bool)
    (G_S : BipartiteGraph (BitString m) (BitString m))
    (hG_sub : G_S.IsSubgraph (hypercubeGraph m))
    (hG_adj : IsAdjusted f X_S Y_S G_S)
    (hG_nonspec : ¬IsSpecial α m G_S)
    (hbdd : ∀ v ∈ G_S.right, IsAlphaBounded β (blockOf f Y_S v))
    (hsize : ∀ v ∈ G_S.right,
      β ^ m * (m : ℝ) ^ m / (2 : ℝ) ^ (α * Real.logb 2 m - 1) ≤ ((blockOf f Y_S v).card : ℝ)) :
    let Y_L := Y_S.filter fun Y => send Y = false
    let Y_R := Y_S.filter fun Y => send Y = true
    ∃ G_L G_R : BipartiteGraph (BitString m) (BitString m),
      G_L.IsSubgraph G_S ∧ G_R.IsSubgraph G_S ∧
      IsAdjusted f X_S Y_L G_L ∧ IsAdjusted f X_S Y_R G_R ∧
      (∀ v ∈ G_L.right, (blockOf f Y_S v).card ≤ 2 * (blockOf f Y_L v).card) ∧
      (∀ v ∈ G_R.right, (blockOf f Y_S v).card ≤ 2 * (blockOf f Y_R v).card) ∧
      G_S.graphMeasure * (1 - 1 / Real.logb 2 m) ≤ G_L.graphMeasure + G_R.graphMeasure := by
  intro Y_L Y_R
  have hdist : ∀ e ∈ G_S.swap.edges, hammingDist e.1 e.2 = 1 := fun e he => by
    rw [hammingDist_comm]
    exact hammingDist_eq_one_of_mem_hypercubeGraph_edges
      (hG_sub.2.2 (BipartiteGraph.mem_swap_edges.1 he))
  obtain ⟨G_L, G_R, hGL_sub, hGR_sub, hGL_adj, hGR_adj, hGL_half, hGR_half, hsemi⟩ :=
    semi_subadditivity_core hm hα hβ_lo f Y_S X_S send G_S.swap hdist
      ((isAdjusted_swap f X_S Y_S G_S).2 hG_adj)
      (fun h => hG_nonspec ((isSpecial_swap G_S).1 h))
      (by simpa only [BipartiteGraph.swap_left] using hbdd)
      (by simpa only [BipartiteGraph.swap_left] using hsize)
  refine ⟨G_L.swap, G_R.swap, ?_, ?_, ?_, ?_,
    by simpa only [BipartiteGraph.swap_right] using hGL_half,
    by simpa only [BipartiteGraph.swap_right] using hGR_half, ?_⟩
  · simpa only [BipartiteGraph.swap_swap] using hGL_sub.swap
  · simpa only [BipartiteGraph.swap_swap] using hGR_sub.swap
  · exact (isAdjusted_swap f X_S Y_L G_L.swap).1
      (by simpa only [BipartiteGraph.swap_swap] using hGL_adj)
  · exact (isAdjusted_swap f X_S Y_R G_R.swap).1
      (by simpa only [BipartiteGraph.swap_swap] using hGR_adj)
  · simpa only [BipartiteGraph.swap_graphMeasure] using hsemi

end Papers.arxiv_2410_10189
