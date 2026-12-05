module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Dubinsky, Kun-Mao Chao, César
   Massri, Gabriel Taubin, "Lower Bounds for the Minimum Spanning Tree Cycle Intersection
   Problem", arXiv:2404.17428, https://arxiv.org/abs/2404.17428. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17428.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Star
import Papers.arxiv_2404_17428.ConvexBound
import Papers.arxiv_2404_17428.UniversalVertex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# $\nu$-Regular Graphs, Equidistribution, and the Conjectural Tight Lower Bound

This module formalizes Section 4 and the Conclusion bound of Dubinsky, Chao, Massri, and Taubin
(`arXiv:2404.17428`) under standard Lean axioms, together with unconditional non-degenerate
joint-hypothesis witness theorems on concrete finite graphs.

## Main results

* `Papers.arxiv_2404_17428.sum_degrees_delete_universal_eq_two_mul_cyclomaticNumber`:
  Degree-sum identity $\sum_{v \in G - \{u\}} d_{G - \{u\}}(v) = 2\nu$ (`main.tex:575`).
* `Papers.arxiv_2404_17428.isNuRegular_iff_isNuRegularCount`: Equivalence of the two
  definitions of $\nu$-regular graphs (Definitions 12 and 13, `main.tex:583-599`).
* `Papers.arxiv_2404_17428.exists_isNuRegular`: Existence of $\nu$-regular graphs for every
  valid `(n, m)` (`main.tex:600-601`).
* `Papers.arxiv_2404_17428.intersectionNumber_of_isNuRegular`: Exact value of $\cap(G)$ for
  any $\nu$-regular graph (`main.tex:698`).
* `Papers.arxiv_2404_17428.intersectionNumber_lt_of_isNuRegular_not_isNuRegular`: Lemma 14
  (`lemma:mu_equidistributed`, `main.tex:609-662`).
* `Papers.arxiv_2404_17428.conjecturedLowerBound_split_le_intersectionNumber` and
  `Papers.arxiv_2404_17428.conjecturedLowerBound_le_intersectionNumber`: Corollary 16
  (`conj:lower_bound`, `main.tex:693-699`), conditional on `NuRegularConjecture`
  (`conj:mu_equidistributed`, `main.tex:682-687`).
* `Papers.arxiv_2404_17428.conjecturedLowerBound_le_capGraph`: Spanning-tree lower bound from
  the Conclusion (`main.tex:808-813`), conditional on `NuRegularConjecture`.
* `Papers.arxiv_2404_17428.nonvacuity_regular_subgraph_K6` and
  `Papers.arxiv_2404_17428.nonvacuity_nuRegular_fin5`: Unconditional non-degenerate
  joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2404_17428

open SimpleGraph

section NuRegularTheory

/-- Degree-sum identity on `G - {u}` (`main.tex:575`): if `u` is a universal vertex of `G`, then
`∑ v ∈ univ.erase u, (d_G(v) - 1) = 2 * ν`. -/
theorem sum_degrees_delete_universal_eq_two_mul_cyclomaticNumber {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u : V} (hu : G.IsUniversal u) :
    ∑ v ∈ Finset.univ.erase u, ((G.neighborSet v).ncard - 1) = 2 * cyclomaticNumber G := by
  classical
  let G' := G.induce {v : V | v ≠ u}
  have hdeg_eq : ∀ x : ↑{v : V | v ≠ u}, (G.neighborSet x.1).ncard - 1 = G'.degree x := by
    intro x
    have himg : Subtype.val '' G'.neighborSet x = G.neighborSet x.1 \ {u} := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, z.2⟩
      · rintro ⟨hw, hwu⟩
        exact ⟨⟨w, hwu⟩, hw, rfl⟩
    have humem : u ∈ G.neighborSet x.1 := (hu x.2.symm).symm
    rw [← ncard_neighborSet, ← Set.ncard_sdiff_singleton_of_mem humem, ← himg,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  have hbij : ∑ v ∈ Finset.univ.erase u, ((G.neighborSet v).ncard - 1) =
      ∑ x : ↑{v : V | v ≠ u}, G'.degree x := by
    refine Finset.sum_bij (fun v hv ↦ ⟨v, (Finset.mem_erase.mp hv).1⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
    · intro x _; exact ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩
    · intro v hv; exact hdeg_eq ⟨v, (Finset.mem_erase.mp hv).1⟩
  have hhand : ∑ x : ↑{v : V | v ≠ u}, G'.degree x = 2 * G'.edgeSet.ncard := by
    rw [G'.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, coe_edgeFinset]
  have hedge_eq : G'.edgeSet.ncard = cyclomaticNumber G := by
    rw [cyclomaticNumber_eq_ncard_sdiff (starGraph_le_iff.mpr hu) (isTree_starGraph u)]
    have himg : Sym2.map (Subtype.val : ↑{v : V | v ≠ u} → V) '' G'.edgeSet =
        G.edgeSet \ (starGraph u).edgeSet := by
      ext f
      constructor
      · rintro ⟨f', hf', rfl⟩
        induction f' using Sym2.ind with
        | _ a b =>
          refine ⟨hf', ?_⟩
          intro h
          rcases (starGraph_adj.mp h).2 with ha | hb
          · exact a.2 ha
          · exact b.2 hb
      · rintro ⟨hfG, hfS⟩
        induction f using Sym2.ind with
        | _ a b =>
          have ha : a ≠ u := by
            rintro rfl
            exact hfS (starGraph_center_adj (G.ne_of_adj hfG))
          have hb : b ≠ u := by
            rintro rfl
            exact hfS (starGraph_center_adj' (G.ne_of_adj hfG).symm)
          exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hfG, rfl⟩
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  rw [hbij, hhand, hedge_eq]

/-- Independence of `IsNuRegular` from the choice of universal vertex `u`. -/
theorem isNuRegular_forall_universal {V : Type*} [Finite V] {G : SimpleGraph V}
    (hreg : IsNuRegular G) {u : V} (hu : G.IsUniversal u) :
    ∀ v : V, v ≠ u →
      (G.neighborSet v).ncard = (2 * cyclomaticNumber G) / (Nat.card V - 1) + 1 ∨
      (G.neighborSet v).ncard = (2 * cyclomaticNumber G) / (Nat.card V - 1) + 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases (isNuRegular_iff G).mp hreg with ⟨_, u₀, hu₀, hdeg₀⟩
  intro v hvu
  by_cases hv0 : v = u₀
  · subst hv0
    have hu_deg : (G.neighborSet u).ncard = Fintype.card V - 1 := by
      rw [ncard_neighborSet]
      exact (G.degree_eq_card_sub_one u).mpr hu
    have hv_deg : (G.neighborSet v).ncard = Fintype.card V - 1 := by
      rw [ncard_neighborSet]
      exact (G.degree_eq_card_sub_one v).mpr hu₀
    rw [hv_deg, ← hu_deg]
    exact hdeg₀ u hvu.symm
  · exact hdeg₀ v hv0

/-- Equivalence of the two definitions of $\nu$-regular graphs (Definitions 12 and 13,
`main.tex:583-599`). -/
theorem isNuRegular_iff_isNuRegularCount {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsNuRegular G ↔ IsNuRegularCount G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [isNuRegular_iff, isNuRegularCount_iff]
  have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  constructor
  · rintro ⟨hgt, u, hu, hdeg⟩
    refine ⟨hgt, u, hu, ?_⟩
    set n := Nat.card V
    set ν := cyclomaticNumber G
    set q := (2 * ν) / (n - 1)
    set r := (2 * ν) % (n - 1)
    let S₁ : Finset V := (Finset.univ.erase u).filter (fun v ↦ (G.neighborSet v).ncard = q + 1)
    let S₂ : Finset V := (Finset.univ.erase u).filter (fun v ↦ (G.neighborSet v).ncard = q + 2)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 := (Finset.mem_filter.mp hv1).2
      have h2 := (Finset.mem_filter.mp hv2).2
      omega
    have hunion : S₁ ∪ S₂ = Finset.univ.erase u := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hv
        rcases hdeg v (Finset.mem_erase.mp hv).1 with h1 | h2
        · exact Or.inl ⟨hv, h1⟩
        · exact Or.inr ⟨hv, h2⟩
    have hcard_sum : S₁.card + S₂.card = n - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, ← hcardV]
    have hsum_deg : S₁.card * q + S₂.card * (q + 1) = 2 * ν := by
      rw [← sum_degrees_delete_universal_eq_two_mul_cyclomaticNumber hu, ← hunion,
        Finset.sum_union hdisj]
      have hs1 : ∑ v ∈ S₁, ((G.neighborSet v).ncard - 1) = S₁.card * q := by
        have h : ∀ v ∈ S₁, (G.neighborSet v).ncard - 1 = q := fun v hv ↦ by
          have hv' : (G.neighborSet v).ncard = q + 1 := (Finset.mem_filter.mp hv).2
          rw [hv', Nat.add_sub_cancel]
        rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]
      have hs2 : ∑ v ∈ S₂, ((G.neighborSet v).ncard - 1) = S₂.card * (q + 1) := by
        have h : ∀ v ∈ S₂, (G.neighborSet v).ncard - 1 = q + 1 := fun v hv ↦ by
          have hv' : (G.neighborSet v).ncard = q + 2 := (Finset.mem_filter.mp hv).2
          rw [hv']
          rfl
        rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]
      rw [hs1, hs2]
    have hdiv : (n - 1) * q + r = 2 * ν := Nat.div_add_mod (2 * ν) (n - 1)
    have hr_lt : r < n - 1 := Nat.mod_lt (2 * ν) (by omega)
    have hS2 : S₂.card = r := by
      have : (S₁.card + S₂.card) * q + S₂.card = 2 * ν := by
        calc
          (S₁.card + S₂.card) * q + S₂.card = S₁.card * q + S₂.card * (q + 1) := by ring
          _ = 2 * ν := hsum_deg
      rw [hcard_sum] at this
      omega
    have hS1 : S₁.card = n - 1 - r := by omega
    have hset1 : {v : V | v ≠ u ∧ (G.neighborSet v).ncard = q + 1} = (S₁ : Set V) := by
      ext v; simp [S₁]
    have hset2 : {v : V | v ≠ u ∧ (G.neighborSet v).ncard = q + 2} = (S₂ : Set V) := by
      ext v; simp [S₂]
    rw [hset1, hset2, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact ⟨hS1, hS2⟩
  · rintro ⟨hgt, u, hu, h1, h2⟩
    refine ⟨hgt, u, hu, ?_⟩
    set n := Nat.card V
    set ν := cyclomaticNumber G
    set q := (2 * ν) / (n - 1)
    set r := (2 * ν) % (n - 1)
    let S₁ : Finset V := (Finset.univ.erase u).filter (fun v ↦ (G.neighborSet v).ncard = q + 1)
    let S₂ : Finset V := (Finset.univ.erase u).filter (fun v ↦ (G.neighborSet v).ncard = q + 2)
    have hset1 : {v : V | v ≠ u ∧ (G.neighborSet v).ncard = q + 1} = (S₁ : Set V) := by
      ext v; simp [S₁]
    have hset2 : {v : V | v ≠ u ∧ (G.neighborSet v).ncard = q + 2} = (S₂ : Set V) := by
      ext v; simp [S₂]
    rw [hset1, Set.ncard_coe_finset] at h1
    rw [hset2, Set.ncard_coe_finset] at h2
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have ha := (Finset.mem_filter.mp hv1).2
      have hb := (Finset.mem_filter.mp hv2).2
      omega
    have hsub : S₁ ∪ S₂ ⊆ Finset.univ.erase u := by
      intro v hv
      rcases Finset.mem_union.mp hv with h | h <;> exact (Finset.mem_filter.mp h).1
    have hr_lt : r < n - 1 := Nat.mod_lt (2 * ν) (by omega)
    have hcard_eq : (S₁ ∪ S₂).card = (Finset.univ.erase u).card := by
      rw [Finset.card_union_of_disjoint hdisj, h1, h2,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, ← hcardV]
      omega
    have hunion : S₁ ∪ S₂ = Finset.univ.erase u := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    intro v hvu
    have hv : v ∈ S₁ ∪ S₂ := hunion.symm ▸ Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
    rcases Finset.mem_union.mp hv with hs1 | hs2
    · exact Or.inl (Finset.mem_filter.mp hs1).2
    · exact Or.inr (Finset.mem_filter.mp hs2).2

/-- Algebraic identity for the conjectured lower bound (`main.tex:698`):
`(n - 1 - r) * choose q 2 + r * choose (q + 1) 2 = (n - 1) * choose q 2 + q * r`. -/
theorem conjecturedLowerBound_eq_split {n ν : ℕ} (hn : 1 < n) :
    (n - 1 - (2 * ν) % (n - 1)) * ((2 * ν) / (n - 1)).choose 2 +
        ((2 * ν) % (n - 1)) * (((2 * ν) / (n - 1)) + 1).choose 2 =
      conjecturedLowerBound n ν := by
  rw [conjecturedLowerBound_eq_formula]
  set q := (2 * ν) / (n - 1)
  set r := (2 * ν) % (n - 1)
  have hr : r ≤ n - 1 := le_of_lt (Nat.mod_lt (2 * ν) (by omega))
  rw [Nat.choose_succ_succ q 1, Nat.choose_one_right, mul_add, add_comm (r * q), ← add_assoc,
    ← add_mul, Nat.sub_add_cancel hr, mul_comm r q]

/-- Exact formula for `intersectionNumber G` when `G` is $\nu$-regular (`main.tex:698`). -/
theorem intersectionNumber_of_isNuRegular {V : Type*} [Finite V] {G : SimpleGraph V}
    (hreg : IsNuRegular G) :
    intersectionNumber G = conjecturedLowerBound (Nat.card V) (cyclomaticNumber G) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcnt := isNuRegular_iff_isNuRegularCount.mp hreg
  rcases (isNuRegular_iff G).mp hreg with ⟨hgt, u, hu, hdeg⟩
  rcases (isNuRegularCount_iff G).mp hcnt with ⟨_, u', hu', h1', h2'⟩
  -- Apply `hdeg` at `u` directly via the counting characterization at `u`.
  set n := Nat.card V
  set ν := cyclomaticNumber G
  set q := (2 * ν) / (n - 1)
  set r := (2 * ν) % (n - 1)
  let S₁ : Finset V := (Finset.univ.erase u).filter (fun v ↦ (G.neighborSet v).ncard = q + 1)
  let S₂ : Finset V := (Finset.univ.erase u).filter (fun v ↦ (G.neighborSet v).ncard = q + 2)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have ha := (Finset.mem_filter.mp hv1).2
    have hb := (Finset.mem_filter.mp hv2).2
    omega
  have hunion : S₁ ∪ S₂ = Finset.univ.erase u := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hv
      rcases hdeg v (Finset.mem_erase.mp hv).1 with ha | hb
      · exact Or.inl ⟨hv, ha⟩
      · exact Or.inr ⟨hv, hb⟩
  have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hcard_sum : S₁.card + S₂.card = n - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, ← hcardV]
  have hsum_deg : S₁.card * q + S₂.card * (q + 1) = 2 * ν := by
    rw [← sum_degrees_delete_universal_eq_two_mul_cyclomaticNumber hu, ← hunion,
      Finset.sum_union hdisj]
    have hs1 : ∑ v ∈ S₁, ((G.neighborSet v).ncard - 1) = S₁.card * q := by
      have h : ∀ v ∈ S₁, (G.neighborSet v).ncard - 1 = q := fun v hv ↦ by
        have hv' : (G.neighborSet v).ncard = q + 1 := (Finset.mem_filter.mp hv).2
        rw [hv', Nat.add_sub_cancel]
      rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]
    have hs2 : ∑ v ∈ S₂, ((G.neighborSet v).ncard - 1) = S₂.card * (q + 1) := by
      have h : ∀ v ∈ S₂, (G.neighborSet v).ncard - 1 = q + 1 := fun v hv ↦ by
        have hv' : (G.neighborSet v).ncard = q + 2 := (Finset.mem_filter.mp hv).2
        rw [hv']
        rfl
      rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]
    rw [hs1, hs2]
  have hdiv : (n - 1) * q + r = 2 * ν := Nat.div_add_mod (2 * ν) (n - 1)
  have hS2 : S₂.card = r := by
    have : (S₁.card + S₂.card) * q + S₂.card = 2 * ν := by
      calc
        (S₁.card + S₂.card) * q + S₂.card = S₁.card * q + S₂.card * (q + 1) := by ring
        _ = 2 * ν := hsum_deg
    rw [hcard_sum] at this
    omega
  have hS1 : S₁.card = n - 1 - r := by omega
  rw [intersectionNumber_eq_star_formula_ncard hu, ← hunion, Finset.sum_union hdisj]
  have hsum1 : ∑ v ∈ S₁, ((G.neighborSet v).ncard - 1).choose 2 = S₁.card * q.choose 2 := by
    have h : ∀ v ∈ S₁, ((G.neighborSet v).ncard - 1).choose 2 = q.choose 2 := fun v hv ↦ by
      have hv' : (G.neighborSet v).ncard = q + 1 := (Finset.mem_filter.mp hv).2
      rw [hv', Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]
  have hsum2 : ∑ v ∈ S₂, ((G.neighborSet v).ncard - 1).choose 2 = S₂.card * (q + 1).choose 2 := by
    have h : ∀ v ∈ S₂, ((G.neighborSet v).ncard - 1).choose 2 = (q + 1).choose 2 := fun v hv ↦ by
      have hv' : (G.neighborSet v).ncard = q + 2 := (Finset.mem_filter.mp hv).2
      rw [hv']
      rfl
    rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]
  rw [hsum1, hsum2, hS1, hS2]
  exact conjecturedLowerBound_eq_split hgt

/-- Edge-switch step (`main.tex:627-661`): every non-$\nu$-regular graph `H` with universal
vertex `u` admits an edge switch preserving `u`'s universality and the edge count while
strictly decreasing `intersectionNumber H`. -/
private lemma exists_edge_switch_lt {V : Type*} [Fintype V]
    {H : SimpleGraph V} {u : V} (hu : H.IsUniversal u) (hn : 1 < Fintype.card V)
    (hnot : ¬IsNuRegular H) :
    ∃ H' : SimpleGraph V, H'.IsUniversal u ∧ H'.edgeSet.ncard = H.edgeSet.ncard ∧
      intersectionNumber H' < intersectionNumber H := by
  classical
  let S : Finset V := Finset.univ.erase u
  have hSne : S.Nonempty := by
    have hcard : 0 < S.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      omega
    exact Finset.card_pos.mp hcard
  obtain ⟨vmax, hvmaxS, hvmax_ge⟩ := S.exists_max_image (fun v ↦ (H.neighborSet v).ncard) hSne
  obtain ⟨vmin, hvminS, hvmin_le⟩ := S.exists_min_image (fun v ↦ (H.neighborSet v).ncard) hSne
  have hvmax_ne : vmax ≠ u := (Finset.mem_erase.mp hvmaxS).1
  have hvmin_ne : vmin ≠ u := (Finset.mem_erase.mp hvminS).1
  have hdeg_pos : ∀ v ∈ S, 1 ≤ (H.neighborSet v).ncard := fun v hv ↦
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, (hu (Finset.mem_erase.mp hv).1.symm).symm⟩
  -- Show d(vmax) - d(vmin) ≥ 2.
  have hgap : (H.neighborSet vmin).ncard + 2 ≤ (H.neighborSet vmax).ncard := by
    by_contra hlt
    push Not at hlt
    set d := (H.neighborSet vmin).ncard - 1
    have hrange : ∀ v ∈ S, (H.neighborSet v).ncard - 1 = d ∨
        (H.neighborSet v).ncard - 1 = d + 1 := by
      intro v hv
      have hlo := hvmin_le v hv
      have hhi := hvmax_ge v hv
      have hp := hdeg_pos vmin hvminS
      omega
    let T₁ : Finset V := S.filter (fun v ↦ (H.neighborSet v).ncard - 1 = d)
    let T₂ : Finset V := S.filter (fun v ↦ (H.neighborSet v).ncard - 1 = d + 1)
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      omega
    have hunion : T₁ ∪ T₂ = S := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, T₁, T₂]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ (hrange v hv).imp (⟨hv, ·⟩) (⟨hv, ·⟩)⟩
    have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
    have hcardS : S.card = Nat.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcardV]
    have hcard_sum : T₁.card + T₂.card = Nat.card V - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hcardS]
    have hvmin_T1 : vmin ∈ T₁ := Finset.mem_filter.mpr ⟨hvminS, rfl⟩
    have hT1_pos : 0 < T₁.card := Finset.card_pos.mpr ⟨vmin, hvmin_T1⟩
    have hT2_lt : T₂.card < Nat.card V - 1 := by omega
    have hsum : (Nat.card V - 1) * d + T₂.card = 2 * cyclomaticNumber H := by
      rw [← sum_degrees_delete_universal_eq_two_mul_cyclomaticNumber hu]
      change (Nat.card V - 1) * d + T₂.card = ∑ v ∈ S, ((H.neighborSet v).ncard - 1)
      rw [← hunion, Finset.sum_union hdisj]
      have hs1 : ∑ v ∈ T₁, ((H.neighborSet v).ncard - 1) = T₁.card * d := by
        rw [Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2),
          Finset.sum_const, smul_eq_mul]
      have hs2 : ∑ v ∈ T₂, ((H.neighborSet v).ncard - 1) = T₂.card * (d + 1) := by
        rw [Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2),
          Finset.sum_const, smul_eq_mul]
      rw [hs1, hs2, ← hcard_sum]
      ring
    have hq_eq : (2 * cyclomaticNumber H) / (Nat.card V - 1) = d := by
      rw [← hsum, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hT2_lt, add_zero]
    apply hnot
    rw [isNuRegular_iff]
    refine ⟨hcardV.symm ▸ hn, u, hu, fun v hvu ↦ ?_⟩
    have hvS : v ∈ S := Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
    have hp := hdeg_pos v hvS
    rw [hq_eq]
    rcases hrange v hvS with h1 | h2 <;> [left; right] <;> omega
  -- Find a neighbor `w` of `vmax` that is neither `vmin` nor adjacent to `vmin`.
  have hvmax_ne_vmin : vmax ≠ vmin := by
    intro h; rw [h] at hgap; omega
  let A : Finset V := (H.neighborFinset vmax).erase vmin
  let B : Finset V := (H.neighborFinset vmin).erase vmax
  have hB_lt_A : B.card < A.card := by
    have hAdeg : (H.neighborFinset vmax).card = (H.neighborSet vmax).ncard := by
      rw [card_neighborFinset_eq_degree, ncard_neighborSet]
    have hBdeg : (H.neighborFinset vmin).card = (H.neighborSet vmin).ncard := by
      rw [card_neighborFinset_eq_degree, ncard_neighborSet]
    by_cases hadj : H.Adj vmax vmin
    · have h1 : vmin ∈ H.neighborFinset vmax := (mem_neighborFinset H vmax vmin).mpr hadj
      have h2 : vmax ∈ H.neighborFinset vmin := (mem_neighborFinset H vmin vmax).mpr hadj.symm
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem h2, hAdeg, hBdeg]
      omega
    · have h1 : vmin ∉ H.neighborFinset vmax := fun h ↦
        hadj ((mem_neighborFinset H vmax vmin).mp h)
      have h2 : vmax ∉ H.neighborFinset vmin := fun h ↦
        hadj ((mem_neighborFinset H vmin vmax).mp h).symm
      simp only [A, B, Finset.erase_eq_of_notMem h1, Finset.erase_eq_of_notMem h2, hAdeg, hBdeg]
      omega
  obtain ⟨w, hwA, hwB⟩ := Finset.exists_mem_notMem_of_card_lt_card hB_lt_A
  have hw_ne_vmin : w ≠ vmin := (Finset.mem_erase.mp hwA).1
  have hvmax_w : H.Adj vmax w := (mem_neighborFinset H vmax w).mp (Finset.mem_erase.mp hwA).2
  have hw_ne_vmax : w ≠ vmax := (H.ne_of_adj hvmax_w).symm
  have hnot_vmin_w : ¬H.Adj vmin w := fun h ↦
    hwB (Finset.mem_erase.mpr ⟨hw_ne_vmax, (mem_neighborFinset H vmin w).mpr h⟩)
  have hw_ne_u : w ≠ u := fun h ↦ hnot_vmin_w (h ▸ (hu hvmin_ne.symm).symm)
  -- Define switched graph H' = (H - {vmax, w}) ∪ {vmin, w}.
  let H' : SimpleGraph V := (H.deleteEdges {s(vmax, w)}) ⊔ SimpleGraph.fromEdgeSet {s(vmin, w)}
  have hH'_adj : ∀ a b : V, H'.Adj a b ↔
      (H.Adj a b ∧ s(a, b) ≠ s(vmax, w)) ∨ (s(a, b) = s(vmin, w) ∧ a ≠ b) := by
    intro a b
    simp only [H', sup_adj, deleteEdges_adj, Set.mem_singleton_iff, fromEdgeSet_adj]
  have hu' : H'.IsUniversal u := by
    intro x hux
    rw [hH'_adj]
    left
    refine ⟨hu hux, fun heq ↦ ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hvmax_ne h1.symm
    · exact hw_ne_u h1.symm
  have hH'_edges : H'.edgeSet = insert s(vmin, w) (H.edgeSet \ {s(vmax, w)}) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeSet, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, hH'_adj]
      constructor
      · rintro (⟨hab, hne⟩ | ⟨heq, _⟩)
        · exact Or.inr ⟨hab, hne⟩
        · exact Or.inl heq
      · rintro (heq | ⟨hab, hne⟩)
        · right
          refine ⟨heq, ?_⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hw_ne_vmin.symm
          · exact hw_ne_vmin
        · exact Or.inl ⟨hab, hne⟩
  have hcardE : H'.edgeSet.ncard = H.edgeSet.ncard := by
    have hnotmem : s(vmin, w) ∉ H.edgeSet \ {s(vmax, w)} := fun h ↦ hnot_vmin_w h.1
    have hmem : s(vmax, w) ∈ H.edgeSet := hvmax_w
    have hpos : 0 < H.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(vmax, w), hmem⟩
    rw [hH'_edges, Set.ncard_insert_of_notMem hnotmem (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem hmem]
    omega
  have hdeg_vmax : (H'.neighborSet vmax).ncard = (H.neighborSet vmax).ncard - 1 := by
    have hset : H'.neighborSet vmax = H.neighborSet vmax \ {w} := by
      ext x
      simp only [mem_neighborSet, hH'_adj, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hx, hne⟩ | ⟨heq, _⟩)
        · refine ⟨hx, fun hxw ↦ hne (by rw [hxw])⟩
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hvmax_ne_vmin h1).elim
          · exact (hw_ne_vmax h1.symm).elim
      · rintro ⟨hx, hxw⟩
        left
        refine ⟨hx, fun heq ↦ ?_⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hxw h2
        · exact H.ne_of_adj hx h2.symm
    rw [hset, Set.ncard_sdiff_singleton_of_mem hvmax_w]
  have hdeg_vmin : (H'.neighborSet vmin).ncard = (H.neighborSet vmin).ncard + 1 := by
    have hset : H'.neighborSet vmin = insert w (H.neighborSet vmin) := by
      ext x
      simp only [mem_neighborSet, hH'_adj, Set.mem_insert_iff]
      constructor
      · rintro (⟨hx, _⟩ | ⟨heq, _⟩)
        · exact Or.inr hx
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
          · exact Or.inl rfl
          · exact (hw_ne_vmin h1.symm).elim
      · rintro (rfl | hx)
        · exact Or.inr ⟨rfl, hw_ne_vmin.symm⟩
        · left
          refine ⟨hx, fun heq ↦ ?_⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvmax_ne_vmin h1.symm
          · exact hw_ne_vmin h1.symm
    rw [hset, Set.ncard_insert_of_notMem hnot_vmin_w (Set.toFinite _)]
  have hdeg_other : ∀ v : V, v ≠ vmax → v ≠ vmin →
      (H'.neighborSet v).ncard = (H.neighborSet v).ncard := by
    intro v hv1 hv2
    by_cases hvw : v = w
    · subst hvw
      have hset : H'.neighborSet v = insert vmin (H.neighborSet v \ {vmax}) := by
        ext x
        simp only [mem_neighborSet, hH'_adj, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff]
        constructor
        · rintro (⟨hx, hne⟩ | ⟨heq, _⟩)
          · refine Or.inr ⟨hx, fun hxv ↦ hne ?_⟩
            rw [hxv, Sym2.eq_swap]
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨_, rfl⟩
            · exact (hw_ne_vmin h1).elim
            · exact Or.inl rfl
        · rintro (rfl | ⟨hx, hxv⟩)
          · exact Or.inr ⟨Sym2.eq_swap, hw_ne_vmin⟩
          · left
            refine ⟨hx, fun heq ↦ ?_⟩
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hw_ne_vmax h1
            · exact hxv h2
      have hnotmem : vmin ∉ H.neighborSet v \ {vmax} := fun h ↦ hnot_vmin_w h.1.symm
      have hpos : 0 < (H.neighborSet v).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨vmax, hvmax_w.symm⟩
      rw [hset, Set.ncard_insert_of_notMem hnotmem (Set.toFinite _),
        Set.ncard_sdiff_singleton_of_mem hvmax_w.symm]
      omega
    · have hset : H'.neighborSet v = H.neighborSet v := by
        ext x
        simp only [mem_neighborSet, hH'_adj]
        constructor
        · rintro (⟨hx, _⟩ | ⟨heq, _⟩)
          · exact hx
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (hv2 h1).elim
            · exact (hvw h1).elim
        · intro hx
          left
          refine ⟨hx, fun heq ↦ ?_⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hv1 h1
          · exact hvw h1
      rw [hset]
  -- Compare intersectionNumber H' and intersectionNumber H via Lemma 7.
  refine ⟨H', hu', hcardE, ?_⟩
  rw [intersectionNumber_eq_star_formula_ncard hu', intersectionNumber_eq_star_formula_ncard hu]
  change ∑ v ∈ S, ((H'.neighborSet v).ncard - 1).choose 2 <
    ∑ v ∈ S, ((H.neighborSet v).ncard - 1).choose 2
  have hvmax_in : vmax ∈ S := hvmaxS
  have hvmin_in : vmin ∈ S.erase vmax := Finset.mem_erase.mpr ⟨hvmax_ne_vmin.symm, hvminS⟩
  rw [← Finset.add_sum_erase S _ hvmax_in, ← Finset.add_sum_erase S _ hvmax_in,
    ← Finset.add_sum_erase (S.erase vmax) _ hvmin_in,
    ← Finset.add_sum_erase (S.erase vmax) _ hvmin_in]
  have hrest_eq :
      ∑ v ∈ (S.erase vmax).erase vmin, ((H'.neighborSet v).ncard - 1).choose 2 =
        ∑ v ∈ (S.erase vmax).erase vmin, ((H.neighborSet v).ncard - 1).choose 2 := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv2 : v ≠ vmin := (Finset.mem_erase.mp hv).1
    have hv1 : v ≠ vmax := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    rw [hdeg_other v hv1 hv2]
  rw [hrest_eq, hdeg_vmax, hdeg_vmin]
  set k := (H.neighborSet vmin).ncard - 1
  set t := (H.neighborSet vmax).ncard - (H.neighborSet vmin).ncard
  have hmin_pos : 1 ≤ (H.neighborSet vmin).ncard := hdeg_pos vmin hvminS
  have ht : 2 ≤ t := by omega
  have h1 : (H.neighborSet vmax).ncard - 1 - 1 = k + (t - 1) := by omega
  have h2 : (H.neighborSet vmax).ncard - 1 = k + (t - 1) + 1 := by omega
  have h3 : (H.neighborSet vmin).ncard + 1 - 1 = k + 1 := by omega
  have hstep1 : (k + (t - 1) + 1).choose 2 = (k + (t - 1)).choose 2 + (k + (t - 1)) := by
    rw [Nat.choose_succ_succ (k + (t - 1)) 1, Nat.choose_one_right, add_comm]
  have hstep2 : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ k 1, Nat.choose_one_right, add_comm]
  rw [h1, h2, h3, hstep1, hstep2]
  omega

/-- Strong-induction helper proving both Lemma 14 (`lemma:mu_equidistributed`) and existence of
$\nu$-regular graphs via repeated edge switches. -/
private lemma exists_isNuRegular_le_of_isUniversal {V : Type*} [Fintype V] :
    ∀ (c : ℕ) (H : SimpleGraph V) (u : V),
      intersectionNumber H = c → H.IsUniversal u → 1 < Fintype.card V →
        (∃ G : SimpleGraph V, IsNuRegular G ∧ G.edgeSet.ncard = H.edgeSet.ncard) ∧
        (¬IsNuRegular H →
          conjecturedLowerBound (Nat.card V) (cyclomaticNumber H) < intersectionNumber H) := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro H u hc hu hn
    by_cases hreg : IsNuRegular H
    · exact ⟨⟨H, hreg, rfl⟩, fun hnot ↦ (hnot hreg).elim⟩
    · obtain ⟨H', hu', hE', hlt⟩ := exists_edge_switch_lt hu hn hreg
      have hcyc_eq : cyclomaticNumber H' = cyclomaticNumber H := by
        rw [cyclomaticNumber_eq, cyclomaticNumber_eq, hE']
      obtain ⟨⟨G, hGreg, hGE⟩, hlt_ih⟩ := ih (intersectionNumber H') (hc ▸ hlt) H' u rfl hu' hn
      refine ⟨⟨G, hGreg, hGE.trans hE'⟩, fun _ ↦ ?_⟩
      by_cases hreg' : IsNuRegular H'
      · rw [← hcyc_eq, ← intersectionNumber_of_isNuRegular hreg']
        exact hlt
      · rw [← hcyc_eq]
        exact lt_trans (hlt_ih hreg') hlt

/-- Existence of a $\nu$-regular graph (`main.tex:600-601`): for every `n > 1` and every
`n - 1 ≤ m ≤ n.choose 2`, there exists a $\nu$-regular graph on `Fin n` with `m` edges. -/
theorem exists_isNuRegular {n m : ℕ} (hn : 1 < n) (hm_lo : n - 1 ≤ m) (hm_hi : m ≤ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), IsNuRegular G ∧ G.edgeSet.ncard = m := by
  classical
  let u₀ : Fin n := ⟨0, by omega⟩
  let topE : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let starE : Finset (Sym2 (Fin n)) := (starGraph u₀).edgeFinset
  have hsub : starE ⊆ topE := edgeFinset_subset_edgeFinset.mpr le_top
  have hcard_top : topE.card = n.choose 2 := by
    change (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hcard_star : starE.card = n - 1 := by
    have h1 : starE.card + 1 = Fintype.card (Fin n) := (isTree_starGraph u₀).card_edgeFinset
    simp only [Fintype.card_fin] at h1
    omega
  have hcard_sdiff : (topE \ starE).card = n.choose 2 - (n - 1) := by
    rw [Finset.card_sdiff_of_subset hsub, hcard_top, hcard_star]
  obtain ⟨S, hSsub, hScard⟩ :=
    Finset.exists_subset_card_eq (s := topE \ starE) (n := m - (n - 1)) (by omega)
  let H₀ : SimpleGraph (Fin n) := starGraph u₀ ⊔ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))
  have hu₀ : H₀.IsUniversal u₀ := by
    rw [← starGraph_le_iff]
    exact le_sup_left
  have hS_nodiag : ∀ e ∈ S, ¬e.IsDiag := fun e he ↦
    not_isDiag_of_mem_edgeFinset (Finset.mem_sdiff.mp (hSsub he)).1
  have hH₀_edges : H₀.edgeSet = (starE : Set (Sym2 (Fin n))) ∪ (S : Set (Sym2 (Fin n))) := by
    ext e
    simp only [H₀, edgeSet_sup, edgeSet_fromEdgeSet, Set.mem_union, Set.mem_sdiff,
      Finset.mem_coe, starE, mem_edgeFinset]
    constructor
    · rintro (h | ⟨heS, _⟩)
      · exact Or.inl h
      · exact Or.inr heS
    · rintro (h | heS)
      · exact Or.inl h
      · exact Or.inr ⟨heS, hS_nodiag e heS⟩
  have hdisj : Disjoint starE S := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_sdiff.mp (hSsub he2)).2 he1
  have hH₀_card : H₀.edgeSet.ncard = m := by
    rw [hH₀_edges, ← Finset.coe_union, Set.ncard_coe_finset,
      Finset.card_union_of_disjoint hdisj, hcard_star, hScard]
    omega
  obtain ⟨⟨G, hGreg, hGE⟩, _⟩ :=
    exists_isNuRegular_le_of_isUniversal (intersectionNumber H₀) H₀ u₀ rfl hu₀ (by simp [hn])
  exact ⟨G, hGreg, hGE.trans hH₀_card⟩

/-- Lemma 14 (`lemma:mu_equidistributed`, `main.tex:609-662`): if `G` is a $\nu$-regular graph
and `H` is a non-$\nu$-regular graph with a universal vertex having the same number of vertices
and edges as `G`, then `intersectionNumber G < intersectionNumber H`. -/
theorem intersectionNumber_lt_of_isNuRegular_not_isNuRegular
    {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} {uH : V₂}
    (hG : IsNuRegular G) (huH : H.IsUniversal uH) (hnot : ¬IsNuRegular H)
    (hV : Nat.card V₁ = Nat.card V₂) (hE : G.edgeSet.ncard = H.edgeSet.ncard) :
    intersectionNumber G < intersectionNumber H := by
  classical
  have : Fintype V₂ := Fintype.ofFinite V₂
  have hgt1 : 1 < Nat.card V₁ := ((isNuRegular_iff G).mp hG).1
  have hn2 : 1 < Fintype.card V₂ := by
    rw [← Nat.card_eq_fintype_card, ← hV]
    exact hgt1
  have hcyc : cyclomaticNumber G = cyclomaticNumber H := by
    rw [cyclomaticNumber_eq, cyclomaticNumber_eq, hV, hE]
  rw [intersectionNumber_of_isNuRegular hG, hV, hcyc]
  exact (exists_isNuRegular_le_of_isUniversal (intersectionNumber H) H uH rfl huH hn2).2 hnot

/-- Corollary 16 (`conj:lower_bound`, `main.tex:693-699`), conditional on Conjecture 15
(`NuRegularConjecture`): for every finite connected graph `G` with `n = |V| > 1`,
`(n - 1) * choose q 2 + q * r ≤ intersectionNumber G`. -/
theorem conjecturedLowerBound_le_intersectionNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    (hConj : NuRegularConjecture) (hG : G.Connected) (hn : 1 < Nat.card V) :
    conjecturedLowerBound (Nat.card V) (cyclomaticNumber G) ≤ intersectionNumber G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let n := Nat.card V
  let eV : V ≃ Fin n := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  let H : SimpleGraph (Fin n) := G.comap eV.symm
  let φ : G ≃g H := {
    toEquiv := eV
    map_rel_iff' := by intro a b; simp [H]
  }
  have hHconn : H.Connected := φ.connected_iff.mp hG
  have hE_eq : G.edgeSet.ncard = H.edgeSet.ncard := by
    have h1 := cyclomaticNumber_add_card_sub_one hG
    have h2 := cyclomaticNumber_add_card_sub_one hHconn
    have h3 := cyclomaticNumber_iso φ
    have h4 : Nat.card V = Nat.card (Fin n) := by simp [n]
    omega
  have hm_lo : n - 1 ≤ H.edgeSet.ncard := by
    have := cyclomaticNumber_add_card_sub_one hHconn
    simp only [Nat.card_fin] at this
    omega
  have hm_hi : H.edgeSet.ncard ≤ n.choose 2 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    simpa using H.card_edgeFinset_le_card_choose_two
  obtain ⟨G₀, hG₀_reg, hG₀_card⟩ := exists_isNuRegular hn hm_lo hm_hi
  have hcap_le : intersectionNumber G₀ ≤ intersectionNumber H :=
    (nuRegularConjecture_iff.mp hConj) n G₀ H hG₀_reg hHconn hG₀_card
  have hcyc_eq : cyclomaticNumber G₀ = cyclomaticNumber G := by
    rw [cyclomaticNumber_eq, cyclomaticNumber_eq, hG₀_card, ← hE_eq, Nat.card_fin]
  rw [intersectionNumber_of_isNuRegular hG₀_reg, Nat.card_fin, hcyc_eq] at hcap_le
  rwa [intersectionNumber_iso φ]

/-- Full verbatim statement of Corollary 16 (`conj:lower_bound`, `main.tex:693-699`), conditional
on `NuRegularConjecture`: both the split equality and the lower bound on `intersectionNumber G`. -/
theorem conjecturedLowerBound_split_le_intersectionNumber {V : Type*} [Finite V]
    {G : SimpleGraph V} (hConj : NuRegularConjecture) (hG : G.Connected) (hn : 1 < Nat.card V) :
    let n := Nat.card V
    let ν := cyclomaticNumber G
    let q := (2 * ν) / (n - 1)
    let r := (2 * ν) % (n - 1)
    (n - 1 - r) * q.choose 2 + r * (q + 1).choose 2 = (n - 1) * q.choose 2 + q * r ∧
      (n - 1) * q.choose 2 + q * r ≤ intersectionNumber G := by
  dsimp only
  rw [← conjecturedLowerBound_eq_formula]
  exact ⟨conjecturedLowerBound_eq_split hn,
    conjecturedLowerBound_le_intersectionNumber hConj hG hn⟩

/-- Spanning-tree form of the conjectured lower bound (Conclusion, `main.tex:808-813`),
conditional on `NuRegularConjecture`: for any spanning tree `T` of a connected graph `G` with
`|V| > 1`, `conjecturedLowerBound (Nat.card V) (cyclomaticNumber G) ≤ capGraph G T hT`. -/
theorem conjecturedLowerBound_le_capGraph {V : Type*} [Finite V] {G T : SimpleGraph V}
    (hConj : NuRegularConjecture) (hTG : T ≤ G) (hT : T.IsTree) (hn : 1 < Nat.card V) :
    conjecturedLowerBound (Nat.card V) (cyclomaticNumber G) ≤ capGraph G T hT := by
  have hGconn : G.Connected := hT.connected.mono hTG
  exact (conjecturedLowerBound_le_intersectionNumber hConj hGconn hn).trans
    (intersectionNumber_le_capGraph hT hTG)

end NuRegularTheory

section NonVacuityWitnesses

/-- Concrete non-degenerate joint-hypothesis witness for `teo:main`, `teo:universal_vertex`,
`lemma:star_formula`, and `lemma:bound_regular_graph` on `K_6`: vertex `0` is universal,
`K_6 - {0}` is `4`-regular (`k = 4 ≥ 4`), `intersectionNumber K_6 = 30`, and
`graphLowerBound K_6 = 5` (giving ratio `1 / 6 ∈ [1 / 8, 1 / 4]`). -/
theorem nonvacuity_regular_subgraph_K6 :
    let G : SimpleGraph (Fin 6) := ⊤
    G.Connected ∧ G.IsUniversal (0 : Fin 6) ∧ 1 < Fintype.card (Fin 6) ∧
      (G.induce {v : Fin 6 | v ≠ 0}).IsRegularOfDegree 4 ∧
      intersectionNumber G = 30 ∧ graphLowerBound G = 5 := by
  let G : SimpleGraph (Fin 6) := ⊤
  have hu : G.IsUniversal (0 : Fin 6) := fun _ h ↦ h
  have hconn : G.Connected := Connected.of_isUniversal hu
  have hn : 1 < Fintype.card (Fin 6) := by decide
  have hreg : (G.induce {v : Fin 6 | v ≠ 0}).IsRegularOfDegree 4 := by
    intro x
    rw [← card_neighborFinset_eq_degree]
    have hnf : (G.induce {v : Fin 6 | v ≠ 0}).neighborFinset x = Finset.univ.erase x := by
      ext y
      simp only [mem_neighborFinset, induce_adj, Finset.mem_erase, Finset.mem_univ, and_true, G,
        top_adj, ne_eq]
      exact ⟨fun h hxy ↦ h (congrArg Subtype.val hxy.symm),
        fun h hxy ↦ h (Subtype.ext hxy.symm)⟩
    rw [hnf, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    have hcard : Fintype.card ↑{v : Fin 6 | v ≠ 0} = 5 := by decide
    omega
  have hcap : intersectionNumber G = 30 := by
    rw [(intersectionNumber_eq_star_formula hu).1, (intersectionNumber_eq_star_formula hu).2]
    decide
  have hlb : graphLowerBound G = 5 := by
    have hratio := lowerBound_ratio_regular_subgraph_eq hu hn hreg (by decide)
    rw [hcap] at hratio
    norm_num at hratio
    linarith
  exact ⟨hconn, hu, hn, hreg, hcap, hlb⟩

/-- Concrete non-degenerate joint-hypothesis witness for `lemma:mu_equidistributed`,
`IsNuRegular`, and `IsNuRegularCount` on `Fin 5` (`n = 5, m = 6, ν = 2`): `G₅` (star at `0`
plus a matching `{1,2}, {3,4}`) is `ν`-regular with `intersectionNumber G₅ = 0`, while `H₅`
(star at `0` plus path `{1,2}, {2,3}`) has universal vertex `0`, is not `ν`-regular, has the
same `6` edges, and has `intersectionNumber H₅ = 1`. -/
theorem nonvacuity_nuRegular_fin5 :
    let G₅ : SimpleGraph (Fin 5) :=
      starGraph (0 : Fin 5) ⊔ SimpleGraph.fromEdgeSet {s(1, 2), s(3, 4)}
    let H₅ : SimpleGraph (Fin 5) :=
      starGraph (0 : Fin 5) ⊔ SimpleGraph.fromEdgeSet {s(1, 2), s(2, 3)}
    IsNuRegular G₅ ∧ H₅.IsUniversal (0 : Fin 5) ∧ ¬IsNuRegular H₅ ∧
      G₅.edgeSet.ncard = 6 ∧ H₅.edgeSet.ncard = 6 ∧
      intersectionNumber G₅ = 0 ∧ intersectionNumber H₅ = 1 := by
  classical
  let G₅ : SimpleGraph (Fin 5) :=
    starGraph (0 : Fin 5) ⊔ SimpleGraph.fromEdgeSet {s(1, 2), s(3, 4)}
  let H₅ : SimpleGraph (Fin 5) :=
    starGraph (0 : Fin 5) ⊔ SimpleGraph.fromEdgeSet {s(1, 2), s(2, 3)}
  have huG : G₅.IsUniversal (0 : Fin 5) := starGraph_le_iff.mp le_sup_left
  have huH : H₅.IsUniversal (0 : Fin 5) := starGraph_le_iff.mp le_sup_left
  have hGE : G₅.edgeSet.ncard = 6 := by
    have hfin : G₅.edgeFinset =
        {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(3, 4)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        fin_cases a <;> fin_cases b <;> simp [G₅, starGraph_adj]
    rw [← coe_edgeFinset, Set.ncard_coe_finset, hfin]
    decide
  have hHE : H₅.edgeSet.ncard = 6 := by
    have hfin : H₅.edgeFinset =
        {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(2, 3)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        fin_cases a <;> fin_cases b <;> simp [H₅, starGraph_adj]
    rw [← coe_edgeFinset, Set.ncard_coe_finset, hfin]
    decide
  have hGcyc : cyclomaticNumber G₅ = 2 := by
    rw [cyclomaticNumber_eq, hGE]
    simp
  have hHcyc : cyclomaticNumber H₅ = 2 := by
    rw [cyclomaticNumber_eq, hHE]
    simp
  have hGdeg : ∀ v : Fin 5, v ≠ 0 → (G₅.neighborSet v).ncard = 2 := by
    intro v hv
    rw [ncard_neighborSet]
    fin_cases v
    · exact (hv rfl).elim
    · change G₅.degree 1 = 2; decide
    · change G₅.degree 2 = 2; decide
    · change G₅.degree 3 = 2; decide
    · change G₅.degree 4 = 2; decide
  have hGreg : IsNuRegular G₅ := by
    rw [isNuRegular_iff]
    refine ⟨by simp, 0, huG, fun v hv ↦ Or.inl ?_⟩
    rw [hGdeg v hv, hGcyc]
    simp
  have hHdeg4 : (H₅.neighborSet 4).ncard = 1 := by
    rw [ncard_neighborSet]
    decide
  have hHnot : ¬IsNuRegular H₅ := by
    intro hreg
    have h4 := isNuRegular_forall_universal hreg huH 4 (by decide)
    rw [hHdeg4, hHcyc] at h4
    simp at h4
  have hcapG : intersectionNumber G₅ = 0 := by
    rw [intersectionNumber_of_isNuRegular hGreg, hGcyc]
    simp [conjecturedLowerBound_eq_formula]
  have hcapH : intersectionNumber H₅ = 1 := by
    rw [(intersectionNumber_eq_star_formula huH).1, (intersectionNumber_eq_star_formula huH).2]
    decide
  exact ⟨hGreg, huH, hHnot, hGE, hHE, hcapG, hcapH⟩

end NonVacuityWitnesses

end Papers.arxiv_2404_17428

end
