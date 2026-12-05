module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, "Solution to an open problem on
   Laplacian ratio", arXiv:2402.15669, https://arxiv.org/abs/2402.15669. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15669.BroomPermanent
public import Papers.arxiv_2402_15669.TreeGrafting

/-!
# Broom Diameter Monotonicity and Caterpillar Leaf Merging

Intermediate reductions for Theorem 1.1 of T. Wu, X. Dong, H.-J. Lai, and X. Zeng, *Solution to
an open problem on Laplacian ratio* (`arXiv:2402.15669v1`, CC BY 4.0):

1. **Broom diameter monotonicity (via Lemma 2.8 (ii))**: for `2 ≤ k ≤ d` and `d + 1 ≤ n`,
   `π(B(n, k)) ≤ π(B(n, d))` with strict inequality whenever `k < d`.
2. **Caterpillar leaf-merging reduction (via Lemma 2.9)**: for any caterpillar
   `caterpillarLeaves d a` whose spine `P_{d+1}` has `a_i` pendant leaves at vertex `i`
   (`a_0 = a_d = 0`, `∑ a_i = n - d - 1`), repeatedly merging leaves from two distinct
   internal spine vertices reduces `π` strictly until all `n - d - 1` leaves are attached
   at a single internal spine vertex `s` (`0 < s < d`).
3. **Single-vertex caterpillar vs. broom `B(n, d)` (via Lemma 2.10)**: any caterpillar with all
   `n - d - 1` leaves at one internal spine vertex `s` has the same degree product
   `2^{d-2}(n - d + 1)` as `B(n, d)`, so `π(B(n, d)) ≤ π(C_s)` with equality iff `C_s ≃g B(n, d)`.
-/

namespace Papers.arxiv_2402_15669

open SimpleGraph Finset

section BroomDiameterMonotonicity

private def graftStarIsoBroomSucc {n m : ℕ} (hm : 2 ≤ m) (hmn : m + 2 ≤ n) :
    graftTree (pathGraph m)
        (starGraph (Sum.inl () : Unit ⊕ Fin (n - m - 1))) ⟨0, by omega⟩ (.inl ()) ≃g
      broomGraph n (m + 1) where
  toFun
    | .inl i => .inl ⟨i.1 + 1, by omega⟩
    | .inr (.inl ()) => .inl ⟨0, by omega⟩
    | .inr (.inr k) => .inr ⟨k.1, by have hk := k.2; omega⟩
  invFun
    | .inl j =>
      if hj0 : j.1 = 0 then .inr (.inl ())
      else .inl ⟨j.1 - 1, by have hj := j.2; omega⟩
    | .inr l => .inr (.inr ⟨l.1, by have hl := l.2; omega⟩)
  left_inv x := by
    rcases x with i | (u | k)
    · simp
    · simp
    · simp
  right_inv y := by
    rcases y with j | l
    · by_cases hj0 : j.1 = 0
      · simp [hj0, Fin.ext_iff]
      · simp only [hj0, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff]
        omega
    · simp
  map_rel_iff' := by
    rintro (i₁ | (u₁ | k₁)) (i₂ | (u₂ | k₂))
    · simp only [Equiv.coe_fn_mk, graftTree_adj_inl_inl, broomGraph_adj_inl_inl, pathGraph_adj]
      omega
    · have hi₁ := i₁.2
      simp only [Equiv.coe_fn_mk, graftTree_adj_inl_inr, broomGraph_adj_inl_inl,
        pathGraph_adj, Fin.ext_iff, and_true]
      have _ := hm; have _ := hmn; omega
    · simp
    · have hi₂ := i₂.2
      simp only [Equiv.coe_fn_mk, graftTree_adj_inr_inl, broomGraph_adj_inl_inl,
        pathGraph_adj, Fin.ext_iff, true_and]
      have _ := hm; have _ := hmn; omega
    · simp
    · simp
    · simp
    · simp
    · simp

private def attachLeavesIsoBroom {n m : ℕ} (hm : 2 ≤ m) (hmn : m + 2 ≤ n) :
    attachLeaves (pathGraph m) ⟨0, by omega⟩
        (Fintype.card (Unit ⊕ Fin (n - m - 1))) ≃g
      broomGraph n m := by
  have hcard : Fintype.card (Unit ⊕ Fin (n - m - 1)) = n - m := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega
  exact
    { toFun := fun
        | .inl i => .inl ⟨i.1, by omega⟩
        | .inr l => .inr ⟨l.1, by have hl := l.2; omega⟩
      invFun := fun
        | .inl j => .inl ⟨j.1, by omega⟩
        | .inr k => .inr ⟨k.1, by have hk := k.2; omega⟩
      left_inv := fun x ↦ by rcases x with i | l <;> simp
      right_inv := fun y ↦ by rcases y with j | k <;> simp
      map_rel_iff' := by
        rintro (i₁ | l₁) (i₂ | l₂)
        · simp only [Equiv.coe_fn_mk, attachLeaves_adj_inl_inl, broomGraph_adj_inl_inl,
            pathGraph_adj]
        · simp only [Equiv.coe_fn_mk, attachLeaves_adj_inl_inr, broomGraph_adj_inl_inr,
            Fin.ext_iff]
        · simp only [Equiv.coe_fn_mk, attachLeaves_adj_inr_inl, broomGraph_adj_inr_inl,
            Fin.ext_iff]
        · simp }

/-- Single-step strict diameter monotonicity for broom graphs (`2 ≤ m`, `m + 2 ≤ n`):
`π(B(n, m)) < π(B(n, m + 1))`. -/
public theorem laplacianRatio_broomGraph_lt_succ {n m : ℕ} (hm : 2 ≤ m) (hmn : m + 2 ≤ n) :
    laplacianRatio (broomGraph n m) < laplacianRatio (broomGraph n (m + 1)) := by
  have hH : (pathGraph m).IsTree := isTree_pathGraph.mpr (by omega)
  have hdegu : (pathGraph m).degree ⟨0, by omega⟩ = 1 := by
    rw [← card_neighborFinset_eq_degree]
    have hs : (pathGraph m).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
      ext j
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hs, Finset.card_singleton]
  have hm_pos : 1 ≤ n - m - 1 := by omega
  have hgt := laplacianRatio_graftTree_star_gt_attachLeaves hH
    (u := ⟨0, by omega⟩) (by rw [hdegu]) (m := n - m - 1) hm_pos
  have hcard : Fintype.card (Unit ⊕ Fin (n - m - 1)) = n - m - 1 + 1 := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    ring
  rw [← hcard] at hgt
  rw [Iso.laplacianRatio_eq (graftStarIsoBroomSucc hm hmn),
    Iso.laplacianRatio_eq (attachLeavesIsoBroom hm hmn)] at hgt
  exact hgt

/-- Diameter monotonicity for broom graphs (`2 ≤ k ≤ d`, `d + 1 ≤ n`):
`π(B(n, k)) ≤ π(B(n, d))`, with strict inequality whenever `k < d`. -/
public theorem laplacianRatio_broomGraph_le_of_le {n k d : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d)
    (hdn : d + 1 ≤ n) :
    laplacianRatio (broomGraph n k) ≤ laplacianRatio (broomGraph n d) ∧
      (k < d → laplacianRatio (broomGraph n k) < laplacianRatio (broomGraph n d)) := by
  obtain ⟨t, rfl⟩ : ∃ t, d = k + t := ⟨d - k, by omega⟩
  induction t with
  | zero => exact ⟨le_rfl, fun h ↦ by omega⟩
  | succ t ih =>
    obtain ⟨hle, _⟩ := ih (by omega) (by omega)
    have hlt := laplacianRatio_broomGraph_lt_succ (n := n) (m := k + t) (by omega) (by omega)
    exact ⟨hle.trans hlt.le, fun _ ↦ lt_of_le_of_lt hle hlt⟩

end BroomDiameterMonotonicity

/-! ### 2. Caterpillar with Arbitrary Spine Leaf Counts and Lemma 2.9 Merging -/

section CaterpillarMerging

/-- Caterpillar obtained from `pathGraph (d + 1)` by attaching `a i` pendant leaves to each
spine vertex `i : Fin (d + 1)`. -/
public def caterpillarLeaves (d : ℕ) (a : Fin (d + 1) → ℕ) :
    SimpleGraph (Fin (d + 1) ⊕ Σ i : Fin (d + 1), Fin (a i)) where
  Adj
    | .inl i, .inl j => (pathGraph (d + 1)).Adj i j
    | .inl i, .inr ⟨j, _⟩ => i = j
    | .inr ⟨i, _⟩, .inl j => i = j
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (i | ⟨i, l⟩) (j | ⟨j, m⟩) h
    · exact (pathGraph (d + 1)).symm.symm i j h
    · exact h.symm
    · exact h.symm
    · exact h⟩
  loopless := ⟨by
    rintro (i | ⟨i, l⟩) h
    · exact (pathGraph (d + 1)).loopless.irrefl i h
    · exact h⟩

@[simp]
public lemma caterpillarLeaves_adj_inl_inl (d : ℕ) (a : Fin (d + 1) → ℕ) (i j : Fin (d + 1)) :
    (caterpillarLeaves d a).Adj (.inl i) (.inl j) ↔ (pathGraph (d + 1)).Adj i j := Iff.rfl

@[simp]
public lemma caterpillarLeaves_adj_inl_inr (d : ℕ) (a : Fin (d + 1) → ℕ)
    (i : Fin (d + 1)) (p : Σ j : Fin (d + 1), Fin (a j)) :
    (caterpillarLeaves d a).Adj (.inl i) (.inr p) ↔ i = p.1 := by
  rcases p with ⟨j, l⟩; rfl

@[simp]
public lemma caterpillarLeaves_adj_inr_inl (d : ℕ) (a : Fin (d + 1) → ℕ)
    (p : Σ i : Fin (d + 1), Fin (a i)) (j : Fin (d + 1)) :
    (caterpillarLeaves d a).Adj (.inr p) (.inl j) ↔ p.1 = j := by
  rcases p with ⟨i, l⟩; rfl

@[simp]
public lemma caterpillarLeaves_adj_inr_inr (d : ℕ) (a : Fin (d + 1) → ℕ)
    (p q : Σ i : Fin (d + 1), Fin (a i)) :
    ¬ (caterpillarLeaves d a).Adj (.inr p) (.inr q) := id

private def attachLeavesCongr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (u₁ : V₁) (u₂ : V₂) (hu : e u₁ = u₂) (m : ℕ) :
    attachLeaves G₁ u₁ m ≃g attachLeaves G₂ u₂ m where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.refl (Fin m))
  map_rel_iff' := by
    rintro (a₁ | k₁) (a₂ | k₂)
    · exact e.map_rel_iff'
    · subst hu; simp [e.injective.eq_iff]
    · subst hu; simp [e.injective.eq_iff]
    · simp

/-- Pointwise equality of leaf-count vectors induces a graph isomorphism of caterpillars. -/
public def caterpillarLeavesCongr {d : ℕ} {a b : Fin (d + 1) → ℕ} (h : ∀ i, a i = b i) :
    caterpillarLeaves d a ≃g caterpillarLeaves d b where
  toFun
    | .inl i => .inl i
    | .inr ⟨i, l⟩ => .inr ⟨i, l.cast (h i)⟩
  invFun
    | .inl i => .inl i
    | .inr ⟨i, l⟩ => .inr ⟨i, l.cast (h i).symm⟩
  left_inv
    | .inl _ => rfl
    | .inr ⟨_, _⟩ => rfl
  right_inv
    | .inl _ => rfl
    | .inr ⟨_, _⟩ => rfl
  map_rel_iff' := by
    rintro (i | ⟨i, l⟩) (j | ⟨j, m⟩) <;> simp

/-- `caterpillarLeaves d (fun _ ↦ 0)` is isomorphic to `pathGraph (d + 1)`. -/
public def caterpillarLeavesZeroIsoPathGraph (d : ℕ) :
    caterpillarLeaves d (fun _ ↦ 0) ≃g pathGraph (d + 1) where
  toFun
    | .inl i => i
    | .inr ⟨_, l⟩ => Fin.elim0 l
  invFun i := .inl i
  left_inv
    | .inl _ => rfl
    | .inr ⟨_, l⟩ => Fin.elim0 l
  right_inv _ := rfl
  map_rel_iff' := by
    rintro (i | ⟨_, l⟩) (j | ⟨_, m⟩)
    · rfl
    · exact Fin.elim0 m
    · exact Fin.elim0 l
    · exact Fin.elim0 l

/-- Attaching `m` pendant leaves to spine vertex `i₀` of `caterpillarLeaves d a` yields
`caterpillarLeaves d (Function.update a i₀ (a i₀ + m))`. -/
public def attachLeavesCaterpillarIso (d : ℕ) (a : Fin (d + 1) → ℕ)
    (i₀ : Fin (d + 1)) (m : ℕ) :
    attachLeaves (caterpillarLeaves d a) (.inl i₀) m ≃g
      caterpillarLeaves d (Function.update a i₀ (a i₀ + m)) where
  toFun
    | .inl (.inl i) => .inl i
    | .inl (.inr ⟨j, l⟩) =>
      have hl := l.2
      have hlt : l.1 < Function.update a i₀ (a i₀ + m) j := by
        by_cases hj : j = i₀
        · subst hj; simp [Function.update]; omega
        · simp [Function.update, hj, hl]
      .inr ⟨j, ⟨l.1, hlt⟩⟩
    | .inr r =>
      have hr := r.2
      .inr ⟨i₀, ⟨a i₀ + r.1, by simp [Function.update]⟩⟩
  invFun
    | .inl i => .inl (.inl i)
    | .inr ⟨j, l⟩ =>
      have hl := l.2
      if hj : j = i₀ then
        if hlt : l.1 < a i₀ then
          .inl (.inr ⟨i₀, ⟨l.1, hlt⟩⟩)
        else
          have hup : Function.update a i₀ (a i₀ + m) j = a i₀ + m := by simp [hj]
          .inr ⟨l.1 - a i₀, by omega⟩
      else
        have hup : Function.update a i₀ (a i₀ + m) j = a j := by simp [hj]
        .inl (.inr ⟨j, ⟨l.1, by omega⟩⟩)
  left_inv x := by
    rcases x with (i | ⟨j, l⟩) | r
    · rfl
    · by_cases hj : j = i₀
      · subst hj; simp [l.2]
      · simp [hj]
    · simp
  right_inv y := by
    rcases y with i | ⟨j, l⟩
    · rfl
    · by_cases hj : j = i₀
      · subst hj
        by_cases hl : l.1 < a j
        · simp [hl]
        · simp only [↓reduceDIte, hl, Sum.inr.injEq, Sigma.mk.injEq,
            heq_eq_eq, true_and, Fin.ext_iff]
          omega
      · simp [hj]
  map_rel_iff' := by
    rintro ((i₁ | ⟨j₁, l₁⟩) | r₁) ((i₂ | ⟨j₂, l₂⟩) | r₂)
    · rfl
    · simp
    · simp [eq_comm]
    · simp
    · simp
    · simp
    · simp [eq_comm]
    · simp
    · simp

/-- `caterpillarLeaves d a` is always a tree. -/
public theorem isTree_caterpillarLeaves (d : ℕ) (a : Fin (d + 1) → ℕ) :
    (caterpillarLeaves d a).IsTree := by
  suffices h : ∀ (k : ℕ), k ≤ d + 1 →
      (caterpillarLeaves d (fun i ↦ if i.1 < k then a i else 0)).IsTree by
    have he : caterpillarLeaves d (fun i ↦ if i.1 < d + 1 then a i else 0) ≃g
        caterpillarLeaves d a := caterpillarLeavesCongr fun i ↦ by simp [i.2]
    exact he.isTree_iff.mp (h (d + 1) (le_refl _))
  intro k
  induction k with
  | zero =>
    intro _
    have he0 : caterpillarLeaves d (fun i ↦ if i.1 < 0 then a i else 0) ≃g
        pathGraph (d + 1) :=
      (caterpillarLeavesCongr fun i ↦ by simp).trans (caterpillarLeavesZeroIsoPathGraph d)
    exact he0.isTree_iff.mpr (isTree_pathGraph.mpr (by omega))
  | succ k ih =>
    intro hk
    let i₀ : Fin (d + 1) := ⟨k, by omega⟩
    let prev : Fin (d + 1) → ℕ := fun i ↦ if i.1 < k then a i else 0
    have hup : ∀ i, Function.update prev i₀ (prev i₀ + a i₀) i =
        if i.1 < k + 1 then a i else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp [prev, i₀]
      · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
        simp only [Function.update, hi, ↓reduceDIte, prev]
        split_ifs <;> omega
    have htree := isTree_attachLeaves (ih (by omega)) (.inl i₀) (a i₀)
    have he : attachLeaves (caterpillarLeaves d prev) (.inl i₀) (a i₀) ≃g
        caterpillarLeaves d (fun i ↦ if i.1 < k + 1 then a i else 0) :=
      (attachLeavesCaterpillarIso d prev i₀ (a i₀)).trans (caterpillarLeavesCongr hup)
    exact he.isTree_iff.mp htree

/-- Degree of an internal spine vertex `i` (`0 < i.1 < d`) in `caterpillarLeaves d a` is
`2 + a i` (for any `DecidableRel` instance). -/
public theorem degree_caterpillarLeaves_internal (d : ℕ) (a : Fin (d + 1) → ℕ)
    (i : Fin (d + 1)) (hi0 : 0 < i.1) (hid : i.1 < d)
    [DecidableRel (caterpillarLeaves d a).Adj] :
    (caterpillarLeaves d a).degree (.inl i) = 2 + a i := by
  classical
  let a' := Function.update a i 0
  have hup : ∀ j, Function.update a' i (a' i + a i) j = a j := by
    intro j; by_cases hj : j = i <;> simp [a', hj]
  let he : attachLeaves (caterpillarLeaves d a') (.inl i) (a i) ≃g caterpillarLeaves d a :=
    (attachLeavesCaterpillarIso d a' i (a i)).trans (caterpillarLeavesCongr hup)
  have hdeg_eq : (caterpillarLeaves d a).degree (.inl i) =
      (attachLeaves (caterpillarLeaves d a') (.inl i) (a i)).degree (.inl (.inl i)) := by
    have hhe : he (.inl (.inl i)) = .inl i := rfl
    rw [← hhe]
    exact he.degree_eq (.inl (.inl i))
  rw [hdeg_eq, degree_attachLeaves_inl_self]
  have hnbh : (caterpillarLeaves d a').neighborFinset (.inl i) =
      {.inl ⟨i.1 - 1, by omega⟩, .inl ⟨i.1 + 1, by omega⟩} := by
    ext (j | ⟨j, l⟩)
    · simp only [mem_neighborFinset, caterpillarLeaves_adj_inl_inl, pathGraph_adj,
        Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff]
      omega
    · simp only [mem_neighborFinset, caterpillarLeaves_adj_inl_inr, Finset.mem_insert,
        Finset.mem_singleton, reduceCtorEq, false_or]
      refine ⟨fun hij ↦ ?_, False.elim⟩
      subst hij
      have hlt := l.2; simp [a'] at hlt
  have hdeg2 : (caterpillarLeaves d a').degree (.inl i) = 2 := by
    rw [← card_neighborFinset_eq_degree, hnbh]
    exact Finset.card_pair (by simp [Fin.ext_iff])
  rw [hdeg2]

/-- Single-vertex leaf configuration `singleLeaf d r s`: `r` leaves at `s`, `0` elsewhere. -/
public def singleLeaf (d r : ℕ) (s : Fin (d + 1)) : Fin (d + 1) → ℕ :=
  fun i ↦ if i = s then r else 0

/-- Support finset of spine vertices with at least one pendant leaf. -/
public def supportFinset {d : ℕ} (a : Fin (d + 1) → ℕ) : Finset (Fin (d + 1)) :=
  Finset.univ.filter fun i ↦ 0 < a i

/-- Lemma 2.9 leaf-merging reduction on caterpillars: for any leaf count vector
`a : Fin (d + 1) → ℕ` with `a 0 = 0`, `a ⟨d, _⟩ = 0`, and `1 ≤ ∑ i, a i`, there exists an
internal spine vertex `s` (`0 < s.1 < d`) such that
`π(caterpillarLeaves d (singleLeaf d (∑ i, a i) s)) ≤ π(caterpillarLeaves d a)`,
with strict inequality unless `a = singleLeaf d (∑ i, a i) s`. -/
public theorem caterpillarLeaves_singleLeaf_le {d : ℕ} :
    ∀ (m : ℕ) (a : Fin (d + 1) → ℕ),
      (supportFinset a).card ≤ m →
      a 0 = 0 →
      a ⟨d, by omega⟩ = 0 →
      1 ≤ ∑ i : Fin (d + 1), a i →
      ∃ s : Fin (d + 1), 0 < s.1 ∧ s.1 < d ∧
        laplacianRatio (caterpillarLeaves d (singleLeaf d (∑ i, a i) s)) ≤
          laplacianRatio (caterpillarLeaves d a) ∧
        (a ≠ singleLeaf d (∑ i, a i) s →
          laplacianRatio (caterpillarLeaves d (singleLeaf d (∑ i, a i) s)) <
            laplacianRatio (caterpillarLeaves d a)) := by
  classical
  intro m
  induction m with
  | zero =>
    intro a hm _ _ hsum
    have hemp : supportFinset a = ∅ := Finset.card_eq_zero.mp (by omega)
    have hall0 : ∀ i : Fin (d + 1), a i = 0 := by
      intro i
      by_contra hne
      have hmem : i ∈ supportFinset a := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty i hmem
    have h0 : ∑ i : Fin (d + 1), a i = 0 := Finset.sum_eq_zero fun i _ ↦ hall0 i
    omega
  | succ m ih =>
    intro a hm ha0 had hsum
    by_cases hcard1 : (supportFinset a).card ≤ 1
    · have hex : (supportFinset a).Nonempty := by
        by_contra hnot
        rw [Finset.not_nonempty_iff_eq_empty] at hnot
        have hall0 : ∀ i : Fin (d + 1), a i = 0 := by
          intro i
          by_contra hne
          have hmem : i ∈ supportFinset a := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
          rw [hnot] at hmem
          exact Finset.notMem_empty i hmem
        have h0 : ∑ i : Fin (d + 1), a i = 0 := Finset.sum_eq_zero fun i _ ↦ hall0 i
        omega
      obtain ⟨s, hs_mem⟩ := hex
      have hs_pos : 0 < a s := (Finset.mem_filter.mp hs_mem).2
      have hs_gt0 : 0 < s.1 := Nat.pos_of_ne_zero (fun h ↦ by
        have hs0 : s = 0 := Fin.ext h
        rw [hs0] at hs_pos; omega)
      have hs_ltd : s.1 < d := by
        have := s.2
        have hne : s.1 ≠ d := fun h ↦ by
          have hsd : s = ⟨d, by omega⟩ := Fin.ext h
          rw [hsd] at hs_pos; omega
        omega
      have ha_eq : a = singleLeaf d (∑ i, a i) s := by
        ext i
        by_cases his : i = s
        · subst his
          have hsum_s : ∑ j : Fin (d + 1), a j = a i := by
            refine Finset.sum_eq_single i (fun j _ hji ↦ ?_)
              (fun hnot ↦ False.elim (hnot (Finset.mem_univ i)))
            by_contra hjpos
            have hj_mem : j ∈ supportFinset a := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
            have hsub : ({i, j} : Finset (Fin (d + 1))) ⊆ supportFinset a := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair (Ne.symm hji)] at hc
            omega
          simp [singleLeaf, hsum_s]
        · have hai0 : a i = 0 := by
            by_contra hne
            have hi_mem : i ∈ supportFinset a := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
            have hsub : ({s, i} : Finset (Fin (d + 1))) ⊆ supportFinset a := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair (Ne.symm his)] at hc
            omega
          simp [singleLeaf, his, hai0]
      refine ⟨s, hs_gt0, hs_ltd, ?_, fun hne ↦ False.elim (hne ha_eq)⟩
      rw [← ha_eq]
    · have hcard2 : 2 ≤ (supportFinset a).card := by omega
      obtain ⟨u, hu_mem, v, hv_mem, huv⟩ := Finset.one_lt_card.mp hcard2
      have hu_pos : 1 ≤ a u := (Finset.mem_filter.mp hu_mem).2
      have hv_pos : 1 ≤ a v := (Finset.mem_filter.mp hv_mem).2
      have hu0 : 0 < u.1 := Nat.pos_of_ne_zero (fun h ↦ by
        have hu' : u = 0 := Fin.ext h; rw [hu'] at hu_pos; omega)
      have hud : u.1 < d := by
        have := u.2; have hne : u.1 ≠ d := fun h ↦ by
          have hu' : u = ⟨d, by omega⟩ := Fin.ext h; rw [hu'] at hu_pos; omega
        omega
      have hv0 : 0 < v.1 := Nat.pos_of_ne_zero (fun h ↦ by
        have hv' : v = 0 := Fin.ext h; rw [hv'] at hv_pos; omega)
      have hvd : v.1 < d := by
        have := v.2; have hne : v.1 ≠ d := fun h ↦ by
          have hv' : v = ⟨d, by omega⟩ := Fin.ext h; rw [hv'] at hv_pos; omega
        omega
      have step_merge : ∀ (p q : Fin (d + 1)), p ≠ q → 1 ≤ a p → 1 ≤ a q → a q ≤ a p →
          0 < p.1 → p.1 < d → 0 < q.1 → q.1 < d →
          ∃ s : Fin (d + 1), 0 < s.1 ∧ s.1 < d ∧
            laplacianRatio (caterpillarLeaves d (singleLeaf d (∑ i, a i) s)) <
              laplacianRatio (caterpillarLeaves d a) := by
        intro p q hpq hp_pos hq_pos hqp hp0 hpd hq0 hqd
        let b0 := Function.update (Function.update a p 0) q 0
        let G'' := caterpillarLeaves d b0
        have hG'' : G''.IsTree := isTree_caterpillarLeaves d b0
        have hdegp : ∀ inst, @SimpleGraph.degree _ G'' (.inl p) inst = 2 := by
          intro inst
          have h1 := @degree_caterpillarLeaves_internal d b0 p hp0 hpd (Classical.decRel _)
          have hb0p : b0 p = 0 := by simp [b0, hpq]
          exact Subsingleton.elim inst _ ▸ (h1.trans (by simp [hb0p]))
        have hdegq : ∀ inst, @SimpleGraph.degree _ G'' (.inl q) inst = 2 := by
          intro inst
          have h1 := @degree_caterpillarLeaves_internal d b0 q hq0 hqd (Classical.decRel _)
          have hb0q : b0 q = 0 := by simp [b0]
          exact Subsingleton.elim inst _ ▸ (h1.trans (by simp [hb0q]))
        have hlt_min := laplacianRatio_attachLeaves_two_gt_min hG''
          (u := Sum.inl p) (v := Sum.inl q) (by simp [hpq])
          (hdegp _) (hdegq _) hq_pos hqp
        have he_orig :
            attachLeaves (attachLeaves G'' (.inl q) (a q)) (.inl (.inl p)) (a p) ≃g
              caterpillarLeaves d a := by
          let h1 : attachLeaves G'' (.inl q) (a q) ≃g
              caterpillarLeaves d (Function.update a p 0) :=
            (attachLeavesCaterpillarIso d b0 q (a q)).trans
              (caterpillarLeavesCongr fun z ↦ by
                by_cases hzq : z = q
                · subst hzq; simp [b0, hpq.symm]
                · by_cases hzp : z = p
                  · subst hzp; simp [b0, hzq]
                  · simp [b0, hzq, hzp])
          have h2 : attachLeaves (caterpillarLeaves d (Function.update a p 0)) (.inl p) (a p) ≃g
              caterpillarLeaves d a :=
            (attachLeavesCaterpillarIso d (Function.update a p 0) p (a p)).trans
              (caterpillarLeavesCongr fun z ↦ by by_cases hzp : z = p <;> simp [hzp])
          have h1p : h1 (.inl (.inl p)) = .inl p := rfl
          exact (attachLeavesCongr h1 (Sum.inl (.inl p)) (Sum.inl p) h1p (a p)).trans h2
        let ap := Function.update b0 p (a p + a q)
        let aq := Function.update b0 q (a p + a q)
        have he_p : attachLeaves G'' (.inl p) (a p + a q) ≃g caterpillarLeaves d ap :=
          (attachLeavesCaterpillarIso d b0 p (a p + a q)).trans
            (caterpillarLeavesCongr fun z ↦ by by_cases hzp : z = p <;> simp [ap, b0, hpq, hzp])
        have he_q : attachLeaves G'' (.inl q) (a p + a q) ≃g caterpillarLeaves d aq :=
          (attachLeavesCaterpillarIso d b0 q (a p + a q)).trans
            (caterpillarLeavesCongr fun z ↦ by by_cases hzq : z = q <;> simp [aq, b0, hzq])
        rw [Iso.laplacianRatio_eq he_orig, Iso.laplacianRatio_eq he_p,
          Iso.laplacianRatio_eq he_q] at hlt_min
        have h0p : (0 : Fin (d + 1)) ≠ p := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        have h0q : (0 : Fin (d + 1)) ≠ q := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        have hdp : (⟨d, by omega⟩ : Fin (d + 1)) ≠ p := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        have hdq : (⟨d, by omega⟩ : Fin (d + 1)) ≠ q := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        have hsum_base : ∑ i : Fin (d + 1), a i =
            a p + (a q + ∑ i ∈ (Finset.univ.erase p).erase q, a i) := by
          have hqp_mem : q ∈ Finset.univ.erase p :=
            Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
            ← Finset.add_sum_erase _ _ hqp_mem]
        have hmerge_step : ∀ (w : Fin (d + 1)) (aw : Fin (d + 1) → ℕ),
            aw = Function.update b0 w (a p + a q) →
            w = p ∨ w = q →
            laplacianRatio (caterpillarLeaves d aw) < laplacianRatio (caterpillarLeaves d a) →
            ∃ s : Fin (d + 1), 0 < s.1 ∧ s.1 < d ∧
              laplacianRatio (caterpillarLeaves d (singleLeaf d (∑ i, a i) s)) <
                laplacianRatio (caterpillarLeaves d a) := by
          intro w aw haw hw_pq hlt_w
          have haw0 : aw 0 = 0 := by
            rw [haw]
            rcases hw_pq with hwp | hwq
            · simp [hwp, b0, h0p, h0q, ha0]
            · simp [hwq, b0, h0p, h0q, ha0]
          have hawd : aw ⟨d, by omega⟩ = 0 := by
            rw [haw]
            rcases hw_pq with hwp | hwq
            · simp [hwp, b0, hdp, hdq, had]
            · simp [hwq, b0, hdp, hdq, had]
          have hsum_eq : ∑ i : Fin (d + 1), aw i = ∑ i : Fin (d + 1), a i := by
            rw [haw, hsum_base]
            rcases hw_pq with hwp | hwq
            · rw [hwp, Finset.sum_update_of_mem (Finset.mem_univ p),
                Finset.sdiff_singleton_eq_erase]
              have hqp_mem : q ∈ Finset.univ.erase p :=
                Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
              rw [← Finset.add_sum_erase _ _ hqp_mem]
              have hb0q : b0 q = 0 := by simp [b0]
              have hb0_rest : ∑ i ∈ (Finset.univ.erase p).erase q, b0 i =
                  ∑ i ∈ (Finset.univ.erase p).erase q, a i := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                rw [Finset.mem_erase, Finset.mem_erase] at hi
                simp [b0, hi.1, hi.2.1]
              rw [hb0q, hb0_rest]
              ring
            · rw [hwq, Finset.sum_update_of_mem (Finset.mem_univ q),
                Finset.sdiff_singleton_eq_erase]
              have hpq_mem : p ∈ Finset.univ.erase q :=
                Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩
              rw [← Finset.add_sum_erase _ _ hpq_mem]
              have hb0p : b0 p = 0 := by simp [b0, hpq]
              have hb0_rest : ∑ i ∈ (Finset.univ.erase q).erase p, b0 i =
                  ∑ i ∈ (Finset.univ.erase p).erase q, a i := by
                rw [Finset.erase_right_comm]
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                rw [Finset.mem_erase, Finset.mem_erase] at hi
                simp [b0, hi.1, hi.2.1]
              rw [hb0p, hb0_rest]
              ring
          have hsupp_lt : (supportFinset aw).card < (supportFinset a).card := by
            have hsub : supportFinset aw ⊂ supportFinset a := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
              · rw [supportFinset, Finset.mem_filter] at hz ⊢
                refine ⟨Finset.mem_univ z, ?_⟩
                rw [haw] at hz
                by_cases hzw : z = w
                · subst hzw
                  rcases hw_pq with hwp | hwq
                  · rw [hwp]; omega
                  · rw [hwq]; omega
                · simp only [Function.update, hzw, ↓reduceDIte, b0] at hz
                  by_cases hzq : z = q <;> by_cases hzp : z = p <;> simp [hzq, hzp] at hz ⊢
                  omega
              · have hother : ∃ z, (z = p ∨ z = q) ∧ z ≠ w := by
                  rcases hw_pq with hwp | hwq
                  · exact ⟨q, Or.inr rfl, hwp ▸ hpq.symm⟩
                  · exact ⟨p, Or.inl rfl, hwq ▸ hpq⟩
                obtain ⟨z, hz_pq, hzw⟩ := hother
                have hz_in_a : z ∈ supportFinset a := Finset.mem_filter.mpr ⟨Finset.mem_univ z, by
                  rcases hz_pq with rfl | rfl <;> omega⟩
                rw [← heq, supportFinset, Finset.mem_filter, haw] at hz_in_a
                simp only [Function.update, hzw, ↓reduceDIte, b0] at hz_in_a
                rcases hz_pq with rfl | rfl <;> simp at hz_in_a
            exact Finset.card_lt_card hsub
          obtain ⟨s, hs0, hsd, hle_s, _⟩ :=
            ih aw (by omega) haw0 hawd (by omega)
          rw [hsum_eq] at hle_s
          exact ⟨s, hs0, hsd, lt_of_le_of_lt hle_s hlt_w⟩
        rcases min_lt_iff.mp hlt_min with hlt1 | hlt2
        · exact hmerge_step p ap rfl (Or.inl rfl) hlt1
        · exact hmerge_step q aq rfl (Or.inr rfl) hlt2
      by_cases hvu : a v ≤ a u
      · obtain ⟨s, hs0, hsd, hlt⟩ := step_merge u v huv hu_pos hv_pos hvu hu0 hud hv0 hvd
        exact ⟨s, hs0, hsd, hlt.le, fun _ ↦ hlt⟩
      · obtain ⟨s, hs0, hsd, hlt⟩ :=
          step_merge v u huv.symm hv_pos hu_pos (by omega) hv0 hvd hu0 hud
        exact ⟨s, hs0, hsd, hlt.le, fun _ ↦ hlt⟩

end CaterpillarMerging

/-! ### 3. Single-Vertex Caterpillar vs. Broom `B(n, d)` (Lemma 2.10) -/

section SingleVertexCaterpillar

private def broomGraphIsoOfEq {n₁ n₂ d : ℕ} (hn : n₁ = n₂) :
    broomGraph n₁ d ≃g broomGraph n₂ d where
  toFun
    | .inl i => .inl i
    | .inr l => .inr (l.cast (by omega))
  invFun
    | .inl i => .inl i
    | .inr l => .inr (l.cast (by omega))
  left_inv
    | .inl _ => rfl
    | .inr _ => rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl
  map_rel_iff' := by
    rintro (i₁ | l₁) (i₂ | l₂) <;> simp

/-- Degree product of `caterpillarLeaves d (singleLeaf d (n - d - 1) s)` (`2 ≤ d`, `d + 2 ≤ n`,
`0 < s.1 < d`) equals `2 ^ (d - 2) * (n - d + 1) = degreeProd (broomGraph n d)`. -/
public theorem degreeProd_caterpillarLeaves_singleLeaf {n d : ℕ} (hd : 2 ≤ d) (hdn : d + 2 ≤ n)
    {s : Fin (d + 1)} (hs0 : 0 < s.1) (hsd : s.1 < d) :
    degreeProd (caterpillarLeaves d (singleLeaf d (n - d - 1) s)) =
      degreeProd (broomGraph n d) := by
  classical
  let a := singleLeaf d (n - d - 1) s
  let G := caterpillarLeaves d a
  have hleaves : (∏ p : Σ i : Fin (d + 1), Fin (a i), G.degree (.inr p)) = 1 := by
    refine Finset.prod_eq_one fun p _ ↦ ?_
    have hnbh : G.neighborFinset (.inr p) = {.inl p.1} := by
      ext (j | q) <;> simp [G, mem_neighborFinset, eq_comm]
    rw [← card_neighborFinset_eq_degree, hnbh, Finset.card_singleton]
  have h0_ne_s : (0 : Fin (d + 1)) ≠ s := by intro h; rw [← h] at hs0; simp at hs0
  have hd_ne_s : (⟨d, by omega⟩ : Fin (d + 1)) ≠ s := by
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  have hd0 : G.degree (.inl 0) = 1 := by
    have hnbh : G.neighborFinset (.inl 0) = {.inl ⟨1, by omega⟩} := by
      ext (j | ⟨j, l⟩)
      · simp only [G, mem_neighborFinset, caterpillarLeaves_adj_inl_inl, pathGraph_adj,
          Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff, Fin.val_zero]
        omega
      · simp only [G, mem_neighborFinset, caterpillarLeaves_adj_inl_inr, Finset.mem_singleton,
          reduceCtorEq]
        refine ⟨fun hij ↦ ?_, False.elim⟩
        subst hij
        have hlt := l.2; simp [a, singleLeaf, h0_ne_s] at hlt
    rw [← card_neighborFinset_eq_degree, hnbh, Finset.card_singleton]
  have hdd : G.degree (.inl ⟨d, by omega⟩) = 1 := by
    have hnbh : G.neighborFinset (.inl ⟨d, by omega⟩) = {.inl ⟨d - 1, by omega⟩} := by
      ext (j | ⟨j, l⟩)
      · simp only [G, mem_neighborFinset, caterpillarLeaves_adj_inl_inl, pathGraph_adj,
          Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff]
        omega
      · simp only [G, mem_neighborFinset, caterpillarLeaves_adj_inl_inr, Finset.mem_singleton,
          reduceCtorEq]
        refine ⟨fun hij ↦ ?_, False.elim⟩
        subst hij
        have hlt := l.2; simp [a, singleLeaf, hd_ne_s] at hlt
    rw [← card_neighborFinset_eq_degree, hnbh, Finset.card_singleton]
  have hds : G.degree (.inl s) = n - d + 1 := by
    have h1 := @degree_caterpillarLeaves_internal d a s hs0 hsd (Classical.decRel _)
    have has : a s = n - d - 1 := by simp [a, singleLeaf]
    change (caterpillarLeaves d a).degree (.inl s) = n - d + 1
    rw [h1, has]
    omega
  have hd_other :
      ∀ i : Fin (d + 1), i ≠ 0 → i ≠ ⟨d, by omega⟩ → i ≠ s → G.degree (.inl i) = 2 := by
    intro i hi0 hid his
    have hi0' : 0 < i.1 := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
    have hid' : i.1 < d := by
      have := i.2; have hne : i.1 ≠ d := fun h ↦ hid (Fin.ext h); omega
    have h1 := @degree_caterpillarLeaves_internal d a i hi0' hid' (Classical.decRel _)
    have hai : a i = 0 := by simp [a, singleLeaf, his]
    change (caterpillarLeaves d a).degree (.inl i) = 2
    rw [h1, hai]
  let v0 : Fin (d + 1) := 0
  let vd : Fin (d + 1) := ⟨d, by omega⟩
  have h0d : v0 ≠ vd := by simp [v0, vd, Fin.ext_iff]; omega
  let rem := ((Finset.univ.erase v0).erase vd).erase s
  have hsplit : (∏ i : Fin (d + 1), G.degree (.inl i)) =
      G.degree (.inl v0) *
        (G.degree (.inl vd) * (G.degree (.inl s) * ∏ i ∈ rem, G.degree (.inl i))) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v0)]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h0d.symm, Finset.mem_univ vd⟩)]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hd_ne_s.symm,
      Finset.mem_erase.mpr ⟨h0_ne_s.symm, Finset.mem_univ s⟩⟩)]
  have hrem_prod : ∏ i ∈ rem, G.degree (.inl i) = 2 ^ (d - 2) := by
    have hconst : ∀ i ∈ rem, G.degree (.inl i) = 2 := by
      intro i hi
      simp only [rem, Finset.mem_erase] at hi
      exact hd_other i hi.2.2.1 hi.2.1 hi.1
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    have hcard : rem.card = d - 2 := by
      simp only [rem]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hd_ne_s.symm,
            Finset.mem_erase.mpr ⟨h0_ne_s.symm, Finset.mem_univ s⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0d.symm, Finset.mem_univ vd⟩),
        Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hcard]
  rw [degreeProd_def, Fintype.prod_sum_type, hleaves, mul_one, hsplit, hd0, hdd, hds, hrem_prod,
    degreeProd_broomGraph hd]
  ring

/-- Comparison of any single-vertex caterpillar (`2 ≤ d`, `d + 2 ≤ n`, `0 < s.1 < d`) with
`B(n, d)` via Lemma 2.10: `π(B(n, d)) ≤ π(caterpillarLeaves d (singleLeaf d (n - d - 1) s))`,
with equality iff `caterpillarLeaves d (singleLeaf d (n - d - 1) s) ≃g broomGraph n d`. -/
public theorem broomGraph_le_caterpillarLeaves_singleLeaf {n d : ℕ} (hd : 2 ≤ d) (hdn : d + 2 ≤ n)
    {s : Fin (d + 1)} (hs0 : 0 < s.1) (hsd : s.1 < d) :
    laplacianRatio (broomGraph n d) ≤
        laplacianRatio (caterpillarLeaves d (singleLeaf d (n - d - 1) s)) ∧
      (laplacianRatio (caterpillarLeaves d (singleLeaf d (n - d - 1) s)) =
          laplacianRatio (broomGraph n d) ↔
        Nonempty (caterpillarLeaves d (singleLeaf d (n - d - 1) s) ≃g broomGraph n d)) := by
  let A := attachLeaves (pathGraph (d + 1)) s (n - d - 1)
  have e_att : A ≃g caterpillarLeaves d (singleLeaf d (n - d - 1) s) :=
    ((attachLeavesCongr (caterpillarLeavesZeroIsoPathGraph d).symm s (.inl s) rfl (n - d - 1)).trans
      (attachLeavesCaterpillarIso d (fun _ ↦ 0) s (n - d - 1))).trans
      (caterpillarLeavesCongr fun z ↦ by by_cases hz : z = s <;> simp [singleLeaf, hz])
  have hA_tree : A.IsTree := isTree_attachLeaves (isTree_pathGraph.mpr (by omega)) s (n - d - 1)
  have hcard : Fintype.card (Fin (d + 1) ⊕ Fin (n - d - 1)) = n := by simp; omega
  have hdiam_ge : d ≤ A.diam := by
    let emb : pathGraph (d + 1) ↪g A := ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩
    have hpath_tree : (pathGraph (d + 1)).IsTree := isTree_pathGraph.mpr (by omega)
    let p := hpath_tree.uniquePath 0 ⟨d, by omega⟩
    have hp_len : p.length = d := by
      rw [hpath_tree.uniquePath_length_eq_dist, SimpleGraph.dist_pathGraph]
      simp
    have hmap_path : (p.map emb.toRelHom).IsPath :=
      (hpath_tree.uniquePath_isPath 0 ⟨d, by omega⟩).map emb.injective
    have hd_le := SimpleGraph.dist_le_diam
      (SimpleGraph.connected_iff_ediam_ne_top.mp hA_tree.connected)
      (u := (Sum.inl 0 : Fin (d + 1) ⊕ Fin (n - d - 1))) (v := Sum.inl ⟨d, by omega⟩)
    have hmap_ends : p.map emb.toRelHom = hA_tree.uniquePath (Sum.inl 0) (Sum.inl ⟨d, by omega⟩) :=
      hA_tree.uniquePath_eq_of_isPath hmap_path
    rw [← hA_tree.uniquePath_length_eq_dist, ← hmap_ends, Walk.length_map, hp_len] at hd_le
    exact hd_le
  let _ : DecidableRel A.Adj := Classical.decRel A.Adj
  have hbroom_iso := broomGraphIsoOfEq (d := d) hcard
  have hperm_le := permanent_lapMatrix_broomGraph_le_of_diam_ge hA_tree hd hdiam_ge
  have hperm_iff := permanent_lapMatrix_eq_broomGraph_iff hA_tree hd hdiam_ge
  rw [Iso.permanent_lapMatrix_eq ℝ hbroom_iso] at hperm_le hperm_iff
  have hPD_eq : degreeProd A = degreeProd (broomGraph n d) :=
    (Iso.degreeProd_eq e_att).trans (degreeProd_caterpillarLeaves_singleLeaf hd hdn hs0 hsd)
  have hPD_pos : (0 : ℝ) < (degreeProd (broomGraph n d) : ℝ) := by
    rw [degreeProd_broomGraph hd]
    positivity
  have hratio_eq :
      laplacianRatio (caterpillarLeaves d (singleLeaf d (n - d - 1) s)) = laplacianRatio A :=
    Iso.laplacianRatio_eq e_att.symm
  rw [hratio_eq]
  refine ⟨?_, ?_⟩
  · rw [laplacianRatio_def, laplacianRatio_def, hPD_eq]
    exact div_le_div_of_nonneg_right hperm_le hPD_pos.le
  · rw [laplacianRatio_def, laplacianRatio_def, hPD_eq, div_eq_div_iff hPD_pos.ne' hPD_pos.ne']
    constructor
    · intro heq
      have hpeq := mul_right_cancel₀ hPD_pos.ne' heq
      obtain ⟨e⟩ := hperm_iff.mp hpeq
      exact ⟨e_att.symm.trans (e.trans hbroom_iso)⟩
    · rintro ⟨e⟩
      have e_ab :
          A ≃g broomGraph (Fintype.card (Fin (d + 1) ⊕ Fin (n - d - 1))) d :=
        e_att.trans (e.trans hbroom_iso.symm)
      have hpeq := hperm_iff.mpr ⟨e_ab⟩
      exact congrArg (fun x : ℝ ↦ x * (degreeProd (broomGraph n d) : ℝ)) hpeq

end SingleVertexCaterpillar

end Papers.arxiv_2402_15669
