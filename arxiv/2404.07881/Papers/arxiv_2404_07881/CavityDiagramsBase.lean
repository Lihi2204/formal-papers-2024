module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.GFOMStateEvolution

/-!
# Cavity Diagrams: Basic Definitions, Conversion, and Gluing

Defines `CavityDiagram` (two ordered roots `0`, `1`), conversion to regular vector diagrams
(`claim:cavity-to-regular`), and gluing of two cavity diagrams (componentwise multiplication).
-/

public section

namespace Papers.arxiv_2404_07881

open scoped BigOperators

/-! ### Section 1: Cavity Diagrams and Conversion (`claim:cavity-to-regular`) -/

/-- A cavity diagram with two distinct ordered roots `0` ($i$) and `1` ($j$) and `numNonRoot`
non-root vertices (`2, ..., numNonRoot + 1`). No non-root vertex may be isolated
(`results-statement.tex`, Definition of cavity diagrams). -/
structure CavityDiagram where
  /-- Number of non-root vertices (indexed `2, ..., numNonRoot + 1`). -/
  numNonRoot : ℕ
  /-- Multiset of linear edges ($E_1$). -/
  edges1 : Multiset (Sym2 (Fin (numNonRoot + 2)))
  /-- Multiset of quadratic edges ($E_2$). -/
  edges2 : Multiset (Sym2 (Fin (numNonRoot + 2)))
  no_isolated_nonroot :
    ∀ v : Fin (numNonRoot + 2), v ≠ 0 → v ≠ 1 → ∃ e ∈ edges1 + edges2, v ∈ e

namespace CavityDiagram

/-- All edges (linear and quadratic) of a cavity diagram. -/
@[expose] def allEdges (α : CavityDiagram) : Multiset (Sym2 (Fin (α.numNonRoot + 2))) :=
  α.edges1 + α.edges2

theorem allEdges_eq (α : CavityDiagram) : α.allEdges = α.edges1 + α.edges2 := rfl

/-- Total edge weight $|E_1| + 2|E_2|$ of a cavity diagram. -/
@[expose] def edgeWeight (α : CavityDiagram) : ℕ :=
  α.edges1.card + 2 * α.edges2.card

theorem edgeWeight_eq (α : CavityDiagram) :
    α.edgeWeight = α.edges1.card + 2 * α.edges2.card := rfl

/-- The set of isolated non-root vertices of a cavity diagram (vertices distinct from both roots
`0` and `1` all of whose incident edges are diagonal or have multiplicity $\ge 2$). -/
@[expose] noncomputable def isolatedSetCav (α : CavityDiagram) : Finset (Fin (α.numNonRoot + 2)) :=
  Finset.univ.filter fun v ↦
    v ≠ 0 ∧ v ≠ 1 ∧ ∀ e ∈ α.allEdges, v ∈ e → e.IsDiag ∨ 2 ≤ α.allEdges.count e

theorem mem_isolatedSetCav {α : CavityDiagram} {v : Fin (α.numNonRoot + 2)} :
    v ∈ α.isolatedSetCav ↔
      v ≠ 0 ∧ v ≠ 1 ∧ ∀ e ∈ α.allEdges, v ∈ e → e.IsDiag ∨ 2 ≤ α.allEdges.count e := by
  classical
  simp [isolatedSetCav]

private theorem mem_vector_isolatedSet {α : VectorDiagram} {v : Fin (α.numNonRoot + 1)} :
    v ∈ α.isolatedSet ↔
      v ≠ 0 ∧ ∀ e ∈ α.allEdges, v ∈ e → e.IsDiag ∨ 2 ≤ α.allEdges.count e := by
  simp [VectorDiagram.isolatedSet_eq]

/-- Cavity combinatorial exponent $|V \setminus \{0, 1\}| - w(E) + |I_{\mathrm{cav}}|$ governing
the typical order $n^{\mathrm{combExponentCav}/2}$ of $Z_{\alpha, i \to j}$ for fixed $i \ne j$. -/
@[expose] noncomputable def combExponentCav (α : CavityDiagram) : ℤ :=
  (α.numNonRoot : ℤ) - (α.edgeWeight : ℤ) + (α.isolatedSetCav.card : ℤ)

theorem combExponentCav_eq (α : CavityDiagram) :
    α.combExponentCav = (α.numNonRoot : ℤ) - (α.edgeWeight : ℤ) + (α.isolatedSetCav.card : ℤ) := rfl

/-- Evaluation $Z_{\alpha, i \to j}(A)$ of a cavity diagram on a matrix $A$. Automatically vanishes
when $i = j$ because no embedding `Fin (m + 2) ↪ Fin n` can map both `0` and `1` to `i`. -/
@[expose] noncomputable def evalCavity (α : CavityDiagram) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  ∑ f ∈ Finset.univ.filter (fun f : Fin (α.numNonRoot + 2) ↪ Fin n ↦ f 0 = i ∧ f 1 = j),
    (α.edges1.map fun e ↦ sym2Entry A (e.map f)).prod *
    (α.edges2.map fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod

theorem evalCavity_eq (α : CavityDiagram) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    α.evalCavity A i j =
      ∑ f ∈ Finset.univ.filter (fun f : Fin (α.numNonRoot + 2) ↪ Fin n ↦ f 0 = i ∧ f 1 = j),
        (α.edges1.map fun e ↦ sym2Entry A (e.map f)).prod *
        (α.edges2.map fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod := rfl

theorem evalCavity_self (α : CavityDiagram) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    α.evalCavity A i i = 0 := by
  classical
  unfold evalCavity
  refine Finset.sum_eq_zero fun f hf ↦ ?_
  have ⟨h0, h1⟩ := (Finset.mem_filter.mp hf).2
  have h01 : (0 : Fin (α.numNonRoot + 2)) = 1 := f.injective (h0.trans h1.symm)
  have hval : (0 : ℕ) = 1 := congrArg Fin.val h01
  omega

/-- The empty cavity diagram (two roots `0`, `1` and no edges or non-root vertices). -/
@[expose] def empty : CavityDiagram where
  numNonRoot := 0
  edges1 := 0
  edges2 := 0
  no_isolated_nonroot := fun v h0 h1 ↦ by
    exfalso
    have hv := v.isLt
    have h0' : v.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
    have h1' : v.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
    omega

theorem evalCavity_empty {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) :
    empty.evalCavity A i j = 1 := by
  classical
  dsimp only [evalCavity, empty]
  simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter
      (fun f : Fin (0 + 2) ↪ Fin n ↦ f 0 = i ∧ f 1 = j)).card = 1 := by
    let f0 : Fin (0 + 2) ↪ Fin n :=
      ⟨fun v ↦ if v.1 = 0 then i else j, fun x y hxy ↦ by
        fin_cases x <;> fin_cases y
        · rfl
        · dsimp only at hxy; exact absurd hxy hij
        · dsimp only at hxy; exact absurd hxy.symm hij
        · rfl⟩
    refine Finset.card_eq_one.mpr ⟨f0, ?_⟩
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h0, h1⟩
      ext v
      fin_cases v
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val h1
    · rintro rfl; exact ⟨rfl, rfl⟩
  exact_mod_cast hcard

theorem combExponentCav_empty : empty.combExponentCav = 0 := by
  classical
  have hiso : empty.isolatedSetCav = ∅ := by
    ext v
    simp only [mem_isolatedSetCav, Finset.notMem_empty, iff_false]
    rintro ⟨h0, h1, _⟩
    have hv : v.1 < 2 := v.isLt
    have h0' : v.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
    have h1' : v.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
    omega
  dsimp only [combExponentCav, edgeWeight]
  rw [hiso, Finset.card_empty]
  simp [empty]

/-- Add a single linear edge `s(0, 1)` between the two roots of a cavity diagram. -/
@[expose] def addRootEdge (α : CavityDiagram) : CavityDiagram where
  numNonRoot := α.numNonRoot
  edges1 := s(0, 1) ::ₘ α.edges1
  edges2 := α.edges2
  no_isolated_nonroot := fun v h0 h1 ↦ by
    obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot v h0 h1
    rcases Multiset.mem_add.mp he with h1' | h2'
    · exact ⟨e, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1')), hmem⟩
    · exact ⟨e, Multiset.mem_add.mpr (Or.inr h2'), hmem⟩

theorem evalCavity_addRootEdge (α : CavityDiagram) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ u v, A u v = A v u) (i j : Fin n) :
    α.addRootEdge.evalCavity A i j = A i j * α.evalCavity A i j := by
  classical
  dsimp only [evalCavity, addRootEdge]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have ⟨h0, h1⟩ := (Finset.mem_filter.mp hf).2
  rw [Multiset.map_cons, Multiset.prod_cons, Sym2.map_mk, h0, h1, sym2Entry_eq_of_symm hA]
  ring

theorem combExponentCav_addRootEdge (α : CavityDiagram) :
    α.addRootEdge.combExponentCav = α.combExponentCav - 1 := by
  classical
  dsimp only [combExponentCav, edgeWeight, addRootEdge]
  let A' : CavityDiagram :=
    { numNonRoot := α.numNonRoot
      edges1 := s(0, 1) ::ₘ α.edges1
      edges2 := α.edges2
      no_isolated_nonroot := α.addRootEdge.no_isolated_nonroot }
  have hiso : A'.isolatedSetCav = α.isolatedSetCav := by
    refine Finset.ext fun (v : Fin (α.numNonRoot + 2)) ↦ ?_
    rw [mem_isolatedSetCav, mem_isolatedSetCav]
    refine and_congr_right fun h0 ↦ and_congr_right fun h1 ↦ ?_
    have hnot : v ∉ (s(0, 1) : Sym2 (Fin (α.numNonRoot + 2))) := by
      rw [Sym2.mem_iff]; push Not; exact ⟨h0, h1⟩
    have hall : A'.allEdges = s(0, 1) ::ₘ α.allEdges := by
      dsimp only [allEdges, A']
      rw [Multiset.cons_add]
    constructor
    · intro h e he hv
      have hne : e ≠ s(0, 1) := fun hEq ↦ hnot (hEq ▸ hv)
      have he' : e ∈ A'.allEdges := by
        rw [hall]; exact Multiset.mem_cons_of_mem he
      rcases h e he' hv with hd | hc
      · exact Or.inl hd
      · right; rw [hall, Multiset.count_cons_of_ne hne] at hc; exact hc
    · intro h e he hv
      rw [hall] at he
      rcases Multiset.mem_cons.mp he with rfl | he'
      · exact absurd hv hnot
      · have hne : e ≠ s(0, 1) := fun hEq ↦ hnot (hEq ▸ hv)
        rcases h e he' hv with hd | hc
        · exact Or.inl hd
        · right; rw [hall, Multiset.count_cons_of_ne hne]; exact hc
  change (α.numNonRoot : ℤ) - (((s(0, 1) ::ₘ α.edges1).card + 2 * α.edges2.card : ℕ) : ℤ) +
      (A'.isolatedSetCav.card : ℤ) = _
  rw [hiso, Multiset.card_cons]
  omega

/-- Conversion of a cavity diagram $\alpha$ to a regular vector diagram $\alpha'$ by adding an edge
between the two roots and unrooting the first root (`claim:cavity-to-regular`). Specifically,
vertices `0` and `1` are swapped so that the second root ($j$) becomes the unique root `0` of
$\alpha'$, the first root ($i$) becomes non-root vertex `1`, and `s(0, 1)` is added to `edges1`. -/
@[expose] def toVectorDiagram (α : CavityDiagram) : VectorDiagram where
  numNonRoot := α.numNonRoot + 1
  edges1 := s(0, 1) ::ₘ α.edges1.map (Sym2.map (Equiv.swap (0 : Fin (α.numNonRoot + 2)) 1))
  edges2 := α.edges2.map (Sym2.map (Equiv.swap (0 : Fin (α.numNonRoot + 2)) 1))
  no_isolated_nonroot := fun v hv0 ↦ by
    by_cases hv1 : v = 1
    · subst hv1
      exact ⟨s(0, 1), Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)),
        Sym2.mem_mk_right 0 1⟩
    · have hsw0 : Equiv.swap (0 : Fin (α.numNonRoot + 2)) 1 v = v :=
        Equiv.swap_apply_of_ne_of_ne hv0 hv1
      obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot v hv0 hv1
      refine ⟨e.map (Equiv.swap 0 1), ?_,
        Sym2.mem_map.mpr ⟨v, hmem, hsw0⟩⟩
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem
          (Multiset.mem_map_of_mem _ h1)))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2))

/-- **Claim `claim:cavity-to-regular`**: for every cavity diagram $\alpha$, symmetric matrix $A$,
and $i \in [n]$, $\sum_{j=1}^n A_{ij} Z_{\alpha, j \to i}(A) = Z_{\alpha', i}(A)$. -/
theorem toVectorDiagram_evalVector (α : CavityDiagram) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ u v, A u v = A v u) (i : Fin n) :
    ∑ j : Fin n, A i j * α.evalCavity A j i = α.toVectorDiagram.evalVector A i := by
  classical
  let sw : Equiv.Perm (Fin (α.numNonRoot + 2)) := Equiv.swap 0 1
  have hLHS : ∑ j : Fin n, A i j * α.evalCavity A j i =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).sigma
        (fun j ↦ Finset.univ.filter (fun f : Fin (α.numNonRoot + 2) ↪ Fin n ↦ f 0 = j ∧ f 1 = i)),
        A i p.1 * ((α.edges1.map fun e ↦ sym2Entry A (e.map p.2)).prod *
          (α.edges2.map fun e ↦ sym2Entry A (e.map p.2) ^ 2 - (n : ℝ)⁻¹).prod) := by
    simp only [evalCavity, Finset.mul_sum]
    exact Finset.sum_sigma' Finset.univ
      (fun j ↦ Finset.univ.filter (fun f : Fin (α.numNonRoot + 2) ↪ Fin n ↦ f 0 = j ∧ f 1 = i))
      (fun j f ↦ A i j * ((α.edges1.map fun e ↦ sym2Entry A (e.map f)).prod *
        (α.edges2.map fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod))
  rw [hLHS]
  simp only [VectorDiagram.evalVector_eq]
  dsimp only [toVectorDiagram]
  refine Finset.sum_bij (fun p _ ↦ sw.toEmbedding.trans p.2) ?_ ?_ ?_ ?_
  · rintro ⟨j, f⟩ hp
    have hf := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change f (sw 0) = i
    simp [sw, hf.2]
  · rintro ⟨j₁, f₁⟩ hp₁ ⟨j₂, f₂⟩ hp₂ hEq
    have hf₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
    have hf₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
    have hf_eq : f₁ = f₂ := by
      refine Function.Embedding.ext fun v ↦ ?_
      have h := congrArg (fun g : Fin (α.numNonRoot + 2) ↪ Fin n ↦ g (sw v)) hEq
      simpa [sw] using h
    subst hf_eq
    have hj : j₁ = j₂ := hf₁.1.symm.trans hf₂.1
    subst hj; rfl
  · intro g hg
    have hg0 : g 0 = i := (Finset.mem_filter.mp hg).2
    refine ⟨⟨g 1, sw.toEmbedding.trans g⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      change g (sw 0) = g 1 ∧ g (sw 1) = i
      simp [sw, hg0]
    · refine Function.Embedding.ext fun v ↦ ?_; simp [sw]
  · rintro ⟨j, f⟩ hp
    have ⟨hf0, hf1⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    have hsw0 : (sw.toEmbedding.trans f) 0 = i := by simp [sw, hf1]
    have hsw1 : (sw.toEmbedding.trans f) 1 = j := by simp [sw, hf0]
    have hmap : ∀ (M : Multiset (Sym2 (Fin (α.numNonRoot + 2)))),
        (M.map (Sym2.map sw)).map (fun e ↦ sym2Entry A (e.map (sw.toEmbedding.trans f))) =
        M.map (fun e ↦ sym2Entry A (e.map f)) := by
      intro M
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y =>
      simp [sw]
    have hmap2 : ∀ (M : Multiset (Sym2 (Fin (α.numNonRoot + 2)))),
        (M.map (Sym2.map sw)).map (fun e ↦ sym2Entry A (e.map (sw.toEmbedding.trans f)) ^ 2 -
          (n : ℝ)⁻¹) =
        M.map (fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹) := by
      intro M
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y =>
      simp [sw]
    change A i j * ((α.edges1.map fun e ↦ sym2Entry A (e.map f)).prod *
        (α.edges2.map fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod) =
      ((s(0, 1) ::ₘ α.edges1.map (Sym2.map sw)).map
        (fun e ↦ sym2Entry A (e.map (sw.toEmbedding.trans f)))).prod *
      ((α.edges2.map (Sym2.map sw)).map
        (fun e ↦ sym2Entry A (e.map (sw.toEmbedding.trans f)) ^ 2 - (n : ℝ)⁻¹)).prod
    rw [Multiset.map_cons, Multiset.prod_cons, Sym2.map_mk, hsw0, hsw1, sym2Entry_eq_of_symm hA,
      hmap, hmap2]
    ring

theorem toVectorDiagram_combExponent_le (α : CavityDiagram) :
    α.toVectorDiagram.combExponent ≤ α.combExponentCav + 1 := by
  classical
  dsimp only [VectorDiagram.combExponent_eq, VectorDiagram.edgeWeight_eq, combExponentCav,
    edgeWeight,
    toVectorDiagram]
  let sw : Equiv.Perm (Fin (α.numNonRoot + 2)) := Equiv.swap 0 1
  let V : VectorDiagram :=
    { numNonRoot := α.numNonRoot + 1
      edges1 := s(0, 1) ::ₘ α.edges1.map (Sym2.map sw)
      edges2 := α.edges2.map (Sym2.map sw)
      no_isolated_nonroot := α.toVectorDiagram.no_isolated_nonroot }
  have hall : V.allEdges = s(0, 1) ::ₘ α.allEdges.map (Sym2.map sw) := by
    dsimp only [VectorDiagram.allEdges_eq, CavityDiagram.allEdges, V]
    rw [Multiset.map_add, Multiset.cons_add]
  have hsub : V.isolatedSet ⊆ insert 1 α.isolatedSetCav := by
    intro v hv
    by_cases hv1 : v = 1
    · subst hv1; exact Finset.mem_insert_self 1 _
    · refine Finset.mem_insert_of_mem ?_
      have hvm := mem_vector_isolatedSet.mp hv
      have hv0 : v ≠ 0 := hvm.1
      have hwall := hvm.2
      refine mem_isolatedSetCav.mpr ⟨hv0, hv1, fun e he hmem ↦ ?_⟩
      have hsw_v : sw v = v := Equiv.swap_apply_of_ne_of_ne hv0 hv1
      have he' : e.map sw ∈ V.allEdges := by
        rw [hall]; exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ he)
      have hmem' : v ∈ e.map sw := Sym2.mem_map.mpr ⟨v, hmem, hsw_v⟩
      have hne : e.map sw ≠ s(0, 1) := fun hEq ↦ by
        rw [hEq, Sym2.mem_iff] at hmem'
        exact hmem'.elim hv0 hv1
      rcases hwall (e.map sw) he' hmem' with hd | hc
      · left
        induction e using Sym2.ind with | _ x y =>
        simp only [Sym2.mk_isDiag_iff] at hd ⊢
        exact sw.injective hd
      · right
        rw [hall, Multiset.count_cons_of_ne hne,
          Multiset.count_map_eq_count' _ _ (Sym2.map.injective sw.injective)] at hc
        exact hc
  have hiso : V.isolatedSet.card ≤ α.isolatedSetCav.card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le 1 α.isolatedSetCav)
  change ((α.numNonRoot + 1 : ℕ) : ℤ) -
      (((s(0, 1) ::ₘ α.edges1.map (Sym2.map sw)).card +
        2 * (α.edges2.map (Sym2.map sw)).card : ℕ) : ℤ) +
      (V.isolatedSet.card : ℤ) ≤ _
  simp only [Multiset.card_cons, Multiset.card_map]
  omega

theorem toVectorDiagram_combExponent_le_of_not_rootEdge (α : CavityDiagram)
    (hno : s(0, 1) ∉ α.allEdges) :
    α.toVectorDiagram.combExponent ≤ α.combExponentCav := by
  classical
  dsimp only [VectorDiagram.combExponent_eq, VectorDiagram.edgeWeight_eq, combExponentCav,
    edgeWeight,
    toVectorDiagram]
  let sw : Equiv.Perm (Fin (α.numNonRoot + 2)) := Equiv.swap 0 1
  let V : VectorDiagram :=
    { numNonRoot := α.numNonRoot + 1
      edges1 := s(0, 1) ::ₘ α.edges1.map (Sym2.map sw)
      edges2 := α.edges2.map (Sym2.map sw)
      no_isolated_nonroot := α.toVectorDiagram.no_isolated_nonroot }
  have hall : V.allEdges = s(0, 1) ::ₘ α.allEdges.map (Sym2.map sw) := by
    dsimp only [VectorDiagram.allEdges_eq, CavityDiagram.allEdges, V]
    rw [Multiset.map_add, Multiset.cons_add]
  have hnot_in : s(0, 1) ∉ α.allEdges.map (Sym2.map sw) := by
    intro hm
    obtain ⟨e, he, heq⟩ := Multiset.mem_map.mp hm
    have he_eq : e = s(0, 1) := by
      apply Sym2.map.injective sw.injective
      rw [heq, Sym2.map_mk]
      simp [sw, Sym2.eq_swap]
    exact hno (he_eq ▸ he)
  have h1_not : (1 : Fin (α.numNonRoot + 2)) ∉ V.isolatedSet := by
    intro h1
    have hwall := (mem_vector_isolatedSet.mp h1).2
    have hmem : (s(0, 1) : Sym2 (Fin (α.numNonRoot + 2))) ∈ V.allEdges := by
      rw [hall]; exact Multiset.mem_cons_self _ _
    rcases hwall s(0, 1) hmem (Sym2.mem_mk_right 0 1) with hd | hc
    · rw [Sym2.mk_isDiag_iff] at hd
      have h01 : (0 : ℕ) = 1 := congrArg Fin.val hd
      omega
    · rw [hall, Multiset.count_cons_self, Multiset.count_eq_zero.mpr hnot_in] at hc
      omega
  have hsub : V.isolatedSet ⊆ α.isolatedSetCav := by
    intro v hv
    have hv1 : v ≠ 1 := fun h ↦ h1_not (h ▸ hv)
    have hvm := mem_vector_isolatedSet.mp hv
    have hv0 : v ≠ 0 := hvm.1
    have hwall := hvm.2
    refine mem_isolatedSetCav.mpr ⟨hv0, hv1, fun e he hmem ↦ ?_⟩
    have hsw_v : sw v = v := Equiv.swap_apply_of_ne_of_ne hv0 hv1
    have he' : e.map sw ∈ V.allEdges := by
      rw [hall]; exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ he)
    have hmem' : v ∈ e.map sw := Sym2.mem_map.mpr ⟨v, hmem, hsw_v⟩
    have hne : e.map sw ≠ s(0, 1) := fun hEq ↦ by
      rw [hEq, Sym2.mem_iff] at hmem'
      exact hmem'.elim hv0 hv1
    rcases hwall (e.map sw) he' hmem' with hd | hc
    · left
      induction e using Sym2.ind with | _ x y =>
      simp only [Sym2.mk_isDiag_iff] at hd ⊢
      exact sw.injective hd
    · right
      rw [hall, Multiset.count_cons_of_ne hne,
        Multiset.count_map_eq_count' _ _ (Sym2.map.injective sw.injective)] at hc
      exact hc
  have hiso : V.isolatedSet.card ≤ α.isolatedSetCav.card := Finset.card_le_card hsub
  change ((α.numNonRoot + 1 : ℕ) : ℤ) -
      (((s(0, 1) ::ₘ α.edges1.map (Sym2.map sw)).card +
        2 * (α.edges2.map (Sym2.map sw)).card : ℕ) : ℤ) +
      (V.isolatedSet.card : ℤ) ≤ _
  simp only [Multiset.card_cons, Multiset.card_map]
  omega

/-! ### Section 2: Gluing Two Cavity Diagrams (Componentwise Product) -/

/-- Canonical embedding of the unmerged non-root vertices `Fin m₂ \ S` into `Fin (m₂ - S.card)`. -/
@[expose] noncomputable def unmergedEquiv {m₂ : ℕ} (S : Finset (Fin m₂)) :
    { v : Fin m₂ // v ∉ S } ≃ Fin (m₂ - S.card) := by
  classical
  have hcard : Fintype.card { v : Fin m₂ // v ∉ S } = m₂ - S.card := by
    have h1 : Fintype.card { v : Fin m₂ // v ∉ S } = (Finset.univ \ S).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        ⟨fun x ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
         fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
  exact (Fintype.equivFin _).trans (finCongr hcard)

/-- Left vertex embedding into a glued cavity diagram. -/
@[expose] def glueLeftEmb (m₁ m₂ k : ℕ) : Fin (m₁ + 2) ↪ Fin ((m₁ + (m₂ - k)) + 2) where
  toFun v :=
    if v.1 = 0 then 0
    else if v.1 = 1 then 1
    else ⟨v.1, by omega⟩
  inj' := by
    intro x y hxy
    dsimp only at hxy
    have hv := congrArg Fin.val hxy
    split_ifs at hv <;> simp only [Fin.val_zero, Fin.val_one] at hv <;> exact Fin.ext (by omega)

/-- Right vertex embedding into a glued cavity diagram along overlap `(S, σ)`. -/
@[expose] noncomputable def glueRightEmb {m₁ m₂ : ℕ} (S : Finset (Fin m₂))
    (σ : S ↪ Fin m₁) : Fin (m₂ + 2) ↪ Fin ((m₁ + (m₂ - S.card)) + 2) where
  toFun v :=
    if h0 : v.1 = 0 then 0
    else if h1 : v.1 = 1 then 1
    else
      let u : Fin m₂ := ⟨v.1 - 2, by omega⟩
      if hu : u ∈ S then ⟨(σ ⟨u, hu⟩).1 + 2, by omega⟩
      else ⟨m₁ + (unmergedEquiv S ⟨u, hu⟩).1 + 2, by omega⟩
  inj' := by
    intro x y hxy
    dsimp only at hxy
    by_cases hx0 : x.1 = 0
    · by_cases hy0 : y.1 = 0
      · exact Fin.ext (by omega)
      · by_cases hy1 : y.1 = 1
        · simp only [dite_eq_left hx0, dite_eq_right hy0, dite_eq_left hy1] at hxy
          have := congrArg Fin.val hxy; simp at this
        · simp only [dite_eq_left hx0, dite_eq_right hy0, dite_eq_right hy1] at hxy
          split_ifs at hxy <;> (have := congrArg Fin.val hxy; simp at this)
    · by_cases hx1 : x.1 = 1
      · by_cases hy0 : y.1 = 0
        · simp only [dite_eq_right hx0, dite_eq_left hx1, dite_eq_left hy0] at hxy
          have := congrArg Fin.val hxy; simp at this
        · by_cases hy1 : y.1 = 1
          · exact Fin.ext (by omega)
          · simp only [dite_eq_right hx0, dite_eq_left hx1, dite_eq_right hy0,
              dite_eq_right hy1] at hxy
            split_ifs at hxy <;> (have := congrArg Fin.val hxy; simp at this)
      · by_cases hy0 : y.1 = 0
        · simp only [dite_eq_right hx0, dite_eq_right hx1, dite_eq_left hy0] at hxy
          split_ifs at hxy <;> (have := congrArg Fin.val hxy; simp at this)
        · by_cases hy1 : y.1 = 1
          · simp only [dite_eq_right hx0, dite_eq_right hx1, dite_eq_right hy0,
              dite_eq_left hy1] at hxy
            split_ifs at hxy <;> (have := congrArg Fin.val hxy; simp at this)
          · simp only [dite_eq_right hx0, dite_eq_right hx1, dite_eq_right hy0,
              dite_eq_right hy1] at hxy
            split_ifs at hxy with hxu hyu hyu'
            · have hval : (σ ⟨⟨x.1 - 2, by omega⟩, hxu⟩).1 = (σ ⟨⟨y.1 - 2, by omega⟩, hyu⟩).1 := by
                have := congrArg Fin.val hxy; simp at this; omega
              have hsub := σ.injective (Fin.ext hval)
              have hu := congrArg (fun z : S ↦ z.1.1) hsub
              dsimp only at hu
              exact Fin.ext (by omega)
            · have := congrArg Fin.val hxy; simp at this
              have hlt := (σ ⟨⟨x.1 - 2, by omega⟩, hxu⟩).isLt
              omega
            · have := congrArg Fin.val hxy; simp at this
              have hlt := (σ ⟨⟨y.1 - 2, by omega⟩, hyu'⟩).isLt
              omega
            · have hval : (unmergedEquiv S ⟨⟨x.1 - 2, by omega⟩, hxu⟩).1 =
                  (unmergedEquiv S ⟨⟨y.1 - 2, by omega⟩, hyu'⟩).1 := by
                have := congrArg Fin.val hxy; simp at this; omega
              have hsub := (unmergedEquiv S).injective (Fin.ext hval)
              have hu := congrArg (fun z : { v : Fin m₂ // v ∉ S } ↦ z.1.1) hsub
              dsimp only at hu
              exact Fin.ext (by omega)

/-- Gluing of two cavity diagrams `α` and `β` at roots `0` and `1` and along the non-root
collision specification `(S, σ)`. -/
@[expose] noncomputable def glue (α β : CavityDiagram) (S : Finset (Fin β.numNonRoot))
    (σ : S ↪ Fin α.numNonRoot) : CavityDiagram where
  numNonRoot := α.numNonRoot + (β.numNonRoot - S.card)
  edges1 := α.edges1.map (Sym2.map (glueLeftEmb α.numNonRoot β.numNonRoot S.card)) +
    β.edges1.map (Sym2.map (glueRightEmb S σ))
  edges2 := α.edges2.map (Sym2.map (glueLeftEmb α.numNonRoot β.numNonRoot S.card)) +
    β.edges2.map (Sym2.map (glueRightEmb S σ))
  no_isolated_nonroot := fun w hw0 hw1 ↦ by
    have hw_ge2 : 2 ≤ w.1 := by
      have h0 : w.1 ≠ 0 := fun h ↦ hw0 (Fin.ext h)
      have h1 : w.1 ≠ 1 := fun h ↦ hw1 (Fin.ext h)
      omega
    by_cases hlt : w.1 < α.numNonRoot + 2
    · let u : Fin (α.numNonRoot + 2) := ⟨w.1, hlt⟩
      have hu0 : u ≠ 0 := fun h ↦ by have h' := congrArg Fin.val h; exact hw0 (Fin.ext h')
      have hu1 : u ≠ 1 := fun h ↦ by have h' := congrArg Fin.val h; exact hw1 (Fin.ext h')
      obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot u hu0 hu1
      have hmap_u : glueLeftEmb α.numNonRoot β.numNonRoot S.card u = w := by
        ext; simp [glueLeftEmb, u, show w.1 ≠ 0 by omega, show w.1 ≠ 1 by omega]
      refine ⟨e.map (glueLeftEmb α.numNonRoot β.numNonRoot S.card), ?_,
        Sym2.mem_map.mpr ⟨u, hmem, hmap_u⟩⟩
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
          (Or.inl (Multiset.mem_map_of_mem _ h1))))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr
          (Or.inl (Multiset.mem_map_of_mem _ h2))))
    · let r : Fin (β.numNonRoot - S.card) := ⟨w.1 - α.numNonRoot - 2, by omega⟩
      let v₀ := (unmergedEquiv S).symm r
      let v : Fin (β.numNonRoot + 2) := ⟨v₀.1.1 + 2, by omega⟩
      have hv0 : v ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [v] at this
      have hv1 : v ≠ 1 := fun h ↦ by have := congrArg Fin.val h; simp [v] at this
      obtain ⟨e, he, hmem⟩ := β.no_isolated_nonroot v hv0 hv1
      have hmap_v : glueRightEmb S σ v = w := by
        ext
        have h1 : v.1 ≠ 0 := by simp [v]
        have h2 : v.1 ≠ 1 := by simp [v]
        have hsub : (⟨v.1 - 2, by omega⟩ : Fin β.numNonRoot) = v₀.1 := by ext; simp [v]
        have hnot : (⟨v.1 - 2, by omega⟩ : Fin β.numNonRoot) ∉ S := hsub ▸ v₀.2
        simp only [glueRightEmb, Function.Embedding.coeFn_mk, dite_eq_right h1, dite_eq_right h2,
          dite_eq_right hnot]
        have heq_sub : (⟨⟨v.1 - 2, by omega⟩, hnot⟩ : { x : Fin β.numNonRoot // x ∉ S }) = v₀ :=
          Subtype.ext hsub
        rw [heq_sub, Equiv.apply_symm_apply]
        dsimp only [r]; omega
      refine ⟨e.map (glueRightEmb S σ), ?_, Sym2.mem_map.mpr ⟨v, hmem, hmap_v⟩⟩
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
          (Or.inr (Multiset.mem_map_of_mem _ h1))))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr
          (Or.inr (Multiset.mem_map_of_mem _ h2))))

/-- Exact product formula for two cavity diagrams: $Z_{\alpha, i \to j} Z_{\beta, i \to j}$ expands
as the sum over all non-root collision patterns `(S, σ)` of `glue α β S σ`. -/
theorem evalCavity_mul (α β : CavityDiagram) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    α.evalCavity A i j * β.evalCavity A i j =
      ∑ p : Σ S : Finset (Fin β.numNonRoot), S ↪ Fin α.numNonRoot,
        (glue α β p.1 p.2).evalCavity A i j := by
  classical
  let ιL (S : Finset (Fin β.numNonRoot)) := glueLeftEmb α.numNonRoot β.numNonRoot S.card
  let ιR (S : Finset (Fin β.numNonRoot)) (σ : S ↪ Fin α.numNonRoot) := glueRightEmb S σ
  have hLHS : α.evalCavity A i j * β.evalCavity A i j =
      ∑ fg ∈ (Finset.univ.filter (fun f : Fin (α.numNonRoot + 2) ↪ Fin n ↦ f 0 = i ∧ f 1 = j)) ×ˢ
        (Finset.univ.filter (fun g : Fin (β.numNonRoot + 2) ↪ Fin n ↦ g 0 = i ∧ g 1 = j)),
        ((α.edges1.map fun e ↦ sym2Entry A (e.map fg.1)).prod *
         (α.edges2.map fun e ↦ sym2Entry A (e.map fg.1) ^ 2 - (n : ℝ)⁻¹).prod) *
        ((β.edges1.map fun e ↦ sym2Entry A (e.map fg.2)).prod *
         (β.edges2.map fun e ↦ sym2Entry A (e.map fg.2) ^ 2 - (n : ℝ)⁻¹).prod) := by
    dsimp only [evalCavity]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hRHS : (∑ p : Σ S : Finset (Fin β.numNonRoot), S ↪ Fin α.numNonRoot,
        (glue α β p.1 p.2).evalCavity A i j) =
      ∑ q ∈ (Finset.univ : Finset (Σ S : Finset (Fin β.numNonRoot), S ↪ Fin α.numNonRoot)).sigma
        (fun p ↦ Finset.univ.filter
          (fun h : Fin ((α.numNonRoot + (β.numNonRoot - p.1.card)) + 2) ↪ Fin n ↦
            h 0 = i ∧ h 1 = j)),
        (((α.edges1.map (Sym2.map (ιL q.1.1)) + β.edges1.map (Sym2.map (ιR q.1.1 q.1.2))).map
            fun e ↦ sym2Entry A (e.map q.2)).prod *
         ((α.edges2.map (Sym2.map (ιL q.1.1)) + β.edges2.map (Sym2.map (ιR q.1.1 q.1.2))).map
            fun e ↦ sym2Entry A (e.map q.2) ^ 2 - (n : ℝ)⁻¹).prod) := by
    dsimp only [evalCavity, glue, ιL, ιR]
    exact Finset.sum_sigma' Finset.univ
      (fun p : Σ S : Finset (Fin β.numNonRoot), S ↪ Fin α.numNonRoot ↦
        Finset.univ.filter
          (fun h : Fin ((α.numNonRoot + (β.numNonRoot - p.1.card)) + 2) ↪ Fin n ↦
            h 0 = i ∧ h 1 = j))
      (fun p h ↦
        (((α.edges1.map (Sym2.map (ιL p.1)) + β.edges1.map (Sym2.map (ιR p.1 p.2))).map
            fun e ↦ sym2Entry A (e.map h)).prod *
         ((α.edges2.map (Sym2.map (ιL p.1)) + β.edges2.map (Sym2.map (ιR p.1 p.2))).map
            fun e ↦ sym2Entry A (e.map h) ^ 2 - (n : ℝ)⁻¹).prod))
  rw [hLHS, hRHS]
  have hS_of : ∀ (f : Fin (α.numNonRoot + 2) ↪ Fin n) (g : Fin (β.numNonRoot + 2) ↪ Fin n),
      f 0 = i → f 1 = j → g 0 = i → g 1 = j →
      ∃ (S : Finset (Fin β.numNonRoot)) (σ : S ↪ Fin α.numNonRoot)
        (h : Fin ((α.numNonRoot + (β.numNonRoot - S.card)) + 2) ↪ Fin n),
        (h 0 = i ∧ h 1 = j) ∧
        (∀ u, h (ιL S u) = f u) ∧ (∀ v, h (ιR S σ v) = g v) := by
    intro f g hf0 hf1 hg0 hg1
    let S : Finset (Fin β.numNonRoot) := Finset.univ.filter fun v ↦
      ∃ u : Fin α.numNonRoot, g ⟨v.1 + 2, by omega⟩ = f ⟨u.1 + 2, by omega⟩
    have hσ_ex : ∀ v : S, ∃ u : Fin α.numNonRoot,
        g ⟨v.1.1 + 2, by omega⟩ = f ⟨u.1 + 2, by omega⟩ := fun v ↦ (Finset.mem_filter.mp v.2).2
    choose σf hσf using hσ_ex
    let σ : S ↪ Fin α.numNonRoot :=
      ⟨σf, fun v₁ v₂ hEq ↦ by
        have hmid : f ⟨(σf v₁).1 + 2, by omega⟩ = f ⟨(σf v₂).1 + 2, by omega⟩ :=
          congrArg f (Fin.ext (by dsimp only; rw [hEq]))
        have h1 : g ⟨v₁.1.1 + 2, by omega⟩ = g ⟨v₂.1.1 + 2, by omega⟩ :=
          (hσf v₁).trans (hmid.trans (hσf v₂).symm)
        have h2 := g.injective h1
        have h3 : v₁.1.1 = v₂.1.1 := by
          have := congrArg Fin.val h2; dsimp only at this; omega
        exact Subtype.ext (Fin.ext h3)⟩
    let hfun : Fin ((α.numNonRoot + (β.numNonRoot - S.card)) + 2) → Fin n := fun w ↦
      if hw : w.1 < α.numNonRoot + 2 then f ⟨w.1, hw⟩
      else g ⟨((unmergedEquiv S).symm ⟨w.1 - α.numNonRoot - 2, by omega⟩).1.1 + 2, by omega⟩
    have hh_inj : Function.Injective hfun := by
      intro x y hxy
      dsimp only [hfun] at hxy
      by_cases hx : x.1 < α.numNonRoot + 2
      · by_cases hy : y.1 < α.numNonRoot + 2
        · simp only [dite_eq_left hx, dite_eq_left hy] at hxy
          have := congrArg Fin.val (f.injective hxy); exact Fin.ext this
        · simp only [dite_eq_left hx, dite_eq_right hy] at hxy
          exfalso
          let v₀ := (unmergedEquiv S).symm ⟨y.1 - α.numNonRoot - 2, by omega⟩
          by_cases hx0 : x.1 = 0
          · have hx0' : (⟨x.1, hx⟩ : Fin (α.numNonRoot + 2)) = 0 := Fin.ext hx0
            have : f 0 = g ⟨v₀.1.1 + 2, by omega⟩ := by rw [← hx0']; exact hxy
            have h2 := g.injective (hg0.trans (hf0.symm.trans this))
            have := congrArg Fin.val h2; simp at this
          · by_cases hx1 : x.1 = 1
            · have hx1' : (⟨x.1, hx⟩ : Fin (α.numNonRoot + 2)) = 1 := Fin.ext hx1
              have : f 1 = g ⟨v₀.1.1 + 2, by omega⟩ := by rw [← hx1']; exact hxy
              have h2 := g.injective (hg1.trans (hf1.symm.trans this))
              have := congrArg Fin.val h2; simp at this
            · exact v₀.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x.1 - 2, by omega⟩, by
                have heq : (⟨(x.1 - 2) + 2, by omega⟩ : Fin (α.numNonRoot + 2)) = ⟨x.1, hx⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [heq]; exact hxy.symm⟩)
      · by_cases hy : y.1 < α.numNonRoot + 2
        · simp only [dite_eq_right hx, dite_eq_left hy] at hxy
          exfalso
          let v₀ := (unmergedEquiv S).symm ⟨x.1 - α.numNonRoot - 2, by omega⟩
          by_cases hy0 : y.1 = 0
          · have hy0' : (⟨y.1, hy⟩ : Fin (α.numNonRoot + 2)) = 0 := Fin.ext hy0
            have : g ⟨v₀.1.1 + 2, by omega⟩ = f 0 := by rw [← hy0']; exact hxy
            have h2 := g.injective (this.trans (hf0.trans hg0.symm))
            have := congrArg Fin.val h2; simp at this
          · by_cases hy1 : y.1 = 1
            · have hy1' : (⟨y.1, hy⟩ : Fin (α.numNonRoot + 2)) = 1 := Fin.ext hy1
              have : g ⟨v₀.1.1 + 2, by omega⟩ = f 1 := by rw [← hy1']; exact hxy
              have h2 := g.injective (this.trans (hf1.trans hg1.symm))
              have := congrArg Fin.val h2; simp at this
            · exact v₀.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y.1 - 2, by omega⟩, by
                have heq : (⟨(y.1 - 2) + 2, by omega⟩ : Fin (α.numNonRoot + 2)) = ⟨y.1, hy⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [heq]; exact hxy⟩)
        · simp only [dite_eq_right hx, dite_eq_right hy] at hxy
          have h1 : ((unmergedEquiv S).symm ⟨x.1 - α.numNonRoot - 2, by omega⟩).1.1 =
              ((unmergedEquiv S).symm ⟨y.1 - α.numNonRoot - 2, by omega⟩).1.1 := by
            have := congrArg Fin.val (g.injective hxy); dsimp only at this; omega
          have h2 := (unmergedEquiv S).symm.injective (Subtype.ext (Fin.ext h1))
          have h3 := congrArg Fin.val h2; dsimp only at h3
          exact Fin.ext (by omega)
    let h : Fin ((α.numNonRoot + (β.numNonRoot - S.card)) + 2) ↪ Fin n := ⟨hfun, hh_inj⟩
    refine ⟨S, σ, h, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp [h, hfun, hf0]
    · simp [h, hfun, hf1]
    · intro u
      by_cases hu0 : u.1 = 0
      · have : u = 0 := Fin.ext hu0; subst this; simp [ιL, glueLeftEmb, h, hfun]
      · by_cases hu1 : u.1 = 1
        · have : u = 1 := Fin.ext hu1; subst this; simp [ιL, glueLeftEmb, h, hfun]
        · have hu0' : u ≠ 0 := fun heq ↦ hu0 (congrArg Fin.val heq)
          simp [ιL, glueLeftEmb, h, hfun, hu0', hu1, u.isLt]
    · intro v
      by_cases hv0 : v.1 = 0
      · have : v = 0 := Fin.ext hv0; subst this; simp [ιR, glueRightEmb, h, hfun, hf0, hg0]
      · by_cases hv1 : v.1 = 1
        · have : v = 1 := Fin.ext hv1; subst this; simp [ιR, glueRightEmb, h, hfun, hf1, hg1]
        · simp only [ιR, glueRightEmb, Function.Embedding.coeFn_mk, dite_eq_right hv0,
            dite_eq_right hv1]
          split_ifs with hmem
          · have hlt : (σ ⟨⟨v.1 - 2, by omega⟩, hmem⟩).1 + 2 < α.numNonRoot + 2 := by
              have := (σ ⟨⟨v.1 - 2, by omega⟩, hmem⟩).isLt; omega
            simp only [h, hfun, Function.Embedding.coeFn_mk, dite_eq_left hlt]
            have h2 := (hσf ⟨⟨v.1 - 2, by omega⟩, hmem⟩).symm
            have hv_eq : (⟨v.1 - 2 + 2, by omega⟩ : Fin (β.numNonRoot + 2)) = v :=
              Fin.ext (by dsimp only; omega)
            rw [hv_eq] at h2; exact h2
          · have hnotlt : ¬(α.numNonRoot + (unmergedEquiv S ⟨⟨v.1 - 2, by omega⟩, hmem⟩).1 + 2 <
                α.numNonRoot + 2) := by omega
            simp only [h, hfun, Function.Embedding.coeFn_mk, dite_eq_right hnotlt]
            have hidx : (⟨α.numNonRoot + (unmergedEquiv S ⟨⟨v.1 - 2, by omega⟩, hmem⟩).1 + 2 -
                α.numNonRoot - 2, by omega⟩ : Fin (β.numNonRoot - S.card)) =
                unmergedEquiv S ⟨⟨v.1 - 2, by omega⟩, hmem⟩ := Fin.ext (by dsimp only; omega)
            refine congrArg g (Fin.ext ?_)
            dsimp only
            rw [hidx, Equiv.symm_apply_apply]
            dsimp only; omega
  symm
  refine Finset.sum_bij
    (fun q _ ↦ ((ιL q.1.1).trans q.2, (ιR q.1.1 q.1.2).trans q.2)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨S, σ⟩, h⟩ hq
    have ⟨hh0, hh1⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · simp [ιL, glueLeftEmb, hh0]
    · simp [ιL, glueLeftEmb, hh1]
    · simp [ιR, glueRightEmb, hh0]
    · simp [ιR, glueRightEmb, hh1]
  · rintro ⟨⟨S₁, σ₁⟩, h₁⟩ _ ⟨⟨S₂, σ₂⟩, h₂⟩ _ hEq
    have hL : (ιL S₁).trans h₁ = (ιL S₂).trans h₂ := (Prod.mk.inj hEq).1
    have hR : (ιR S₁ σ₁).trans h₁ = (ιR S₂ σ₂).trans h₂ := (Prod.mk.inj hEq).2
    have hS_eq : S₁ = S₂ := by
      ext v
      have hcomm : ∀ (S : Finset (Fin β.numNonRoot)) (σ : S ↪ Fin α.numNonRoot)
          (h : Fin ((α.numNonRoot + (β.numNonRoot - S.card)) + 2) ↪ Fin n),
          v ∈ S ↔ ∃ u : Fin α.numNonRoot,
            h (ιR S σ ⟨v.1 + 2, by omega⟩) = h (ιL S ⟨u.1 + 2, by omega⟩) := by
        intro S σ h
        constructor
        · intro hv
          refine ⟨σ ⟨v, hv⟩, ?_⟩
          congr 1; ext
          simp [ιR, glueRightEmb, ιL, glueLeftEmb, hv]
        · rintro ⟨u, hu⟩
          have h1 := congrArg Fin.val (h.injective hu)
          by_contra hv
          simp [ιR, glueRightEmb, ιL, glueLeftEmb, hv] at h1
          have := u.isLt; omega
      rw [hcomm S₁ σ₁ h₁, hcomm S₂ σ₂ h₂]
      refine exists_congr fun u ↦ ?_
      have eL := congrArg (fun f : Fin (α.numNonRoot + 2) ↪ Fin n ↦ f ⟨u.1 + 2, by omega⟩) hL
      have eR := congrArg (fun f : Fin (β.numNonRoot + 2) ↪ Fin n ↦ f ⟨v.1 + 2, by omega⟩) hR
      simp only [Function.Embedding.trans_apply] at eL eR
      rw [eL, eR]
    subst hS_eq
    have hσ_eq : σ₁ = σ₂ := by
      ext v
      have eR := congrArg (fun f : Fin (β.numNonRoot + 2) ↪ Fin n ↦ f ⟨v.1.1 + 2, by omega⟩) hR
      have eL := congrArg (fun f : Fin (α.numNonRoot + 2) ↪ Fin n ↦ f ⟨(σ₁ v).1 + 2, by omega⟩) hL
      simp only [Function.Embedding.trans_apply] at eR eL
      have h1 : ιR S₁ σ₁ ⟨v.1.1 + 2, by omega⟩ = ιL S₁ ⟨(σ₁ v).1 + 2, by omega⟩ := by
        ext; simp [ιR, glueRightEmb, ιL, glueLeftEmb, v.2]
      have h2 : ιR S₁ σ₂ ⟨v.1.1 + 2, by omega⟩ = ιL S₁ ⟨(σ₂ v).1 + 2, by omega⟩ := by
        ext; simp [ιR, glueRightEmb, ιL, glueLeftEmb, v.2]
      rw [h1, eL, h2] at eR
      have h3 := congrArg Fin.val (h₂.injective eR)
      have h4 : (σ₁ v).1 = (σ₂ v).1 := by simpa [ιL, glueLeftEmb] using h3
      exact h4
    subst hσ_eq
    have hh_eq : h₁ = h₂ := by
      refine Function.Embedding.ext fun w ↦ ?_
      by_cases hw : w.1 < α.numNonRoot + 2
      · have eL := congrArg (fun f : Fin (α.numNonRoot + 2) ↪ Fin n ↦ f ⟨w.1, hw⟩) hL
        have h1 : ιL S₁ ⟨w.1, hw⟩ = w := by
          ext; dsimp only [ιL, glueLeftEmb, Function.Embedding.coeFn_mk]
          split_ifs <;> simp_all
        simpa [h1] using eL
      · have hw_lt : w.1 - α.numNonRoot - 2 < β.numNonRoot - S₁.card := by
          have := w.isLt; dsimp only at this; omega
        let v₀ := (unmergedEquiv S₁).symm ⟨w.1 - α.numNonRoot - 2, hw_lt⟩
        have eR := congrArg (fun f : Fin (β.numNonRoot + 2) ↪ Fin n ↦ f ⟨v₀.1.1 + 2, by omega⟩) hR
        have h1 : ιR S₁ σ₁ ⟨v₀.1.1 + 2, by omega⟩ = w := by
          ext
          simp only [ιR, glueRightEmb, Function.Embedding.coeFn_mk,
            dite_eq_right (show v₀.1.1 + 2 ≠ 0 by omega),
            dite_eq_right (show v₀.1.1 + 2 ≠ 1 by omega)]
          have hsub : (⟨v₀.1.1 + 2 - 2, by omega⟩ : Fin β.numNonRoot) = v₀.1 :=
            Fin.ext (by dsimp only; omega)
          have hnot : (⟨v₀.1.1 + 2 - 2, by omega⟩ : Fin β.numNonRoot) ∉ S₁ := by
            rw [hsub]; exact v₀.2
          rw [dite_eq_right hnot]
          have heq_sub : (⟨⟨v₀.1.1 + 2 - 2, by omega⟩, hnot⟩ : { x : Fin β.numNonRoot // x ∉ S₁ })
              = v₀ := Subtype.ext hsub
          dsimp only
          rw [heq_sub, Equiv.apply_symm_apply]; dsimp only; omega
        simpa [h1] using eR
    subst hh_eq; rfl
  · rintro ⟨f, g⟩ hfg
    obtain ⟨hf, hg⟩ := Finset.mem_product.mp hfg
    obtain ⟨hf0, hf1⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨hg0, hg1⟩ := (Finset.mem_filter.mp hg).2
    obtain ⟨S, σ, h, hh01, hL, hR⟩ := hS_of f g hf0 hf1 hg0 hg1
    refine ⟨⟨⟨S, σ⟩, h⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh01⟩⟩, ?_⟩
    exact Prod.ext (Function.Embedding.ext hL) (Function.Embedding.ext hR)
  · rintro ⟨⟨S, σ⟩, h⟩ _
    dsimp only
    rw [Multiset.map_add, Multiset.prod_add, Multiset.map_add, Multiset.prod_add,
      Multiset.map_map, Multiset.map_map, Multiset.map_map, Multiset.map_map]
    have hcomp : ∀ {m₁ m₂ : ℕ} (e : Fin m₁ ↪ Fin m₂) (k : Fin m₂ ↪ Fin n)
        (M : Multiset (Sym2 (Fin m₁))) (F : Sym2 (Fin n) → ℝ),
        M.map ((fun p ↦ F (p.map k)) ∘ Sym2.map e) = M.map (fun p ↦ F (p.map (e.trans k))) := by
      intro _ _ e k M F
      refine Multiset.map_congr rfl fun p _ ↦ ?_
      induction p using Sym2.ind with | _ x y => rfl
    rw [hcomp (ιL S) h α.edges1 (sym2Entry A), hcomp (ιR S σ) h β.edges1 (sym2Entry A),
      hcomp (ιL S) h α.edges2 (fun s ↦ sym2Entry A s ^ 2 - (n : ℝ)⁻¹),
      hcomp (ιR S σ) h β.edges2 (fun s ↦ sym2Entry A s ^ 2 - (n : ℝ)⁻¹)]
    ring

theorem combExponentCav_glue_le (α β : CavityDiagram) (S : Finset (Fin β.numNonRoot))
    (σ : S ↪ Fin α.numNonRoot) :
    (glue α β S σ).combExponentCav ≤ α.combExponentCav + β.combExponentCav := by
  classical
  dsimp only [combExponentCav, edgeWeight, glue]
  let ιL := glueLeftEmb α.numNonRoot β.numNonRoot S.card
  let ιR := glueRightEmb S σ
  let G : CavityDiagram :=
    { numNonRoot := α.numNonRoot + (β.numNonRoot - S.card)
      edges1 := α.edges1.map (Sym2.map ιL) + β.edges1.map (Sym2.map ιR)
      edges2 := α.edges2.map (Sym2.map ιL) + β.edges2.map (Sym2.map ιR)
      no_isolated_nonroot := (glue α β S σ).no_isolated_nonroot }
  have hall : G.allEdges = α.allEdges.map (Sym2.map ιL) + β.allEdges.map (Sym2.map ιR) := by
    simp only [allEdges, G, Multiset.map_add]
    abel
  let A_img : Finset (Fin ((α.numNonRoot + (β.numNonRoot - S.card)) + 2)) :=
    α.isolatedSetCav.image ιL
  let B_img : Finset (Fin ((α.numNonRoot + (β.numNonRoot - S.card)) + 2)) :=
    β.isolatedSetCav.image ιR
  let M_img : Finset (Fin ((α.numNonRoot + (β.numNonRoot - S.card)) + 2)) :=
    S.attach.image fun v ↦ ιL ⟨(σ v).1 + 2, by omega⟩
  have hsub : G.isolatedSetCav ⊆ A_img ∪ B_img ∪ M_img := by
    intro w hw
    have ⟨hw0, hw1, hwall⟩ := mem_isolatedSetCav.mp hw
    have hw_ge2 : 2 ≤ w.1 := by
      have h0 : w.1 ≠ 0 := fun h ↦ hw0 (Fin.ext h)
      have h1 : w.1 ≠ 1 := fun h ↦ hw1 (Fin.ext h)
      omega
    by_cases hlt : w.1 < α.numNonRoot + 2
    · let u : Fin α.numNonRoot := ⟨w.1 - 2, by omega⟩
      by_cases hmerg : ∃ v : S, σ v = u
      · obtain ⟨v, hv⟩ := hmerg
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_attach _ _, ?_⟩)
        ext
        have h1 : (σ v).1 = w.1 - 2 := congrArg Fin.val hv
        simp [ιL, glueLeftEmb, h1]; omega
      · push Not at hmerg
        refine Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨⟨w.1, hlt⟩, ?_, ?_⟩))
        · refine mem_isolatedSetCav.mpr
            ⟨fun h ↦ by have h' := congrArg Fin.val h; exact hw0 (Fin.ext h'),
             fun h ↦ by have h' := congrArg Fin.val h; exact hw1 (Fin.ext h'), fun e he hmem ↦ ?_⟩
          have hιu : ιL ⟨w.1, hlt⟩ = w := by
            ext; simp [ιL, glueLeftEmb, show w.1 ≠ 0 by omega, show w.1 ≠ 1 by omega]
          have he' : e.map ιL ∈ G.allEdges := by
            rw [hall]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ he))
          have hmem' : w ∈ e.map ιL := Sym2.mem_map.mpr ⟨⟨w.1, hlt⟩, hmem, hιu⟩
          rcases hwall (e.map ιL) he' hmem' with hd | hc
          · left
            induction e using Sym2.ind with | _ x y =>
            simp only [Sym2.mk_isDiag_iff] at hd ⊢
            exact ιL.injective hd
          · right
            rw [hall, Multiset.count_add] at hc
            have h0_R : Multiset.count (e.map ιL) (β.allEdges.map (Sym2.map ιR)) = 0 := by
              rw [Multiset.count_eq_zero]
              intro hm
              obtain ⟨e', _, he'eq⟩ := Multiset.mem_map.mp hm
              have hw_in : w ∈ e'.map ιR := he'eq.symm ▸ hmem'
              obtain ⟨z, _, hz⟩ := Sym2.mem_map.mp hw_in
              by_cases hz0 : z.1 = 0
              · have : z = 0 := Fin.ext hz0; subst this; simp [ιR, glueRightEmb] at hz
                exact hw0 hz.symm
              · by_cases hz1 : z.1 = 1
                · have : z = 1 := Fin.ext hz1; subst this; simp [ιR, glueRightEmb] at hz
                  exact hw1 hz.symm
                · simp only [ιR, glueRightEmb, Function.Embedding.coeFn_mk,
                    dite_eq_right hz0, dite_eq_right hz1] at hz
                  split_ifs at hz with hzs
                  · have hval := congrArg Fin.val hz; simp at hval
                    exact hmerg ⟨⟨z.1 - 2, by omega⟩, hzs⟩ (Fin.ext (by dsimp only [u]; omega))
                  · have hval := congrArg Fin.val hz; simp at hval; omega
            rw [h0_R, add_zero, Multiset.count_map_eq_count' _ _ (Sym2.map.injective ιL.injective)]
              at hc
            exact hc
        · ext; simp [ιL, glueLeftEmb, show w.1 ≠ 0 by omega, show w.1 ≠ 1 by omega]
    · have hw_lt : w.1 - α.numNonRoot - 2 < β.numNonRoot - S.card := by
        have := w.isLt; dsimp only [G] at this; omega
      let r : Fin (β.numNonRoot - S.card) := ⟨w.1 - α.numNonRoot - 2, hw_lt⟩
      let v₀ := (unmergedEquiv S).symm r
      let v : Fin (β.numNonRoot + 2) := ⟨v₀.1.1 + 2, by omega⟩
      have hιv : ιR v = w := by
        ext
        have h1 : v.1 ≠ 0 := by simp [v]
        have h2 : v.1 ≠ 1 := by simp [v]
        have hsub' : (⟨v.1 - 2, by omega⟩ : Fin β.numNonRoot) = v₀.1 := Fin.ext (by simp [v])
        have hnot : (⟨v.1 - 2, by omega⟩ : Fin β.numNonRoot) ∉ S := by rw [hsub']; exact v₀.2
        simp only [ιR, glueRightEmb, Function.Embedding.coeFn_mk, dite_eq_right h1,
          dite_eq_right h2, dite_eq_right hnot]
        have heq_sub : (⟨⟨v.1 - 2, by omega⟩, hnot⟩ : { x : Fin β.numNonRoot // x ∉ S }) = v₀ :=
          Subtype.ext hsub'
        rw [heq_sub, Equiv.apply_symm_apply]; dsimp only [r]; omega
      refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, ?_, hιv⟩))
      refine mem_isolatedSetCav.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp [v] at this,
        fun h ↦ by have := congrArg Fin.val h; simp [v] at this, fun e he hmem ↦ ?_⟩
      have he' : e.map ιR ∈ G.allEdges := by
        rw [hall]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ he))
      have hmem' : w ∈ e.map ιR := Sym2.mem_map.mpr ⟨v, hmem, hιv⟩
      rcases hwall (e.map ιR) he' hmem' with hd | hc
      · left
        induction e using Sym2.ind with | _ x y =>
        simp only [Sym2.mk_isDiag_iff] at hd ⊢
        exact ιR.injective hd
      · right
        rw [hall, Multiset.count_add] at hc
        have h0_L : Multiset.count (e.map ιR) (α.allEdges.map (Sym2.map ιL)) = 0 := by
          rw [Multiset.count_eq_zero]
          intro hm
          obtain ⟨e', _, he'eq⟩ := Multiset.mem_map.mp hm
          have hw_in : w ∈ e'.map ιL := he'eq.symm ▸ hmem'
          obtain ⟨z, _, hz⟩ := Sym2.mem_map.mp hw_in
          have hval := congrArg Fin.val hz
          simp only [ιL, glueLeftEmb, Function.Embedding.coeFn_mk] at hval
          split_ifs at hval <;> (have := z.isLt; simp at hval; omega)
        rw [h0_L, zero_add,
          Multiset.count_map_eq_count' _ _ (Sym2.map.injective ιR.injective)] at hc
        exact hc
  have hcard_le : G.isolatedSetCav.card ≤
      α.isolatedSetCav.card + β.isolatedSetCav.card + S.card := by
    calc G.isolatedSetCav.card
        ≤ (A_img ∪ B_img ∪ M_img).card := Finset.card_le_card hsub
      _ ≤ (A_img ∪ B_img).card + M_img.card := Finset.card_union_le _ _
      _ ≤ A_img.card + B_img.card + M_img.card := by linarith [Finset.card_union_le A_img B_img]
      _ ≤ α.isolatedSetCav.card + β.isolatedSetCav.card + S.card := by
          have hA : A_img.card ≤ α.isolatedSetCav.card := Finset.card_image_le
          have hB : B_img.card ≤ β.isolatedSetCav.card := Finset.card_image_le
          have hM : M_img.card ≤ S.card :=
            Finset.card_image_le.trans (by rw [Finset.card_attach])
          omega
  have hS_le : S.card ≤ β.numNonRoot :=
    (Finset.card_le_univ S).trans (by rw [Fintype.card_fin])
  change ((α.numNonRoot + (β.numNonRoot - S.card) : ℕ) : ℤ) -
      (((α.edges1.map (Sym2.map ιL) + β.edges1.map (Sym2.map ιR)).card +
        2 * (α.edges2.map (Sym2.map ιL) + β.edges2.map (Sym2.map ιR)).card : ℕ) : ℤ) +
      (G.isolatedSetCav.card : ℤ) ≤ _
  simp only [Multiset.card_add, Multiset.card_map]
  omega

theorem glue_not_rootEdge (α β : CavityDiagram) (S : Finset (Fin β.numNonRoot))
    (σ : S ↪ Fin α.numNonRoot) (hα : s(0, 1) ∉ α.allEdges) (hβ : s(0, 1) ∉ β.allEdges) :
    s(0, 1) ∉ (glue α β S σ).allEdges := by
  let ιL := glueLeftEmb α.numNonRoot β.numNonRoot S.card
  let ιR := glueRightEmb S σ
  intro hm
  dsimp only [allEdges, glue] at hm
  have hall : α.edges1.map (Sym2.map ιL) + β.edges1.map (Sym2.map ιR) +
        (α.edges2.map (Sym2.map ιL) + β.edges2.map (Sym2.map ιR)) =
      α.allEdges.map (Sym2.map ιL) + β.allEdges.map (Sym2.map ιR) := by
    simp only [allEdges, Multiset.map_add]; abel
  rw [hall] at hm
  rcases Multiset.mem_add.mp hm with h1 | h2
  · obtain ⟨e, he, heq⟩ := Multiset.mem_map.mp h1
    have he_eq : e = s(0, 1) := by
      apply Sym2.map.injective ιL.injective
      rw [heq, Sym2.map_mk]; simp [ιL, glueLeftEmb]; rfl
    exact hα (he_eq ▸ he)
  · obtain ⟨e, he, heq⟩ := Multiset.mem_map.mp h2
    have he_eq : e = s(0, 1) := by
      apply Sym2.map.injective ιR.injective
      rw [heq, Sym2.map_mk]; simp [ιR, glueRightEmb]; rfl
    exact hβ (he_eq ▸ he)

end CavityDiagram

end Papers.arxiv_2404_07881
