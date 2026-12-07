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

public import Papers.arxiv_2404_07881.CavityBPAMPBase
public import Papers.arxiv_2404_07881.GeneralStateEvolution

/-!
# Cavity Submatrix Bridge and Tree Evaluation

Provides the cavity submatrix $A^{(-j)}$ (`submatrixDel`), isomorphism invariance of
`CavityDiagram.ofVectorDiagram`, exact cavity tree evaluations (`evalCavityRootedTree`,
`cavityTreeEval`), and the lifting theorem `cavityDiagramEqInf_of_vectorDiagramEqInf` accounting
for the $O(n^{-2})$ shift between $m^{-1}$ and $(m + 1)^{-1}$ on 2-labeled edges.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_07881

/-- The $m \times m$ principal submatrix $A^{(-j)}$ of an $(m + 1) \times (m + 1)$ matrix $A$
obtained by deleting row and column $j$. -/
@[expose] def submatrixDel {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (j : Fin (m + 1)) : Matrix (Fin m) (Fin m) ℝ :=
  fun u v ↦ A (j.succAbove u) (j.succAbove v)

private theorem fin_val_one_of_add_two (k : ℕ) : (1 : Fin (k + 2)).1 = 1 := by
  simp

private theorem submatrixDel_symm {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : ∀ u v, A u v = A v u) (j : Fin (m + 1)) (u v : Fin m) :
    submatrixDel A j u v = submatrixDel A j v u :=
  hA _ _

private noncomputable def evalMixed (α : VectorDiagram)
    (Eold Enew : Multiset (Sym2 (Fin (α.numNonRoot + 1))))
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (j : Fin (m + 1)) (r : Fin m) : ℝ :=
  ∑ g ∈ Finset.univ.filter (fun g : Fin (α.numNonRoot + 1) ↪ Fin m ↦ g 0 = r),
    (α.edges1.map fun e ↦ sym2Entry (submatrixDel A j) (e.map g)).prod *
    ((Eold.map fun e ↦ sym2Entry (submatrixDel A j) (e.map g) ^ 2 - (m : ℝ)⁻¹).prod *
     (Enew.map fun e ↦
        sym2Entry (submatrixDel A j) (e.map g) ^ 2 - ((m + 1 : ℕ) : ℝ)⁻¹).prod)

private theorem evalMixed_all_old (α : VectorDiagram) {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (j : Fin (m + 1)) (r : Fin m) :
    evalMixed α α.edges2 0 A j r = α.evalVector (submatrixDel A j) r := by
  simp [evalMixed, VectorDiagram.evalVector_eq]

private theorem evalCavity_ofVectorDiagram_eq (α : VectorDiagram) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (CavityDiagram.ofVectorDiagram α).evalCavity A i j =
      ∑ f ∈ Finset.univ.filter (fun f : Fin (α.numNonRoot + 2) ↪ Fin n ↦ f 0 = i ∧ f 1 = j),
        ((α.edges1.map (Sym2.map fun v ↦
          if v.1 = 0 then (0 : Fin (α.numNonRoot + 2)) else ⟨v.1 + 1, by omega⟩)).map
            fun e ↦ sym2Entry A (e.map f)).prod *
        ((α.edges2.map (Sym2.map fun v ↦
          if v.1 = 0 then (0 : Fin (α.numNonRoot + 2)) else ⟨v.1 + 1, by omega⟩)).map
            fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod := rfl

private theorem evalCavity_ofVectorDiagram_eq_evalMixed_zero (α : VectorDiagram) {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (j : Fin (m + 1)) (r : Fin m) :
    (CavityDiagram.ofVectorDiagram α).evalCavity A (j.succAbove r) j =
      evalMixed α 0 α.edges2 A j r := by
  classical
  let lift : Fin (α.numNonRoot + 1) → Fin (α.numNonRoot + 2) :=
    fun v ↦ if v.1 = 0 then 0 else ⟨v.1 + 1, by omega⟩
  have hlift_val : ∀ v : Fin (α.numNonRoot + 1),
      (lift v).1 = if v.1 = 0 then 0 else v.1 + 1 := fun v ↦ by
    dsimp only [lift]; split_ifs <;> rfl
  let toCavFun (g : Fin (α.numNonRoot + 1) ↪ Fin m) (w : Fin (α.numNonRoot + 2)) : Fin (m + 1) :=
    if h0 : w.1 = 0 then j.succAbove (g 0)
    else if h1 : w.1 = 1 then j
    else j.succAbove (g ⟨w.1 - 1, by omega⟩)
  let toCav (g : Fin (α.numNonRoot + 1) ↪ Fin m) : Fin (α.numNonRoot + 2) ↪ Fin (m + 1) :=
    ⟨toCavFun g, by
      intro x y hxy
      dsimp only [toCavFun] at hxy
      split_ifs at hxy with hx0 hy0 hy1 hx1 hy0' hy1' hx1' hy0''
      · exact Fin.ext (by omega)
      · exact absurd hxy (j.succAbove_ne _)
      · have hgx := g.injective (j.succAbove_right_injective hxy)
        have hv := congrArg Fin.val hgx; simp at hv; omega
      · exact absurd hxy.symm (j.succAbove_ne _)
      · exact Fin.ext (by omega)
      · exact absurd hxy.symm (j.succAbove_ne _)
      · have hgx := g.injective (j.succAbove_right_injective hxy)
        have hv := congrArg Fin.val hgx; simp at hv; omega
      · exact absurd hxy (j.succAbove_ne _)
      · have hgx := g.injective (j.succAbove_right_injective hxy)
        have hv := congrArg Fin.val hgx; dsimp only at hv; exact Fin.ext (by omega)⟩
  have htoCav_lift : ∀ (g : Fin (α.numNonRoot + 1) ↪ Fin m) (v : Fin (α.numNonRoot + 1)),
      toCav g (lift v) = j.succAbove (g v) := by
    intro g v
    change toCavFun g (lift v) = j.succAbove (g v)
    by_cases hv : v.1 = 0
    · have hv0 : v = 0 := Fin.ext hv
      subst hv0; simp [toCavFun, lift]
    · have h1 : (lift v).1 ≠ 0 := by rw [hlift_val, ite_eq_right hv]; omega
      have h2 : (lift v).1 ≠ 1 := by rw [hlift_val, ite_eq_right hv]; omega
      dsimp only [toCavFun]
      rw [dite_eq_right h1, dite_eq_right h2]
      congr 2; ext; dsimp only; rw [hlift_val, ite_eq_right hv]; omega
  rw [evalCavity_ofVectorDiagram_eq]
  dsimp only [evalMixed]
  symm
  refine Finset.sum_bij (fun g _ ↦ toCav g) ?_ ?_ ?_ ?_
  · intro g hg
    have hg0 : g 0 = r := (Finset.mem_filter.mp hg).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp [toCav, toCavFun, hg0]
    · have h10 : (1 : Fin (α.numNonRoot + 2)).1 ≠ 0 := by
        rw [fin_val_one_of_add_two]; omega
      have h11 : (1 : Fin (α.numNonRoot + 2)).1 = 1 := fin_val_one_of_add_two _
      change toCavFun g 1 = j
      dsimp only [toCavFun]
      rw [dite_eq_right h10, dite_eq_left h11]
  · intro g₁ _ g₂ _ hEq
    ext v
    have hv := congrFun (congrArg DFunLike.coe hEq) (lift v)
    rw [htoCav_lift, htoCav_lift] at hv
    exact congrArg Fin.val (j.succAbove_right_injective hv)
  · intro f hf
    obtain ⟨_, hf0, hf1⟩ := Finset.mem_filter.mp hf
    have hne_j : ∀ v : Fin (α.numNonRoot + 1), f (lift v) ≠ j := by
      intro v hEq
      have h1 := f.injective (hEq.trans hf1.symm)
      have hv := congrArg Fin.val h1
      rw [hlift_val, fin_val_one_of_add_two] at hv
      split_ifs at hv; omega
    have hex_g : ∀ v : Fin (α.numNonRoot + 1), ∃ u : Fin m, j.succAbove u = f (lift v) :=
      fun v ↦ Fin.exists_succAbove_eq (hne_j v)
    choose gFun hsucc_g using hex_g
    let g : Fin (α.numNonRoot + 1) ↪ Fin m :=
      ⟨gFun, fun u v huv ↦ by
        have h1 : f (lift u) = f (lift v) := by rw [← hsucc_g u, ← hsucc_g v, huv]
        have h2 := f.injective h1
        have hv := congrArg Fin.val h2
        rw [hlift_val, hlift_val] at hv
        split_ifs at hv <;> exact Fin.ext (by omega)⟩
    refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · apply j.succAbove_right_injective
      change j.succAbove (gFun 0) = j.succAbove r
      rw [hsucc_g 0]; simpa [lift] using hf0
    · ext w
      change (toCavFun g w).1 = (f w).1
      by_cases hw0 : w.1 = 0
      · have hw : w = 0 := Fin.ext hw0
        subst hw
        have h0 : toCavFun g 0 = j.succAbove (g 0) := by simp [toCavFun]
        rw [h0]; change (j.succAbove (gFun 0)).1 = (f 0).1
        rw [hsucc_g 0]; simp [lift]
      · by_cases hw1 : w.1 = 1
        · have hw : w = 1 := Fin.ext (hw1.trans (fin_val_one_of_add_two _).symm)
          subst hw
          dsimp only [toCavFun]
          rw [dite_eq_right hw0, dite_eq_left hw1, hf1]
        · dsimp only [toCavFun]
          rw [dite_eq_right hw0, dite_eq_right hw1]
          let v : Fin (α.numNonRoot + 1) := ⟨w.1 - 1, by omega⟩
          change (j.succAbove (gFun v)).1 = (f w).1
          rw [hsucc_g v]
          have hlv : lift v = w := by
            ext; rw [hlift_val, ite_eq_right (by dsimp only [v]; omega)]; dsimp only [v]; omega
          rw [hlv]
  · intro g _
    simp only [Multiset.map_zero, Multiset.prod_zero, one_mul]
    congr 1
    · rw [Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun e _ ↦ ?_)
      induction e using Sym2.ind with | _ u v =>
      dsimp only [Function.comp_def]
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.map_mk, htoCav_lift, htoCav_lift]
      rfl
    · rw [Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun e _ ↦ ?_)
      induction e using Sym2.ind with | _ u v =>
      dsimp only [Function.comp_def]
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.map_mk, htoCav_lift, htoCav_lift]
      rfl

/-- Exact cavity-submatrix identity for diagrams without 2-labeled edges (in particular all trees):
evaluating `CavityDiagram.ofVectorDiagram α` on $A$ at $(j.\mathrm{succAbove}\, r, j)$ equals
evaluating $\alpha$ on the cavity submatrix $A^{(-j)}$ at $r$. -/
theorem evalCavity_ofVectorDiagram_eq_evalVector_submatrixDel (α : VectorDiagram)
    (h2 : α.edges2 = 0) {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (j : Fin (m + 1)) (r : Fin m) :
    (CavityDiagram.ofVectorDiagram α).evalCavity A (j.succAbove r) j =
      α.evalVector (submatrixDel A j) r := by
  rw [evalCavity_ofVectorDiagram_eq_evalMixed_zero, ← evalMixed_all_old, h2]

theorem evalCavity_ofVectorDiagram_of_iso {α β : VectorDiagram}
    (e : VectorDiagram.Iso α β) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (_hij : i ≠ j) :
    (CavityDiagram.ofVectorDiagram α).evalCavity A i j =
      (CavityDiagram.ofVectorDiagram β).evalCavity A i j := by
  classical
  let liftA : Fin (α.numNonRoot + 1) → Fin (α.numNonRoot + 2) :=
    fun v ↦ if v.1 = 0 then 0 else ⟨v.1 + 1, by omega⟩
  let liftB : Fin (β.numNonRoot + 1) → Fin (β.numNonRoot + 2) :=
    fun v ↦ if v.1 = 0 then 0 else ⟨v.1 + 1, by omega⟩
  have hne0_fwd : ∀ v : Fin (α.numNonRoot + 1), v.1 ≠ 0 → (e.toEquiv v).1 ≠ 0 := by
    intro v hv h0
    have hv0 : e.toEquiv v = 0 := Fin.ext h0
    have := e.toEquiv.injective (hv0.trans e.map_root.symm)
    exact hv (congrArg Fin.val this)
  have hne0_inv : ∀ v : Fin (β.numNonRoot + 1), v.1 ≠ 0 → (e.toEquiv.symm v).1 ≠ 0 := by
    intro v hv h0
    have hv0 : e.toEquiv.symm v = 0 := Fin.ext h0
    have h0sym : e.toEquiv.symm 0 = 0 := e.toEquiv.symm_apply_eq.mpr e.map_root.symm
    have := e.toEquiv.symm.injective (hv0.trans h0sym.symm)
    exact hv (congrArg Fin.val this)
  let fwd (w : Fin (α.numNonRoot + 2)) : Fin (β.numNonRoot + 2) :=
    if h0 : w.1 = 0 then 0
    else if h1 : w.1 = 1 then 1
    else ⟨(e.toEquiv ⟨w.1 - 1, by omega⟩).1 + 1, by omega⟩
  let inv (w : Fin (β.numNonRoot + 2)) : Fin (α.numNonRoot + 2) :=
    if h0 : w.1 = 0 then 0
    else if h1 : w.1 = 1 then 1
    else ⟨(e.toEquiv.symm ⟨w.1 - 1, by omega⟩).1 + 1, by omega⟩
  have hleft : Function.LeftInverse inv fwd := by
    intro w
    by_cases hw0 : w.1 = 0
    · have hw : w = 0 := Fin.ext hw0
      subst hw; simp [fwd, inv]
    · by_cases hw1 : w.1 = 1
      · ext
        have h10 : (1 : Fin (β.numNonRoot + 2)).1 ≠ 0 := by
          rw [fin_val_one_of_add_two]; omega
        have h11 : (1 : Fin (β.numNonRoot + 2)).1 = 1 := fin_val_one_of_add_two _
        dsimp only [fwd]; rw [dite_eq_right hw0, dite_eq_left hw1]
        dsimp only [inv]; rw [dite_eq_right h10, dite_eq_left h11, fin_val_one_of_add_two]; omega
      · ext
        have hv_ne : (⟨w.1 - 1, by omega⟩ : Fin (α.numNonRoot + 1)).1 ≠ 0 := by dsimp only; omega
        have he_ne := hne0_fwd _ hv_ne
        dsimp only [fwd]; rw [dite_eq_right hw0, dite_eq_right hw1]
        have hf0 : (⟨(e.toEquiv ⟨w.1 - 1, by omega⟩).1 + 1, by omega⟩ :
            Fin (β.numNonRoot + 2)).1 ≠ 0 := by dsimp only; omega
        have hf1 : (⟨(e.toEquiv ⟨w.1 - 1, by omega⟩).1 + 1, by omega⟩ :
            Fin (β.numNonRoot + 2)).1 ≠ 1 := by dsimp only; omega
        dsimp only [inv]; rw [dite_eq_right hf0, dite_eq_right hf1]
        dsimp only
        have hsub : (⟨(e.toEquiv ⟨w.1 - 1, by omega⟩).1 + 1 - 1, by omega⟩ :
            Fin (β.numNonRoot + 1)) = e.toEquiv ⟨w.1 - 1, by omega⟩ := by
          ext; dsimp only; omega
        rw [hsub, Equiv.symm_apply_apply]; dsimp only; omega
  have hright : Function.RightInverse inv fwd := by
    intro w
    by_cases hw0 : w.1 = 0
    · have hw : w = 0 := Fin.ext hw0
      subst hw; simp [fwd, inv]
    · by_cases hw1 : w.1 = 1
      · ext
        have h10 : (1 : Fin (α.numNonRoot + 2)).1 ≠ 0 := by
          rw [fin_val_one_of_add_two]; omega
        have h11 : (1 : Fin (α.numNonRoot + 2)).1 = 1 := fin_val_one_of_add_two _
        dsimp only [inv]; rw [dite_eq_right hw0, dite_eq_left hw1]
        dsimp only [fwd]; rw [dite_eq_right h10, dite_eq_left h11, fin_val_one_of_add_two]; omega
      · ext
        have hv_ne : (⟨w.1 - 1, by omega⟩ : Fin (β.numNonRoot + 1)).1 ≠ 0 := by dsimp only; omega
        have he_ne := hne0_inv _ hv_ne
        dsimp only [inv]; rw [dite_eq_right hw0, dite_eq_right hw1]
        have hf0 : (⟨(e.toEquiv.symm ⟨w.1 - 1, by omega⟩).1 + 1, by omega⟩ :
            Fin (α.numNonRoot + 2)).1 ≠ 0 := by dsimp only; omega
        have hf1 : (⟨(e.toEquiv.symm ⟨w.1 - 1, by omega⟩).1 + 1, by omega⟩ :
            Fin (α.numNonRoot + 2)).1 ≠ 1 := by dsimp only; omega
        dsimp only [fwd]; rw [dite_eq_right hf0, dite_eq_right hf1]
        dsimp only
        have hsub : (⟨(e.toEquiv.symm ⟨w.1 - 1, by omega⟩).1 + 1 - 1, by omega⟩ :
            Fin (α.numNonRoot + 1)) = e.toEquiv.symm ⟨w.1 - 1, by omega⟩ := by
          ext; dsimp only; omega
        rw [hsub, Equiv.apply_symm_apply]; dsimp only; omega
  let eCav : Fin (α.numNonRoot + 2) ≃ Fin (β.numNonRoot + 2) := ⟨fwd, inv, hleft, hright⟩
  have hlift_comm : ∀ v : Fin (α.numNonRoot + 1), eCav (liftA v) = liftB (e.toEquiv v) := by
    intro v
    by_cases hv : v.1 = 0
    · have hv0 : v = 0 := Fin.ext hv
      subst hv0; ext; simp [eCav, fwd, liftA, liftB, e.map_root]
    · have he_ne := hne0_fwd v hv
      have h1 : (liftA v).1 ≠ 0 := by dsimp only [liftA]; rw [ite_eq_right hv]; dsimp only; omega
      have h2 : (liftA v).1 ≠ 1 := by dsimp only [liftA]; rw [ite_eq_right hv]; dsimp only; omega
      ext
      change (fwd (liftA v)).1 = (liftB (e.toEquiv v)).1
      dsimp only [fwd, liftB]
      rw [dite_eq_right h1, dite_eq_right h2, ite_eq_right he_ne]
      dsimp only
      have hsub : (⟨(liftA v).1 - 1, by omega⟩ : Fin (α.numNonRoot + 1)) = v := by
        ext; dsimp only [liftA]; rw [ite_eq_right hv]; dsimp only; omega
      rw [hsub]
  have h0 : eCav 0 = 0 := by simp [eCav, fwd]
  have h1 : eCav 1 = 1 := by
    ext
    change (fwd 1).1 = (1 : Fin (β.numNonRoot + 2)).1
    dsimp only [fwd]
    have h10 : (1 : Fin (α.numNonRoot + 2)).1 ≠ 0 := by rw [fin_val_one_of_add_two]; omega
    have h11 : (1 : Fin (α.numNonRoot + 2)).1 = 1 := fin_val_one_of_add_two _
    rw [dite_eq_right h10, dite_eq_left h11]
  have he1 : (α.edges1.map (Sym2.map liftA)).map (Sym2.map eCav) =
      β.edges1.map (Sym2.map liftB) := by
    rw [Multiset.map_map, ← e.map_edges1, Multiset.map_map]
    refine Multiset.map_congr rfl fun ed _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [Sym2.map_map, Sym2.map_map]
    exact Sym2.map_congr fun v _ ↦ hlift_comm v
  have he2 : (α.edges2.map (Sym2.map liftA)).map (Sym2.map eCav) =
      β.edges2.map (Sym2.map liftB) := by
    rw [Multiset.map_map, ← e.map_edges2, Multiset.map_map]
    refine Multiset.map_congr rfl fun ed _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [Sym2.map_map, Sym2.map_map]
    exact Sym2.map_congr fun v _ ↦ hlift_comm v
  rw [evalCavity_ofVectorDiagram_eq, evalCavity_ofVectorDiagram_eq]
  refine Finset.sum_bij (fun f _ ↦ eCav.symm.toEmbedding.trans f) ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨_, hf0, hf1⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      rw [show eCav.symm 0 = 0 by exact eCav.symm_apply_eq.mpr h0.symm, hf0]
    · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      rw [show eCav.symm 1 = 1 by exact eCav.symm_apply_eq.mpr h1.symm, hf1]
  · intro f₁ _ f₂ _ hEq
    ext w
    have := congrFun (congrArg DFunLike.coe hEq) (eCav w)
    simpa only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
      using congrArg Fin.val this
  · intro g hg
    obtain ⟨_, hg0, hg1⟩ := Finset.mem_filter.mp hg
    refine ⟨eCav.toEmbedding.trans g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, h0, hg0]
    · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, h1, hg1]
    · ext w; simp
  · intro f _
    congr 1
    · change ((α.edges1.map (Sym2.map liftA)).map (fun ed ↦ sym2Entry A (ed.map f))).prod =
        ((β.edges1.map (Sym2.map liftB)).map
          (fun ed ↦ sym2Entry A (ed.map (eCav.symm.toEmbedding.trans f)))).prod
      rw [← he1, Multiset.map_map, Multiset.map_map, Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun ed _ ↦ ?_)
      dsimp only [Function.comp_def]
      rw [Sym2.map_map, Sym2.map_map, Sym2.map_map]
      congr 1
      exact Sym2.map_congr fun v _ ↦ by simp
    · change ((α.edges2.map (Sym2.map liftA)).map
          (fun ed ↦ sym2Entry A (ed.map f) ^ 2 - (n : ℝ)⁻¹)).prod =
        ((β.edges2.map (Sym2.map liftB)).map
          (fun ed ↦ sym2Entry A (ed.map (eCav.symm.toEmbedding.trans f)) ^ 2 - (n : ℝ)⁻¹)).prod
      rw [← he2, Multiset.map_map, Multiset.map_map, Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun ed _ ↦ ?_)
      dsimp only [Function.comp_def]
      rw [Sym2.map_map, Sym2.map_map, Sym2.map_map]
      congr 3
      exact Sym2.map_congr fun v _ ↦ by simp

/-- Cavity evaluation of a rooted tree isomorphism class `τ : RootedTree`: $Z_{\tau, i \to j}(A)$
with nothing attached to $j$, and $0$ when $i = j$. -/
@[expose] noncomputable def evalCavityRootedTree (τ : RootedTree) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  if hij : i = j then 0
  else Quotient.liftOn τ.1 (fun α ↦ (CavityDiagram.ofVectorDiagram α).evalCavity A i j)
    (fun _ _ h ↦ evalCavity_ofVectorDiagram_of_iso (Classical.choice h) A hij)

theorem evalCavityRootedTree_eq (τ : RootedTree) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    evalCavityRootedTree τ A i j =
      if hij : i = j then 0
      else Quotient.liftOn τ.1 (fun α ↦ (CavityDiagram.ofVectorDiagram α).evalCavity A i j)
        (fun _ _ h ↦ evalCavity_ofVectorDiagram_of_iso (Classical.choice h) A hij) := rfl

theorem evalCavityRootedTree_mk (a : VectorDiagram) (ha : a.IsTree) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) :
    evalCavityRootedTree ⟨FourierDiagram.mk a, ha⟩ A i j =
      (CavityDiagram.ofVectorDiagram a).evalCavity A i j := by
  rw [evalCavityRootedTree_eq, dite_eq_right hij]
  dsimp only
  rw [FourierDiagram.mk_eq]
  exact Quotient.liftOn_mk _ _ a

/-- Exact cavity tree evaluation of an asymptotic state $X \in \Omega$:
$\sum_\tau c_\tau(X)\, Z_{\tau, i \to j}(A)$ for $i \ne j$ (and $0$ for $i = j$). -/
@[expose] noncomputable def cavityTreeEval (X : OmegaSpace) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  (omegaExpand X).sum fun τ c ↦ c * evalCavityRootedTree τ A i j

theorem cavityTreeEval_eq (X : OmegaSpace) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    cavityTreeEval X n A i j =
      (omegaExpand X).sum fun τ c ↦ c * evalCavityRootedTree τ A i j := rfl

theorem cavityTreeEval_self (X : OmegaSpace) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    cavityTreeEval X n A i i = 0 := by
  classical
  simp [cavityTreeEval, evalCavityRootedTree, Finsupp.sum]

theorem cavityTreeEval_eq_treeEval_submatrixDel (X : OmegaSpace) {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (j : Fin (m + 1)) (r : Fin m) :
    cavityTreeEval X (m + 1) A (j.succAbove r) j = treeEval X m (submatrixDel A j) r := by
  classical
  simp only [cavityTreeEval_eq, treeEval_eq]
  rw [Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  congr 1
  obtain ⟨a, ha⟩ := Quotient.exists_rep τ.1
  change FourierDiagram.mk a = τ.1 at ha
  have ha_tree : a.IsTree := by have h := τ.2; rwa [← ha] at h
  have hτ : τ = ⟨FourierDiagram.mk a, ha_tree⟩ := Subtype.ext ha.symm
  have hne : j.succAbove r ≠ j := j.succAbove_ne r
  conv_lhs => rw [hτ, evalCavityRootedTree_mk a ha_tree A hne]
  rw [evalCavity_ofVectorDiagram_eq_evalVector_submatrixDel a ha_tree.1.1, ← ha]
  rfl

private theorem coeffDecayHalf_shift_sub_one {a : ℕ → ℝ} {d : ℕ} (ha : CoeffDecayHalf a d) :
    CoeffDecayHalf (fun n ↦ a (n - 1)) d := by
  obtain ⟨C, hC_nn, hC⟩ := ha
  refine ⟨max |a 0| (C * (2 : ℝ) ^ ((d : ℝ) / 2)), le_trans (abs_nonneg _) (le_max_left _ _),
    fun n hn ↦ ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.sub_self, Nat.cast_one, Real.one_rpow, mul_one]
    exact le_max_left _ _
  · have hn2 : 2 ≤ n := by omega
    have hsub1 : 1 ≤ n - 1 := by omega
    have hstep := hC (n - 1) hsub1
    have hpos2 : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    have hge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2 * (n - 1) by omega)
      linarith
    have hrpow_le : ((n - 1 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) ≤ ((n : ℝ) / 2) ^ (-(d : ℝ) / 2) := by
      have hneg : -(d : ℝ) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      exact Real.rpow_le_rpow_of_nonpos hpos2 hge hneg
    have hdiv_eq : ((n : ℝ) / 2) ^ (-(d : ℝ) / 2) =
        (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) ^ (-(d : ℝ) / 2) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      ring_nf
    calc |a (n - 1)| ≤ C * ((n - 1 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) := hstep
      _ ≤ C * ((n : ℝ) / 2) ^ (-(d : ℝ) / 2) := mul_le_mul_of_nonneg_left hrpow_le hC_nn
      _ = (C * (2 : ℝ) ^ ((d : ℝ) / 2)) * (n : ℝ) ^ (-(d : ℝ) / 2) := by rw [hdiv_eq]; ring
      _ ≤ max |a 0| (C * (2 : ℝ) ^ ((d : ℝ) / 2)) * (n : ℝ) ^ (-(d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)

private theorem coeffDecayHalf_inv_diff_descFactorial (k q : ℕ) (hq : q ≤ 2) :
    CoeffDecayHalf (fun n ↦ if n ≤ 1 then 0 else
        (((n : ℝ)⁻¹ - ((n - 1 : ℕ) : ℝ)⁻¹) * (((n - 1) - (k + 1)).descFactorial q : ℝ)))
      (4 - 2 * q) := by
  refine ⟨2, by norm_num, fun n hn ↦ ?_⟩
  by_cases hn1 : n ≤ 1
  · dsimp only; rw [ite_eq_left hn1, abs_zero]; positivity
  · simp only [ite_eq_right hn1]
    have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hdiff : |(n : ℝ)⁻¹ - ((n - 1 : ℕ) : ℝ)⁻¹| ≤ 2 * (n : ℝ) ^ (-2 : ℝ) := by
      have heq : (n : ℝ)⁻¹ - ((n - 1 : ℕ) : ℝ)⁻¹ = -(((n : ℝ) * ((n - 1 : ℕ) : ℝ))⁻¹) := by
        field_simp [hn_pos.ne', hnm1_pos.ne']
        rw [hnm1_cast]; ring
      rw [heq, abs_neg, abs_of_pos (inv_pos.mpr (mul_pos hn_pos hnm1_pos))]
      have hge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [hnm1_cast]; have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have hmul : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hge hn_pos.le
        linarith
      have hinv := inv_anti₀ (by positivity) hmul
      calc ((n : ℝ) * ((n - 1 : ℕ) : ℝ))⁻¹ ≤ ((n : ℝ) ^ 2 / 2)⁻¹ := hinv
        _ = 2 * (n : ℝ) ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hn_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
            field_simp [hn_pos.ne']
    have hdesc : |(((n - 1) - (k + 1)).descFactorial q : ℝ)| ≤ (n : ℝ) ^ (q : ℝ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg _), Real.rpow_natCast]
      have hle : ((n - 1) - (k + 1)).descFactorial q ≤ n ^ q :=
        le_trans (Nat.descFactorial_le_pow _ _) (Nat.pow_le_pow_left (by omega) q)
      exact_mod_cast hle
    rw [abs_mul]
    calc |(n : ℝ)⁻¹ - ((n - 1 : ℕ) : ℝ)⁻¹| * |(((n - 1) - (k + 1)).descFactorial q : ℝ)|
        ≤ (2 * (n : ℝ) ^ (-2 : ℝ)) * (n : ℝ) ^ (q : ℝ) :=
          mul_le_mul hdiff hdesc (abs_nonneg _) (by positivity)
      _ = 2 * ((n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (q : ℝ)) := by ring
      _ = 2 * (n : ℝ) ^ (-((4 - 2 * q : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_add hn_pos]
          congr 2
          rw [Nat.cast_sub (by omega : 2 * q ≤ 4)]
          push_cast; ring

private theorem sum_embedding_extend_card {α β : ℕ} (emb : Fin α ↪ Fin β) {m : ℕ}
    (g₀ : Fin α ↪ Fin m) (F : (Fin α ↪ Fin m) → ℝ) :
    ∑ g ∈ Finset.univ.filter (fun g : Fin β ↪ Fin m ↦ emb.trans g = g₀), F (emb.trans g) =
      ((m - α).descFactorial (β - α) : ℝ) * F g₀ := by
  classical
  have hconst : ∀ g ∈ Finset.univ.filter (fun g : Fin β ↪ Fin m ↦ emb.trans g = g₀),
      F (emb.trans g) = F g₀ := fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  norm_cast
  let R : Finset (Fin β) := Finset.univ.image emb
  let D : Finset (Fin β) := Finset.univ \ R
  let T : Finset (Fin m) := Finset.univ \ Finset.univ.image g₀
  have hR_card : R.card = α := by
    rw [Finset.card_image_of_injective _ emb.injective, Finset.card_fin]
  have hD_card : D.card = β - α := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hR_card]
  have hT_card : T.card = m - α := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
      Finset.card_image_of_injective _ g₀.injective, Finset.card_fin]
  have hbij : (Finset.univ.filter (fun g : Fin β ↪ Fin m ↦ emb.trans g = g₀)).card =
      Fintype.card (D ↪ T) := by
    refine Finset.card_bij
      (s := Finset.univ.filter (fun g : Fin β ↪ Fin m ↦ emb.trans g = g₀))
      (t := (Finset.univ : Finset (D ↪ T)))
      (fun g hg ↦ ⟨fun d ↦ ⟨g d.1, by
        have hcomp := (Finset.mem_filter.mp hg).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
        have hga : g (emb a) = g d.1 := by
          change (emb.trans g) a = g d.1; rw [hcomp, ha]
        have hdR : d.1 ∈ R := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, g.injective hga⟩
        exact (Finset.mem_sdiff.mp d.2).2 hdR⟩,
        fun d₁ d₂ hEq ↦ Subtype.ext (g.injective (congrArg Subtype.val hEq))⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro g₁ hg₁ g₂ hg₂ hEq
      have hc₁ := (Finset.mem_filter.mp hg₁).2
      have hc₂ := (Finset.mem_filter.mp hg₂).2
      ext x
      by_cases hx : x ∈ R
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        change ((emb.trans g₁) a).1 = ((emb.trans g₂) a).1
        rw [hc₁, hc₂]
      · have hxD : x ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
        have h := congrFun (congrArg DFunLike.coe hEq) ⟨x, hxD⟩
        exact congrArg (fun y : T ↦ y.1.1) h
    · intro h _
      let gFun (x : Fin β) : Fin m :=
        if hx : x ∈ R then g₀ (Classical.choose (Finset.mem_image.mp hx))
        else (h ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1
      have hg_emb : ∀ a : Fin α, gFun (emb a) = g₀ a := by
        intro a
        have ha : emb a ∈ R := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
        dsimp only [gFun]; rw [dite_eq_left ha]
        have hch := (Classical.choose_spec (Finset.mem_image.mp ha)).2
        rw [emb.injective hch]
      have hg_inj : Function.Injective gFun := by
        intro x y hxy
        dsimp only [gFun] at hxy
        split_ifs at hxy with hx hy hy'
        · have hx' := (Classical.choose_spec (Finset.mem_image.mp hx)).2
          have hy' := (Classical.choose_spec (Finset.mem_image.mp hy)).2
          rw [← hx', ← hy', g₀.injective hxy]
        · exfalso
          have hmemT := (h ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).2
          exact (Finset.mem_sdiff.mp hmemT).2
            (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hxy⟩)
        · exfalso
          have hmemT := (h ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).2
          exact (Finset.mem_sdiff.mp hmemT).2
            (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hxy.symm⟩)
        · exact congrArg Subtype.val (h.injective (Subtype.ext hxy))
      refine ⟨⟨gFun, hg_inj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · ext a; exact congrArg Fin.val (hg_emb a)
      · ext ⟨x, hx⟩
        have hxR : x ∉ R := (Finset.mem_sdiff.mp hx).2
        change (gFun x).1 = (h ⟨x, hx⟩).1.1
        dsimp only [gFun]; rw [dite_eq_right hxR]
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, hT_card, hD_card]

private theorem evalMixed_sub_evalCavity :
    ∀ (k : ℕ) (α : VectorDiagram) (Eold Enew : Multiset (Sym2 (Fin (α.numNonRoot + 1)))),
      α.edges2 = Eold + Enew → Eold.card = k →
      ∃ L : List ((ℕ → ℝ) × CavityDiagram),
        (∀ t ∈ L, ∃ d : ℕ, CoeffDecayHalf t.1 d ∧
          s(0, 1) ∉ t.2.allEdges ∧ t.2.combExponentCav ≤ α.combExponent + (d : ℤ)) ∧
        ∀ (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (j : Fin (m + 1)) (r : Fin m),
          evalMixed α Eold Enew A j r -
            (CavityDiagram.ofVectorDiagram α).evalCavity A (j.succAbove r) j =
            (L.map fun t ↦ t.1 (m + 1) * t.2.evalCavity A (j.succAbove r) j).sum
  | 0, α, Eold, Enew, hsplit, hcard => by
    have hE0 : Eold = 0 := Multiset.card_eq_zero.mp hcard
    subst hE0
    rw [zero_add] at hsplit; subst hsplit
    refine ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), fun m A j r ↦ ?_⟩
    rw [evalCavity_ofVectorDiagram_eq_evalMixed_zero, sub_self]
    simp
  | k + 1, α, Eold, Enew, hsplit, hcard => by
    classical
    have hne : Eold ≠ 0 := by intro h; simp [h] at hcard
    obtain ⟨e, he_mem⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨Eold', rfl⟩ := Multiset.exists_cons_of_mem he_mem
    have hcard' : Eold'.card = k := by simp at hcard; omega
    have hsplit1 : α.edges2 = Eold' + (e ::ₘ Enew) := by
      rw [hsplit, Multiset.cons_add, Multiset.add_cons]
    obtain ⟨L1, hL1_prop, hL1_eq⟩ :=
      evalMixed_sub_evalCavity k α Eold' (e ::ₘ Enew) hsplit1 hcard'
    let remEdges : Multiset (Sym2 (Fin (α.numNonRoot + 1))) := α.edges1 + (Eold' + Enew)
    have hall_split : α.allEdges = e ::ₘ remEdges := by
      dsimp only [VectorDiagram.allEdges_eq, remEdges]
      rw [hsplit, Multiset.cons_add, Multiset.add_cons]
    let keep : Finset (Fin (α.numNonRoot + 1)) :=
      Finset.univ.filter fun v ↦ v = 0 ∨ ∃ e' ∈ remEdges, v ∈ e'
    have h0_keep : (0 : Fin (α.numNonRoot + 1)) ∈ keep :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
    have hkeep_pos : 1 ≤ keep.card := Finset.card_pos.mpr ⟨0, h0_keep⟩
    let D : Finset (Fin (α.numNonRoot + 1)) := Finset.univ \ keep
    let q : ℕ := D.card
    let kβ : ℕ := keep.card - 1
    have hkeep_eq : keep.card = kβ + 1 := by omega
    have hkq : kβ + q = α.numNonRoot := by
      have hcard_sdiff := Finset.card_sdiff_of_subset (Finset.subset_univ keep)
      have hkeep_le : keep.card ≤ α.numNonRoot + 1 := by simpa using Finset.card_le_univ keep
      rw [Finset.card_fin] at hcard_sdiff
      dsimp only [q, D, kβ]; omega
    let iso : Fin (kβ + 1) ≃o keep := keep.orderIsoOfFin hkeep_eq
    let emb : Fin (kβ + 1) ↪ Fin (α.numNonRoot + 1) :=
      iso.toEmbedding.trans (Function.Embedding.subtype _)
    have hemb0 : emb 0 = 0 := by
      have hle : iso 0 ≤ iso (iso.symm ⟨0, h0_keep⟩) := iso.monotone (Fin.zero_le _)
      rw [iso.apply_symm_apply] at hle
      exact Fin.le_zero_iff.mp hle
    have hmem_keep_of_rem : ∀ e' ∈ remEdges, ∀ v ∈ e', v ∈ keep := fun e' he' v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨e', he', hv⟩⟩
    let pullV (v : Fin (α.numNonRoot + 1)) : Fin (kβ + 1) :=
      if hv : v ∈ keep then iso.symm ⟨v, hv⟩ else 0
    have hemb_pullV : ∀ v ∈ keep, emb (pullV v) = v := fun v hv ↦ by
      dsimp only [emb, pullV]
      rw [dite_eq_left hv]
      simp [iso]
    have hpullV_emb : ∀ u : Fin (kβ + 1), pullV (emb u) = u := fun u ↦ by
      have hu : emb u ∈ keep := by change (iso u : Fin (α.numNonRoot + 1)) ∈ keep; exact (iso u).2
      dsimp only [pullV]
      rw [dite_eq_left hu]
      exact iso.symm_apply_apply u
    let pullE : Sym2 (Fin (α.numNonRoot + 1)) → Sym2 (Fin (kβ + 1)) := Sym2.map pullV
    have hmap_pullE : ∀ e' ∈ remEdges, (pullE e').map emb = e' := fun e' he' ↦ by
      dsimp only [pullE]; rw [Sym2.map_map]
      have hid : ∀ v ∈ e', (emb ∘ pullV) v = v :=
        fun v hv ↦ hemb_pullV v (hmem_keep_of_rem e' he' v hv)
      simpa using Sym2.map_congr hid
    have hpullE_inj : ∀ e₁ ∈ remEdges, ∀ e₂ ∈ remEdges, pullE e₁ = pullE e₂ → e₁ = e₂ := by
      intro e₁ h₁ e₂ h₂ hEq
      rw [← hmap_pullE e₁ h₁, ← hmap_pullE e₂ h₂, hEq]
    let β : VectorDiagram :=
      { numNonRoot := kβ
        edges1 := α.edges1.map pullE
        edges2 := (Eold' + Enew).map pullE
        no_isolated_nonroot := by
          intro v hv
          have hmem : emb v ∈ keep := by
            change (iso v : Fin (α.numNonRoot + 1)) ∈ keep; exact (iso v).2
          have hne0 : emb v ≠ 0 := fun h ↦ hv (emb.injective (h.trans hemb0.symm))
          rcases (Finset.mem_filter.mp hmem).2 with h0 | ⟨e', he', hve'⟩
          · exact absurd h0 hne0
          · refine ⟨pullE e', ?_, Sym2.mem_map.mpr ⟨emb v, hve', hpullV_emb v⟩⟩
            dsimp only [remEdges] at he'
            rcases Multiset.mem_add.mp he' with h1 | h2
            · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h1))
            · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2)) }
    have hβ_all : β.allEdges = remEdges.map pullE :=
      (Multiset.map_add pullE α.edges1 (Eold' + Enew)).symm
    have hβ_split : β.edges2 = Eold'.map pullE + Enew.map pullE :=
      Multiset.map_add pullE Eold' Enew
    have hβ_card : (Eold'.map pullE).card = k := by rw [Multiset.card_map, hcard']
    obtain ⟨L2, hL2_prop, hL2_eq⟩ :=
      evalMixed_sub_evalCavity k β (Eold'.map pullE) (Enew.map pullE) hβ_split hβ_card
    have hq_le : q ≤ 2 ∧ β.combExponent ≤ α.combExponent + (4 - 2 * q : ℕ) := by
      induction e using Sym2.ind with | _ u₁ u₂ =>
      have hD_sub : D ⊆ ({u₁, u₂} : Finset (Fin (α.numNonRoot + 1))) := by
        intro v hv
        have hv_not := (Finset.mem_sdiff.mp hv).2
        have hv0 : v ≠ 0 := fun h ↦ hv_not (h ▸ h0_keep)
        obtain ⟨e', he', hve'⟩ := α.no_isolated_nonroot v hv0
        change e' ∈ α.allEdges at he'
        rw [hall_split] at he'
        rcases Multiset.mem_cons.mp he' with rfl | hrem
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Sym2.mem_iff.mp hve'
        · exact False.elim (hv_not
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨e', hrem, hve'⟩⟩))
      have hq2 : q ≤ 2 :=
        le_trans (Finset.card_le_card hD_sub) (le_trans (Finset.card_insert_le _ _) (by simp))
      have hiso_sub : β.isolatedSet.image emb ⊆
          α.isolatedSet ∪ (({u₁, u₂} : Finset _) \ D) := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        dsimp only [VectorDiagram.isolatedSet_eq] at hw
        obtain ⟨_, hw0, hwall⟩ := Finset.mem_filter.mp hw
        have hew0 : emb w ≠ 0 := fun h ↦ hw0 (emb.injective (h.trans hemb0.symm))
        have hew_notD : emb w ∉ D := fun h ↦ (Finset.mem_sdiff.mp h).2 (iso w).2
        by_cases hmemα : emb w ∈ α.isolatedSet
        · exact Finset.mem_union_left _ hmemα
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, hew_notD⟩)
          simp only [VectorDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and,
            not_and, not_forall, not_or, not_le] at hmemα
          obtain ⟨e', he', hwe', hndiag, hlt⟩ := hmemα hew0
          rw [hall_split] at he'
          rcases Multiset.mem_cons.mp he' with rfl | hrem
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            exact Sym2.mem_iff.mp hwe'
          · exfalso
            have hpe_mem : pullE e' ∈ β.allEdges := by
              rw [hβ_all]; exact Multiset.mem_map_of_mem _ hrem
            have hw_mem : w ∈ pullE e' := Sym2.mem_map.mpr ⟨emb w, hwe', hpullV_emb w⟩
            rcases hwall (pullE e') hpe_mem hw_mem with hdiag | hge2
            · apply hndiag
              rw [← hmap_pullE e' hrem]
              exact Sym2.IsDiag.map (f := emb) hdiag
            · have hcnt : β.allEdges.count (pullE e') = remEdges.count e' := by
                rw [hβ_all, Multiset.count_map]
                have hfil : Multiset.filter (fun a ↦ pullE e' = pullE a) remEdges =
                    Multiset.filter (fun a ↦ e' = a) remEdges := by
                  refine Multiset.filter_congr fun a ha ↦ ?_
                  exact ⟨fun h ↦ hpullE_inj e' hrem a ha h, fun h ↦ by rw [h]⟩
                rw [hfil, Multiset.count_eq_card_filter_eq]
              have hle_cnt : remEdges.count e' ≤ α.allEdges.count e' := by
                rw [hall_split, Multiset.count_cons]; omega
              omega
      have hiso_le : β.isolatedSet.card ≤ α.isolatedSet.card + (2 - q) := by
        have h1 : (β.isolatedSet.image emb).card = β.isolatedSet.card :=
          Finset.card_image_of_injective _ emb.injective
        have h2 := Finset.card_le_card hiso_sub
        have h3 := Finset.card_union_le α.isolatedSet (({u₁, u₂} : Finset _) \ D)
        have h4 : (({u₁, u₂} : Finset _) \ D).card ≤ 2 - q := by
          rw [Finset.card_sdiff_of_subset hD_sub]
          have : ({u₁, u₂} : Finset (Fin (α.numNonRoot + 1))).card ≤ 2 :=
            le_trans (Finset.card_insert_le _ _) (by simp)
          dsimp only [q]; omega
        omega
      refine ⟨hq2, ?_⟩
      dsimp only [VectorDiagram.combExponent_eq, VectorDiagram.edgeWeight_eq]
      have hβ1 : β.edges1.card = α.edges1.card := Multiset.card_map _ _
      have hβ2 : β.edges2.card = (Eold' + Enew).card := Multiset.card_map _ _
      have hβn : β.numNonRoot = kβ := rfl
      have hα2 : α.edges2.card = (Eold' + Enew).card + 1 := by
        rw [hsplit, Multiset.cons_add, Multiset.card_cons]
      have hsub_nat : ((4 - 2 * q : ℕ) : ℤ) = 4 - 2 * (q : ℤ) := by omega
      rw [hβ1, hβ2, hα2, hsub_nat]
      omega
    let c : ℕ → ℝ := fun n ↦ if n ≤ 1 then 0 else
      (((n : ℝ)⁻¹ - ((n - 1 : ℕ) : ℝ)⁻¹) * (((n - 1) - (kβ + 1)).descFactorial q : ℝ))
    have hc_dec : CoeffDecayHalf c (4 - 2 * q) :=
      coeffDecayHalf_inv_diff_descFactorial kβ q hq_le.1
    refine ⟨L1 ++ (c, CavityDiagram.ofVectorDiagram β) ::
        L2.map (fun t ↦ (fun n ↦ c n * t.1 n, t.2)), ?_, ?_⟩
    · intro u hu
      rw [List.mem_append, List.mem_cons] at hu
      rcases hu with h1 | rfl | h2
      · exact hL1_prop u h1
      · refine ⟨4 - 2 * q, hc_dec, CavityDiagram.ofVectorDiagram_not_rootEdge β, ?_⟩
        rw [CavityDiagram.ofVectorDiagram_combExponentCav]
        exact hq_le.2
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
        obtain ⟨d, hdec, hnr, hce⟩ := hL2_prop t ht
        refine ⟨(4 - 2 * q) + d, coeffDecayHalf_mul hc_dec hdec, hnr, ?_⟩
        push_cast; linarith [hq_le.2]
    · intro m A j r
      have hm1 : 1 ≤ m := by
        cases m with
        | zero => exact Fin.elim0 r
        | succ _ => omega
      have hc_val : c (m + 1) =
          (((m + 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹) * ((m - (kβ + 1)).descFactorial q : ℝ) := by
        dsimp only [c]; rw [ite_eq_right (by omega), Nat.add_sub_cancel]
      have hstep : evalMixed α (e ::ₘ Eold') Enew A j r =
          evalMixed α Eold' (e ::ₘ Enew) A j r +
            c (m + 1) * evalMixed β (Eold'.map pullE) (Enew.map pullE) A j r := by
        dsimp only [evalMixed]
        have hterm : ∀ g : Fin (α.numNonRoot + 1) ↪ Fin m,
            (α.edges1.map fun ed ↦ sym2Entry (submatrixDel A j) (ed.map g)).prod *
              (((e ::ₘ Eold').map fun ed ↦
                  sym2Entry (submatrixDel A j) (ed.map g) ^ 2 - (m : ℝ)⁻¹).prod *
               (Enew.map fun ed ↦
                  sym2Entry (submatrixDel A j) (ed.map g) ^ 2 - ((m + 1 : ℕ) : ℝ)⁻¹).prod) =
            (α.edges1.map fun ed ↦ sym2Entry (submatrixDel A j) (ed.map g)).prod *
              ((Eold'.map fun ed ↦
                  sym2Entry (submatrixDel A j) (ed.map g) ^ 2 - (m : ℝ)⁻¹).prod *
               ((e ::ₘ Enew).map fun ed ↦
                  sym2Entry (submatrixDel A j) (ed.map g) ^ 2 - ((m + 1 : ℕ) : ℝ)⁻¹).prod) +
            (((m + 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹) *
              ((α.edges1.map fun ed ↦ sym2Entry (submatrixDel A j) (ed.map g)).prod *
                ((Eold'.map fun ed ↦
                    sym2Entry (submatrixDel A j) (ed.map g) ^ 2 - (m : ℝ)⁻¹).prod *
                 (Enew.map fun ed ↦
                    sym2Entry (submatrixDel A j) (ed.map g) ^ 2 - ((m + 1 : ℕ) : ℝ)⁻¹).prod)) := by
          intro g
          simp only [Multiset.map_cons, Multiset.prod_cons]
          ring
        rw [Finset.sum_congr rfl fun g _ ↦ hterm g, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [hc_val, mul_assoc]
        congr 1
        let F : (Fin (kβ + 1) ↪ Fin m) → ℝ := fun g₀ ↦
          ((α.edges1.map pullE).map fun ed ↦ sym2Entry (submatrixDel A j) (ed.map g₀)).prod *
          (((Eold'.map pullE).map fun ed ↦
              sym2Entry (submatrixDel A j) (ed.map g₀) ^ 2 - (m : ℝ)⁻¹).prod *
           ((Enew.map pullE).map fun ed ↦
              sym2Entry (submatrixDel A j) (ed.map g₀) ^ 2 - ((m + 1 : ℕ) : ℝ)⁻¹).prod)
        have hF_eq : ∀ g : Fin (α.numNonRoot + 1) ↪ Fin m,
            (α.edges1.map fun ed ↦ sym2Entry (submatrixDel A j) (ed.map g)).prod *
              ((Eold'.map fun ed ↦
                  sym2Entry (submatrixDel A j) (ed.map g) ^ 2 - (m : ℝ)⁻¹).prod *
               (Enew.map fun ed ↦
                  sym2Entry (submatrixDel A j) (ed.map g) ^ 2 - ((m + 1 : ℕ) : ℝ)⁻¹).prod) =
            F (emb.trans g) := by
          intro g
          dsimp only [F]
          have hmap_eq : ∀ (M : Multiset (Sym2 (Fin (α.numNonRoot + 1)))),
              (∀ ed ∈ M, ed ∈ remEdges) →
              ∀ (φ : Sym2 (Fin m) → ℝ),
                M.map (fun ed ↦ φ (ed.map g)) =
                  (M.map pullE).map (fun ed ↦ φ (ed.map (emb.trans g))) := by
            intro M hM φ
            rw [Multiset.map_map]
            refine Multiset.map_congr rfl fun ed hed ↦ ?_
            dsimp only [Function.comp_def]
            have hcomp : Sym2.map (emb.trans g) (pullE ed) = Sym2.map g ed := by
              change Sym2.map (g ∘ emb) (pullE ed) = Sym2.map g ed
              rw [← Sym2.map_map, hmap_pullE ed (hM ed hed)]
            rw [hcomp]
          rw [hmap_eq α.edges1 (fun ed hed ↦ Multiset.mem_add.mpr (Or.inl hed))
                (fun ed ↦ sym2Entry (submatrixDel A j) ed),
            hmap_eq Eold' (fun ed hed ↦
              Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl hed))))
                (fun ed ↦ sym2Entry (submatrixDel A j) ed ^ 2 - (m : ℝ)⁻¹),
            hmap_eq Enew (fun ed hed ↦
              Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hed))))
                (fun ed ↦ sym2Entry (submatrixDel A j) ed ^ 2 - ((m + 1 : ℕ) : ℝ)⁻¹)]
        rw [Finset.sum_congr rfl fun g _ ↦ hF_eq g]
        rw [← Finset.sum_fiberwise_of_maps_to
          (t := Finset.univ.filter (fun g₀ : Fin (kβ + 1) ↪ Fin m ↦ g₀ 0 = r))
          (g := fun g : Fin (α.numNonRoot + 1) ↪ Fin m ↦ emb.trans g)]
        · have hfib : ∀ g₀ ∈ Finset.univ.filter (fun g₀ : Fin (kβ + 1) ↪ Fin m ↦ g₀ 0 = r),
              ∑ g ∈ (Finset.univ.filter (fun g : Fin (α.numNonRoot + 1) ↪ Fin m ↦ g 0 = r)).filter
                  (fun g ↦ emb.trans g = g₀), F (emb.trans g) =
                ((m - (kβ + 1)).descFactorial q : ℝ) * F g₀ := by
            intro g₀ hg₀
            have hg₀0 : g₀ 0 = r := (Finset.mem_filter.mp hg₀).2
            have hfil : (Finset.univ.filter
                  (fun g : Fin (α.numNonRoot + 1) ↪ Fin m ↦ g 0 = r)).filter
                (fun g ↦ emb.trans g = g₀) =
                Finset.univ.filter
                  (fun g : Fin (α.numNonRoot + 1) ↪ Fin m ↦ emb.trans g = g₀) := by
              ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
              have := congrFun (congrArg DFunLike.coe h) 0
              simpa [hemb0, hg₀0] using this
            rw [hfil, sum_embedding_extend_card emb g₀ F]
            have hsubq : (α.numNonRoot + 1) - (kβ + 1) = q := by omega
            rw [hsubq]
          rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
        · intro g hg
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [Function.Embedding.trans_apply, hemb0, (Finset.mem_filter.mp hg).2]
      rw [hstep]
      have h2 := hL2_eq m A j r
      have h1 := hL1_eq m A j r
      rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map]
      have hsum_L2 : (L2.map ((fun t : (ℕ → ℝ) × CavityDiagram ↦
          t.1 (m + 1) * t.2.evalCavity A (j.succAbove r) j) ∘
          fun t ↦ (fun n ↦ c n * t.1 n, t.2))).sum =
          c (m + 1) * (L2.map fun t ↦ t.1 (m + 1) * t.2.evalCavity A (j.succAbove r) j).sum := by
        rw [← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
        simp only [Function.comp_def]; ring
      rw [hsum_L2]
      dsimp only
      rw [← h1, ← h2]
      ring

/-- Lifting `VectorDiagramEqInf` to `CavityDiagramEqInf` via the cavity submatrix $A^{(-j)}$,
accounting for the $O(n^{-2})$ shift between $m^{-1}$ and $(m + 1)^{-1}$ on 2-labeled edges. -/
theorem cavityDiagramEqInf_of_vectorDiagramEqInf
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hxy : VectorDiagramEqInf x y)
    {xc yc : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hxc : ∀ (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (j : Fin (m + 1)) (r : Fin m),
      xc (m + 1) A (j.succAbove r) j = x m (submatrixDel A j) r)
    (hyc : ∀ (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (j : Fin (m + 1)) (r : Fin m),
      yc (m + 1) A (j.succAbove r) j = y m (submatrixDel A j) r) :
    CavityDiagramEqInf xc yc := by
  classical
  obtain ⟨L, hL, heq⟩ := hxy
  have hL_each : ∀ t ∈ L, ∃ Lt : List ((ℕ → ℝ) × CavityDiagram),
      (∀ u ∈ Lt, IsStrongNegCavityTerm u.1 u.2) ∧
      ∀ (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (j : Fin (m + 1)) (r : Fin m),
        t.1 m * t.2.evalVector (submatrixDel A j) r =
          (Lt.map fun u ↦ u.1 (m + 1) * u.2.evalCavity A (j.succAbove r) j).sum := by
    intro t ht
    obtain ⟨mt, hdec, hce⟩ := hL t ht
    have hdec' := coeffDecayHalf_shift_sub_one hdec
    obtain ⟨Lerr, hLerr_prop, hLerr_eq⟩ :=
      evalMixed_sub_evalCavity t.2.edges2.card t.2 t.2.edges2 0 (add_zero _).symm rfl
    refine ⟨(fun n ↦ t.1 (n - 1), CavityDiagram.ofVectorDiagram t.2) ::
        Lerr.map (fun u ↦ (fun n ↦ t.1 (n - 1) * u.1 n, u.2)), ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hmem
      · refine ⟨mt, hdec', Or.inl ⟨CavityDiagram.ofVectorDiagram_not_rootEdge t.2, ?_⟩⟩
        rw [CavityDiagram.ofVectorDiagram_combExponentCav]; exact hce
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨d, hd_dec, hnr, hd_ce⟩ := hLerr_prop v hv
        refine ⟨mt + d, coeffDecayHalf_mul hdec' hd_dec, Or.inl ⟨hnr, ?_⟩⟩
        push_cast; linarith
    · intro m A j r
      have hdiff := hLerr_eq m A j r
      rw [evalMixed_all_old] at hdiff
      rw [List.map_cons, List.sum_cons]
      dsimp only
      rw [Nat.add_sub_cancel, List.map_map]
      have hmul_sum : (Lerr.map ((fun u : (ℕ → ℝ) × CavityDiagram ↦
          u.1 (m + 1) * u.2.evalCavity A (j.succAbove r) j) ∘
          fun u ↦ (fun n ↦ t.1 (n - 1) * u.1 n, u.2))).sum =
          t.1 m * (Lerr.map fun u ↦ u.1 (m + 1) * u.2.evalCavity A (j.succAbove r) j).sum := by
        rw [← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun u _ ↦ ?_)
        simp only [Function.comp_def, Nat.add_sub_cancel]; ring
      rw [hmul_sum, ← hdiff]
      ring
  have hconcat : ∀ (M : List ((ℕ → ℝ) × VectorDiagram)),
      (∀ t ∈ M, ∃ Lt : List ((ℕ → ℝ) × CavityDiagram),
        (∀ u ∈ Lt, IsStrongNegCavityTerm u.1 u.2) ∧
        ∀ (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (j : Fin (m + 1)) (r : Fin m),
          t.1 m * t.2.evalVector (submatrixDel A j) r =
            (Lt.map fun u ↦ u.1 (m + 1) * u.2.evalCavity A (j.succAbove r) j).sum) →
      ∃ Lc : List ((ℕ → ℝ) × CavityDiagram),
        (∀ u ∈ Lc, IsStrongNegCavityTerm u.1 u.2) ∧
        ∀ (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (j : Fin (m + 1)) (r : Fin m),
          (M.map fun t ↦ t.1 m * t.2.evalVector (submatrixDel A j) r).sum =
            (Lc.map fun u ↦ u.1 (m + 1) * u.2.evalCavity A (j.succAbove r) j).sum := by
    intro M
    induction M with
    | nil => intro _; exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), fun _ _ _ _ ↦ by simp⟩
    | cons t M ih =>
      intro hM
      obtain ⟨Lt, hLt_p, hLt_e⟩ := hM t (List.mem_cons_self ..)
      obtain ⟨LM, hLM_p, hLM_e⟩ := ih (fun s hs ↦ hM s (List.mem_cons_of_mem _ hs))
      refine ⟨Lt ++ LM, fun u hu ↦ (List.mem_append.mp hu).elim (hLt_p u) (hLM_p u),
        fun m A j r ↦ ?_⟩
      rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append, hLt_e, hLM_e]
  obtain ⟨Lc, hLc_p, hLc_e⟩ := hconcat L hL_each
  refine ⟨Lc, hLc_p, fun n _ A hA i j hij ↦ ?_⟩
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
    have hm_pos : 1 ≤ m := by
      cases m with
      | zero => exact Fin.elim0 r
      | succ _ => omega
    rw [hxc m A j r, hyc m A j r, heq m hm_pos (submatrixDel A j) (submatrixDel_symm hA j) r,
      hLc_e m A j r]

theorem cavityTreeEval_isStrongOrderOne (X : OmegaSpace) :
    IsStrongOrderOneCavityExpr (cavityTreeEval X) := by
  classical
  have htree : ∀ τ : RootedTree,
      IsStrongOrderOneCavityExpr (fun _ A i j ↦ evalCavityRootedTree τ A i j) := by
    intro τ
    obtain ⟨a, ha⟩ := Quotient.exists_rep τ.1
    change FourierDiagram.mk a = τ.1 at ha
    have ha_tree : a.IsTree := by have h := τ.2; rwa [← ha] at h
    refine ⟨[(fun _ ↦ 1, CavityDiagram.ofVectorDiagram a)], fun t ht ↦ ?_,
      fun _ _ A _ i j hij ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
      refine ⟨0, ⟨1, zero_le_one, fun n _ ↦ by simp⟩,
        Or.inl ⟨CavityDiagram.ofVectorDiagram_not_rootEdge a, ?_⟩⟩
      rw [CavityDiagram.ofVectorDiagram_combExponentCav]
      have hfl0 : a.numFloatingComponents = 0 := by
        have h := τ.numFloatingComponents_eq_zero
        rwa [← ha, FourierDiagram.numFloatingComponents_mk] at h
      have hiso0 : a.numFloatingIsolatedComponents = 0 := by
        have h := τ.numFloatingIsolatedComponents_eq_zero
        rwa [← ha, FourierDiagram.numFloatingIsolatedComponents_mk] at h
      have hle := a.classify_full.1
      rw [hfl0, hiso0] at hle
      simpa using hle
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
      have hτ : τ = ⟨FourierDiagram.mk a, ha_tree⟩ := Subtype.ext ha.symm
      rw [hτ, evalCavityRootedTree_mk a ha_tree A hij]
  have hsum : ∀ (S : Finset RootedTree) (c : RootedTree → ℝ),
      IsStrongOrderOneCavityExpr (fun n A i j ↦ ∑ τ ∈ S, c τ * evalCavityRootedTree τ A i j) := by
    intro S c
    induction S using Finset.induction_on with
    | empty => simpa using IsStrongOrderOneCavityExpr.const 0
    | insert τ s hτ ih =>
      simp only [Finset.sum_insert hτ]
      exact ((IsStrongOrderOneCavityExpr.const (c τ)).mul (htree τ)).add ih
  exact hsum (omegaExpand X).support (omegaExpand X)

theorem cavityTreeEval_mvPolynomial {m : ℕ} (X : Fin m → OmegaSpace)
    (p : MvPolynomial (Fin m) ℝ) :
    CavityDiagramEqInf
      (fun n A i j ↦ MvPolynomial.aeval (fun s ↦ cavityTreeEval (X s) n A i j) p)
      (cavityTreeEval (MvPolynomial.aeval X p)) := by
  have hvec : VectorDiagramEqInf
      (fun n B r ↦ MvPolynomial.aeval (fun s ↦ treeEval (X s) n B r) p)
      (treeEval (MvPolynomial.aeval X p)) :=
    hasAsymptoticState_mvPolynomial (fun s ↦ VectorDiagramEqInf.refl (treeEval (X s))) p
  refine cavityDiagramEqInf_of_vectorDiagramEqInf hvec ?_ ?_
  · intro m' A j r
    exact congrArg (fun v ↦ MvPolynomial.aeval v p)
      (funext fun s ↦ cavityTreeEval_eq_treeEval_submatrixDel (X s) A j r)
  · intro m' A j r
    exact cavityTreeEval_eq_treeEval_submatrixDel (MvPolynomial.aeval X p) A j r

end Papers.arxiv_2404_07881
