module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.ElementarySubhypergraphDefs

/-!
# Section 6 Source Discrepancies: Edge-Minimality and Cycle-Cover Cardinality

Formalizes the two source discrepancies in Section 6 of R. Vishnupriya and R. Rajkumar,
"New matrices for spectral hypergraph theory, I" (`arXiv:2411.07214v1`):

- `lemma6_1_literal_counterexample`: Definition 6.1(i) lacks edge-minimality, admitting distinct
  literal elementary `4`-subhypergraphs with identical cycle/partition data that collapse under
  the map to elementary subgraphs of `assocGraph H` and inflate the determinant sum (`2 ≠ 1`).
- `exists_card_cycles_ne_sum_length` and `card_cycleCoverUnion_eq_sum_length`: the cardinality
  claim `|\mathcal{C}(H')| = \sum l(C)` fails on a 3-cycle (`1 \neq 3`), while the cycle-cover
  union `\mathcal{C}^*(H')` satisfies `|\mathcal{C}^*(H')| = \sum l(C)`.

All results are proved under standard Lean axioms.

## Source correspondence & errata

- `Part1.tex` (`arXiv:2411.07214v1`):
  - `Part1.tex:444` (Def 6.1(i)): missing edge-induced minimality on `H'`.
  - `Part1.tex:451`: states `|\mathcal{C}(H')| = \sum l(C_i)` in place of
    `|\mathcal{C}^*(H')| = \sum l(C_i)`.
-/

public section

open scoped Finset BigOperators Matrix

namespace Papers.arxiv_2411_07214

/-! ### 2. Section 6 Source Discrepancies -/

section Errata

variable {V E : Type*}

private def path4Edges : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1} | 1 => {2, 3} | 2 => {1, 2}

private def path4Hypergraph : MultiHypergraph (Fin 4) (Fin 3) :=
  ⟨Finset.univ, Finset.univ, path4Edges, fun _ _ ↦ Finset.subset_univ _,
    fun _ h ↦ (h (Finset.mem_univ _)).elim⟩

private def path4EpClean : Finset (Finset (Finset (Fin 4))) :=
  {({({(0 : Fin 4)} : Finset (Fin 4)), {1}} : Finset (Finset (Fin 4))), {{2}, {3}}}

private def path4Sub1 : ElementarySubhypergraph (Fin 4) (Fin 3) :=
  ⟨⟨Finset.univ, {0, 1}, fun | 0 => {0, 1} | 1 => {2, 3} | _ => ∅,
      fun _ _ ↦ Finset.subset_univ _, fun e he ↦ by fin_cases e <;> simp at he ⊢⟩,
    ∅, path4EpClean⟩

private def path4Sub2 : ElementarySubhypergraph (Fin 4) (Fin 3) :=
  ⟨path4Hypergraph, ∅, path4EpClean⟩

/-- **Erratum 1 (`Part1.tex:444`, Def 6.1(i))**: literal Definition 6.1(i) requires only that `H'`
is a subhypergraph of `H` without edge-minimality. On the simple 4-vertex path hypergraph `H`
(`eIndex H = 4`), there exist two distinct literal elementary `4`-subhypergraphs `X₁ ≠ X₂` sharing
the same cycle and $2$-partition sets, so they collapse to the same `4`-vertex elementary subgraph
of `assocGraph H`, breaking the bijection of Lemma 6.1 and inflating the determinant sum of Theorem
6.1 (`2 ≠ 1 = det(U(H))`). -/
theorem lemma6_1_literal_counterexample :
    ∃ (H : MultiHypergraph (Fin 4) (Fin 3))
      (X₁ X₂ : ElementarySubhypergraph (Fin 4) (Fin 3))
      (S : Finset (ElementarySubhypergraph (Fin 4) (Fin 3)))
      (U : SimpleGraph.SachsSubgraph (assocGraph H) 4),
      IsSimple H ∧ eIndex H = 4 ∧ X₁ ≠ X₂ ∧
        IsElementarySubhypergraphLiteral H 4 X₁ ∧ IsElementarySubhypergraphLiteral H 4 X₂ ∧
        X₁.cycles = X₂.cycles ∧ X₁.edgeParts = X₂.edgeParts ∧
        (∀ X, X ∈ S ↔ IsElementarySubhypergraphLiteral H 4 X) ∧
        (∀ C ∈ X₁.cycles, ∃ γ ∈ U.cycles, C = γ.edges.image (Sym2.map Subtype.val)) ∧
        (∀ T ∈ X₁.edgeParts, ∃ p ∈ U.edges, T = (p.map Subtype.val).toFinset) ∧
        (∑ X ∈ S, (-1 : ℝ) ^ (eIndex H - X.cycleCount - X.edgeCount) * (2 : ℝ) ^ X.cycleCount) ≠
          (unifiedMatrix ℝ H).det := by
  let H := path4Hypergraph
  have hsimple : IsSimple H := ⟨fun e _ ↦ by fin_cases e <;> decide, fun e₁ _ e₂ _ heq ↦ by
    fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | (exfalso; revert heq; decide)⟩
  have hI : ∀ S : Finset (Fin 4), S ∈ unifiedIndex H ↔ ∃ v : Fin 4, S = {v} := fun S ↦ by
    rw [mem_unifiedIndex_iff]
    refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ ↦ Or.inl ⟨v, Finset.mem_univ _, hv⟩⟩
    rcases h with ⟨v, _, rfl⟩ | ⟨e, _, hSne, hSsub⟩
    · exact ⟨v, rfl⟩
    · have hcard : #(H.inc e) = 2 := by fin_cases e <;> decide
      have hlt : #S < 2 := hcard ▸ Finset.card_lt_card hSsub
      have hpos : 0 < #S := Finset.card_pos.mpr hSne
      exact Finset.card_eq_one.mp (by omega)
  have heidx : eIndex H = 4 := by
    classical
    rw [eIndex_def, show unifiedIndex H = Finset.univ.image (fun v : Fin 4 ↦ ({v} : Finset (Fin 4)))
      by ext S; rw [hI, Finset.mem_image]; simp [eq_comm],
      Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_fin]
  let s : Fin 4 → unifiedIndex H := fun v ↦
    ⟨{v}, singleton_mem_unifiedIndex_iff.mpr (Finset.mem_univ v)⟩
  have hlit_char : ∀ (K : MultiHypergraph (Fin 4) (Fin 3)), IsSubhypergraph K H →
      (0 : Fin 3) ∈ K.edges → (1 : Fin 3) ∈ K.edges → K.inc 0 = H.inc 0 → K.inc 1 = H.inc 1 →
      IsElementarySubhypergraphLiteral H 4 ⟨K, ∅, path4EpClean⟩ := fun K hK h0 h1 hi0 hi1 ↦ by
    rw [isElementarySubhypergraphLiteral_iff]
    refine ⟨hK, by simp, by simp, fun T hT ↦ ?_,
      by dsimp only; rw [Finset.sum_empty, zero_add]; decide,
      by simp, fun T₁ hT₁ T₂ hT₂ hne ↦ ?_⟩
    · rcases Finset.mem_insert.mp hT with rfl | hT'
      · exact ⟨0, h0, hi0 ▸ mem_twoPartitions_iff_disjoint_union.mpr
          ⟨Finset.singleton_nonempty 0, Finset.singleton_nonempty 1, by decide, by decide⟩⟩
      · rw [Finset.mem_singleton.mp hT']
        exact ⟨1, h1, hi1 ▸ mem_twoPartitions_iff_disjoint_union.mpr
          ⟨Finset.singleton_nonempty 2, Finset.singleton_nonempty 3, by decide, by decide⟩⟩
    · simp only [path4EpClean, Finset.mem_insert, Finset.mem_singleton] at hT₁ hT₂
      rcases hT₁ with rfl | rfl <;> rcases hT₂ with rfl | rfl <;>
        first | exact (hne rfl).elim | decide
  have hX1_lit : IsElementarySubhypergraphLiteral H 4 path4Sub1 :=
    hlit_char path4Sub1.sub (isSubhypergraph_iff.mpr ⟨Finset.subset_univ _, Finset.subset_univ _,
      fun e he ↦ by fin_cases e <;> simp [path4Sub1, H, path4Hypergraph, path4Edges] at he ⊢⟩)
      (by decide) (by decide) rfl rfl
  have hX2_lit : IsElementarySubhypergraphLiteral H 4 path4Sub2 :=
    hlit_char H (IsSubhypergraph.refl H) (Finset.mem_univ _) (Finset.mem_univ _) rfl rfl
  have hneX : path4Sub1 ≠ path4Sub2 := fun heq ↦ absurd
    (congrArg (fun X : ElementarySubhypergraph (Fin 4) (Fin 3) ↦ (2 : Fin 3) ∈ X.sub.edges) heq)
    (by decide)
  have hno_cyc : ∀ C, ¬ IsExactCycleSet H C := fun C hC ↦ by
    classical
    obtain ⟨c, hc, _⟩ := (isExactCycleSet_iff_exists_simpleCycle H C).mp hC
    let γ : SimpleGraph.SimpleCycle (assocGraph H) := ⟨c, hc⟩
    have hadj_end : ∀ (v : Fin 4), v = 0 ∨ v = 3 → ∀ B : unifiedIndex H,
        (assocGraph H).Adj (s v) B → B = s (if v = 0 then 1 else 2) := fun v hv B hadj ↦ by
      rw [assocGraph_adj_iff, partAdj_iff] at hadj
      obtain ⟨e, _, hinc⟩ := mem_distinctEdges_iff.mp
        (mem_distinctEdges_iff_edgeMult_pos.mpr hadj.2.2.2)
      obtain ⟨w, hw⟩ := (hI B.1).mp B.2
      have hvw : ({v} : Finset (Fin 4)) ∪ {w} = H.inc e := by
        rw [← hw]; convert hinc.symm using 1
        rw [Subsingleton.elim (Classical.decEq (Fin 4)) inferInstance]
      rcases hv with rfl | rfl <;> fin_cases e <;> fin_cases w <;>
        first | exact Subtype.ext hw | (exfalso; revert hvw; decide)
    have hnot_mem : ∀ v : Fin 4, v = 0 ∨ v = 3 → s v ∉ γ.edges.biUnion Sym2.toFinset := by
      intro v hv hm; rcases Finset.mem_biUnion.mp hm with ⟨e₀, he₀, hve₀⟩
      have h2 := γ.card_edges_incident_of_mem ⟨e₀, he₀, Sym2.mem_toFinset.mp hve₀⟩
      have hsub1 : γ.edges.filter (s v ∈ ·) ⊆ {s(s v, s (if v = 0 then 1 else 2))} := fun e he ↦ by
        rcases Finset.mem_filter.mp he with ⟨heγ, hve⟩
        obtain ⟨B, rfl⟩ := Sym2.mem_iff_exists.mp hve
        rw [hadj_end v hv B (γ.edges_subset_edgeSet heγ)]; simp
      have := Finset.card_le_card hsub1; rw [h2, Finset.card_singleton] at this; omega
    have hsub : γ.edges.biUnion Sym2.toFinset ⊆ {s 1, s 2} := fun A hA ↦ by
      obtain ⟨v, hv⟩ := (hI A.1).mp A.2; have hAs : A = s v := Subtype.ext hv; subst hAs
      fin_cases v
      · exact absurd hA (hnot_mem 0 (Or.inl rfl))
      · simp
      · simp
      · exact absurd hA (hnot_mem 3 (Or.inr rfl))
    have hcard := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [← γ.verts_def, γ.card_verts_eq_length] at hcard; have := γ.three_le_length; omega
  have hset_eq : ∀ X : ElementarySubhypergraph (Fin 4) (Fin 3),
      IsElementarySubhypergraphLiteral H 4 X ↔ X = path4Sub1 ∨ X = path4Sub2 := fun X ↦ by
    refine ⟨fun hX ↦ ?_, fun hX ↦ hX.elim (· ▸ hX1_lit) (· ▸ hX2_lit)⟩
    rw [isElementarySubhypergraphLiteral_iff] at hX
    have hsub := isSubhypergraph_iff.mp hX.1
    have hc0 : X.cycles = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun C hC ↦
      hno_cyc C (IsExactCycleSet.of_isSubhypergraph hX.1 (hX.2.1 C hC))
    have he2 : #X.edgeParts = 2 := by
      have hsum := hX.2.2.2.2.1; rw [hc0, Finset.sum_empty, zero_add] at hsum; omega
    have hpair : ∀ (T : Finset (Finset (Fin 4))) (a b : Fin 4), a ≠ b →
        T ∈ twoPartitions ({a, b} : Finset (Fin 4)) → T = {{a}, {b}} := fun T a b hab h ↦ by
      rw [twoPartitions_pair hab,
        Subsingleton.elim (Classical.decEq (Finset (Finset (Fin 4)))) inferInstance,
        Subsingleton.elim (Classical.decEq (Finset (Fin 4))) inferInstance] at h
      exact Finset.mem_singleton.mp h
    have hmem_part : ∀ T ∈ X.edgeParts,
        T = ({({(0 : Fin 4)} : Finset (Fin 4)), {1}} : Finset (Finset (Fin 4))) ∨
        T = {{1}, {2}} ∨ T = {{2}, {3}} := fun T hT ↦ by
      obtain ⟨e, he, hTp⟩ := hX.2.2.2.1 T hT; rw [hsub.2.2 _ he] at hTp
      fin_cases e <;> dsimp only at hTp
      · exact Or.inl (hpair T 0 1 (by decide) hTp)
      · exact Or.inr (Or.inr (hpair T 2 3 (by decide) hTp))
      · exact Or.inr (Or.inl (hpair T 1 2 (by decide) hTp))
    have hnot12 : ({({(1 : Fin 4)} : Finset (Fin 4)), {2}} : Finset (Finset (Fin 4))) ∉
        X.edgeParts := fun h12 ↦ by
      obtain ⟨T', hT', hne⟩ := Finset.exists_mem_ne (by omega : 1 < #X.edgeParts) _
      rcases hmem_part T' hT' with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (hX.2.2.2.2.2.2 h12 hT' hne.symm)
          (by decide : ({1} : Finset (Fin 4)) ∈ _) (by decide)
      · exact hne rfl
      · exact Finset.disjoint_left.mp (hX.2.2.2.2.2.2 h12 hT' hne.symm)
          (by decide : ({2} : Finset (Fin 4)) ∈ _) (by decide)
    have hed_eq : X.edgeParts = path4EpClean := Finset.eq_of_subset_of_card_le (fun T hT ↦ by
      rcases hmem_part T hT with rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact absurd hT hnot12
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by rw [he2]; decide)
    have hinc_of_part : ∀ (e : Fin 3) (T : Finset (Finset (Fin 4))), T ∈ X.edgeParts →
        T.biUnion id = H.inc e → e ∈ X.sub.edges := fun e T hT hbi ↦ by
      obtain ⟨e', he', hTp⟩ := hX.2.2.2.1 T hT
      rcases mem_twoPartitions_iff.mp hTp with ⟨A, B, _, _, _, hu, rfl⟩
      rw [Subsingleton.elim (Classical.decEq (Fin 4)) inferInstance] at hu
      exact (hsimple.2 (hsub.2.1 he') (Finset.mem_univ e)
        (by rw [← hsub.2.2 _ he', ← hu, ← hbi]; ext x; simp)) ▸ he'
    have h0 : (0 : Fin 3) ∈ X.sub.edges := hinc_of_part 0
      ({({(0 : Fin 4)} : Finset (Fin 4)), {1}}) (hed_eq ▸ by decide) (by decide)
    have h1 : (1 : Fin 3) ∈ X.sub.edges := hinc_of_part 1
      ({({(2 : Fin 4)} : Finset (Fin 4)), {3}}) (hed_eq ▸ by decide) (by decide)
    have hverts : X.sub.verts = Finset.univ := Finset.eq_univ_of_forall fun v ↦ by
      have h0i := hsub.2.2 _ h0; have h1i := hsub.2.2 _ h1
      fin_cases v
      · exact X.sub.inc_subset_verts h0 (h0i ▸ by decide)
      · exact X.sub.inc_subset_verts h0 (h0i ▸ by decide)
      · exact X.sub.inc_subset_verts h1 (h1i ▸ by decide)
      · exact X.sub.inc_subset_verts h1 (h1i ▸ by decide)
    by_cases h2 : (2 : Fin 3) ∈ X.sub.edges
    · right; have hE' : X.sub.edges = Finset.univ := by ext e; fin_cases e <;> simp [h0, h1, h2]
      exact ElementarySubhypergraph.ext
        (MultiHypergraph.ext hverts hE' (funext fun e ↦ hsub.2.2 _ (hE' ▸ Finset.mem_univ e)))
        hc0 hed_eq
    · left; have hE' : X.sub.edges = {0, 1} := by ext e; fin_cases e <;> simp [h0, h1, h2]
      exact ElementarySubhypergraph.ext (MultiHypergraph.ext hverts hE' (funext fun e ↦ by
        fin_cases e <;> first | exact hsub.2.2 _ h0 | exact hsub.2.2 _ h1 |
          exact X.sub.inc_eq_empty_of_notMem h2)) hc0 hed_eq
  have hadj01 : (assocGraph H).Adj (s 0) (s 1) := assocGraph_adj_of_step (e := 0)
    (Finset.mem_univ _) (by decide)
    (by rw [Subsingleton.elim (Classical.decEq (Fin 4)) inferInstance]; decide)
  have hadj23 : (assocGraph H).Adj (s 2) (s 3) := assocGraph_adj_of_step (e := 1)
    (Finset.mem_univ _) (by decide)
    (by rw [Subsingleton.elim (Classical.decEq (Fin 4)) inferInstance]; decide)
  have hdisj : Disjoint s(s 0, s 1).toFinset s(s 2, s 3).toFinset :=
    Finset.disjoint_left.mpr fun x h₁ h₂ ↦ by
      simp only [Sym2.mem_toFinset, Sym2.mem_iff] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with h | h <;>
        exact absurd (congrArg Subtype.val h) (by decide)
  have hneq : s(s 0, s 1) ≠ s(s 2, s 3) := fun h ↦ absurd
    (congrArg (fun p : Sym2 (unifiedIndex H) ↦ (s 0).1 ∈ (p.map Subtype.val).toFinset) h)
    (by simp [s])
  let U : SimpleGraph.SachsSubgraph (assocGraph H) 4 :=
    { edges := {s(s 0, s 1), s(s 2, s 3)}
      cycles := ∅
      mem_edgeSet := fun p hp ↦ (Finset.mem_insert.mp hp).elim (· ▸ hadj01)
        (fun hp' ↦ (Finset.mem_singleton.mp hp').symm ▸ hadj23)
      disjoint_edges := fun e₁ he₁ e₂ he₂ hne ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
        rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
          first | exact (hne rfl).elim | exact hdisj | exact hdisj.symm
      disjoint_cycles := fun _ h ↦ absurd h (Finset.notMem_empty _)
      disjoint_edges_cycles := fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)
      card_verts_eq := by rw [Finset.sum_empty, add_zero, Finset.card_pair hneq] }
  have hdet : (unifiedMatrix ℝ H).det = 1 := by
    let eI : unifiedIndex H ≃ Fin 4 :=
      { toFun := fun S ↦ if (0 : Fin 4) ∈ S.1 then 0 else if 1 ∈ S.1 then 1
          else if 2 ∈ S.1 then 2 else 3
        invFun := s
        left_inv := fun S ↦ by
          obtain ⟨v, hv⟩ := (hI S.1).mp S.2; apply Subtype.ext; fin_cases v <;> simp [hv, s]
        right_inv := fun v ↦ by fin_cases v <;> decide }
    have hm : ∀ a b : Fin 4, a ≠ b →
        unifiedMatrix ℝ H (s a) (s b) =
          (#(Finset.univ.filter fun e : Fin 3 ↦ path4Edges e = {a, b}) : ℝ) := fun a b hab ↦ by
      rw [unifiedMatrix_apply_of_disjoint ℝ H (Finset.disjoint_singleton.mpr hab)]
      dsimp only
      rw [Subsingleton.elim (Classical.decEq (Fin 4)) inferInstance,
        edgeMult_def, Subsingleton.elim (Classical.decPred _) inferInstance]
      have heq : H.edges.filter (fun e : Fin 3 ↦ H.inc e = (s a).1 ∪ (s b).1) =
          Finset.univ.filter (fun e : Fin 3 ↦ path4Edges e = {a, b}) := by
        ext e; simp [H, path4Hypergraph, s, Finset.singleton_union]
      rw [heq]
    have hcount : ∀ a b : Fin 4,
        #(Finset.univ.filter fun e : Fin 3 ↦ path4Edges e = {a, b}) =
          !![(0 : ℕ), 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0] a b := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    have hre : (unifiedMatrix ℝ H).reindex eI eI =
        !![0, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0] := by
      ext i j; rw [Matrix.reindex_apply, Matrix.submatrix_apply,
        show eI.symm i = s i from rfl, show eI.symm j = s j from rfl]
      by_cases hij : i = j
      · subst hij; rw [unifiedMatrix_apply_diag_of_isLoopless ℝ hsimple.1]; fin_cases i <;> rfl
      · rw [hm i j hij, hcount]; fin_cases i <;> fin_cases j <;> simp
    rw [← Matrix.det_reindex_self eI (unifiedMatrix ℝ H), hre]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
      Fin.succAbove]
  classical
  refine ⟨H, path4Sub1, path4Sub2, {path4Sub1, path4Sub2}, U, hsimple, heidx, hneX, hX1_lit,
    hX2_lit, rfl, rfl, fun X ↦ by simpa using (hset_eq X).symm, by simp [path4Sub1],
    fun T hT ↦ ?_, ?_⟩
  · simp only [path4Sub1, path4EpClean, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact ⟨s(s 0, s 1), Finset.mem_insert_self _ _, by
        ext x; rw [Sym2.map_mk, Sym2.mem_toFinset, Sym2.mem_iff]; simp [s]⟩
    · exact ⟨s(s 2, s 3), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by
        ext x; rw [Sym2.map_mk, Sym2.mem_toFinset, Sym2.mem_iff]; simp [s]⟩
  · rw [Finset.sum_pair hneX, hdet]
    have hc1 : path4Sub1.cycleCount = 0 := by
      simp [ElementarySubhypergraph.cycleCount_def, path4Sub1]
    have he1 : path4Sub1.edgeCount = 2 := by
      rw [ElementarySubhypergraph.edgeCount_def]; exact (by decide : #path4EpClean = 2)
    have hc2 : path4Sub2.cycleCount = 0 := by
      simp [ElementarySubhypergraph.cycleCount_def, path4Sub2]
    have he2 : path4Sub2.edgeCount = 2 := by
      rw [ElementarySubhypergraph.edgeCount_def]; exact (by decide : #path4EpClean = 2)
    rw [heidx, hc1, he1, hc2, he2]; norm_num

/-- **Erratum 2 (`Part1.tex:451`)**: the paper claims
`|\mathcal{C}(H')| = \sum_{C \in \mathcal{C}(H')} l(C)` whenever `\mathcal{C}(H') \neq \emptyset`.
On a single 3-cycle, `|\mathcal{C}(H')| = 1 \neq 3`. -/
theorem exists_card_cycles_ne_sum_length :
    ∃ (H : MultiHypergraph (Fin 3) (Fin 3)) (X : ElementarySubhypergraph (Fin 3) (Fin 3)),
      IsSimple H ∧ IsElementarySubhypergraph H 3 X ∧ X.cycles.Nonempty ∧
        #X.cycles = 1 ∧ (∑ C ∈ X.cycles, #C) = 3 ∧
        #X.cycles ≠ ∑ C ∈ X.cycles, #C := by
  let H : MultiHypergraph (Fin 3) (Fin 3) :=
    ⟨Finset.univ, Finset.univ, fun | 0 => {0, 1} | 1 => {1, 2} | 2 => {2, 0},
      fun _ _ ↦ Finset.subset_univ _, fun _ h ↦ (h (Finset.mem_univ _)).elim⟩
  have hsimple : IsSimple H := ⟨fun e _ ↦ by fin_cases e <;> decide, fun e₁ _ e₂ _ heq ↦ by
    fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | (exfalso; revert heq; decide)⟩
  let s : Fin 3 → unifiedIndex H := fun v ↦
    ⟨{v}, singleton_mem_unifiedIndex_iff.mpr (Finset.mem_univ v)⟩
  let w : ExactWalk H (s 0) (s 0) :=
    ExactWalk.consOfUnion (S₁ := s 1) 0 (Finset.mem_univ _) (by decide) (by decide)
      (ExactWalk.consOfUnion (S₁ := s 2) 1 (Finset.mem_univ _) (by decide) (by decide)
        (ExactWalk.consOfUnion (S₁ := s 0) 2 (Finset.mem_univ _) (by decide) (by decide) .nil))
  let γ : ExactCycle H := ⟨w.partPairs.toFinset, s 0, w,
    ExactWalk.isExactCycle_iff_three_le_length_and_nodup_tail.mpr ⟨by decide, by decide⟩,
    fun _ ↦ List.mem_toFinset⟩
  let C : Finset (Sym2 (Finset (Fin 3))) := {s({0}, {1}), s({1}, {2}), s({2}, {0})}
  let X : ElementarySubhypergraph (Fin 3) (Fin 3) := ⟨H, {C}, ∅⟩
  have hC_eq : C = @Finset.image (Sym2 (unifiedIndex H)) (Sym2 (Finset (Fin 3)))
      (Classical.decEq _) (Sym2.map Subtype.val) γ.partPairSet := by
    classical
    rw [Subsingleton.elim (Classical.decEq (Sym2 (Finset (Fin 3)))) inferInstance]
    have hwpp : w.partPairs = [s(s 0, s 1), s(s 1, s 2), s(s 2, s 0)] := rfl
    ext p; rw [ExactCycle.partPairSet_def]
    simp only [C, γ, hwpp, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]
    refine ⟨?_, by rintro ⟨q, hq, rfl⟩; rcases hq with rfl | rfl | rfl <;> simp [s]⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨s(s 0, s 1), Or.inl rfl, by simp [s]⟩
    · exact ⟨s(s 1, s 2), Or.inr (Or.inl rfl), by simp [s]⟩
    · exact ⟨s(s 2, s 0), Or.inr (Or.inr rfl), by simp [s]⟩
  have hX : IsElementarySubhypergraph H 3 X := by
    rw [isElementarySubhypergraph_iff, isElementarySubhypergraphLiteral_iff]
    refine ⟨⟨IsSubhypergraph.refl H,
        fun C' hC' ↦ (Finset.mem_singleton.mp hC') ▸ (isExactCycleSet_def H C).mpr ⟨γ, hC_eq⟩,
        fun C₁ hC₁ C₂ hC₂ hne ↦
          (hne ((Finset.mem_singleton.mp hC₁).trans (Finset.mem_singleton.mp hC₂).symm)).elim,
        fun T hT ↦ absurd hT (Finset.notMem_empty T),
        by rw [show X.cycles = {C} from rfl, show X.edgeParts = ∅ from rfl,
          Finset.sum_singleton, Finset.card_empty]; decide,
        fun T hT ↦ absurd hT (Finset.notMem_empty T),
        fun T₁ hT₁ ↦ absurd hT₁ (Finset.notMem_empty T₁)⟩,
      fun e _ ↦ Or.inl ⟨C, Finset.mem_singleton_self C, ?_⟩, ?_⟩
    · fin_cases e <;> [exact ⟨s({0}, {1}), by decide, by decide⟩;
        exact ⟨s({1}, {2}), by decide, by decide⟩; exact ⟨s({2}, {0}), by decide, by decide⟩]
    · ext v; constructor <;> intro _
      · fin_cases v <;> [exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by decide⟩;
          exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, by decide⟩;
          exact Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ _, by decide⟩]
      · exact Finset.mem_univ _
  exact ⟨H, X, hsimple, hX, ⟨C, Finset.mem_singleton_self C⟩, Finset.card_singleton C,
    by decide, by decide⟩

/-- **Repaired Erratum 2 (`Part1.tex:451`)**: for any literal (or sharp) elementary
$q$-subhypergraph `X`, the cardinality of the cycle-cover union `\mathcal{C}^*(H')` equals
`\sum_{C \in \mathcal{C}(H')} l(C)`. -/
theorem card_cycleCoverUnion_eq_sum_length {H : MultiHypergraph V E} {q : ℕ}
    {X : ElementarySubhypergraph V E} (hX : IsElementarySubhypergraphLiteral H q X) :
    #X.cycleCoverUnion = ∑ C ∈ X.cycles, #C := by
  classical
  have hl := isElementarySubhypergraphLiteral_iff.mp hX
  rw [ElementarySubhypergraph.cycleCoverUnion_def,
    Subsingleton.elim (Classical.decEq (Finset V)) inferInstance,
    Finset.card_biUnion (fun _ h₁ _ h₂ hne ↦ hl.2.2.1 h₁ h₂ hne)]
  exact Finset.sum_congr rfl fun C hC ↦ (hl.2.1 C hC).card_biUnion_toFinset

end Errata

end Papers.arxiv_2411_07214
