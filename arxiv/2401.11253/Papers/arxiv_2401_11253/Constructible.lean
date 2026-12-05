module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Navara, Jan Ševic,
   "Maximum Likelihood Estimators of Quantum Probabilities", arXiv:2401.11253 (v1),
   https://arxiv.org/abs/2401.11253. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_11253.DirectProduct
import Mathlib.Tactic.IntervalCases

/-!
# Constructible Quantum Probability Models and General MLE Existence/Uniqueness

This module formalizes Section 9 of Mirko Navara and Jan Ševic,
*"Maximum Likelihood Estimators of Quantum Probabilities"* (`arXiv:2401.11253v1`):

1. **Constructible hypergraphs** (`IsConstructible`): the inductive class generated from finite
   non-empty classical Boolean systems `(A, {A})` by finite vertex-disjoint horizontal sums and
   finite vertex-disjoint direct products (Janowitz constructible models).
2. **Structural and isomorphism properties** (`isConstructible_singleOutcome`,
   `IsConstructible.isOutcomeHypergraph`, `IsConstructible.of_horizontalSum`,
   `IsConstructible.of_directProd`, `IsConstructible.of_iso`): closure under reindexed finite sums,
   products, and hypergraph isomorphisms `Hypergraph.Iso`.
3. **Existence and uniqueness of MLE on constructible models**
   (`IsConstructible.exists_pos_isProb`, `IsConstructible.exists_isMLE`,
   `IsConstructible.existsUnique_probState_isMLE`): every constructible hypergraph admits a
   strictly positive probability assignment, hence admits an MLE for all counts and a unique
   bundled MLE state `ProbState H` whenever all outcome counts are positive.
4. **Constructibility of one- and two-block linear Greechie diagrams**
   (`isConstructible_of_edgeSet_ncard_eq_one`,
   `isConstructible_of_isLinearGreechieOML_of_edgeSet_ncard_le_two`): every linear Greechie
   diagram with at most two operations is constructible.

## Main declarations

- `IsConstructible`: Janowitz inductive class of constructible outcome hypergraphs.
- `IsConstructible.of_iso`, `IsConstructible.of_horizontalSum`, `IsConstructible.of_directProd`:
  isomorphism invariance and `Finset`-indexed closure rules.
- `IsConstructible.exists_pos_isProb`, `IsConstructible.exists_isMLE`,
  `IsConstructible.existsUnique_probState_isMLE`: strictly positive probability state existence
  and unique MLE existence on all finite constructible models.
- `isConstructible_of_isLinearGreechieOML_of_edgeSet_ncard_le_two`: constructibility of all linear
  Greechie OML diagrams with at most two blocks.

## Source correspondence

- Section 9 (`\label{s:constructible}`, lines 628–640): `IsConstructible`,
  `IsConstructible.exists_pos_isProb`, `IsConstructible.exists_isMLE`,
  `IsConstructible.existsUnique_probState_isMLE`.
- Section 10 (line 645, minimality context):
  `isConstructible_of_isLinearGreechieOML_of_edgeSet_ncard_le_two`.
-/

public section

namespace Papers.arxiv_2401_11253

open scoped Finset Hypergraph

section ConstructibleClass

/-- Inductive class of *constructible outcome hypergraphs* (Janowitz constructible models,
Section 9 `\label{s:constructible}`, lines 630–635): the smallest class of hypergraphs generated
from finite non-empty classical systems `(A, {A})` by finite vertex-disjoint horizontal sums and
finite vertex-disjoint direct products. -/
inductive IsConstructible {α : Type*} : Hypergraph α → Prop
  /-- Every finite non-empty classical model `(A, {A})` is constructible. -/
  | classical {A : Set α} (hA : A.Finite) (hne : A.Nonempty) :
      IsConstructible (classicalHypergraph A)
  /-- The horizontal sum of a non-empty finite vertex-disjoint family of constructible hypergraphs
  is constructible. -/
  | horizontalSum {k : ℕ} (hk : 0 < k) (H : Fin k → Hypergraph α)
      (hdisj : Pairwise (fun i j : Fin k ↦ Disjoint V(H i) V(H j)))
      (hH : ∀ i : Fin k, IsConstructible (H i)) :
      IsConstructible (horizontalSum Finset.univ H)
  /-- The direct product of a non-empty finite vertex-disjoint family of constructible hypergraphs
  is constructible. -/
  | directProd {k : ℕ} (hk : 0 < k) (H : Fin k → Hypergraph α)
      (hdisj : Pairwise (fun i j : Fin k ↦ Disjoint V(H i) V(H j)))
      (hH : ∀ i : Fin k, IsConstructible (H i)) :
      IsConstructible (directProd Finset.univ H)

variable {α : Type*}

/-- Every single-outcome diagram `singleOutcome e` is constructible. -/
theorem isConstructible_singleOutcome (e : α) : IsConstructible (singleOutcome e) := by
  rw [singleOutcome_def]
  exact IsConstructible.classical (Set.finite_singleton e) (Set.singleton_nonempty e)

/-- Every constructible hypergraph is a finite non-empty outcome hypergraph. -/
theorem IsConstructible.isOutcomeHypergraph {H : Hypergraph α} (h : IsConstructible H) :
    IsOutcomeHypergraph H := by
  induction h with
  | classical hA hne => exact isOutcomeHypergraph_classical hA hne
  | @horizontalSum k hk _ _ _ ih =>
    have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
    exact isOutcomeHypergraph_horizontalSum Finset.univ_nonempty fun i _ ↦ ih i
  | @directProd k hk _ _ _ ih =>
    have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
    exact isOutcomeHypergraph_directProd Finset.univ_nonempty fun i _ ↦ ih i

/-- `Finset`-indexed constructor for `IsConstructible` under horizontal sums. -/
theorem IsConstructible.of_horizontalSum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (H : ι → Hypergraph α) (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ V(H i)))
    (hH : ∀ i ∈ s, IsConstructible (H i)) :
    IsConstructible (Papers.arxiv_2401_11253.horizontalSum s H) := by
  have hk : 0 < s.card := Finset.card_pos.mpr hs
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  rw [← horizontalSum_equiv e H]
  exact IsConstructible.horizontalSum hk (fun i ↦ H (e i))
    (fun i₁ i₂ hne ↦ hdisj (e i₁).2 (e i₂).2 fun h ↦ hne (e.injective (Subtype.ext h)))
    (fun i ↦ hH (e i) (e i).2)

/-- `Finset`-indexed constructor for `IsConstructible` under direct products. -/
theorem IsConstructible.of_directProd {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (H : ι → Hypergraph α) (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ V(H i)))
    (hH : ∀ i ∈ s, IsConstructible (H i)) :
    IsConstructible (Papers.arxiv_2401_11253.directProd s H) := by
  have hk : 0 < s.card := Finset.card_pos.mpr hs
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  rw [← directProd_equiv e H]
  exact IsConstructible.directProd hk (fun i ↦ H (e i))
    (fun i₁ i₂ hne ↦ hdisj (e i₁).2 (e i₂).2 fun h ↦ hne (e.injective (Subtype.ext h)))
    (fun i ↦ hH (e i) (e i).2)

private lemma mapSet_iUnion {γ : Type*} {G : Hypergraph α} {H' : Hypergraph γ}
    (e : V(G) ≃ V(H')) {ι : Type*} (f : ι → Set α) :
    Hypergraph.mapSet e (⋃ i, f i) = ⋃ i, Hypergraph.mapSet e (f i) := by
  ext y
  simp only [Hypergraph.mem_mapSet_iff, Set.mem_iUnion]
  exact ⟨fun ⟨x, ⟨i, hxi⟩, he⟩ ↦ ⟨i, x, hxi, he⟩, fun ⟨i, x, hxi, he⟩ ↦ ⟨x, ⟨i, hxi⟩, he⟩⟩

private lemma disjoint_mapSet_of_disjoint {γ : Type*} {G : Hypergraph α} {H' : Hypergraph γ}
    (e : V(G) ≃ V(H')) {s t : Set α} (hd : Disjoint s t) :
    Disjoint (Hypergraph.mapSet e s) (Hypergraph.mapSet e t) := by
  rw [Set.disjoint_left]
  rintro y hy1 hy2
  rw [Hypergraph.mem_mapSet_iff] at hy1 hy2
  rcases hy1 with ⟨x1, hx1, rfl⟩
  rcases hy2 with ⟨x2, hx2, h2⟩
  have h12 : x1 = x2 := e.injective (Subtype.ext h2.symm)
  exact Set.disjoint_left.mp hd hx1 (h12 ▸ hx2)

private def isoTransportComponent {γ : Type*} {G : Hypergraph α} {H' : Hypergraph γ}
    (φ : G.Iso H') (K : Hypergraph α) : Hypergraph γ where
  vertexSet := Hypergraph.mapSet φ.toEquiv V(K)
  edgeSet := Hypergraph.mapSet φ.toEquiv '' E(K)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨B, hB, rfl⟩ y hy
    rw [Hypergraph.mem_mapSet_iff] at hy ⊢
    rcases hy with ⟨x, hxB, rfl⟩
    exact ⟨x, K.mem_vertexSet_of_mem_edgeSet hB hxB, rfl⟩

private def isoComponentEquiv {γ : Type*} {G : Hypergraph α} {H' : Hypergraph γ}
    (φ : G.Iso H') (K : Hypergraph α) (hKV : V(K) ⊆ V(G)) :
    V(K) ≃ V(isoTransportComponent φ K) where
  toFun x := ⟨(φ.toEquiv ⟨x.1, hKV x.2⟩).1,
    (Hypergraph.mem_mapSet_iff φ.toEquiv).mpr ⟨⟨x.1, hKV x.2⟩, x.2, rfl⟩⟩
  invFun y :=
    ⟨(φ.toEquiv.symm ⟨y.1, Hypergraph.mapSet_subset_vertexSet φ.toEquiv V(K) y.2⟩).1, by
      obtain ⟨x, hxK, hxy⟩ := (Hypergraph.mem_mapSet_iff φ.toEquiv).mp y.2
      have heq : φ.toEquiv.symm ⟨y.1, Hypergraph.mapSet_subset_vertexSet φ.toEquiv V(K) y.2⟩ =
          x := by
        apply φ.toEquiv.injective
        rw [φ.toEquiv.apply_symm_apply]
        exact Subtype.ext hxy.symm
      rwa [heq]⟩
  left_inv x := Subtype.ext (by
    dsimp only
    have heq : φ.toEquiv.symm ⟨(φ.toEquiv ⟨x.1, hKV x.2⟩).1,
        Hypergraph.mapSet_subset_vertexSet φ.toEquiv V(K)
          ((Hypergraph.mem_mapSet_iff φ.toEquiv).mpr ⟨⟨x.1, hKV x.2⟩, x.2, rfl⟩)⟩ =
        ⟨x.1, hKV x.2⟩ := by
      apply φ.toEquiv.injective
      rw [φ.toEquiv.apply_symm_apply]
    exact congrArg Subtype.val heq)
  right_inv y := Subtype.ext (by
    dsimp only
    exact congrArg Subtype.val
      (φ.toEquiv.apply_symm_apply ⟨y.1, Hypergraph.mapSet_subset_vertexSet φ.toEquiv V(K) y.2⟩))

private def isoComponentIso {γ : Type*} {G : Hypergraph α} {H' : Hypergraph γ}
    (φ : G.Iso H') (K : Hypergraph α) (hKV : V(K) ⊆ V(G)) :
    K.Iso (isoTransportComponent φ K) where
  toEquiv := isoComponentEquiv φ K hKV
  map_edgeSet' := by
    change Hypergraph.mapSet (isoComponentEquiv φ K hKV) '' E(K) =
      Hypergraph.mapSet φ.toEquiv '' E(K)
    ext B'
    simp only [Set.mem_image]
    refine exists_congr fun B ↦ and_congr_right fun hB ↦ ?_
    have hmap :
        Hypergraph.mapSet (isoComponentEquiv φ K hKV) B = Hypergraph.mapSet φ.toEquiv B := by
      ext z
      simp only [Hypergraph.mem_mapSet_iff, isoComponentEquiv, Equiv.coe_fn_mk]
      exact ⟨fun ⟨x, hxB, hz⟩ ↦ ⟨⟨x.1, hKV x.2⟩, hxB, hz⟩,
        fun ⟨x, hxB, hz⟩ ↦ ⟨⟨x.1, K.mem_vertexSet_of_mem_edgeSet hB hxB⟩, hxB, hz⟩⟩
    rw [hmap]

/-- Constructibility is invariant under hypergraph isomorphism `Hypergraph.Iso`. -/
theorem IsConstructible.of_iso {γ : Type*} {H : Hypergraph α} (h : IsConstructible H) :
    ∀ {H' : Hypergraph γ}, H.Iso H' → IsConstructible H' := by
  induction h with
  | @classical A hA hne =>
    intro H' φ
    have hVfin : V(H').Finite := by
      have hfinA : Finite A := hA.to_subtype
      have hfinV : Finite V(classicalHypergraph A) := by
        simpa only [classicalHypergraph_vertexSet] using hfinA
      have hfinH' : Finite V(H') := (Equiv.finite_iff φ.toEquiv).mp hfinV
      exact @Set.toFinite γ V(H') hfinH'
    have hVne : V(H').Nonempty := by
      obtain ⟨a, ha⟩ := hne
      have haV : a ∈ V(classicalHypergraph A) := by rwa [classicalHypergraph_vertexSet]
      exact ⟨(φ.toEquiv ⟨a, haV⟩).1, (φ.toEquiv ⟨a, haV⟩).2⟩
    have hmapV : Hypergraph.mapSet φ.toEquiv A = V(H') := by
      refine Set.Subset.antisymm (Hypergraph.mapSet_subset_vertexSet φ.toEquiv A) fun y hy ↦ ?_
      refine (Hypergraph.mem_mapSet_iff φ.toEquiv).mpr ⟨φ.toEquiv.symm ⟨y, hy⟩, ?_, ?_⟩
      · simpa only [classicalHypergraph_vertexSet] using (φ.toEquiv.symm ⟨y, hy⟩).2
      · exact congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨y, hy⟩)
    have hEq : H' = classicalHypergraph V(H') := by
      ext x
      · rw [classicalHypergraph_vertexSet]
      · have hE := φ.map_edgeSet
        rw [classicalHypergraph_edgeSet, Set.image_singleton, hmapV] at hE
        simp [← hE]
    rw [hEq]
    exact IsConstructible.classical hVfin hVne
  | @horizontalSum k hk H hdisj _ ih =>
    intro H' φ
    have hsub : ∀ i : Fin k, V(H i) ⊆ V(Papers.arxiv_2401_11253.horizontalSum Finset.univ H) :=
      fun i x hx ↦ by
        rw [horizontalSum_vertexSet]
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, hx⟩
    let K : Fin k → Hypergraph γ := fun i ↦ isoTransportComponent φ (H i)
    have hKdisj : Pairwise (fun i j : Fin k ↦ Disjoint V(K i) V(K j)) := fun i j hij ↦
      disjoint_mapSet_of_disjoint φ.toEquiv (hdisj hij)
    have hKconstr : ∀ i : Fin k, IsConstructible (K i) := fun i ↦
      ih i (isoComponentIso φ (H i) (hsub i))
    have hEq : H' = Papers.arxiv_2401_11253.horizontalSum Finset.univ K := by
      ext x
      · have hV : V(Papers.arxiv_2401_11253.horizontalSum Finset.univ K) =
            Hypergraph.mapSet φ.toEquiv
              V(Papers.arxiv_2401_11253.horizontalSum Finset.univ H) := by
          simp only [horizontalSum_vertexSet, Finset.mem_univ, Set.iUnion_true]
          exact (mapSet_iUnion φ.toEquiv fun i ↦ V(H i)).symm
        rw [hV]
        refine ⟨fun hx ↦ ?_, fun hx ↦ Hypergraph.mapSet_subset_vertexSet φ.toEquiv _ hx⟩
        rw [Hypergraph.mem_mapSet_iff]
        exact ⟨φ.toEquiv.symm ⟨x, hx⟩, (φ.toEquiv.symm ⟨x, hx⟩).2,
          congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨x, hx⟩)⟩
      · have hE := φ.map_edgeSet
        rw [← hE]
        simp only [horizontalSum_edgeSet, Finset.mem_univ, Set.iUnion_true, Set.mem_image,
          Set.mem_iUnion]
        exact ⟨fun ⟨B, ⟨i, hBi⟩, hBx⟩ ↦ ⟨i, B, hBi, hBx⟩,
          fun ⟨i, B, hBi, hBx⟩ ↦ ⟨B, ⟨i, hBi⟩, hBx⟩⟩
    rw [hEq]
    exact IsConstructible.horizontalSum hk K hKdisj hKconstr
  | @directProd k hk H hdisj _ ih =>
    intro H' φ
    have hsub : ∀ i : Fin k, V(H i) ⊆ V(Papers.arxiv_2401_11253.directProd Finset.univ H) :=
      fun i x hx ↦ by
        rw [directProd_vertexSet]
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, hx⟩
    let K : Fin k → Hypergraph γ := fun i ↦ isoTransportComponent φ (H i)
    have hKdisj : Pairwise (fun i j : Fin k ↦ Disjoint V(K i) V(K j)) := fun i j hij ↦
      disjoint_mapSet_of_disjoint φ.toEquiv (hdisj hij)
    have hKconstr : ∀ i : Fin k, IsConstructible (K i) := fun i ↦
      ih i (isoComponentIso φ (H i) (hsub i))
    have hEq : H' = Papers.arxiv_2401_11253.directProd Finset.univ K := by
      ext x
      · have hV : V(Papers.arxiv_2401_11253.directProd Finset.univ K) =
            Hypergraph.mapSet φ.toEquiv
              V(Papers.arxiv_2401_11253.directProd Finset.univ H) := by
          simp only [directProd_vertexSet, Finset.mem_univ, Set.iUnion_true]
          exact (mapSet_iUnion φ.toEquiv fun i ↦ V(H i)).symm
        rw [hV]
        refine ⟨fun hx ↦ ?_, fun hx ↦ Hypergraph.mapSet_subset_vertexSet φ.toEquiv _ hx⟩
        rw [Hypergraph.mem_mapSet_iff]
        exact ⟨φ.toEquiv.symm ⟨x, hx⟩, (φ.toEquiv.symm ⟨x, hx⟩).2,
          congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨x, hx⟩)⟩
      · have hE := φ.map_edgeSet
        rw [← hE]
        simp only [mem_directProd_edgeSet_iff, Finset.mem_univ, Set.iUnion_true, true_imp_iff,
          Set.mem_image]
        constructor
        · rintro ⟨B, ⟨C, hC, rfl⟩, rfl⟩
          refine ⟨fun i ↦ Hypergraph.mapSet φ.toEquiv (C i),
            fun i ↦ ⟨C i, hC i, rfl⟩, mapSet_iUnion φ.toEquiv C⟩
        · rintro ⟨D, hD, rfl⟩
          choose C hCE hCD using hD
          refine ⟨⋃ i, C i, ⟨C, hCE, rfl⟩, ?_⟩
          rw [mapSet_iUnion φ.toEquiv C]
          exact Set.iUnion_congr fun i ↦ hCD i
    rw [hEq]
    exact IsConstructible.directProd hk K hKdisj hKconstr

end ConstructibleClass

section ConstructibleProbAndMLE

variable {α : Type*}

/-- Every constructible hypergraph admits a probability assignment `p` that is strictly positive
on every outcome `x ∈ V(H)`. -/
theorem IsConstructible.exists_pos_isProb {H : Hypergraph α} (h : IsConstructible H) :
    ∃ p : α → ℝ, IsProb H p ∧ ∀ x ∈ V(H), 0 < p x := by
  classical
  induction h with
  | classical hA hne =>
    have hcard_pos : 0 < (hA.toFinset.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (hA.toFinset_nonempty.mpr hne)
    refine ⟨fun _ ↦ 1 / (hA.toFinset.card : ℝ), ?_, fun _ _ ↦ div_pos one_pos hcard_pos⟩
    rw [isProb_classical_iff hA]
    refine ⟨fun _ _ ↦ ⟨div_nonneg zero_le_one hcard_pos.le,
        div_le_one_of_le₀ (by exact_mod_cast Finset.card_pos.mpr (hA.toFinset_nonempty.mpr hne))
          hcard_pos.le⟩, ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne']
  | @horizontalSum k hk H hdisj hH ih =>
    choose w hw_prob hw_pos using ih
    let p : α → ℝ := fun x ↦ if hx : ∃ i : Fin k, x ∈ V(H i) then w hx.choose x else 0
    have hp_eq : ∀ i : Fin k, Set.EqOn p (w i) V(H i) := by
      intro i x hx
      have hex : ∃ j : Fin k, x ∈ V(H j) := ⟨i, hx⟩
      have hj : hex.choose = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) hex.choose_spec hx
      simp only [p, hex, ↓reduceDIte]
      rw [hj]
    refine ⟨p, (isProb_horizontalSum_iff H).mpr fun i _ ↦ ?_, fun x hx ↦ ?_⟩
    · exact (IsProb.congr (hp_eq i)).mpr (hw_prob i)
    · rw [horizontalSum_vertexSet, Set.mem_iUnion₂] at hx
      rcases hx with ⟨i, _, hxi⟩
      rw [hp_eq i hxi]
      exact hw_pos i x hxi
  | @directProd k hk H hdisj hH ih =>
    choose w hw_prob hw_pos using ih
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    let u : Fin k → ℝ := fun _ ↦ (1 : ℝ) / k
    have hu_nn : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ u i := fun _ _ ↦
      div_nonneg zero_le_one hk_pos.le
    have hu_sum : ∑ i : Fin k, u i = 1 := by
      simp only [u, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hk_pos.ne']
    have hOut : ∀ i ∈ (Finset.univ : Finset (Fin k)), IsOutcomeHypergraph (H i) :=
      fun i _ ↦ (hH i).isOutcomeHypergraph
    have hdisj' : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
        (fun i ↦ V(H i)) := fun i _ j _ hij ↦ hdisj hij
    have hp_glue := isProb_directProd_glue hOut hdisj' hu_nn hu_sum fun i _ ↦ hw_prob i
    dsimp only at hp_glue
    rcases hp_glue with ⟨hp_prob, _, hp_eq⟩
    refine ⟨_, hp_prob, fun x hx ↦ ?_⟩
    rw [directProd_vertexSet, Set.mem_iUnion₂] at hx
    rcases hx with ⟨i, hi, hxi⟩
    rw [hp_eq i hi x hxi]
    exact mul_pos (div_pos one_pos hk_pos) (hw_pos i x hxi)

/-- Every constructible hypergraph admits an MLE for arbitrary sample frequencies `n : α → ℕ`. -/
theorem IsConstructible.exists_isMLE {H : Hypergraph α} (h : IsConstructible H) (n : α → ℕ) :
    ∃ p : α → ℝ, IsMLE H n p := by
  obtain ⟨p₀, hp₀, _⟩ := h.exists_pos_isProb
  exact (exists_isMLE_iff_exists_isProb h.isOutcomeHypergraph.vertexSet_finite n).mpr ⟨p₀, hp₀⟩

/-- **Main constructible MLE existence and uniqueness theorem** (Section 9
`\label{s:constructible}`, lines 637–640):
on any constructible outcome hypergraph `H` with strictly positive frequencies `0 < n x` for all
outcomes `x ∈ V(H)`, there exists a unique bundled probability state `s : ProbState H` that is a
maximum likelihood estimator for `n`. -/
theorem IsConstructible.existsUnique_probState_isMLE {H : Hypergraph α} (h : IsConstructible H)
    {n : α → ℕ} (hn : ∀ x ∈ V(H), 0 < n x) :
    ∃! s : ProbState H, s.IsMLE n :=
  existsUnique_probState_isMLE_of_forall_pos h.isOutcomeHypergraph.vertexSet_finite hn
    h.exists_pos_isProb

end ConstructibleProbAndMLE

section LowEdgeCountConstructible

variable {α : Type*}

/-- Any finite non-empty outcome hypergraph with a single edge is constructible (`classical`). -/
theorem isConstructible_of_edgeSet_ncard_eq_one {H : Hypergraph α} (hH : IsOutcomeHypergraph H)
    (h1 : E(H).ncard = 1) : IsConstructible H := by
  obtain ⟨B, hEB⟩ := Set.ncard_eq_one.mp h1
  have hVB : V(H) = B := by
    rw [← hH.sUnion_edgeSet, hEB, Set.sUnion_singleton]
  have hEq : H = classicalHypergraph V(H) := by
    ext x
    · rw [classicalHypergraph_vertexSet]
    · rw [classicalHypergraph_edgeSet, hEB, hVB]
  rw [hEq]
  exact IsConstructible.classical hH.vertexSet_finite hH.vertexSet_nonempty

/-- Any linear outcome hypergraph satisfying `(G1)` with two operations (`E(H).ncard = 2`) is
constructible (either a horizontal sum of two classical models if disjoint, or a direct product of
`singleOutcome e` with a horizontal sum of two classical models if intersecting at `e`). -/
theorem isConstructible_of_isLinear_hasBlockDiffTwo_of_edgeSet_ncard_eq_two {H : Hypergraph α}
    (hH : IsOutcomeHypergraph H) (hlin : H.IsLinear) (hg1 : HasBlockDiffTwo H)
    (h2 : E(H).ncard = 2) : IsConstructible H := by
  classical
  rw [Hypergraph.isLinear_def] at hlin
  rw [hasBlockDiffTwo_iff] at hg1
  obtain ⟨B₁, B₂, hne, hE⟩ := Set.ncard_eq_two.mp h2
  have hB₁E : B₁ ∈ E(H) := hE ▸ Set.mem_insert B₁ {B₂}
  have hB₂E : B₂ ∈ E(H) := hE ▸ Set.mem_insert_of_mem B₁ rfl
  have hB₁fin : B₁.Finite := hH.finite_of_mem_edgeSet hB₁E
  have hB₂fin : B₂.Finite := hH.finite_of_mem_edgeSet hB₂E
  have hV : V(H) = B₁ ∪ B₂ := by
    rw [← hH.sUnion_edgeSet, hE, Set.sUnion_insert, Set.sUnion_singleton]
  by_cases hdisj : Disjoint B₁ B₂
  · let F : Fin 2 → Hypergraph α := ![classicalHypergraph B₁, classicalHypergraph B₂]
    have hFdisj : Pairwise (fun i j : Fin 2 ↦ Disjoint V(F i) V(F j)) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simpa [F] using hdisj
      · simpa [F] using hdisj.symm
      · exact (hij rfl).elim
    have hFcon : ∀ i : Fin 2, IsConstructible (F i) := fun i ↦ by
      fin_cases i
      · exact IsConstructible.classical hB₁fin (hH.nonempty_of_mem_edgeSet hB₁E)
      · exact IsConstructible.classical hB₂fin (hH.nonempty_of_mem_edgeSet hB₂E)
    have hEq : H = horizontalSum Finset.univ F := by
      ext x
      · simp only [horizontalSum_vertexSet, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion,
          Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          classicalHypergraph_vertexSet, F]
        rw [hV, Set.mem_union]
      · simp only [horizontalSum_edgeSet, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion,
          Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          classicalHypergraph_edgeSet, F]
        rw [hE]
        simp [Set.mem_insert_iff]
    rw [hEq]
    exact IsConstructible.horizontalSum (by decide : 0 < 2) F hFdisj hFcon
  · rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨e, heB₁, heB₂⟩ := hdisj
    have hB₁_eq : B₁ \ B₂ = B₁ \ {e} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx1, fun hxe ↦ hx2 (hxe ▸ heB₂)⟩,
        fun ⟨hx1, hxe⟩ ↦ ⟨hx1, fun hx2 ↦ hxe (hlin hB₁E hB₂E hne ⟨hx1, hx2⟩ ⟨heB₁, heB₂⟩)⟩⟩
    have hB₂_eq : B₂ \ B₁ = B₂ \ {e} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hx2, hx1⟩ ↦ ⟨hx2, fun hxe ↦ hx1 (hxe ▸ heB₁)⟩,
        fun ⟨hx2, hxe⟩ ↦ ⟨hx2, fun hx1 ↦ hxe (hlin hB₁E hB₂E hne ⟨hx1, hx2⟩ ⟨heB₁, heB₂⟩)⟩⟩
    have hD₁_ne : (B₁ \ {e}).Nonempty := by
      rw [← hB₁_eq]
      have hcard := hg1 hB₁E hB₂E hne
      exact Set.nonempty_of_ncard_ne_zero (by omega)
    have hD₂_ne : (B₂ \ {e}).Nonempty := by
      rw [← hB₂_eq]
      have hcard := hg1 hB₂E hB₁E hne.symm
      exact Set.nonempty_of_ncard_ne_zero (by omega)
    have hD_disj : Disjoint (B₁ \ {e}) (B₂ \ {e}) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hxe : x = e := hlin hB₁E hB₂E hne ⟨hx1.1, hx2.1⟩ ⟨heB₁, heB₂⟩
      exact hx1.2 hxe
    let M : Fin 2 → Hypergraph α :=
      ![classicalHypergraph (B₁ \ {e}), classicalHypergraph (B₂ \ {e})]
    have hMdisj : Pairwise (fun i j : Fin 2 ↦ Disjoint V(M i) V(M j)) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simpa [M] using hD_disj
      · simpa [M] using hD_disj.symm
      · exact (hij rfl).elim
    have hMcon : ∀ i : Fin 2, IsConstructible (M i) := fun i ↦ by
      fin_cases i
      · exact IsConstructible.classical (hB₁fin.subset Set.sdiff_subset) hD₁_ne
      · exact IsConstructible.classical (hB₂fin.subset Set.sdiff_subset) hD₂_ne
    let P : Fin 2 → Hypergraph α := ![singleOutcome e, horizontalSum Finset.univ M]
    have hPdisj : Pairwise (fun i j : Fin 2 ↦ Disjoint V(P i) V(P j)) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simp [P, M]
      · simp [P, M, Set.disjoint_right]
      · exact (hij rfl).elim
    have hPcon : ∀ i : Fin 2, IsConstructible (P i) := fun i ↦ by
      fin_cases i
      · exact isConstructible_singleOutcome e
      · exact IsConstructible.horizontalSum (by decide : 0 < 2) M hMdisj hMcon
    have hEq : H = directProd Finset.univ P := by
      ext x
      · simp only [directProd_vertexSet, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion,
          Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, singleOutcome_vertexSet,
          horizontalSum_vertexSet, classicalHypergraph_vertexSet, P, M, hV]
        constructor
        · rintro (hx1 | hx2)
          · by_cases hxe : x = e
            · exact Or.inl hxe
            · exact Or.inr (Or.inl ⟨hx1, hxe⟩)
          · by_cases hxe : x = e
            · exact Or.inl hxe
            · exact Or.inr (Or.inr ⟨hx2, hxe⟩)
        · rintro (rfl | (⟨hx1, _⟩ | ⟨hx2, _⟩))
          · exact Or.inl heB₁
          · exact Or.inl hx1
          · exact Or.inr hx2
      · simp only [mem_directProd_edgeSet_iff, Finset.mem_univ, Set.iUnion_true, true_imp_iff,
          Fin.forall_fin_two, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          singleOutcome_edgeSet, horizontalSum_edgeSet, Set.mem_singleton_iff, Set.mem_iUnion,
          classicalHypergraph_edgeSet, P, M]
        rw [hE]
        constructor
        · rintro (hx | hx)
          · refine ⟨![{e}, B₁ \ {e}], ⟨rfl, Or.inl rfl⟩, ?_⟩
            rw [hx]
            ext y
            simp only [Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_sdiff]
            by_cases hy : y = e <;> simp [hy, heB₁]
          · refine ⟨![{e}, B₂ \ {e}], ⟨rfl, Or.inr rfl⟩, ?_⟩
            rw [hx]
            ext y
            simp only [Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_sdiff]
            by_cases hy : y = e <;> simp [hy, heB₂]
        · rintro ⟨C, ⟨hC0, (hC1 | hC1)⟩, rfl⟩
          · left
            ext y
            simp only [Set.mem_iUnion, Fin.exists_fin_two, hC0, hC1, Set.mem_singleton_iff,
              Set.mem_sdiff]
            by_cases hy : y = e <;> simp [hy, heB₁]
          · right
            ext y
            simp only [Set.mem_iUnion, Fin.exists_fin_two, hC0, hC1, Set.mem_singleton_iff,
              Set.mem_sdiff]
            by_cases hy : y = e <;> simp [hy, heB₂]
    rw [hEq]
    exact IsConstructible.directProd (by decide : 0 < 2) P hPdisj hPcon

/-- Every linear Greechie orthomodular lattice diagram with at most two operations is
constructible (context for Section 10, line 645). -/
theorem isConstructible_of_isLinearGreechieOML_of_edgeSet_ncard_le_two {H : Hypergraph α}
    (hH : IsLinearGreechieOML H) (hle : E(H).ncard ≤ 2) : IsConstructible H := by
  have h1 : 1 ≤ E(H).ncard :=
    Set.ncard_pos hH.isOutcomeHypergraph.edgeSet_finite |>.mpr
      hH.isOutcomeHypergraph.edgeSet_nonempty
  interval_cases hcard : E(H).ncard
  · exact isConstructible_of_edgeSet_ncard_eq_one hH.isOutcomeHypergraph hcard
  · exact isConstructible_of_isLinear_hasBlockDiffTwo_of_edgeSet_ncard_eq_two
      hH.isOutcomeHypergraph hH.isLinear hH.hasBlockDiffTwo hcard

end LowEdgeCountConstructible

end Papers.arxiv_2401_11253
