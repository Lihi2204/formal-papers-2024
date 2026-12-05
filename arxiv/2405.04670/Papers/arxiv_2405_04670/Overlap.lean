module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Lenoir, "Isomorphisms between random
   $d$-hypergraphs", arXiv:2405.04670 (v1), https://arxiv.org/abs/2405.04670v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04670.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fintype

/-!
# Combinatorial Second-Moment Overlap Decomposition and Algebraic Upper Bound

This module formalizes the combinatorial overlap expansion, three-event cylinder factorization,
relabelling reduction, self-overlap estimation, and combined algebraic upper bound for the second
moment $\mathbb{E}[W^2]$ of the common-tuple counting variable $W$ in Théo Lenoir,
*Isomorphisms between random $d$-hypergraphs*, `arXiv:2405.04670v1`, under standard Lean axioms:

1. **Image finsets and second-moment overlap partition**:
   `tupleImage`, `overlapTerm` ($S_m$ for $m \in \{0, \dots, \ell\}$), and the partition
   `integral_commonTupleCount_sq_eq_sum_overlapTerm` splitting $\mathbb{E}[W^2]$ into
   $S_0 + \sum_{m=1}^\ell S_m$ by the vertex overlap $|B \cap D|$.
2. **Disjoint-image contribution $S_0$**:
   conditional independence of induced hyperedge constraints when $B \cap D = \emptyset$ and
   $d \ge 1$, bijection of disjoint-image pairs $(B, D)$ with injective $2\ell$-tuples, exact
   evaluation `overlapTerm_zero_eq`, and geometric-mean bound `overlapTerm_zero_le`.
3. **Positive-overlap contribution $S_m$ and relabelling reduction**:
   canonical parametrization of pairs $(B, D)$ with $|B \cap D| = m$, three-event conditioning
   factorization on $\Gamma_2$, `selfOverlapSum` ($T_m$), vertex-permutation relabelling
   invariance, exact formula `overlapTerm_eq`, and upper bound `overlapTerm_le`.
4. **Self-overlap sum $T_m$ and combined second-moment algebraic bound**:
   overlap-size decomposition and cylinder factorization of $T_m$ yielding `selfOverlapSum_le`,
   and assembly into `integral_commonTupleCount_sq_le_algebraic`.

## Main declarations

- `Papers.arxiv_2405_04670.tupleImage`, `tupleImage_def`, `card_tupleImage`
- `Papers.arxiv_2405_04670.overlapTerm`, `overlapTerm_def`,
  `integral_commonTupleCount_sq_eq_sum_overlapTerm`
- `Papers.arxiv_2405_04670.overlapTerm_zero_eq`, `overlapTerm_zero_le`
- `Papers.arxiv_2405_04670.selfOverlapSum`, `selfOverlapSum_def`, `overlapTerm_eq`,
  `overlapTerm_le`
- `Papers.arxiv_2405_04670.selfOverlapSum_le`, `integral_commonTupleCount_sq_le_algebraic`

## Source correspondence

- `main.tex`, Section 3 (lines 305–369):
  - Lines 305–315 ($\mathbb{E}[W^2] = S_0 + \sum_{m=1}^\ell S_m$): `tupleImage`, `overlapTerm`,
    `overlapTerm_def`, `integral_commonTupleCount_sq_eq_sum_overlapTerm`.
  - Lines 316–319 (disjoint-image probability and Eq. `(6)`): `overlapTerm_zero_eq`,
    `overlapTerm_zero_le`.
  - Lines 323–356 (three-event intersection $\mathcal{E}_1 \cap \mathcal{E}_2 \cap \mathcal{E}_3$,
    relabelling reduction, and Eq. `(7)`): `selfOverlapSum`, `selfOverlapSum_def`,
    `overlapTerm_eq`, `overlapTerm_le`.
  - Lines 358–364 (self-overlap sum $T_m$ and Eq. `(8)`): `selfOverlapSum_le`.
  - Lines 366–369 (combined algebraic upper bound on $\mathbb{E}[W^2]$):
    `integral_commonTupleCount_sq_le_algebraic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_04670

open Finset MeasureTheory ProbabilityTheory

/-! ### 1. Tuple images and second-moment overlap partition -/

/-- Image finset $\{B(0), \dots, B(k - 1)\} \subseteq \mathrm{Fin}\,M$ of an injective $k$-tuple
$B : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,M$. -/
def tupleImage {k M : ℕ} (B : Fin k ↪ Fin M) : Finset (Fin M) :=
  (Finset.univ : Finset (Fin k)).map B

/-- Definitional unfolding of `tupleImage`. -/
theorem tupleImage_def {k M : ℕ} (B : Fin k ↪ Fin M) :
    tupleImage B = (Finset.univ : Finset (Fin k)).map B := rfl

/-- Membership in `tupleImage B` holds iff the vertex lies in the range of $B$. -/
@[simp, grind =]
theorem mem_tupleImage_iff {k M : ℕ} {B : Fin k ↪ Fin M} {x : Fin M} :
    x ∈ tupleImage B ↔ ∃ i : Fin k, B i = x := by
  simp [tupleImage_def]

/-- Every value $B(i)$ belongs to `tupleImage B`. -/
theorem apply_mem_tupleImage {k M : ℕ} (B : Fin k ↪ Fin M) (i : Fin k) :
    B i ∈ tupleImage B :=
  mem_tupleImage_iff.mpr ⟨i, rfl⟩

/-- The cardinality of `tupleImage B` for $B : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,M$ is
$k$. -/
@[simp, grind =]
theorem card_tupleImage {k M : ℕ} (B : Fin k ↪ Fin M) :
    #(tupleImage B) = k := by
  simp [tupleImage_def]

/-- The overlap size `#(tupleImage B ∩ tupleImage D)` of two injective $\ell$-tuples in `Fin N₁`
is at most $\ell$. -/
theorem card_tupleImage_inter_le {N₁ ℓ : ℕ} (B D : Fin ℓ ↪ Fin N₁) :
    #(tupleImage B ∩ tupleImage D) ≤ ℓ :=
  (Finset.card_le_card Finset.inter_subset_left).trans_eq (card_tupleImage B)

/-- Second-moment overlap contribution $S_m$ summing joint matching probabilities over all tuple
pairs $(B, D) \in \mathcal{A}_{N_1, \ell}^2$ with $|B \cap D| = m$ and
$(A, C) \in \mathcal{A}_{N_2, \ell}^2$. -/
noncomputable def overlapTerm (d N₁ N₂ ℓ m : ℕ) : ℝ :=
  ∑ B : Fin ℓ ↪ Fin N₁, ∑ D : Fin ℓ ↪ Fin N₁,
    if #(tupleImage B ∩ tupleImage D) = m then
      ∑ A : Fin ℓ ↪ Fin N₂, ∑ C : Fin ℓ ↪ Fin N₂,
        (pairMeasure d N₁ N₂).real
          {p | induceTuple p.1 B = induceTuple p.2 A ∧ induceTuple p.1 D = induceTuple p.2 C}
    else 0

/-- Definitional unfolding of `overlapTerm`. -/
theorem overlapTerm_def (d N₁ N₂ ℓ m : ℕ) :
    overlapTerm d N₁ N₂ ℓ m =
      ∑ B : Fin ℓ ↪ Fin N₁, ∑ D : Fin ℓ ↪ Fin N₁,
        if #(tupleImage B ∩ tupleImage D) = m then
          ∑ A : Fin ℓ ↪ Fin N₂, ∑ C : Fin ℓ ↪ Fin N₂,
            (pairMeasure d N₁ N₂).real
              {p | induceTuple p.1 B = induceTuple p.2 A ∧ induceTuple p.1 D = induceTuple p.2 C}
        else 0 := rfl

/-- Partition of the second moment $\mathbb{E}[W^2]$ according to the overlap size
$m = |B \cap D| \in \{0, \dots, \ell\}$:
$\mathbb{E}[W^2] = S_0 + \sum_{m=1}^\ell S_m$. -/
theorem integral_commonTupleCount_sq_eq_sum_overlapTerm (d N₁ N₂ ℓ : ℕ) :
    ∫ p, (commonTupleCount d N₁ N₂ ℓ p : ℝ) ^ 2 ∂(pairMeasure d N₁ N₂) =
      overlapTerm d N₁ N₂ ℓ 0 + ∑ m ∈ Finset.Icc 1 ℓ, overlapTerm d N₁ N₂ ℓ m := by
  let Pair := TauCeti.UniformHypergraph d (Fin N₁) × TauCeti.UniformHypergraph d (Fin N₂)
  have hpoint : ∀ p : Pair, (commonTupleCount d N₁ N₂ ℓ p : ℝ) ^ 2 =
      ∑ B : Fin ℓ ↪ Fin N₁, ∑ D : Fin ℓ ↪ Fin N₁,
        ∑ A : Fin ℓ ↪ Fin N₂, ∑ C : Fin ℓ ↪ Fin N₂,
          ({q : Pair | induceTuple q.1 B = induceTuple q.2 A ∧
              induceTuple q.1 D = induceTuple q.2 C}).indicator (1 : Pair → ℝ) p := by
    intro p
    rw [commonTupleCount_sq_eq_sum_ite]
    refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun D _ ↦
      Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun C _ ↦ ?_
    by_cases h : induceTuple p.1 B = induceTuple p.2 A ∧ induceTuple p.1 D = induceTuple p.2 C <;>
      simp [h]
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  simp_rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
    integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _)]
  have hIcc : insert 0 (Finset.Icc 1 ℓ) = Finset.range (ℓ + 1) := by
    ext m
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]
    omega
  have hnot0 : (0 : ℕ) ∉ Finset.Icc 1 ℓ := by simp
  conv_rhs => rw [← Finset.sum_insert (f := overlapTerm d N₁ N₂ ℓ) hnot0, hIcc]
  simp_rw [overlapTerm_def]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [Finset.sum_ite_eq]
  have hmem : #(tupleImage B ∩ tupleImage D) ∈ Finset.range (ℓ + 1) :=
    Finset.mem_range_succ_iff.mpr (card_tupleImage_inter_le B D)
  rw [ite_eq_left hmem]

/-! ### 2. Disjoint-image contribution $S_0$ -/

private def tupleEdgeSet {k M : ℕ} (d : ℕ) (I : Fin k ↪ Fin M) : Finset (Finset (Fin M)) :=
  ((Finset.univ : Finset (Fin k)).powersetCard d).map (Finset.mapEmbedding I).toEmbedding

private theorem card_tupleEdgeSet {k M : ℕ} (d : ℕ) (I : Fin k ↪ Fin M) :
    #(tupleEdgeSet d I) = k.choose d := by
  rw [tupleEdgeSet, Finset.card_map, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem card_eq_of_mem_tupleEdgeSet {d k M : ℕ} {I : Fin k ↪ Fin M}
    {e : Finset (Fin M)} (he : e ∈ tupleEdgeSet d I) : #e = d := by
  rcases Finset.mem_map.mp he with ⟨K, hK, rfl⟩
  simpa using (Finset.mem_powersetCard.mp hK).2

private theorem subset_tupleImage_of_mem_tupleEdgeSet {d k M : ℕ} {I : Fin k ↪ Fin M}
    {e : Finset (Fin M)} (he : e ∈ tupleEdgeSet d I) : e ⊆ tupleImage I := by
  rcases Finset.mem_map.mp he with ⟨K, _, rfl⟩
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
  exact apply_mem_tupleImage I i

private theorem disjoint_tupleEdgeSet_of_disjoint_tupleImage {d k₁ k₂ M : ℕ} (hd : 1 ≤ d)
    {B : Fin k₁ ↪ Fin M} {D : Fin k₂ ↪ Fin M} (hdisj : Disjoint (tupleImage B) (tupleImage D)) :
    Disjoint (tupleEdgeSet d B) (tupleEdgeSet d D) := by
  rw [Finset.disjoint_left]
  intro e heB heD
  have hne : e.Nonempty := Finset.card_pos.mp (by have := card_eq_of_mem_tupleEdgeSet heB; omega)
  rcases hne with ⟨x, hx⟩
  exact Finset.disjoint_left.mp hdisj
    (subset_tupleImage_of_mem_tupleEdgeSet heB hx)
    (subset_tupleImage_of_mem_tupleEdgeSet heD hx)

private theorem induceTuple_eq_iff_forall_tupleEdgeSet {d k M : ℕ}
    {G : TauCeti.UniformHypergraph d (Fin M)} {I : Fin k ↪ Fin M}
    {H : TauCeti.UniformHypergraph d (Fin k)} :
    induceTuple G I = H ↔
      ∀ e ∈ tupleEdgeSet d I, (e ∈ G.edges ↔ ∃ K ∈ H.edges, K.map I = e) := by
  rw [TauCeti.UniformHypergraph.ext_iff, Finset.ext_iff]
  simp only [mem_induceTuple_edges_iff]
  refine ⟨fun h e he ↦ ?_, fun h K ↦ ?_⟩
  · rcases Finset.mem_map.mp he with ⟨K, _, rfl⟩
    change K.map I ∈ G.edges ↔ ∃ K' ∈ H.edges, K'.map I = K.map I
    rw [h K]
    exact ⟨fun hKH ↦ ⟨K, hKH, rfl⟩,
      fun ⟨K', hK'H, hEq⟩ ↦ (Finset.mapEmbedding I).injective hEq ▸ hK'H⟩
  · by_cases hKd : #K = d
    · have hKS : K.map I ∈ tupleEdgeSet d I :=
        Finset.mem_map.mpr ⟨K, Finset.mem_powersetCard_univ.mpr hKd, rfl⟩
      rw [h (K.map I) hKS]
      exact ⟨fun ⟨K', hK'H, hEq⟩ ↦ (Finset.mapEmbedding I).injective hEq ▸ hK'H,
        fun hKH ↦ ⟨K, hKH, rfl⟩⟩
    · refine ⟨fun hG ↦ ?_, fun hH ↦ absurd (H.edge_card K hH) hKd⟩
      have hc := G.edge_card (K.map I) hG
      rw [Finset.card_map] at hc
      exact absurd hc hKd

private theorem pairMeasure_real_disjoint_tupleImage {d N₁ N₂ ℓ : ℕ} (hd : 1 ≤ d)
    {B D : Fin ℓ ↪ Fin N₁} (hdisj : Disjoint (tupleImage B) (tupleImage D))
    (A C : Fin ℓ ↪ Fin N₂) :
    (pairMeasure d N₁ N₂).real
      {p | induceTuple p.1 B = induceTuple p.2 A ∧ induceTuple p.1 D = induceTuple p.2 C} =
      (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 := by
  rw [pairMeasure_real_eq_integral_snd]
  have hfiber : ∀ G₂ : TauCeti.UniformHypergraph d (Fin N₂),
      (uniformHypergraphMeasure d (Fin N₁)).real
        {G₁ | induceTuple G₁ B = induceTuple G₂ A ∧ induceTuple G₁ D = induceTuple G₂ C} =
        (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 := by
    intro G₂
    let S_B := tupleEdgeSet d B
    let S_D := tupleEdgeSet d D
    have hdisjE : Disjoint S_B S_D := disjoint_tupleEdgeSet_of_disjoint_tupleImage hd hdisj
    let P : Finset (Fin N₁) → Prop := fun e ↦
      if e ∈ S_B then ∃ K ∈ (induceTuple G₂ A).edges, K.map B = e
      else ∃ K ∈ (induceTuple G₂ C).edges, K.map D = e
    have hev : {G₁ : TauCeti.UniformHypergraph d (Fin N₁) |
        induceTuple G₁ B = induceTuple G₂ A ∧ induceTuple G₁ D = induceTuple G₂ C} =
        {G₁ | ∀ e ∈ S_B ∪ S_D, (e ∈ G₁.edges ↔ P e)} := by
      ext G₁
      simp only [Set.mem_ofPred_eq, induceTuple_eq_iff_forall_tupleEdgeSet]
      refine ⟨fun ⟨hB, hD⟩ e he ↦ ?_, fun h ↦ ⟨fun e heB ↦ ?_, fun e heD ↦ ?_⟩⟩
      · rcases Finset.mem_union.mp he with heB | heD
        · dsimp only [P]
          rw [ite_eq_left heB]
          exact hB e heB
        · have hnotB : e ∉ S_B := Finset.disjoint_right.mp hdisjE heD
          dsimp only [P]
          rw [ite_eq_right hnotB]
          exact hD e heD
      · have h1 := h e (Finset.mem_union_left _ heB)
        dsimp only [P] at h1
        rwa [ite_eq_left heB] at h1
      · have hnotB : e ∉ S_B := Finset.disjoint_right.mp hdisjE heD
        have h1 := h e (Finset.mem_union_right _ heD)
        dsimp only [P] at h1
        rwa [ite_eq_right hnotB] at h1
    have hSd : ∀ e ∈ S_B ∪ S_D, #e = d := by
      intro e he
      rcases Finset.mem_union.mp he with heB | heD
      · exact card_eq_of_mem_tupleEdgeSet heB
      · exact card_eq_of_mem_tupleEdgeSet heD
    rw [hev, uniformHypergraphMeasure_real_edge_constraints hSd P,
      Finset.card_union_of_disjoint hdisjE, card_tupleEdgeSet, card_tupleEdgeSet, ← two_mul,
      mul_comm 2, pow_mul, inv_pow]
  simp_rw [Set.mem_ofPred_eq, hfiber]
  simp

private def disjointTupleEquiv (N₁ ℓ : ℕ) :
    {BD : (Fin ℓ ↪ Fin N₁) × (Fin ℓ ↪ Fin N₁) // Disjoint (tupleImage BD.1) (tupleImage BD.2)} ≃
      (Fin (2 * ℓ) ↪ Fin N₁) := by
  let eFin : Fin ℓ ⊕ Fin ℓ ≃ Fin (2 * ℓ) :=
    finSumFinEquiv.trans (finCongr (two_mul ℓ).symm)
  refine
    { toFun := fun ⟨⟨B, D⟩, hdisj⟩ ↦
        eFin.symm.toEmbedding.trans
          ⟨Sum.elim B D, by
            rintro (i | i) (j | j) hij
            · exact congrArg Sum.inl (B.injective hij)
            · exfalso
              change B i = D j at hij
              exact Finset.disjoint_left.mp hdisj (apply_mem_tupleImage B i)
                (hij ▸ apply_mem_tupleImage D j)
            · exfalso
              change D i = B j at hij
              exact Finset.disjoint_left.mp hdisj (hij.symm ▸ apply_mem_tupleImage B j)
                (apply_mem_tupleImage D i)
            · exact congrArg Sum.inr (D.injective hij)⟩
      invFun := fun F ↦
        let B : Fin ℓ ↪ Fin N₁ :=
          (Function.Embedding.inl (α := Fin ℓ) (β := Fin ℓ)).trans (eFin.toEmbedding.trans F)
        let D : Fin ℓ ↪ Fin N₁ :=
          (Function.Embedding.inr (α := Fin ℓ) (β := Fin ℓ)).trans (eFin.toEmbedding.trans F)
        ⟨(B, D), by
          rw [Finset.disjoint_left]
          intro x hxB hxD
          rcases mem_tupleImage_iff.mp hxB with ⟨i, rfl⟩
          rcases mem_tupleImage_iff.mp hxD with ⟨j, hj⟩
          have heq : eFin (Sum.inl i) = eFin (Sum.inr j) := F.injective hj.symm
          exact Sum.inl_ne_inr (eFin.injective heq)⟩
      left_inv := fun ⟨⟨B, D⟩, _⟩ ↦ by
        apply Subtype.ext
        refine Prod.ext (DFunLike.ext _ _ fun i ↦ ?_) (DFunLike.ext _ _ fun i ↦ ?_)
        · change Sum.elim B D (eFin.symm (eFin (Sum.inl i))) = B i
          rw [eFin.symm_apply_apply]
          rfl
        · change Sum.elim B D (eFin.symm (eFin (Sum.inr i))) = D i
          rw [eFin.symm_apply_apply]
          rfl
      right_inv := fun F ↦ by
        apply DFunLike.ext
        intro k
        obtain ⟨s, rfl⟩ := eFin.surjective k
        cases s <;> simp }

private theorem card_disjoint_tupleImage (N₁ ℓ : ℕ) :
    #(Finset.univ.filter fun BD : (Fin ℓ ↪ Fin N₁) × (Fin ℓ ↪ Fin N₁) ↦
        #(tupleImage BD.1 ∩ tupleImage BD.2) = 0) =
      N₁.descFactorial (2 * ℓ) := by
  have hiff : ∀ BD : (Fin ℓ ↪ Fin N₁) × (Fin ℓ ↪ Fin N₁),
      #(tupleImage BD.1 ∩ tupleImage BD.2) = 0 ↔ Disjoint (tupleImage BD.1) (tupleImage BD.2) := by
    intro BD
    rw [Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]
  simp_rw [hiff]
  rw [← Fintype.card_subtype, Fintype.card_congr (disjointTupleEquiv N₁ ℓ), card_embedding_fin]

/-- Exact formula for the disjoint-image second-moment term $S_0$: for $d \ge 1$,
$S_0 = (N_1)_{2\ell} (N_2)_\ell^2 2^{-2\binom{\ell}{d}}$. -/
theorem overlapTerm_zero_eq {d : ℕ} (hd : 1 ≤ d) (N₁ N₂ ℓ : ℕ) :
    overlapTerm d N₁ N₂ ℓ 0 =
      (N₁.descFactorial (2 * ℓ) : ℝ) * (N₂.descFactorial ℓ : ℝ) ^ 2 *
        (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 := by
  rw [overlapTerm_def, ← Fintype.sum_prod_type']
  have hcongr : ∀ BD ∈ (Finset.univ : Finset ((Fin ℓ ↪ Fin N₁) × (Fin ℓ ↪ Fin N₁))),
      (if #(tupleImage BD.1 ∩ tupleImage BD.2) = 0 then
        ∑ A : Fin ℓ ↪ Fin N₂, ∑ C : Fin ℓ ↪ Fin N₂,
          (pairMeasure d N₁ N₂).real
            {p | induceTuple p.1 BD.1 = induceTuple p.2 A ∧
              induceTuple p.1 BD.2 = induceTuple p.2 C}
      else 0) =
      if #(tupleImage BD.1 ∩ tupleImage BD.2) = 0 then
        (N₂.descFactorial ℓ : ℝ) ^ 2 * (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2
      else 0 := by
    intro BD _
    split_ifs with h0
    · have hdisj : Disjoint (tupleImage BD.1) (tupleImage BD.2) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
      simp_rw [pairMeasure_real_disjoint_tupleImage hd hdisj, Finset.sum_const, Finset.card_univ,
        card_embedding_fin, nsmul_eq_mul]
      ring
    · rfl
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, Finset.sum_const,
    card_disjoint_tupleImage, nsmul_eq_mul, mul_assoc]

/-- Upper bound on the disjoint-image second-moment term $S_0$: for $d \ge 1$ and $N_2 \ge 1$,
$S_0 \le N^{4\ell} \left(\frac{(N_2)_\ell}{N_2^\ell}\right)^2 2^{-2\binom{\ell}{d}}$ where
$N = \sqrt{N_1 N_2}$. -/
theorem overlapTerm_zero_le {d N₂ : ℕ} (hd : 1 ≤ d) (hN₂ : 1 ≤ N₂) (N₁ ℓ : ℕ) :
    overlapTerm d N₁ N₂ ℓ 0 ≤
      geomMeanSize N₁ N₂ ^ (4 * ℓ) * ((N₂.descFactorial ℓ : ℝ) / (N₂ : ℝ) ^ ℓ) ^ 2 *
        (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 := by
  rw [overlapTerm_zero_eq hd]
  have hN₂_ne : (N₂ : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (Nat.cast_ne_zero.mpr (by omega))
  have hgeom : geomMeanSize N₁ N₂ ^ (4 * ℓ) = (N₁ : ℝ) ^ (2 * ℓ) * (N₂ : ℝ) ^ (2 * ℓ) := by
    have h4 : 4 * ℓ = 2 * (2 * ℓ) := by ring
    rw [geomMeanSize_def, h4, pow_mul, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)), mul_pow]
  have hdesc : (N₁.descFactorial (2 * ℓ) : ℝ) ≤ (N₁ : ℝ) ^ (2 * ℓ) := by
    exact_mod_cast Nat.descFactorial_le_pow N₁ (2 * ℓ)
  have hpow2 : ((N₂ : ℝ) ^ ℓ) ^ 2 = (N₂ : ℝ) ^ (2 * ℓ) := by
    rw [← pow_mul, mul_comm]
  have hident : geomMeanSize N₁ N₂ ^ (4 * ℓ) * ((N₂.descFactorial ℓ : ℝ) / (N₂ : ℝ) ^ ℓ) ^ 2 =
      (N₁ : ℝ) ^ (2 * ℓ) * (N₂.descFactorial ℓ : ℝ) ^ 2 := by
    rw [hgeom, div_pow, hpow2]
    field_simp [hN₂_ne]
  rw [hident]
  gcongr

/-! ### 3. Positive-overlap contribution $S_m$ and relabelling reduction -/

/-- Order embeddings `Fin m ↪o Fin ℓ` correspond bijectively to $m$-element subsets of `Fin ℓ`. -/
private def orderEmbEquivPowersetCard (m ℓ : ℕ) :
    (Fin m ↪o Fin ℓ) ≃ {s : Finset (Fin ℓ) // #s = m} where
  toFun iEmb := ⟨tupleImage iEmb.toEmbedding, card_tupleImage iEmb.toEmbedding⟩
  invFun s := s.1.orderEmbOfFin s.2
  left_inv iEmb :=
    (Finset.orderEmbOfFin_unique' (card_tupleImage iEmb.toEmbedding)
      (fun p ↦ apply_mem_tupleImage iEmb.toEmbedding p)).symm
  right_inv s := by
    apply Subtype.ext
    exact Finset.map_orderEmbOfFin_univ s.1 s.2

private theorem card_orderEmb_fin (m ℓ : ℕ) :
    Fintype.card (Fin m ↪o Fin ℓ) = ℓ.choose m := by
  rw [Fintype.card_congr (orderEmbEquivPowersetCard m ℓ), card_subCardEq, Fintype.card_fin]

private def extendTupleFun {m ℓ M : ℕ}
    (jEmb : Fin m ↪ Fin ℓ) [DecidablePred (· ∈ tupleImage jEmb)]
    (jIso : Fin m ≃ tupleImage jEmb)
    (cIso : Fin (ℓ - m) ≃ (Finset.univ \ tupleImage jEmb : Finset (Fin ℓ)))
    (S : Finset (Fin M)) (u : Fin m ↪ Fin M)
    (g : Fin (ℓ - m) ↪ {x : Fin M // x ∉ S}) (k : Fin ℓ) : Fin M :=
  if hk : k ∈ tupleImage jEmb then u (jIso.symm ⟨k, hk⟩)
  else (g (cIso.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩)).1

/-- Bijection extending a prescribed injective partial assignment on `tupleImage jEmb` by an
injective assignment from the complement indices `Fin (ℓ - m)` into `{x : Fin M // x ∉ S}`. -/
private noncomputable def extendTupleEquiv {m ℓ M : ℕ}
    (jEmb : Fin m ↪ Fin ℓ) (S : Finset (Fin M))
    (u : Fin m ↪ Fin M) (hu : ∀ p : Fin m, u p ∈ S) :
    (Fin (ℓ - m) ↪ {x : Fin M // x ∉ S}) ≃
      {D : Fin ℓ ↪ Fin M //
        (∀ p : Fin m, D (jEmb p) = u p) ∧ ∀ k : Fin ℓ, D k ∈ S ↔ k ∈ tupleImage jEmb} := by
  classical
  let J := tupleImage jEmb
  let Jc : Finset (Fin ℓ) := Finset.univ \ J
  have hJc_card : #Jc = ℓ - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      card_tupleImage]
  let cEmb : Fin (ℓ - m) ↪o Fin ℓ := Jc.orderEmbOfFin hJc_card
  have hcEmb_mem : ∀ q : Fin (ℓ - m), cEmb q ∈ Jc := Finset.orderEmbOfFin_mem Jc hJc_card
  have hcEmb_notJ : ∀ q : Fin (ℓ - m), cEmb q ∉ J :=
    fun q ↦ (Finset.mem_sdiff.mp (hcEmb_mem q)).2
  let jIso : Fin m ≃ J :=
    Equiv.ofBijective (fun p ↦ ⟨jEmb p, apply_mem_tupleImage jEmb p⟩)
      ⟨fun p₁ p₂ h ↦ jEmb.injective (congrArg Subtype.val h),
       fun ⟨k, hk⟩ ↦ by
         rcases mem_tupleImage_iff.mp hk with ⟨p, rfl⟩
         exact ⟨p, rfl⟩⟩
  let cIso : Fin (ℓ - m) ≃ Jc := (Jc.orderIsoOfFin hJc_card).toEquiv
  have hfj : ∀ g p, extendTupleFun jEmb jIso cIso S u g (jEmb p) = u p := by
    intro g p
    have hmem : jEmb p ∈ tupleImage jEmb := apply_mem_tupleImage jEmb p
    rw [extendTupleFun, dite_eq_left hmem]
    exact congrArg u (jIso.symm_apply_apply p)
  have hfS : ∀ g k, extendTupleFun jEmb jIso cIso S u g k ∈ S ↔ k ∈ tupleImage jEmb := by
    intro g k
    by_cases hk : k ∈ tupleImage jEmb
    · rw [extendTupleFun, dite_eq_left hk]
      exact ⟨fun _ ↦ hk, fun _ ↦ hu _⟩
    · rw [extendTupleFun, dite_eq_right hk]
      exact ⟨fun hmem ↦ False.elim ((g _).2 hmem), fun hmem ↦ False.elim (hk hmem)⟩
  have hfinj : ∀ g, Function.Injective (extendTupleFun jEmb jIso cIso S u g) := by
    intro g k₁ k₂ heq
    by_cases hk₁ : k₁ ∈ tupleImage jEmb <;> by_cases hk₂ : k₂ ∈ tupleImage jEmb
    · rw [extendTupleFun, extendTupleFun, dite_eq_left hk₁, dite_eq_left hk₂] at heq
      have hsub := congrArg jIso (u.injective heq)
      rw [jIso.apply_symm_apply, jIso.apply_symm_apply] at hsub
      exact congrArg Subtype.val hsub
    · exfalso
      exact hk₂ ((hfS g k₂).mp (heq ▸ (hfS g k₁).mpr hk₁))
    · exfalso
      exact hk₁ ((hfS g k₁).mp (heq.symm ▸ (hfS g k₂).mpr hk₂))
    · rw [extendTupleFun, extendTupleFun, dite_eq_right hk₁, dite_eq_right hk₂] at heq
      have hsub := congrArg cIso (g.injective (Subtype.ext heq))
      rw [cIso.apply_symm_apply, cIso.apply_symm_apply] at hsub
      exact congrArg Subtype.val hsub
  refine
    { toFun := fun g ↦ ⟨⟨extendTupleFun jEmb jIso cIso S u g, hfinj g⟩, hfj g, hfS g⟩
      invFun := fun ⟨D, _, hDS⟩ ↦
        ⟨fun q ↦ ⟨D (cEmb q), fun hmem ↦ hcEmb_notJ q ((hDS (cEmb q)).mp hmem)⟩,
         fun q₁ q₂ h ↦ cEmb.injective (D.injective (congrArg Subtype.val h))⟩
      left_inv := fun g ↦ by
        apply DFunLike.ext
        intro q
        apply Subtype.ext
        have hnotJ : cEmb q ∉ tupleImage jEmb := hcEmb_notJ q
        have hcsymm : cIso.symm ⟨cEmb q, hcEmb_mem q⟩ = q := cIso.symm_apply_apply q
        change extendTupleFun jEmb jIso cIso S u g (cEmb q) = (g q).1
        rw [extendTupleFun, dite_eq_right hnotJ, hcsymm]
      right_inv := fun ⟨D, hDj, hDS⟩ ↦ by
        apply Subtype.ext
        apply DFunLike.ext
        intro k
        let gD : Fin (ℓ - m) ↪ {x : Fin M // x ∉ S} :=
          ⟨fun q ↦ ⟨D (cEmb q), fun hmem ↦ hcEmb_notJ q ((hDS (cEmb q)).mp hmem)⟩,
           fun q₁ q₂ h ↦ cEmb.injective (D.injective (congrArg Subtype.val h))⟩
        change extendTupleFun jEmb jIso cIso S u gD k = D k
        by_cases hk : k ∈ tupleImage jEmb
        · obtain ⟨p, hp⟩ := jIso.surjective ⟨k, hk⟩
          have hpk : jEmb p = k := congrArg Subtype.val hp
          subst hpk
          rw [hfj gD p, hDj p]
        · have hkJc : k ∈ Jc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
          rw [extendTupleFun, dite_eq_right hk]
          have hval : cEmb (cIso.symm ⟨k, hkJc⟩) = k := by
            rw [← Finset.coe_orderIsoOfFin_apply Jc hJc_card]
            exact congrArg Subtype.val ((Jc.orderIsoOfFin hJc_card).apply_symm_apply ⟨k, hkJc⟩)
          change D (cEmb (cIso.symm ⟨k, hkJc⟩)) = D k
          rw [hval] }

private theorem card_extendTuple {m ℓ M s : ℕ}
    (jEmb : Fin m ↪ Fin ℓ) (S : Finset (Fin M)) (hS : #S = s)
    (u : Fin m ↪ Fin M) (hu : ∀ p : Fin m, u p ∈ S) :
    #(Finset.univ.filter fun D : Fin ℓ ↪ Fin M ↦
        (∀ p : Fin m, D (jEmb p) = u p) ∧ ∀ k : Fin ℓ, D k ∈ S ↔ k ∈ tupleImage jEmb) =
      (M - s).descFactorial (ℓ - m) := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_congr (extendTupleEquiv jEmb S u hu)]
  have hSc : Fintype.card {x : Fin M // x ∉ S} = M - s := by
    have heq : Fintype.card {x : Fin M // x ∉ S} = #(Finset.univ \ S) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
          invFun := fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin, hS]
  let eSc : {x : Fin M // x ∉ S} ≃ Fin (M - s) :=
    (Fintype.equivFin _).trans (finCongr hSc)
  rw [Fintype.card_congr (Equiv.embeddingCongr (Equiv.refl _) eSc), card_embedding_fin]

/-- Each pair `(B, D)` with `#(tupleImage B ∩ tupleImage D) = m` determines a unique
`(iEmb : Fin m ↪o Fin ℓ)` and `(jEmb : Fin m ↪ Fin ℓ)` with `∀ p, B (iEmb p) = D (jEmb p)` and
`∀ k, D k ∈ tupleImage B ↔ k ∈ tupleImage jEmb`. -/
private theorem existsUnique_overlap_param {m ℓ N₁ : ℕ} {B D : Fin ℓ ↪ Fin N₁}
    (hcard : #(tupleImage B ∩ tupleImage D) = m) :
    ∃! ij : (Fin m ↪o Fin ℓ) × (Fin m ↪ Fin ℓ),
      (∀ p : Fin m, B (ij.1 p) = D (ij.2 p)) ∧
        ∀ k : Fin ℓ, D k ∈ tupleImage B ↔ k ∈ tupleImage ij.2 := by
  let I_set : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ B i ∈ tupleImage D
  have hI_map : I_set.map B = tupleImage B ∩ tupleImage D := by
    ext x
    simp only [I_set, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter, mem_tupleImage_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, ⟨j, hj⟩, rfl⟩
      exact ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
    · rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
      exact ⟨i, ⟨j, hj⟩, rfl⟩
  have hI_card : #I_set = m := by
    rw [← Finset.card_map B, hI_map, hcard]
  let iEmb : Fin m ↪o Fin ℓ := I_set.orderEmbOfFin hI_card
  have hi_mem : ∀ p : Fin m, B (iEmb p) ∈ tupleImage D := by
    intro p
    exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem I_set hI_card p)).2
  classical
  let jFun : Fin m → Fin ℓ := fun p ↦ (mem_tupleImage_iff.mp (hi_mem p)).choose
  have hj_spec : ∀ p : Fin m, D (jFun p) = B (iEmb p) :=
    fun p ↦ (mem_tupleImage_iff.mp (hi_mem p)).choose_spec
  have hj_inj : Function.Injective jFun := by
    intro p₁ p₂ hp
    have hBD : B (iEmb p₁) = B (iEmb p₂) := by rw [← hj_spec p₁, ← hj_spec p₂, hp]
    exact iEmb.injective (B.injective hBD)
  let jEmb : Fin m ↪ Fin ℓ := ⟨jFun, hj_inj⟩
  have hj_iff : ∀ k : Fin ℓ, D k ∈ tupleImage B ↔ k ∈ tupleImage jEmb := by
    intro k
    refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
    · rcases mem_tupleImage_iff.mp hk with ⟨i, hi⟩
      have hiI : i ∈ I_set :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, mem_tupleImage_iff.mpr ⟨k, hi.symm⟩⟩
      have hi_range : i ∈ tupleImage iEmb.toEmbedding := by
        rw [tupleImage_def, Finset.map_orderEmbOfFin_univ]
        exact hiI
      rcases mem_tupleImage_iff.mp hi_range with ⟨p, hp⟩
      refine mem_tupleImage_iff.mpr ⟨p, D.injective ?_⟩
      change D (jFun p) = D k
      rw [hj_spec p, ← hi]
      exact congrArg B hp
    · rcases mem_tupleImage_iff.mp hk with ⟨p, rfl⟩
      change D (jFun p) ∈ tupleImage B
      rw [hj_spec p]
      exact apply_mem_tupleImage B (iEmb p)
  refine ⟨(iEmb, jEmb), ⟨fun p ↦ (hj_spec p).symm, hj_iff⟩, ?_⟩
  rintro ⟨iEmb', jEmb'⟩ ⟨heq', hiff'⟩
  have hi_sub : ∀ p : Fin m, iEmb' p ∈ I_set := by
    intro p
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [heq' p]
    exact apply_mem_tupleImage D (jEmb' p)
  have hi_eq : iEmb' = iEmb := Finset.orderEmbOfFin_unique' hI_card hi_sub
  subst hi_eq
  refine Prod.ext rfl ?_
  apply DFunLike.ext
  intro p
  exact D.injective ((heq' p).symm.trans (hj_spec p).symm)

private theorem card_inter_eq_of_overlap_param {m ℓ N₁ : ℕ} {B D : Fin ℓ ↪ Fin N₁}
    {iEmb : Fin m ↪o Fin ℓ} {jEmb : Fin m ↪ Fin ℓ}
    (heq : ∀ p : Fin m, B (iEmb p) = D (jEmb p))
    (hiff : ∀ k : Fin ℓ, D k ∈ tupleImage B ↔ k ∈ tupleImage jEmb) :
    #(tupleImage B ∩ tupleImage D) = m := by
  have hinter : tupleImage B ∩ tupleImage D = (tupleImage jEmb).map D := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨hxB, hxD⟩
      rcases mem_tupleImage_iff.mp hxD with ⟨k, rfl⟩
      rcases mem_tupleImage_iff.mp ((hiff k).mp hxB) with ⟨p, rfl⟩
      exact ⟨jEmb p, apply_mem_tupleImage jEmb p, rfl⟩
    · rintro ⟨_, hk, rfl⟩
      rcases mem_tupleImage_iff.mp hk with ⟨p, rfl⟩
      exact ⟨heq p ▸ apply_mem_tupleImage B (iEmb p), apply_mem_tupleImage D (jEmb p)⟩
  rw [hinter, Finset.card_map, card_tupleImage]

private theorem card_powersetCard_filter_not_subset {m ℓ : ℕ} (d : ℕ) (jEmb : Fin m ↪ Fin ℓ) :
    #(((Finset.univ : Finset (Fin ℓ)).powersetCard d).filter (fun K ↦ ¬ K ⊆ tupleImage jEmb)) =
      ℓ.choose d - m.choose d := by
  have hsub :
      (((Finset.univ : Finset (Fin ℓ)).powersetCard d).filter (fun K ↦ K ⊆ tupleImage jEmb)) =
        (tupleImage jEmb).powersetCard d := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨_, hd⟩, h⟩ ↦ ⟨h, hd⟩, fun ⟨h, hd⟩ ↦ ⟨⟨Finset.subset_univ _, hd⟩, h⟩⟩
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin ℓ)).powersetCard d) (p := fun K ↦ K ⊆ tupleImage jEmb)
  rw [hsub, Finset.card_powersetCard, card_tupleImage, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin] at hpart
  omega

private theorem exists_preimage_finset_map {m ℓ : ℕ} {jEmb : Fin m ↪ Fin ℓ} {K : Finset (Fin ℓ)}
    (hKsub : K ⊆ tupleImage jEmb) : ∃ P₀ : Finset (Fin m), P₀.map jEmb = K := by
  refine ⟨Finset.univ.filter (fun p ↦ jEmb p ∈ K), ?_⟩
  ext k
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨p, hpK, hp⟩ ↦ hp ▸ hpK, fun hkK ↦ ?_⟩
  rcases mem_tupleImage_iff.mp (hKsub hkK) with ⟨p, rfl⟩
  exact ⟨p, hkK, rfl⟩

/-- Three-event joint probability formula on `pairMeasure`: when $B$ and $D$ overlap in $m$
vertices via $B \circ i = D \circ j$, conditioning on $\Gamma_2$ yields
$2^{-2\binom{\ell}{d} + \binom{m}{d}} \mathbb{P}(\Gamma_{2, A \circ i} = \Gamma_{2, C \circ j})$. -/
private theorem pairMeasure_real_overlap_param {d m ℓ N₁ N₂ : ℕ} (hm : m ≤ ℓ)
    {B D : Fin ℓ ↪ Fin N₁} {iEmb : Fin m ↪o Fin ℓ} {jEmb : Fin m ↪ Fin ℓ}
    (heq : ∀ p : Fin m, B (iEmb p) = D (jEmb p))
    (hiff : ∀ k : Fin ℓ, D k ∈ tupleImage B ↔ k ∈ tupleImage jEmb)
    (A C : Fin ℓ ↪ Fin N₂) :
    (pairMeasure d N₁ N₂).real
      {p | induceTuple p.1 B = induceTuple p.2 A ∧ induceTuple p.1 D = induceTuple p.2 C} =
      (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 * (2 : ℝ) ^ m.choose d *
        (uniformHypergraphMeasure d (Fin N₂)).real
          {G₂ | induceTuple G₂ (iEmb.toEmbedding.trans A) =
            induceTuple G₂ (jEmb.trans C)} := by
  classical
  let E₂ : Set (TauCeti.UniformHypergraph d (Fin N₂)) :=
    {G₂ | induceTuple G₂ (iEmb.toEmbedding.trans A) = induceTuple G₂ (jEmb.trans C)}
  have hchoose_le : m.choose d ≤ ℓ.choose d := Nat.choose_le_choose d hm
  have hpow_alg : ((2 : ℝ) ^ (2 * ℓ.choose d - m.choose d))⁻¹ =
      (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 * (2 : ℝ) ^ m.choose d := by
    have hsub : 2 * ℓ.choose d - m.choose d + m.choose d = 2 * ℓ.choose d :=
      Nat.sub_add_cancel (by omega)
    have hne : (2 : ℝ) ^ (2 * ℓ.choose d - m.choose d) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hneℓ : (2 : ℝ) ^ ℓ.choose d ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [inv_eq_iff_eq_inv]
    field_simp [hne, hneℓ]
    rw [← pow_add, hsub, mul_comm 2, pow_mul]
  have hfiber : ∀ G₂ : TauCeti.UniformHypergraph d (Fin N₂),
      (uniformHypergraphMeasure d (Fin N₁)).real
        {G₁ | induceTuple G₁ B = induceTuple G₂ A ∧ induceTuple G₁ D = induceTuple G₂ C} =
        E₂.indicator (fun _ ↦ (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 * (2 : ℝ) ^ m.choose d) G₂ := by
    intro G₂
    by_cases hG₂ : G₂ ∈ E₂
    · rw [Set.indicator_of_mem hG₂, ← hpow_alg]
      let S_B := tupleEdgeSet d B
      let K_rest : Finset (Finset (Fin ℓ)) :=
        ((Finset.univ : Finset (Fin ℓ)).powersetCard d).filter (fun K ↦ ¬ K ⊆ tupleImage jEmb)
      let S_rest : Finset (Finset (Fin N₁)) := K_rest.map (Finset.mapEmbedding D).toEmbedding
      have hdisj : Disjoint S_B S_rest := by
        rw [Finset.disjoint_left]
        intro e heB heR
        rcases Finset.mem_map.mp heR with ⟨K, hK, rfl⟩
        exact (Finset.mem_filter.mp hK).2 fun k hk ↦
          (hiff k).mp (subset_tupleImage_of_mem_tupleEdgeSet heB (Finset.mem_map_of_mem D hk))
      let P : Finset (Fin N₁) → Prop := fun e ↦
        if e ∈ S_B then ∃ K ∈ (induceTuple G₂ A).edges, K.map B = e
        else ∃ K ∈ (induceTuple G₂ C).edges, K.map D = e
      have hev : {G₁ : TauCeti.UniformHypergraph d (Fin N₁) |
          induceTuple G₁ B = induceTuple G₂ A ∧ induceTuple G₁ D = induceTuple G₂ C} =
          {G₁ | ∀ e ∈ S_B ∪ S_rest, (e ∈ G₁.edges ↔ P e)} := by
        ext G₁
        simp only [Set.mem_ofPred_eq]
        refine ⟨fun ⟨hB, hD⟩ e he ↦ ?_, fun h ↦ ?_⟩
        · rcases Finset.mem_union.mp he with heB | heR
          · dsimp only [P]
            rw [ite_eq_left heB]
            exact induceTuple_eq_iff_forall_tupleEdgeSet.mp hB e heB
          · dsimp only [P]
            rw [ite_eq_right (Finset.disjoint_right.mp hdisj heR)]
            rcases Finset.mem_map.mp heR with ⟨K, hK, rfl⟩
            exact induceTuple_eq_iff_forall_tupleEdgeSet.mp hD _
              (Finset.mem_map.mpr ⟨K, (Finset.mem_filter.mp hK).1, rfl⟩)
        · have hB : induceTuple G₁ B = induceTuple G₂ A := by
            rw [induceTuple_eq_iff_forall_tupleEdgeSet]
            intro e heB
            have h1 := h e (Finset.mem_union_left _ heB)
            dsimp only [P] at h1
            rwa [ite_eq_left heB] at h1
          refine ⟨hB, induceTuple_eq_iff.mpr fun K hKd ↦ ?_⟩
          by_cases hKsub : K ⊆ tupleImage jEmb
          · rcases exists_preimage_finset_map hKsub with ⟨P₀, rfl⟩
            have hji : iEmb.toEmbedding.trans B = jEmb.trans D := DFunLike.ext _ _ fun p ↦ heq p
            have hmap_eq : (P₀.map jEmb).map D = (P₀.map iEmb.toEmbedding).map B := by
              rw [Finset.map_map, Finset.map_map, hji]
            have hE₂ : induceTuple G₂ (iEmb.toEmbedding.trans A) =
                induceTuple G₂ (jEmb.trans C) := hG₂
            rw [hmap_eq, ← mem_induceTuple_edges_iff, hB, mem_induceTuple_edges_iff,
              Finset.map_map, ← mem_induceTuple_edges_iff, hE₂, mem_induceTuple_edges_iff,
              ← Finset.map_map]
          · have heR : K.map D ∈ S_rest := Finset.mem_map.mpr
              ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard_univ.mpr hKd, hKsub⟩, rfl⟩
            have h1 := h (K.map D) (Finset.mem_union_right _ heR)
            dsimp only [P] at h1
            rw [ite_eq_right (Finset.disjoint_right.mp hdisj heR)] at h1
            rw [h1]
            exact ⟨fun ⟨K', hK'C, hEq⟩ ↦
                (Finset.mapEmbedding D).injective hEq ▸ mem_induceTuple_edges_iff.mp hK'C,
              fun hKC ↦ ⟨K, mem_induceTuple_edges_iff.mpr hKC, rfl⟩⟩
      have hSd : ∀ e ∈ S_B ∪ S_rest, #e = d := by
        intro e he
        rcases Finset.mem_union.mp he with heB | heR
        · exact card_eq_of_mem_tupleEdgeSet heB
        · rcases Finset.mem_map.mp heR with ⟨K, hK, rfl⟩
          simpa using (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hK).1).2
      have hcard_union : #(S_B ∪ S_rest) = 2 * ℓ.choose d - m.choose d := by
        have hSr : #S_rest = ℓ.choose d - m.choose d := by
          rw [Finset.card_map]
          exact card_powersetCard_filter_not_subset d jEmb
        rw [Finset.card_union_of_disjoint hdisj, card_tupleEdgeSet, hSr]
        omega
      rw [hev, uniformHypergraphMeasure_real_edge_constraints hSd P, hcard_union]
    · rw [Set.indicator_of_notMem hG₂]
      have hempty : {G₁ : TauCeti.UniformHypergraph d (Fin N₁) |
          induceTuple G₁ B = induceTuple G₂ A ∧ induceTuple G₁ D = induceTuple G₂ C} = ∅ := by
        ext G₁
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hB, hD⟩
        apply hG₂
        change induceTuple G₂ (iEmb.toEmbedding.trans A) =
          induceTuple G₂ (jEmb.trans C)
        have hji : iEmb.toEmbedding.trans B = jEmb.trans D :=
          DFunLike.ext _ _ fun p ↦ heq p
        rw [← induceTuple_trans, ← hB, induceTuple_trans, hji, ← induceTuple_trans, hD,
          induceTuple_trans]
      rw [hempty, measureReal_empty]
  rw [pairMeasure_real_eq_integral_snd]
  simp_rw [Set.mem_ofPred_eq, hfiber]
  rw [integral_indicator_const _ (DiscreteMeasurableSpace.forall_measurableSet E₂), smul_eq_mul,
    mul_comm]

/-- Self-overlap sum $T_m = \sum_{E \in \mathcal{A}_{N_2, m}}
\mathbb{P}(\Gamma_{2, (1, \dots, m)} = \Gamma_{2, E})$ for $m \le N_2$. -/
noncomputable def selfOverlapSum (d N₂ m : ℕ) (h : m ≤ N₂) : ℝ :=
  ∑ E : Fin m ↪ Fin N₂,
    (uniformHypergraphMeasure d (Fin N₂)).real
      {G₂ | induceTuple G₂ (Fin.castLEOrderEmb h).toEmbedding = induceTuple G₂ E}

/-- Definitional unfolding of `selfOverlapSum`. -/
theorem selfOverlapSum_def (d N₂ m : ℕ) (h : m ≤ N₂) :
    selfOverlapSum d N₂ m h =
      ∑ E : Fin m ↪ Fin N₂,
        (uniformHypergraphMeasure d (Fin N₂)).real
          {G₂ | induceTuple G₂ (Fin.castLEOrderEmb h).toEmbedding = induceTuple G₂ E} := rfl

/-- Relabelling reduction on `uniformHypergraphMeasure`: for any $u : \mathrm{Fin}\,m
\hookrightarrow \mathrm{Fin}\,N_2$ and $j : \mathrm{Fin}\,m \hookrightarrow \mathrm{Fin}\,\ell$
with $m \le \ell \le N_2$, summing $\mathbb{P}(\Gamma_{2, u} = \Gamma_{2, C \circ j})$ over all
$C \in \mathcal{A}_{N_2, \ell}$ yields $(N_2 - m)_{\ell - m} T_m$. -/
private theorem sum_measureReal_induceTuple_eq_selfOverlapSum {d m ℓ N₂ : ℕ}
    (hm : m ≤ ℓ) (hℓ : ℓ ≤ N₂) (u : Fin m ↪ Fin N₂) (jEmb : Fin m ↪ Fin ℓ) :
    (∑ C : Fin ℓ ↪ Fin N₂,
      (uniformHypergraphMeasure d (Fin N₂)).real
        {G₂ | induceTuple G₂ u = induceTuple G₂ (jEmb.trans C)}) =
      ((N₂ - m).descFactorial (ℓ - m) : ℝ) * selfOverlapSum d N₂ m (hm.trans hℓ) := by
  let h : m ≤ N₂ := hm.trans hℓ
  let ι₀ : Fin m ↪ Fin N₂ := (Fin.castLEOrderEmb h).toEmbedding
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair ι₀ u ι₀.injective u.injective
  have hσ_emb : ι₀.trans σ.toEmbedding = u :=
    DFunLike.ext _ _ fun p ↦ hσ p
  have hrelab : ∀ C : Fin ℓ ↪ Fin N₂,
      (uniformHypergraphMeasure d (Fin N₂)).real
        {G₂ | induceTuple G₂ u = induceTuple G₂ (jEmb.trans C)} =
      (uniformHypergraphMeasure d (Fin N₂)).real
        {G₂ | induceTuple G₂ ι₀ =
          induceTuple G₂ (jEmb.trans (C.trans σ.symm.toEmbedding))} := by
    intro C
    let Aset : Set (TauCeti.UniformHypergraph d (Fin N₂)) :=
      {G₂ | induceTuple G₂ u = induceTuple G₂ (jEmb.trans C)}
    rw [← uniformHypergraphMeasure_real_mapEquiv_preimage σ Aset]
    congr 1
    ext G₂
    change induceTuple (G₂.mapEquiv σ) u = induceTuple (G₂.mapEquiv σ) (jEmb.trans C) ↔
      induceTuple G₂ ι₀ = induceTuple G₂ (jEmb.trans (C.trans σ.symm.toEmbedding))
    rw [← hσ_emb, induceTuple_mapEquiv, induceTuple_mapEquiv_apply]
    have hassoc : (jEmb.trans C).trans σ.symm.toEmbedding =
        jEmb.trans (C.trans σ.symm.toEmbedding) := DFunLike.ext _ _ fun _ ↦ rfl
    rw [hassoc]
  simp_rw [hrelab]
  let eC : (Fin ℓ ↪ Fin N₂) ≃ (Fin ℓ ↪ Fin N₂) :=
    Equiv.embeddingCongr (Equiv.refl (Fin ℓ)) σ.symm
  rw [← Equiv.sum_comp eC.symm]
  have heC_cancel : ∀ C : Fin ℓ ↪ Fin N₂,
      (eC.symm C).trans σ.symm.toEmbedding = C := by
    intro C
    apply DFunLike.ext
    intro k
    exact σ.symm_apply_apply (C k)
  simp_rw [heC_cancel]
  rw [selfOverlapSum_def, Finset.mul_sum]
  have hpart : ∀ C : Fin ℓ ↪ Fin N₂,
      (uniformHypergraphMeasure d (Fin N₂)).real
        {G₂ | induceTuple G₂ ι₀ = induceTuple G₂ (jEmb.trans C)} =
      ∑ E : Fin m ↪ Fin N₂,
        if jEmb.trans C = E then
          (uniformHypergraphMeasure d (Fin N₂)).real
            {G₂ | induceTuple G₂ ι₀ = induceTuple G₂ E}
        else 0 := by
    intro C
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [hpart]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hiff_ext : ∀ C : Fin ℓ ↪ Fin N₂,
      jEmb.trans C = E ↔
        (∀ p : Fin m, C (jEmb p) = E p) ∧
          ∀ k : Fin ℓ, C k ∈ tupleImage E ↔ k ∈ tupleImage jEmb := by
    intro C
    refine ⟨fun hCE ↦ ?_, fun ⟨hp, _⟩ ↦ DFunLike.ext _ _ fun p ↦ hp p⟩
    subst hCE
    refine ⟨fun _ ↦ rfl, fun k ↦ ?_⟩
    simp only [mem_tupleImage_iff, Function.Embedding.trans_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, C.injective hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, congrArg C hi⟩⟩
  simp_rw [hiff_ext]
  exact_mod_cast card_extendTuple jEmb (tupleImage E) (card_tupleImage E) E
    (apply_mem_tupleImage E)

/-- Exact formula for the positive-overlap second-moment term $S_m$ ($m \le \ell \le N_2$):
$S_m = (N_2)_\ell (N_1)_\ell (N_1 - \ell)_{\ell - m} \binom{\ell}{m} (N_2 - m)_{\ell - m} (\ell)_m
2^{-2\binom{\ell}{d}} 2^{\binom{m}{d}} T_m$. -/
theorem overlapTerm_eq {d N₁ N₂ ℓ m : ℕ} (hm : m ≤ ℓ) (hℓ : ℓ ≤ N₂) :
    overlapTerm d N₁ N₂ ℓ m =
      (N₂.descFactorial ℓ : ℝ) * (N₁.descFactorial ℓ : ℝ) *
        ((N₁ - ℓ).descFactorial (ℓ - m) : ℝ) * (ℓ.choose m : ℝ) *
        ((N₂ - m).descFactorial (ℓ - m) : ℝ) * (ℓ.descFactorial m : ℝ) *
        (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 * (2 : ℝ) ^ m.choose d *
        selfOverlapSum d N₂ m (hm.trans hℓ) := by
  classical
  have hterm_BD : ∀ (B D : Fin ℓ ↪ Fin N₁),
      (if #(tupleImage B ∩ tupleImage D) = m then
        ∑ A : Fin ℓ ↪ Fin N₂, ∑ C : Fin ℓ ↪ Fin N₂,
          (pairMeasure d N₁ N₂).real
            {p | induceTuple p.1 B = induceTuple p.2 A ∧ induceTuple p.1 D = induceTuple p.2 C}
      else 0) =
      ∑ iEmb : Fin m ↪o Fin ℓ, ∑ jEmb : Fin m ↪ Fin ℓ,
        if (∀ p : Fin m, B (iEmb p) = D (jEmb p)) ∧
            (∀ k : Fin ℓ, D k ∈ tupleImage B ↔ k ∈ tupleImage jEmb) then
          ∑ A : Fin ℓ ↪ Fin N₂, ∑ C : Fin ℓ ↪ Fin N₂,
            (pairMeasure d N₁ N₂).real
              {p | induceTuple p.1 B = induceTuple p.2 A ∧
                induceTuple p.1 D = induceTuple p.2 C}
        else 0 := by
    intro B D
    let val : ℝ :=
      ∑ A : Fin ℓ ↪ Fin N₂, ∑ C : Fin ℓ ↪ Fin N₂,
        (pairMeasure d N₁ N₂).real
          {p | induceTuple p.1 B = induceTuple p.2 A ∧ induceTuple p.1 D = induceTuple p.2 C}
    change (if #(tupleImage B ∩ tupleImage D) = m then val else 0) =
      ∑ iEmb : Fin m ↪o Fin ℓ, ∑ jEmb : Fin m ↪ Fin ℓ,
        if (∀ p : Fin m, B (iEmb p) = D (jEmb p)) ∧
            (∀ k : Fin ℓ, D k ∈ tupleImage B ↔ k ∈ tupleImage jEmb) then val else 0
    rw [← Fintype.sum_prod_type' (fun (iEmb : Fin m ↪o Fin ℓ) (jEmb : Fin m ↪ Fin ℓ) ↦
      if (∀ p : Fin m, B (iEmb p) = D (jEmb p)) ∧
          (∀ k : Fin ℓ, D k ∈ tupleImage B ↔ k ∈ tupleImage jEmb) then val else 0)]
    by_cases hcard : #(tupleImage B ∩ tupleImage D) = m
    · rw [ite_eq_left hcard]
      obtain ⟨ij₀, hij₀, huniq⟩ := existsUnique_overlap_param hcard
      symm
      rw [Finset.sum_eq_single ij₀]
      · exact ite_eq_left hij₀
      · intro ij _ hij_ne
        exact ite_eq_right fun h ↦ hij_ne (huniq ij h)
      · intro hnotMem
        exact False.elim (hnotMem (Finset.mem_univ ij₀))
    · rw [ite_eq_right hcard]
      symm
      refine Finset.sum_eq_zero fun ij _ ↦ ite_eq_right fun hij ↦ ?_
      exact hcard (card_inter_eq_of_overlap_param hij.1 hij.2)
  rw [overlapTerm_def]
  simp_rw [hterm_BD]
  conv_lhs =>
    arg 2
    ext B
    rw [Finset.sum_comm]
    arg 2
    ext iEmb
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext iEmb
    rw [Finset.sum_comm]
  have hinner : ∀ (iEmb : Fin m ↪o Fin ℓ) (jEmb : Fin m ↪ Fin ℓ) (B : Fin ℓ ↪ Fin N₁),
      (∑ D : Fin ℓ ↪ Fin N₁,
        if (∀ p : Fin m, B (iEmb p) = D (jEmb p)) ∧
            (∀ k : Fin ℓ, D k ∈ tupleImage B ↔ k ∈ tupleImage jEmb) then
          ∑ A : Fin ℓ ↪ Fin N₂, ∑ C : Fin ℓ ↪ Fin N₂,
            (pairMeasure d N₁ N₂).real
              {p | induceTuple p.1 B = induceTuple p.2 A ∧
                induceTuple p.1 D = induceTuple p.2 C}
        else 0) =
      ((N₁ - ℓ).descFactorial (ℓ - m) : ℝ) * (N₂.descFactorial ℓ : ℝ) *
        ((N₂ - m).descFactorial (ℓ - m) : ℝ) *
        (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 * (2 : ℝ) ^ m.choose d *
        selfOverlapSum d N₂ m (hm.trans hℓ) := by
    intro iEmb jEmb B
    have hD_congr : ∀ D ∈ (Finset.univ : Finset (Fin ℓ ↪ Fin N₁)),
        (if (∀ p : Fin m, B (iEmb p) = D (jEmb p)) ∧
            (∀ k : Fin ℓ, D k ∈ tupleImage B ↔ k ∈ tupleImage jEmb) then
          ∑ A : Fin ℓ ↪ Fin N₂, ∑ C : Fin ℓ ↪ Fin N₂,
            (pairMeasure d N₁ N₂).real
              {p | induceTuple p.1 B = induceTuple p.2 A ∧
                induceTuple p.1 D = induceTuple p.2 C}
        else 0) =
        if (∀ p : Fin m, D (jEmb p) = (iEmb.toEmbedding.trans B) p) ∧
            (∀ k : Fin ℓ, D k ∈ tupleImage B ↔ k ∈ tupleImage jEmb) then
          (N₂.descFactorial ℓ : ℝ) * ((N₂ - m).descFactorial (ℓ - m) : ℝ) *
            (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 * (2 : ℝ) ^ m.choose d *
            selfOverlapSum d N₂ m (hm.trans hℓ)
        else 0 := by
      intro D _
      have hcond_eq : ((∀ p : Fin m, B (iEmb p) = D (jEmb p)) ∧
          (∀ k : Fin ℓ, D k ∈ tupleImage B ↔ k ∈ tupleImage jEmb)) ↔
          ((∀ p : Fin m, D (jEmb p) = (iEmb.toEmbedding.trans B) p) ∧
            (∀ k : Fin ℓ, D k ∈ tupleImage B ↔ k ∈ tupleImage jEmb)) :=
        and_congr_left' ⟨fun h p ↦ (h p).symm, fun h p ↦ (h p).symm⟩
      by_cases hcond : (∀ p : Fin m, B (iEmb p) = D (jEmb p)) ∧
          (∀ k : Fin ℓ, D k ∈ tupleImage B ↔ k ∈ tupleImage jEmb)
      · rw [ite_eq_left hcond, ite_eq_left (hcond_eq.mp hcond)]
        have hAC : ∀ A : Fin ℓ ↪ Fin N₂,
            (∑ C : Fin ℓ ↪ Fin N₂,
              (pairMeasure d N₁ N₂).real
                {p | induceTuple p.1 B = induceTuple p.2 A ∧
                  induceTuple p.1 D = induceTuple p.2 C}) =
            (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 * (2 : ℝ) ^ m.choose d *
              (((N₂ - m).descFactorial (ℓ - m) : ℝ) * selfOverlapSum d N₂ m (hm.trans hℓ)) := by
          intro A
          simp_rw [pairMeasure_real_overlap_param hm hcond.1 hcond.2 A, ← Finset.mul_sum]
          rw [sum_measureReal_induceTuple_eq_selfOverlapSum hm hℓ (iEmb.toEmbedding.trans A) jEmb]
        simp_rw [hAC, Finset.sum_const, Finset.card_univ, card_embedding_fin, nsmul_eq_mul]
        ring
      · rw [ite_eq_right hcond, ite_eq_right (fun h ↦ hcond (hcond_eq.mpr h))]
    rw [Finset.sum_congr rfl hD_congr, ← Finset.sum_filter, Finset.sum_const,
      card_extendTuple jEmb (tupleImage B) (card_tupleImage B) (iEmb.toEmbedding.trans B)
        (fun p ↦ apply_mem_tupleImage B (iEmb p)),
      nsmul_eq_mul]
    ring
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, card_orderEmb_fin, card_embedding_fin,
    nsmul_eq_mul]
  ring

/-- Upper bound on the positive-overlap second-moment term $S_m$ ($m \le \ell \le N_2$):
$S_m \le N^{4\ell - 2m} \ell^{2m} 2^{-2\binom{\ell}{d}} 2^{\binom{m}{d}} T_m$. -/
theorem overlapTerm_le {d N₁ N₂ ℓ m : ℕ} (hm : m ≤ ℓ) (hℓ : ℓ ≤ N₂) :
    overlapTerm d N₁ N₂ ℓ m ≤
      geomMeanSize N₁ N₂ ^ (4 * ℓ - 2 * m) * (ℓ : ℝ) ^ (2 * m) *
        (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 * (2 : ℝ) ^ m.choose d *
        selfOverlapSum d N₂ m (hm.trans hℓ) := by
  rw [overlapTerm_eq hm hℓ]
  have hT_nonneg : 0 ≤ selfOverlapSum d N₂ m (hm.trans hℓ) :=
    Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hgeom : geomMeanSize N₁ N₂ ^ (4 * ℓ - 2 * m) =
      (N₁ : ℝ) ^ (2 * ℓ - m) * (N₂ : ℝ) ^ (2 * ℓ - m) := by
    have h42 : 4 * ℓ - 2 * m = 2 * (2 * ℓ - m) := by omega
    rw [geomMeanSize_def, h42, pow_mul, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)), mul_pow]
  have hN₁_prod : N₁.descFactorial ℓ * (N₁ - ℓ).descFactorial (ℓ - m) ≤ N₁ ^ (2 * ℓ - m) := by
    have h1 : N₁.descFactorial ℓ ≤ N₁ ^ ℓ := Nat.descFactorial_le_pow N₁ ℓ
    have h2 : (N₁ - ℓ).descFactorial (ℓ - m) ≤ N₁ ^ (ℓ - m) :=
      (Nat.descFactorial_le_pow (N₁ - ℓ) (ℓ - m)).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    have hexp : ℓ + (ℓ - m) = 2 * ℓ - m := by omega
    calc N₁.descFactorial ℓ * (N₁ - ℓ).descFactorial (ℓ - m)
        ≤ N₁ ^ ℓ * N₁ ^ (ℓ - m) := Nat.mul_le_mul h1 h2
      _ = N₁ ^ (2 * ℓ - m) := by rw [← pow_add, hexp]
  have hN₂_prod : N₂.descFactorial ℓ * (N₂ - m).descFactorial (ℓ - m) ≤ N₂ ^ (2 * ℓ - m) := by
    have h1 : N₂.descFactorial ℓ ≤ N₂ ^ ℓ := Nat.descFactorial_le_pow N₂ ℓ
    have h2 : (N₂ - m).descFactorial (ℓ - m) ≤ N₂ ^ (ℓ - m) :=
      (Nat.descFactorial_le_pow (N₂ - m) (ℓ - m)).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    have hexp : ℓ + (ℓ - m) = 2 * ℓ - m := by omega
    calc N₂.descFactorial ℓ * (N₂ - m).descFactorial (ℓ - m)
        ≤ N₂ ^ ℓ * N₂ ^ (ℓ - m) := Nat.mul_le_mul h1 h2
      _ = N₂ ^ (2 * ℓ - m) := by rw [← pow_add, hexp]
  have hℓ_prod : ℓ.choose m * ℓ.descFactorial m ≤ ℓ ^ (2 * m) := by
    have h1 : ℓ.choose m ≤ ℓ ^ m := by
      calc ℓ.choose m ≤ ℓ.descFactorial m := Nat.choose_le_descFactorial ℓ m
        _ ≤ ℓ ^ m := Nat.descFactorial_le_pow ℓ m
    have h2 : ℓ.descFactorial m ≤ ℓ ^ m := Nat.descFactorial_le_pow ℓ m
    calc ℓ.choose m * ℓ.descFactorial m
        ≤ ℓ ^ m * ℓ ^ m := Nat.mul_le_mul h1 h2
      _ = ℓ ^ (2 * m) := by rw [← pow_add, two_mul]
  have hcomb_nat :
      (N₂.descFactorial ℓ * (N₂ - m).descFactorial (ℓ - m)) *
        (N₁.descFactorial ℓ * (N₁ - ℓ).descFactorial (ℓ - m)) *
        (ℓ.choose m * ℓ.descFactorial m) ≤
        N₂ ^ (2 * ℓ - m) * N₁ ^ (2 * ℓ - m) * ℓ ^ (2 * m) :=
    Nat.mul_le_mul (Nat.mul_le_mul hN₂_prod hN₁_prod) hℓ_prod
  have hcomb_real :
      (N₂.descFactorial ℓ : ℝ) * (N₁.descFactorial ℓ : ℝ) *
        ((N₁ - ℓ).descFactorial (ℓ - m) : ℝ) * (ℓ.choose m : ℝ) *
        ((N₂ - m).descFactorial (ℓ - m) : ℝ) * (ℓ.descFactorial m : ℝ) ≤
        geomMeanSize N₁ N₂ ^ (4 * ℓ - 2 * m) * (ℓ : ℝ) ^ (2 * m) := by
    rw [hgeom]
    have hcast :
        ((N₂.descFactorial ℓ : ℝ) * ((N₂ - m).descFactorial (ℓ - m) : ℝ)) *
          ((N₁.descFactorial ℓ : ℝ) * ((N₁ - ℓ).descFactorial (ℓ - m) : ℝ)) *
          ((ℓ.choose m : ℝ) * (ℓ.descFactorial m : ℝ)) ≤
          (N₂ : ℝ) ^ (2 * ℓ - m) * (N₁ : ℝ) ^ (2 * ℓ - m) * (ℓ : ℝ) ^ (2 * m) := by
      exact_mod_cast hcomb_nat
    linarith
  have hpow_nonneg : 0 ≤ (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 * (2 : ℝ) ^ m.choose d *
      selfOverlapSum d N₂ m (hm.trans hℓ) := by positivity
  calc (N₂.descFactorial ℓ : ℝ) * (N₁.descFactorial ℓ : ℝ) *
        ((N₁ - ℓ).descFactorial (ℓ - m) : ℝ) * (ℓ.choose m : ℝ) *
        ((N₂ - m).descFactorial (ℓ - m) : ℝ) * (ℓ.descFactorial m : ℝ) *
        (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 * (2 : ℝ) ^ m.choose d *
        selfOverlapSum d N₂ m (hm.trans hℓ)
      = ((N₂.descFactorial ℓ : ℝ) * (N₁.descFactorial ℓ : ℝ) *
          ((N₁ - ℓ).descFactorial (ℓ - m) : ℝ) * (ℓ.choose m : ℝ) *
          ((N₂ - m).descFactorial (ℓ - m) : ℝ) * (ℓ.descFactorial m : ℝ)) *
        ((((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 * (2 : ℝ) ^ m.choose d *
          selfOverlapSum d N₂ m (hm.trans hℓ)) := by ring
    _ ≤ (geomMeanSize N₁ N₂ ^ (4 * ℓ - 2 * m) * (ℓ : ℝ) ^ (2 * m)) *
        ((((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 * (2 : ℝ) ^ m.choose d *
          selfOverlapSum d N₂ m (hm.trans hℓ)) :=
        mul_le_mul_of_nonneg_right hcomb_real hpow_nonneg
    _ = geomMeanSize N₁ N₂ ^ (4 * ℓ - 2 * m) * (ℓ : ℝ) ^ (2 * m) *
        (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 * (2 : ℝ) ^ m.choose d *
        selfOverlapSum d N₂ m (hm.trans hℓ) := by ring

/-! ### 4. Self-overlap sum $T_m$ and combined second-moment algebraic bound -/

/-- Upper bound on the self-overlap sum $T_m$ ($m \le N_2$):
$T_m \le \sum_{j=0}^m N_2^{m - j} m^{2j} 2^{-\binom{m}{d}} 2^{\binom{j}{d}}$. -/
theorem selfOverlapSum_le {d N₂ m : ℕ} (h : m ≤ N₂) :
    selfOverlapSum d N₂ m h ≤
      ∑ j ∈ Finset.range (m + 1),
        (N₂ : ℝ) ^ (m - j) * (m : ℝ) ^ (2 * j) *
          ((2 : ℝ) ^ m.choose d)⁻¹ * (2 : ℝ) ^ j.choose d := by
  classical
  let ι₀ : Fin m ↪ Fin N₂ := (Fin.castLEOrderEmb h).toEmbedding
  let S := tupleImage ι₀
  have hS_card : #S = m := card_tupleImage ι₀
  have hpart :
      selfOverlapSum d N₂ m h =
        ∑ j ∈ Finset.range (m + 1),
          ∑ E : Fin m ↪ Fin N₂,
            if #(S ∩ tupleImage E) = j then
              (uniformHypergraphMeasure d (Fin N₂)).real
                {G₂ | induceTuple G₂ ι₀ = induceTuple G₂ E}
            else 0 := by
    rw [selfOverlapSum_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [Finset.sum_ite_eq]
    have hmem : #(S ∩ tupleImage E) ∈ Finset.range (m + 1) :=
      Finset.mem_range_succ_iff.mpr (card_tupleImage_inter_le ι₀ E)
    rw [ite_eq_left hmem]
  rw [hpart]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_le : j ≤ m := Finset.mem_range_succ_iff.mp hj
  have hchoose_le : j.choose d ≤ m.choose d := Nat.choose_le_choose d hj_le
  have hpow_alg : ((2 : ℝ) ^ (m.choose d - j.choose d))⁻¹ =
      ((2 : ℝ) ^ m.choose d)⁻¹ * (2 : ℝ) ^ j.choose d := by
    have hsub : m.choose d - j.choose d + j.choose d = m.choose d :=
      Nat.sub_add_cancel hchoose_le
    have hne : (2 : ℝ) ^ (m.choose d - j.choose d) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hnem : (2 : ℝ) ^ m.choose d ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [inv_eq_iff_eq_inv]
    field_simp [hne, hnem]
    rw [← pow_add, hsub]
  -- Bound each probability term when #(S ∩ tupleImage E) = j by 2^{-m.choose d + j.choose d}:
  have hprob_le : ∀ E : Fin m ↪ Fin N₂, #(S ∩ tupleImage E) = j →
      (uniformHypergraphMeasure d (Fin N₂)).real
        {G₂ | induceTuple G₂ ι₀ = induceTuple G₂ E} ≤
        ((2 : ℝ) ^ m.choose d)⁻¹ * (2 : ℝ) ^ j.choose d := by
    intro E hcard
    obtain ⟨⟨_, pEmb⟩, hp_eq, hp_iff⟩ :=
      (existsUnique_overlap_param (B := ι₀) (D := E) hcard).exists
    let S₀ : Finset (Finset (Fin N₂)) := S.powersetCard d
    let K_rest : Finset (Finset (Fin m)) :=
      ((Finset.univ : Finset (Fin m)).powersetCard d).filter (fun K ↦ ¬ K ⊆ tupleImage pEmb)
    let S₁ : Finset (Finset (Fin N₂)) := K_rest.map (Finset.mapEmbedding E).toEmbedding
    have hS₀_d : ∀ e ∈ S₀, #e = d := fun _ he ↦ (Finset.mem_powersetCard.mp he).2
    have hS₁_d : ∀ e ∈ S₁, #e = d := by
      intro e he
      rcases Finset.mem_map.mp he with ⟨K, hK, rfl⟩
      simpa using (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hK).1).2
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]
      intro e he₀ he₁
      rcases Finset.mem_map.mp he₁ with ⟨K, hK, rfl⟩
      have hnotSub : ¬ K ⊆ tupleImage pEmb := (Finset.mem_filter.mp hK).2
      apply hnotSub
      intro r hr
      exact (hp_iff r).mp ((Finset.mem_powersetCard.mp he₀).1 (Finset.mem_map_of_mem E hr))
    let Aev : Set (TauCeti.UniformHypergraph d (Fin N₂)) :=
      {G₂ | induceTuple G₂ (pEmb.trans ι₀) = induceTuple G₂ (pEmb.trans E)}
    have hA_dep : ∀ G₁ G₂ : TauCeti.UniformHypergraph d (Fin N₂),
        (∀ e ∈ S₀, (e ∈ G₁.edges ↔ e ∈ G₂.edges)) → (G₁ ∈ Aev ↔ G₂ ∈ Aev) := by
      intro G₁ G₂ hag
      simp only [Aev, Set.mem_ofPred_eq, induceTuple_eq_iff]
      refine forall₂_congr fun P hPd ↦ ?_
      have hP₀ : P.map (pEmb.trans ι₀) ∈ S₀ := by
        refine Finset.mem_powersetCard.mpr ⟨?_, by simpa using hPd⟩
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨q, _, rfl⟩
        exact apply_mem_tupleImage ι₀ (pEmb q)
      have hPE : P.map (pEmb.trans E) ∈ S₀ := by
        refine Finset.mem_powersetCard.mpr ⟨?_, by simpa using hPd⟩
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨q, _, rfl⟩
        exact (hp_iff (pEmb q)).mpr (apply_mem_tupleImage pEmb q)
      rw [hag _ hP₀, hag _ hPE]
    let Q : TauCeti.UniformHypergraph d (Fin N₂) → Finset (Fin N₂) → Prop :=
      fun G₂ e ↦ ∃ K ∈ K_rest, K.map E = e ∧ K.map ι₀ ∈ G₂.edges
    have hQ_dep : ∀ G₁ G₂ : TauCeti.UniformHypergraph d (Fin N₂),
        (∀ e ∈ S₀, (e ∈ G₁.edges ↔ e ∈ G₂.edges)) → ∀ e ∈ S₁, (Q G₁ e ↔ Q G₂ e) := by
      intro G₁ G₂ hag e _
      dsimp only [Q]
      refine exists_congr fun K ↦ and_congr_right fun hK ↦ and_congr_right fun _ ↦ ?_
      have hKd : #K = d := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hK).1).2
      have hK₀ : K.map ι₀ ∈ S₀ := by
        refine Finset.mem_powersetCard.mpr ⟨?_, by simpa using hKd⟩
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨q, _, rfl⟩
        exact apply_mem_tupleImage ι₀ q
      exact hag _ hK₀
    have hev : {G₂ : TauCeti.UniformHypergraph d (Fin N₂) |
        induceTuple G₂ ι₀ = induceTuple G₂ E} =
        {G₂ | G₂ ∈ Aev ∧ ∀ e ∈ S₁, (e ∈ G₂.edges ↔ Q G₂ e)} := by
      ext G₂
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun hEq ↦ ⟨?_, fun e he₁ ↦ ?_⟩, fun ⟨hA, hS₁_eq⟩ ↦ ?_⟩
      · change induceTuple G₂ (pEmb.trans ι₀) = induceTuple G₂ (pEmb.trans E)
        rw [← induceTuple_trans, ← induceTuple_trans, hEq]
      · rcases Finset.mem_map.mp he₁ with ⟨K, hK, rfl⟩
        have hKd : #K = d := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hK).1).2
        change K.map E ∈ G₂.edges ↔ ∃ K' ∈ K_rest, K'.map E = K.map E ∧ K'.map ι₀ ∈ G₂.edges
        rw [← (induceTuple_eq_iff.mp hEq K hKd)]
        exact ⟨fun hK₀ ↦ ⟨K, hK, rfl, hK₀⟩,
          fun ⟨K', _, hEqK, hK'₀⟩ ↦ (Finset.mapEmbedding E).injective hEqK ▸ hK'₀⟩
      · refine induceTuple_eq_iff.mpr fun K hKd ↦ ?_
        by_cases hKsub : K ⊆ tupleImage pEmb
        · rcases exists_preimage_finset_map hKsub with ⟨P₀, rfl⟩
          have hP₀_d : #P₀ = d := by simpa using hKd
          have hAE : induceTuple G₂ (pEmb.trans ι₀) = induceTuple G₂ (pEmb.trans E) := hA
          simpa only [Finset.map_map] using induceTuple_eq_iff.mp hAE P₀ hP₀_d
        · have hK_mem : K ∈ K_rest :=
            Finset.mem_filter.mpr ⟨Finset.mem_powersetCard_univ.mpr hKd, hKsub⟩
          rw [hS₁_eq (K.map E) (Finset.mem_map.mpr ⟨K, hK_mem, rfl⟩)]
          exact ⟨fun hK₀ ↦ ⟨K, hK_mem, rfl, hK₀⟩,
            fun ⟨K', _, hEqK, hK'₀⟩ ↦ (Finset.mapEmbedding E).injective hEqK ▸ hK'₀⟩
    have hS₁_card : #S₁ = m.choose d - j.choose d := by
      rw [Finset.card_map]
      exact card_powersetCard_filter_not_subset d pEmb
    rw [hev, uniformHypergraphMeasure_real_inter_outside_constraints hS₀_d hS₁_d hdisj hA_dep
      hQ_dep, hS₁_card, hpow_alg]
    exact mul_le_of_le_one_right (by positivity) measureReal_le_one
  -- Now bound the sum over E with #(S ∩ tupleImage E) = j by counting such E!
  have hsum_le :
      (∑ E : Fin m ↪ Fin N₂,
        if #(S ∩ tupleImage E) = j then
          (uniformHypergraphMeasure d (Fin N₂)).real
            {G₂ | induceTuple G₂ ι₀ = induceTuple G₂ E}
        else 0) ≤
      (#(Finset.univ.filter fun E : Fin m ↪ Fin N₂ ↦ #(S ∩ tupleImage E) = j) : ℝ) *
        (((2 : ℝ) ^ m.choose d)⁻¹ * (2 : ℝ) ^ j.choose d) := by
    rw [← Finset.sum_filter, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun E hE ↦ hprob_le E (Finset.mem_filter.mp hE).2
  -- Count E with #(S ∩ tupleImage E) = j using existsUnique_overlap_param with B = ι₀!
  have hcount :
      #(Finset.univ.filter fun E : Fin m ↪ Fin N₂ ↦ #(S ∩ tupleImage E) = j) =
        m.choose j * m.descFactorial j * (N₂ - m).descFactorial (m - j) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hE_expand : ∀ E : Fin m ↪ Fin N₂,
        (if #(S ∩ tupleImage E) = j then 1 else 0) =
        ∑ iEmb : Fin j ↪o Fin m, ∑ pEmb : Fin j ↪ Fin m,
          if (∀ q : Fin j, E (pEmb q) = (iEmb.toEmbedding.trans ι₀) q) ∧
              (∀ r : Fin m, E r ∈ S ↔ r ∈ tupleImage pEmb) then 1 else 0 := by
      intro E
      rw [← Fintype.sum_prod_type' (fun (iEmb : Fin j ↪o Fin m) (pEmb : Fin j ↪ Fin m) ↦
        if (∀ q : Fin j, E (pEmb q) = (iEmb.toEmbedding.trans ι₀) q) ∧
            (∀ r : Fin m, E r ∈ S ↔ r ∈ tupleImage pEmb) then 1 else 0)]
      by_cases hcard : #(S ∩ tupleImage E) = j
      · rw [ite_eq_left hcard]
        obtain ⟨ij₀, hij₀, huniq⟩ := existsUnique_overlap_param (B := ι₀) (D := E) hcard
        symm
        rw [Finset.sum_eq_single ij₀]
        · exact ite_eq_left ⟨fun q ↦ (hij₀.1 q).symm, hij₀.2⟩
        · intro ij _ hij_ne
          refine ite_eq_right fun hij ↦ hij_ne (huniq ij ⟨fun q ↦ (hij.1 q).symm, hij.2⟩)
        · intro hnotMem
          exact False.elim (hnotMem (Finset.mem_univ ij₀))
      · rw [ite_eq_right hcard]
        symm
        refine Finset.sum_eq_zero fun ij _ ↦ ite_eq_right fun hij ↦ ?_
        exact hcard (card_inter_eq_of_overlap_param (fun q ↦ (hij.1 q).symm) hij.2)
    simp_rw [hE_expand]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext iEmb
      rw [Finset.sum_comm]
    have hinner : ∀ (iEmb : Fin j ↪o Fin m) (pEmb : Fin j ↪ Fin m),
        (∑ E : Fin m ↪ Fin N₂,
          if (∀ q : Fin j, E (pEmb q) = (iEmb.toEmbedding.trans ι₀) q) ∧
              (∀ r : Fin m, E r ∈ S ↔ r ∈ tupleImage pEmb) then 1 else 0) =
        (N₂ - m).descFactorial (m - j) := by
      intro iEmb pEmb
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      exact card_extendTuple pEmb S hS_card (iEmb.toEmbedding.trans ι₀)
        (fun q ↦ apply_mem_tupleImage ι₀ (iEmb q))
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, card_orderEmb_fin, card_embedding_fin,
      smul_eq_mul]
    ring
  have hcount_le :
      m.choose j * m.descFactorial j * (N₂ - m).descFactorial (m - j) ≤
        N₂ ^ (m - j) * m ^ (2 * j) := by
    have h1 : m.choose j ≤ m ^ j :=
      (Nat.choose_le_descFactorial m j).trans (Nat.descFactorial_le_pow m j)
    have h2 : m.descFactorial j ≤ m ^ j := Nat.descFactorial_le_pow m j
    have h3 : (N₂ - m).descFactorial (m - j) ≤ N₂ ^ (m - j) :=
      (Nat.descFactorial_le_pow (N₂ - m) (m - j)).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    calc m.choose j * m.descFactorial j * (N₂ - m).descFactorial (m - j)
        ≤ (m ^ j * m ^ j) * N₂ ^ (m - j) := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = N₂ ^ (m - j) * m ^ (2 * j) := by rw [← pow_add, two_mul, mul_comm]
  have hcount_real :
      (#(Finset.univ.filter fun E : Fin m ↪ Fin N₂ ↦ #(S ∩ tupleImage E) = j) : ℝ) ≤
        (N₂ : ℝ) ^ (m - j) * (m : ℝ) ^ (2 * j) := by
    rw [hcount]
    exact_mod_cast hcount_le
  refine hsum_le.trans ?_
  calc (#(Finset.univ.filter fun E : Fin m ↪ Fin N₂ ↦ #(S ∩ tupleImage E) = j) : ℝ) *
        (((2 : ℝ) ^ m.choose d)⁻¹ * (2 : ℝ) ^ j.choose d)
      ≤ ((N₂ : ℝ) ^ (m - j) * (m : ℝ) ^ (2 * j)) *
          (((2 : ℝ) ^ m.choose d)⁻¹ * (2 : ℝ) ^ j.choose d) :=
        mul_le_mul_of_nonneg_right hcount_real (by positivity)
    _ = (N₂ : ℝ) ^ (m - j) * (m : ℝ) ^ (2 * j) *
          ((2 : ℝ) ^ m.choose d)⁻¹ * (2 : ℝ) ^ j.choose d := by ring

/-- Combined algebraic upper bound on the second moment $\mathbb{E}[W^2]$ for $d \ge 1$ and
$1 \le \ell \le N_2 \le N_1$:
$$\mathbb{E}[W^2] \le N^{4\ell} 2^{-2\binom{\ell}{d}} \left(
\left(\frac{(N_2)_\ell}{N_2^\ell}\right)^2
+ \sum_{m=1}^\ell \left(\frac{\ell^2}{N_1}\right)^m
+ \sum_{j=1}^\ell \sum_{m=j}^\ell \left(\frac{\ell^2}{N_1}\right)^m 2^{\binom{j}{d}}
  N_2^{-j} \ell^{2j}\right).$$ -/
theorem integral_commonTupleCount_sq_le_algebraic {d N₁ N₂ ℓ : ℕ}
    (hd : 1 ≤ d) (hℓ_pos : 1 ≤ ℓ) (hℓ_N₂ : ℓ ≤ N₂) (hN₂_N₁ : N₂ ≤ N₁) :
    ∫ p, (commonTupleCount d N₁ N₂ ℓ p : ℝ) ^ 2 ∂(pairMeasure d N₁ N₂) ≤
      geomMeanSize N₁ N₂ ^ (4 * ℓ) * (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 *
        (((N₂.descFactorial ℓ : ℝ) / (N₂ : ℝ) ^ ℓ) ^ 2 +
          (∑ m ∈ Finset.Icc 1 ℓ, ((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m) +
          ∑ j ∈ Finset.Icc 1 ℓ, ∑ m ∈ Finset.Icc j ℓ,
            ((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m * (2 : ℝ) ^ j.choose d *
              ((N₂ : ℝ) ^ j)⁻¹ * (ℓ : ℝ) ^ (2 * j)) := by
  have hN₂_pos : 1 ≤ N₂ := hℓ_pos.trans hℓ_N₂
  have hN₁_pos : 1 ≤ N₁ := hN₂_pos.trans hN₂_N₁
  have hN₁_ne : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN₂_ne : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let pref : ℝ := geomMeanSize N₁ N₂ ^ (4 * ℓ) * (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2
  have hgeom_pos : 0 < geomMeanSize N₁ N₂ := geomMeanSize_pos hN₁_pos hN₂_pos
  have hgeom_sq : geomMeanSize N₁ N₂ ^ 2 = (N₁ : ℝ) * (N₂ : ℝ) := by
    rw [geomMeanSize_def, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hSm_le : ∀ m ∈ Finset.Icc 1 ℓ,
      overlapTerm d N₁ N₂ ℓ m ≤
        pref * ∑ j ∈ Finset.range (m + 1),
          ((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m * (2 : ℝ) ^ j.choose d *
            ((N₂ : ℝ) ^ j)⁻¹ * (ℓ : ℝ) ^ (2 * j) := by
    intro m hmIcc
    have hm_le : m ≤ ℓ := (Finset.mem_Icc.mp hmIcc).2
    have hm_N₂ : m ≤ N₂ := hm_le.trans hℓ_N₂
    have h1 := overlapTerm_le (d := d) (N₁ := N₁) hm_le hℓ_N₂
    have h2 := selfOverlapSum_le (d := d) hm_N₂
    have hnonneg_coeff :
        0 ≤ geomMeanSize N₁ N₂ ^ (4 * ℓ - 2 * m) * (ℓ : ℝ) ^ (2 * m) *
          (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 * (2 : ℝ) ^ m.choose d := by positivity
    have h12 : overlapTerm d N₁ N₂ ℓ m ≤
        (geomMeanSize N₁ N₂ ^ (4 * ℓ - 2 * m) * (ℓ : ℝ) ^ (2 * m) *
          (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 * (2 : ℝ) ^ m.choose d) *
          ∑ j ∈ Finset.range (m + 1),
            (N₂ : ℝ) ^ (m - j) * (m : ℝ) ^ (2 * j) *
              ((2 : ℝ) ^ m.choose d)⁻¹ * (2 : ℝ) ^ j.choose d :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hnonneg_coeff)
    refine h12.trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_m : j ≤ m := Finset.mem_range_succ_iff.mp hj
    have hm_pow_le : (m : ℝ) ^ (2 * j) ≤ (ℓ : ℝ) ^ (2 * j) := by
      gcongr
    have hgeom_split : geomMeanSize N₁ N₂ ^ (4 * ℓ) =
        geomMeanSize N₁ N₂ ^ (4 * ℓ - 2 * m) * ((N₁ : ℝ) ^ m * (N₂ : ℝ) ^ m) := by
      have hexp : 4 * ℓ = (4 * ℓ - 2 * m) + 2 * m := (Nat.sub_add_cancel (by omega)).symm
      conv_lhs => rw [hexp]
      rw [pow_add, pow_mul, hgeom_sq, mul_pow]
    have hN₂_split : (N₂ : ℝ) ^ m = (N₂ : ℝ) ^ (m - j) * (N₂ : ℝ) ^ j := by
      conv_lhs => rw [← Nat.sub_add_cancel hj_m]
      rw [pow_add]
    have h2m_ne : (2 : ℝ) ^ m.choose d ≠ 0 := pow_ne_zero _ two_ne_zero
    have hN₁m_ne : (N₁ : ℝ) ^ m ≠ 0 := pow_ne_zero m hN₁_ne
    have hN₂j_ne : (N₂ : ℝ) ^ j ≠ 0 := pow_ne_zero j hN₂_ne
    have halg :
        (geomMeanSize N₁ N₂ ^ (4 * ℓ - 2 * m) * (ℓ : ℝ) ^ (2 * m) *
          (((2 : ℝ) ^ ℓ.choose d)⁻¹) ^ 2 * (2 : ℝ) ^ m.choose d) *
          ((N₂ : ℝ) ^ (m - j) * (ℓ : ℝ) ^ (2 * j) *
            ((2 : ℝ) ^ m.choose d)⁻¹ * (2 : ℝ) ^ j.choose d) =
        pref * (((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m * (2 : ℝ) ^ j.choose d *
          ((N₂ : ℝ) ^ j)⁻¹ * (ℓ : ℝ) ^ (2 * j)) := by
      dsimp only [pref]
      rw [hgeom_split, hN₂_split, div_pow, ← pow_mul]
      field_simp [h2m_ne, hN₁m_ne, hN₂j_ne]
    rw [← halg]
    gcongr
  -- Step 2: Split range (m + 1) into j = 0 and j ∈ Icc 1 m, then swap sums over m and j!
  have hdouble_eq :
      (∑ m ∈ Finset.Icc 1 ℓ,
        ∑ j ∈ Finset.range (m + 1),
          ((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m * (2 : ℝ) ^ j.choose d *
            ((N₂ : ℝ) ^ j)⁻¹ * (ℓ : ℝ) ^ (2 * j)) =
      (∑ m ∈ Finset.Icc 1 ℓ, ((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m) +
        ∑ j ∈ Finset.Icc 1 ℓ, ∑ m ∈ Finset.Icc j ℓ,
          ((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m * (2 : ℝ) ^ j.choose d *
            ((N₂ : ℝ) ^ j)⁻¹ * (ℓ : ℝ) ^ (2 * j) := by
    have hsplit_m : ∀ m ∈ Finset.Icc 1 ℓ,
        (∑ j ∈ Finset.range (m + 1),
          ((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m * (2 : ℝ) ^ j.choose d *
            ((N₂ : ℝ) ^ j)⁻¹ * (ℓ : ℝ) ^ (2 * j)) =
        ((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m +
          ∑ j ∈ Finset.Icc 1 m,
            ((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m * (2 : ℝ) ^ j.choose d *
              ((N₂ : ℝ) ^ j)⁻¹ * (ℓ : ℝ) ^ (2 * j) := by
      intro m _
      have hrng : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hrng, Finset.sum_insert (by simp)]
      have hj0 : ((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m * (2 : ℝ) ^ (0 : ℕ).choose d *
          ((N₂ : ℝ) ^ 0)⁻¹ * (ℓ : ℝ) ^ (2 * 0) = ((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m := by
        have hch0 : (0 : ℕ).choose d = 0 := Nat.choose_eq_zero_of_lt hd
        rw [hch0]
        simp
      rw [hj0]
    rw [Finset.sum_congr rfl hsplit_m, Finset.sum_add_distrib]
    congr 1
    -- Swap ∑_{m ∈ Icc 1 ℓ} ∑_{j ∈ Icc 1 m} with ∑_{j ∈ Icc 1 ℓ} ∑_{m ∈ Icc j ℓ}
    let term (m j : ℕ) : ℝ :=
      ((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m * (2 : ℝ) ^ j.choose d *
        ((N₂ : ℝ) ^ j)⁻¹ * (ℓ : ℝ) ^ (2 * j)
    have hIcc_m : ∀ m ∈ Finset.Icc 1 ℓ,
        (∑ j ∈ Finset.Icc 1 m, term m j) =
          ∑ j ∈ Finset.Icc 1 ℓ, if j ≤ m then term m j else 0 := by
      intro m hm
      have hm_le : m ≤ ℓ := (Finset.mem_Icc.mp hm).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext j
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    have hIcc_j : ∀ j ∈ Finset.Icc 1 ℓ,
        (∑ m ∈ Finset.Icc j ℓ, term m j) =
          ∑ m ∈ Finset.Icc 1 ℓ, if j ≤ m then term m j else 0 := by
      intro j hj
      have hj_pos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext m
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [Finset.sum_congr rfl hIcc_m, Finset.sum_comm, ← Finset.sum_congr rfl hIcc_j]
  rw [integral_commonTupleCount_sq_eq_sum_overlapTerm]
  have hS0 : overlapTerm d N₁ N₂ ℓ 0 ≤ pref * ((N₂.descFactorial ℓ : ℝ) / (N₂ : ℝ) ^ ℓ) ^ 2 := by
    have h := overlapTerm_zero_le hd hN₂_pos N₁ ℓ
    dsimp only [pref]
    linarith
  have hSum_le :
      (∑ m ∈ Finset.Icc 1 ℓ, overlapTerm d N₁ N₂ ℓ m) ≤
        pref * ((∑ m ∈ Finset.Icc 1 ℓ, ((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m) +
          ∑ j ∈ Finset.Icc 1 ℓ, ∑ m ∈ Finset.Icc j ℓ,
            ((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m * (2 : ℝ) ^ j.choose d *
              ((N₂ : ℝ) ^ j)⁻¹ * (ℓ : ℝ) ^ (2 * j)) := by
    rw [← hdouble_eq, Finset.mul_sum]
    exact Finset.sum_le_sum hSm_le
  calc overlapTerm d N₁ N₂ ℓ 0 + ∑ m ∈ Finset.Icc 1 ℓ, overlapTerm d N₁ N₂ ℓ m
      ≤ pref * ((N₂.descFactorial ℓ : ℝ) / (N₂ : ℝ) ^ ℓ) ^ 2 +
          pref * ((∑ m ∈ Finset.Icc 1 ℓ, ((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m) +
            ∑ j ∈ Finset.Icc 1 ℓ, ∑ m ∈ Finset.Icc j ℓ,
              ((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m * (2 : ℝ) ^ j.choose d *
                ((N₂ : ℝ) ^ j)⁻¹ * (ℓ : ℝ) ^ (2 * j)) := add_le_add hS0 hSum_le
    _ = pref * (((N₂.descFactorial ℓ : ℝ) / (N₂ : ℝ) ^ ℓ) ^ 2 +
          (∑ m ∈ Finset.Icc 1 ℓ, ((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m) +
          ∑ j ∈ Finset.Icc 1 ℓ, ∑ m ∈ Finset.Icc j ℓ,
            ((ℓ : ℝ) ^ 2 / (N₁ : ℝ)) ^ m * (2 : ℝ) ^ j.choose d *
              ((N₂ : ℝ) ^ j)⁻¹ * (ℓ : ℝ) ^ (2 * j)) := by ring

end Papers.arxiv_2405_04670
