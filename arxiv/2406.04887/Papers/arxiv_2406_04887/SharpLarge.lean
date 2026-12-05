module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Xiangzhou Liu, Fei Peng, "A
   variable version of the quasi-kernel conjecture", arXiv:2406.04887,
   https://arxiv.org/abs/2406.04887. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Eulerian
public import Papers.arxiv_2406_04887.Equivalences

/-!
# Sharp Large Quasi-Kernel Equivalence, Independent-Set Relaxation, and Eulerian Tournaments

This module formalizes Proposition 1.6 and the surrounding sharpness results of
Jiangdong Ai, Xiangzhou Liu, and Fei Peng, *"A variable version of the quasi-kernel conjecture"*
(`v2.tex`), directly on genuine `Digraph V` carriers under standard Lean axioms,
building on `Papers.arxiv_2406_04887.Equivalences` (`IIIsf ↔ III`):

1. **Sink-free reduction and equivalence of `III`, `IIIsf`, `IV`, and `IVsf`
   (Proposition 1.6(a))**:
   - `sharpLargeQuasiKernelSinkFreeConjectureAt_imp_sharpLargeQuasiKernelConjectureAt`:
     `IVsf(α) → IV(α)` for all `α : ℝ`, proved for `α ≤ 1 / 2` by strong induction on `Nat.card V`
     restricting to `(D.closedInNeighborSet {v})ᶜ` at a sink `v`, and for `1 / 2 < α` via
     `Digraph.not_sharpLargeQuasiKernelSinkFreeConjectureAt_of_half_lt`.
   - `Papers.arxiv_2406_04887.largeQuasiKernelConjectureAt_imp_sharpLargeQuasiKernelConjectureAt`:
     `III(α) → IV(α)` for all `α : ℝ`, proved by iterating `Digraph.cycThreeBlowup` along
     `β_k = 1 / 2 + 1 / (2 * 3 ^ k)` and passing to large `k` against the minimum failing gap on
     any fixed finite loopless digraph.
   - Full equivalences for all `α : ℝ` (combining with
     `Papers.arxiv_2406_04887.largeQuasiKernelSinkFreeConjectureAt_imp_largeQuasiKernelConjectureAt`
     from `Equivalences`):
     `Papers.arxiv_2406_04887.largeQuasiKernelConjectureAt_iff_sharpLargeQuasiKernelConjectureAt`,
     `largeQuasiKernelSinkFreeConjectureAt_iff_sharpLargeQuasiKernelSinkFreeConjectureAt`,
     `Papers.arxiv_2406_04887.sharpLargeQuasiKernelConjectureAt_iff_sinkFree`, and
     `Papers.arxiv_2406_04887.largeQuasiKernelConjecture_iff_sharpLargeQuasiKernelConjectureAt_half`
     (answering Spiro's Question 7.9 at `α = 1 / 2`).
2. **Sharpness of `IV(1/2)` via disjoint unions of Eulerian tournaments**:
   - `Papers.arxiv_2406_04887.disjointUnion` on `Σ i, V i`, preserving looplessness and
     sink-freeness and splitting independent sets, open/closed in-neighborhoods, and quasi-kernels
     fiberwise.
   - Every finite nonempty balanced tournament `T : Digraph W` is Eulerian (`IsEulerianTrail`),
     has odd vertex cardinality `2 * T.inDegree v + 1 = Nat.card W` (and is sink-free whenever
     `Nontrivial W`), and satisfies `(Q.ncard : ℝ) / 2 + ((T.openInNeighborSet Q).ncard : ℝ) =
     (Nat.card W : ℝ) / 2` for every quasi-kernel `Q` (with concrete odd-order family
     `Papers.arxiv_2406_04887.regCycTournament`).
   - Every finite nonempty disjoint union of finite nonempty balanced tournaments satisfies
     `HasSharpLargeQuasiKernel (1 / 2)` with exact equality on every quasi-kernel and fails
     `HasSharpLargeQuasiKernel α` for every `1 / 2 < α`.
3. **Unconditional independent-set relaxation and tightness (Proposition 1.6(b))**:
   - `Papers.arxiv_2406_04887.exists_isMaximalIndepSet_half_ncard_add_openInNeighborSet` and
     `Papers.arxiv_2406_04887.exists_isIndepSet_half_ncard_add_openInNeighborSet`: every finite
     loopless digraph admits a (maximal) independent set `I` with `(Nat.card V : ℝ) / 2 ≤
     (I.ncard : ℝ) / 2 + ((D.openInNeighborSet I).ncard : ℝ)`, proved directly by strong induction
     on `Nat.card V` at a vertex `v` with `D.outDegree v ≤ D.inDegree v`.
   - Tightness on finite balanced tournaments (both individually and under `disjointUnion`, as well
     as concretely on `Digraph.cycTournamentFinThree`), where every independent set `I` satisfies
     `(I.ncard : ℝ) / 2 + ((T.openInNeighborSet I).ncard : ℝ) ≤ (Nat.card V : ℝ) / 2`.

## Main declarations

- `sharpLargeQuasiKernelSinkFreeConjectureAt_imp_sharpLargeQuasiKernelConjectureAt`,
  `Papers.arxiv_2406_04887.cycThreeBlowup_isQuasiKernel_proj`,
  `Papers.arxiv_2406_04887.cycThreeBlowup_ncard_proj`,
  `Papers.arxiv_2406_04887.cycThreeBlowup_openInNeighborSet_ncard`,
  `Papers.arxiv_2406_04887.largeQuasiKernelConjectureAt_imp_sharpLargeQuasiKernelConjectureAt`,
  `Papers.arxiv_2406_04887.largeQuasiKernelConjectureAt_iff_sharpLargeQuasiKernelConjectureAt`,
  `largeQuasiKernelSinkFreeConjectureAt_iff_sharpLargeQuasiKernelSinkFreeConjectureAt`,
  `Papers.arxiv_2406_04887.sharpLargeQuasiKernelConjectureAt_iff_sinkFree`,
  `Papers.arxiv_2406_04887.largeQuasiKernelConjecture_iff_sharpLargeQuasiKernelConjectureAt_half`
- `Papers.arxiv_2406_04887.disjointUnion`,
  `Papers.arxiv_2406_04887.IsTournament.exists_closed_isEulerianTrail_of_isBalanced`,
  `Papers.arxiv_2406_04887.IsTournament.two_mul_inDegree_add_one_eq_card_of_isBalanced`,
  `Papers.arxiv_2406_04887.IsTournament.odd_card_of_isBalanced`,
  `Papers.arxiv_2406_04887.IsTournament.isSinkFree_iff_nontrivial_of_isBalanced`,
  `Papers.arxiv_2406_04887.IsTournament.sharpLarge_value_eq_of_isBalanced`,
  `Papers.arxiv_2406_04887.IsTournament.hasSharpLargeQuasiKernel_half_of_isBalanced`,
  `Papers.arxiv_2406_04887.IsTournament.not_hasSharpLargeQuasiKernel_of_isBalanced_of_half_lt`,
  `Papers.arxiv_2406_04887.disjointUnion_sharpLarge_value_eq_of_isBalanced`,
  `Papers.arxiv_2406_04887.disjointUnion_hasSharpLargeQuasiKernel_half_of_isBalanced`,
  `Papers.arxiv_2406_04887.disjointUnion_not_hasSharpLargeQuasiKernel_of_isBalanced_of_half_lt`,
  `Papers.arxiv_2406_04887.disjointUnion_isSinkFree_of_isBalanced`,
  `Papers.arxiv_2406_04887.regCycTournament`,
  `Papers.arxiv_2406_04887.disjointUnion_regCycTournament_sharpness`
- `Papers.arxiv_2406_04887.exists_outDegree_le_inDegree`,
  `Papers.arxiv_2406_04887.exists_isMaximalIndepSet_half_ncard_add_openInNeighborSet`,
  `Papers.arxiv_2406_04887.exists_isIndepSet_half_ncard_add_openInNeighborSet`,
  `Papers.arxiv_2406_04887.IsTournament.indepSet_sharpLarge_value_le_of_isBalanced`,
  `Papers.arxiv_2406_04887.IsTournament.maximalIndepSet_sharpLarge_value_eq_of_isBalanced`,
  `Papers.arxiv_2406_04887.disjointUnion_indepSet_sharpLarge_value_le_of_isBalanced`,
  `Papers.arxiv_2406_04887.isBalanced_cycTournamentFinThree`,
  `Papers.arxiv_2406_04887.cycTournamentFinThree_indepSet_sharpLarge_value_le`

## Source correspondence

- `v2.tex`:
  - Conjecture 1.2, Conjecture Scheme 1.3 (parts III and IV), and Proposition 1.6(a):
    (`sharpLargeQuasiKernelSinkFreeConjectureAt_imp_sharpLargeQuasiKernelConjectureAt`,
    `largeQuasiKernelConjectureAt_imp_sharpLargeQuasiKernelConjectureAt`, and full equivalences
    including `largeQuasiKernelConjecture_iff_sharpLargeQuasiKernelConjectureAt_half`), lines
    152–159 and 217–224.
  - Sharpness of `IV(1/2)` and independent-set tightness via disjoint unions of Eulerian
    tournaments: line 152 (`disjointUnion`,
    `IsTournament.exists_closed_isEulerianTrail_of_isBalanced`,
    `disjointUnion_hasSharpLargeQuasiKernel_half_of_isBalanced`,
    `disjointUnion_not_hasSharpLargeQuasiKernel_of_isBalanced_of_half_lt`,
    `disjointUnion_indepSet_sharpLarge_value_le_of_isBalanced`).
  - Proposition 1.6(b): lines 157 and 225–229
    (`exists_isMaximalIndepSet_half_ncard_add_openInNeighborSet`,
    `exists_isIndepSet_half_ncard_add_openInNeighborSet`).
-/

@[expose] public section

open Finset Function Digraph

namespace Papers.arxiv_2406_04887

/-! ### 1. Proposition 1.6(a): Sink-Free Reductions and `C₃`-Blowup Equivalence -/

section Proposition16a

private lemma hasSharpLargeQuasiKernel_of_sinkFree_of_le_half {α : ℝ} (hα : α ≤ 1 / 2)
    (hsf : SharpLargeQuasiKernelSinkFreeConjectureAt α) :
    ∀ (n : ℕ) (V : Type) [Finite V] (D : Digraph V),
      Nat.card V = n → D.IsLoopless → D.HasSharpLargeQuasiKernel α := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ D hn hD
    by_cases hD_sf : D.IsSinkFree
    · exact (sharpLargeQuasiKernelSinkFreeConjectureAt_iff_finite.{0} α).mp hsf V D hD hD_sf
    · rw [isSinkFree_iff] at hD_sf
      push Not at hD_sf
      obtain ⟨v, hv_out⟩ := hD_sf
      have hv : D.IsSink v := isSink_iff.mpr hv_out
      let A : Set V := (D.closedInNeighborSet {v})ᶜ
      have hvA : v ∉ A := by
        simp [A]
      have hcard_A : Nat.card A < n := by
        rw [← hn, Nat.card_coe_set_eq, ← Set.ncard_univ]
        exact Set.ncard_lt_ncard
          (Set.ssubset_univ_iff.mpr fun hU ↦ hvA (hU ▸ Set.mem_univ v))
      obtain ⟨Q_A, hQ_A, hbound_A⟩ := ih (Nat.card A) hcard_A A (D.induce A) rfl (hD.induce A)
      let Q : Set V := insert v (Subtype.val '' Q_A)
      have hQ : D.IsQuasiKernel Q := hQ_A.insert_isSink (hD v) hv
      have hv_not_im : v ∉ Subtype.val '' Q_A := fun ⟨x, _, hxv⟩ ↦ hvA (hxv ▸ x.2)
      have hQ_card : Q.ncard = Q_A.ncard + 1 := by
        rw [Set.ncard_insert_of_notMem hv_not_im (Set.toFinite _),
          Set.ncard_image_of_injective _ Subtype.val_injective]
      let S₁ : Set V := Subtype.val '' ((D.induce A).openInNeighborSet Q_A)
      let S₂ : Set V := D.inNeighborSet v
      have hS₁_sub : S₁ ⊆ D.openInNeighborSet Q := by
        rintro _ ⟨x, hx, rfl⟩
        rw [mem_openInNeighborSet_iff] at hx ⊢
        obtain ⟨hxQ, y, hyQ, hxy⟩ := hx
        refine ⟨?_, y.1, .inr ⟨y, hyQ, rfl⟩, induce_adj.mp hxy⟩
        rintro (hx_v | ⟨z, hzQ, hzx⟩)
        · exact hvA (hx_v ▸ x.2)
        · exact hxQ (Subtype.ext hzx ▸ hzQ)
      have hS₂_sub : S₂ ⊆ D.openInNeighborSet Q := by
        rintro u huv
        rw [mem_openInNeighborSet_iff]
        refine ⟨?_, v, .inl rfl, huv⟩
        rintro (huv_eq | ⟨y, _, hyu⟩)
        · have huv' : D.Adj u v := huv
          exact hD v (huv_eq ▸ huv')
        · exact y.2 (mem_closedInNeighborSet_iff.mpr (.inr ⟨v, rfl, hyu ▸ huv⟩))
      have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun u ⟨x, _, hxu⟩ huv ↦
        x.2 (hxu ▸ mem_closedInNeighborSet_iff.mpr (.inr ⟨v, rfl, huv⟩))
      have hopen_le : ((D.induce A).openInNeighborSet Q_A).ncard + S₂.ncard ≤
          (D.openInNeighborSet Q).ncard := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        change S₁.ncard + S₂.ncard ≤ (D.openInNeighborSet Q).ncard
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
        exact Set.ncard_le_ncard (Set.union_subset hS₁_sub hS₂_sub) (Set.toFinite _)
      have hAc : Aᶜ = insert v S₂ := by
        ext u
        simp only [A, compl_compl, mem_closedInNeighborSet_iff, Set.mem_singleton_iff,
          exists_eq_left, Set.mem_insert_iff, S₂, mem_inNeighborSet_iff]
      have hAc_card : Aᶜ.ncard = S₂.ncard + 1 :=
        hAc ▸ Set.ncard_insert_of_notMem (hD v) (Set.toFinite _)
      have hsum : A.ncard + Aᶜ.ncard = Nat.card V := by
        rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
          Set.union_compl_self, Set.ncard_univ]
      have hA_le : (Nat.card A : ℝ) + 1 ≤ (Nat.card V : ℝ) := by
        rw [Nat.card_coe_set_eq]
        exact_mod_cast (by omega : A.ncard + 1 ≤ Nat.card V)
      have hS₂_sum : (Nat.card A : ℝ) + (S₂.ncard : ℝ) + 1 = (Nat.card V : ℝ) := by
        rw [Nat.card_coe_set_eq]
        exact_mod_cast (by omega : A.ncard + S₂.ncard + 1 = Nat.card V)
      have hQ_cardR : (Q.ncard : ℝ) = (Q_A.ncard : ℝ) + 1 := by exact_mod_cast hQ_card
      have hopen_leR : (((D.induce A).openInNeighborSet Q_A).ncard : ℝ) + (S₂.ncard : ℝ) ≤
          ((D.openInNeighborSet Q).ncard : ℝ) := by exact_mod_cast hopen_le
      have hmul : (α - 1) * ((Nat.card V : ℝ) - 1) ≤ (α - 1) * (Nat.card A : ℝ) :=
        mul_le_mul_of_nonpos_left (by linarith) (by linarith)
      exact ⟨Q, hQ, by linarith⟩

/-- For every `α : ℝ`, the sink-free sharp large quasi-kernel conjecture at `α` implies the
unconditional sharp large quasi-kernel conjecture at `α`. -/
theorem sharpLargeQuasiKernelSinkFreeConjectureAt_imp_sharpLargeQuasiKernelConjectureAt
    {α : ℝ} (h : SharpLargeQuasiKernelSinkFreeConjectureAt α) :
    SharpLargeQuasiKernelConjectureAt α := by
  by_cases hα : α ≤ 1 / 2
  · exact fun n D hD ↦
      hasSharpLargeQuasiKernel_of_sinkFree_of_le_half hα h n (Fin n) D (Nat.card_fin n) hD
  · exact (not_sharpLargeQuasiKernelSinkFreeConjectureAt_of_half_lt (not_le.mp hα) h).elim

/-- Any independent set `Q'` in `D.cycThreeBlowup` meets each `Fin 3`-fiber in at most one
vertex, so `Prod.fst` is injective on `Q'`. -/
theorem cycThreeBlowup_injOn_fst_of_isIndepSet {V : Type*} {D : Digraph V}
    {Q' : Set (V × Fin 3)} (hQ' : D.cycThreeBlowup.IsIndepSet Q') : Set.InjOn Prod.fst Q' := by
  rintro ⟨u, i⟩ hui ⟨v, j⟩ hvj (rfl : u = v)
  by_contra hne
  have hij : i ≠ j := fun h ↦ hne (congrArg (Prod.mk u) h)
  rcases isTournament_cycTournamentFinThree.adj_or_adj hij with h | h
  · exact hQ' hui hvj ((cycThreeBlowup_adj D (u, i) (u, j)).mpr (.inl ⟨rfl, h⟩))
  · exact hQ' hvj hui ((cycThreeBlowup_adj D (u, j) (u, i)).mpr (.inl ⟨rfl, h⟩))

/-- The projection `Prod.fst '' Q'` of any quasi-kernel `Q'` of `D.cycThreeBlowup` is a
quasi-kernel of `D`. -/
theorem cycThreeBlowup_isQuasiKernel_proj {V : Type*} {D : Digraph V} {Q' : Set (V × Fin 3)}
    (hQ' : D.cycThreeBlowup.IsQuasiKernel Q') : D.IsQuasiKernel (Prod.fst '' Q') := by
  rw [isQuasiKernel_iff_forall]
  refine ⟨?_, fun u ↦ ?_⟩
  · rintro u ⟨⟨u', i⟩, hui, rfl⟩ v ⟨⟨v', j⟩, hvj, rfl⟩ huv
    exact hQ'.isIndepSet hui hvj ((cycThreeBlowup_adj D (u', i) (v', j)).mpr (.inr huv))
  · rcases (isQuasiKernel_iff_forall.mp hQ').2 (u, 0) with
        hu | ⟨⟨v, j⟩, hvj, huv⟩ | ⟨⟨w, k⟩, huw, ⟨v, j⟩, hvj, hwv⟩
    · exact .inl ⟨(u, 0), hu, rfl⟩
    · rw [cycThreeBlowup_adj] at huv
      rcases huv with ⟨rfl, -⟩ | huv
      · exact .inl ⟨(u, j), hvj, rfl⟩
      · exact .inr (.inl ⟨v, ⟨(v, j), hvj, rfl⟩, huv⟩)
    · rw [cycThreeBlowup_adj] at huw hwv
      rcases huw with ⟨rfl, -⟩ | huw <;> rcases hwv with ⟨rfl, -⟩ | hwv
      · exact .inl ⟨(u, j), hvj, rfl⟩
      · exact .inr (.inl ⟨v, ⟨(v, j), hvj, rfl⟩, hwv⟩)
      · exact .inr (.inl ⟨w, ⟨(w, j), hvj, rfl⟩, huw⟩)
      · exact .inr (.inr ⟨w, huw, v, ⟨(v, j), hvj, rfl⟩, hwv⟩)

/-- Every quasi-kernel `Q'` of `D.cycThreeBlowup` has the same cardinality as its projection
`Prod.fst '' Q'`. -/
theorem cycThreeBlowup_ncard_proj {V : Type*} {D : Digraph V} {Q' : Set (V × Fin 3)}
    (hQ' : D.cycThreeBlowup.IsQuasiKernel Q') : Q'.ncard = (Prod.fst '' Q').ncard :=
  (cycThreeBlowup_injOn_fst_of_isIndepSet hQ'.isIndepSet).ncard_image.symm

private lemma cycTournamentFinThree_adj_iff_eq_add_two (i j : Fin 3) :
    cycTournamentFinThree.Adj i j ↔ i = j + 2 := by
  fin_cases i <;> fin_cases j <;> decide

/-- For any quasi-kernel `Q'` of a finite digraph `D.cycThreeBlowup` with projection
`Q := Prod.fst '' Q'`, `|N⁻(Q')| = |Q| + 3 * |N⁻(Q)|`. -/
theorem cycThreeBlowup_openInNeighborSet_ncard {V : Type*} [Finite V] {D : Digraph V}
    {Q' : Set (V × Fin 3)} (hQ' : D.cycThreeBlowup.IsQuasiKernel Q') :
    (D.cycThreeBlowup.openInNeighborSet Q').ncard =
      (Prod.fst '' Q').ncard + 3 * (D.openInNeighborSet (Prod.fst '' Q')).ncard := by
  let Q : Set V := Prod.fst '' Q'
  let f : V × Fin 3 → V × Fin 3 := fun x ↦ (x.1, x.2 + 2)
  have hf_inj : Injective f := fun ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ h ↦ by
    obtain ⟨rfl, hi⟩ := Prod.mk.injEq u₁ (i₁ + 2) u₂ (i₂ + 2) ▸ h
    have hi' : i₁ = i₂ := by
      have : i₁ + 2 + 1 = i₂ + 2 + 1 := congrArg (· + 1) hi
      simpa [add_assoc] using this
    exact congrArg (Prod.mk u₁) hi'
  let S₁ : Set (V × Fin 3) := f '' Q'
  let S₂ : Set (V × Fin 3) := D.openInNeighborSet Q ×ˢ (Set.univ : Set (Fin 3))
  have hS_eq : D.cycThreeBlowup.openInNeighborSet Q' = S₁ ∪ S₂ := by
    ext ⟨u, i⟩
    rw [mem_openInNeighborSet_iff, Set.mem_union]
    constructor
    · rintro ⟨hui, ⟨v, j⟩, hvj, huv⟩
      rw [cycThreeBlowup_adj] at huv
      rcases huv with ⟨rfl, hij⟩ | huv
      · rw [cycTournamentFinThree_adj_iff_eq_add_two] at hij
        exact .inl ⟨(u, j), hvj, Prod.ext rfl hij.symm⟩
      · refine .inr ⟨⟨?_, v, ⟨(v, j), hvj, rfl⟩, huv⟩, Set.mem_univ i⟩
        rintro ⟨⟨u', i'⟩, hui', rfl⟩
        exact hQ'.isIndepSet hui' hvj ((cycThreeBlowup_adj D (u', i') (v, j)).mpr (.inr huv))
    · rintro (⟨⟨v, j⟩, hvj, hfv⟩ | ⟨⟨huQ, v, ⟨⟨v', j⟩, hvj, rfl⟩, huv⟩, -⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hfv
        refine ⟨fun hmem ↦ ?_, (v, j), hvj,
          (cycThreeBlowup_adj D (v, j + 2) (v, j)).mpr
            (.inl ⟨rfl, (cycTournamentFinThree_adj_iff_eq_add_two (j + 2) j).mpr rfl⟩)⟩
        exact hQ'.isIndepSet hmem hvj ((cycThreeBlowup_adj D (v, j + 2) (v, j)).mpr
          (.inl ⟨rfl, (cycTournamentFinThree_adj_iff_eq_add_two (j + 2) j).mpr rfl⟩))
      · refine ⟨fun hmem ↦ huQ ⟨(u, i), hmem, rfl⟩, (v', j), hvj,
          (cycThreeBlowup_adj D (u, i) (v', j)).mpr (.inr huv)⟩
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun ⟨u, i⟩ h₁ h₂ ↦ by
    obtain ⟨⟨v, j⟩, hvj, hfv⟩ := h₁
    obtain ⟨rfl, -⟩ := Prod.mk.injEq _ _ _ _ ▸ hfv
    exact h₂.1.1 ⟨(v, j), hvj, rfl⟩
  rw [hS_eq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective Q' hf_inj, cycThreeBlowup_ncard_proj hQ', Set.ncard_prod,
    Set.ncard_univ, Nat.card_fin, mul_comm]

private noncomputable def βSeq (k : ℕ) : ℝ := 1 / 2 + 1 / (2 * (3 : ℝ) ^ k)

private lemma βSeq_zero : βSeq 0 = 1 := by
  simp [βSeq]
  norm_num

private lemma βSeq_succ (k : ℕ) : βSeq (k + 1) = (βSeq k + 1) / 3 := by
  simp only [βSeq, pow_succ]
  field_simp
  ring

private lemma exists_isQuasiKernel_βSeq {α : ℝ} (h : LargeQuasiKernelConjectureAt α) (k : ℕ) :
    ∀ {V : Type} [Finite V] (D : Digraph V), D.IsLoopless →
      ∃ Q : Set V, D.IsQuasiKernel Q ∧
        α * (Nat.card V : ℝ) ≤ βSeq k * (Q.ncard : ℝ) + ((D.openInNeighborSet Q).ncard : ℝ) := by
  induction k with
  | zero =>
    intro V _ D hD
    obtain ⟨Q, hQ, hcard⟩ := (largeQuasiKernelConjectureAt_iff_finite.{0} α).mp h V D hD
    rw [D.ncard_closedInNeighborSet Q] at hcard
    refine ⟨Q, hQ, ?_⟩
    rw [βSeq_zero, one_mul]
    exact_mod_cast hcard
  | succ k ih =>
    intro V _ D hD
    obtain ⟨Q', hQ', hcard'⟩ := ih D.cycThreeBlowup hD.cycThreeBlowup
    let Q : Set V := Prod.fst '' Q'
    have hQ : D.IsQuasiKernel Q := cycThreeBlowup_isQuasiKernel_proj hQ'
    have hQ_card : Q'.ncard = Q.ncard := cycThreeBlowup_ncard_proj hQ'
    have hopen_card : (D.cycThreeBlowup.openInNeighborSet Q').ncard =
        Q.ncard + 3 * (D.openInNeighborSet Q).ncard :=
      cycThreeBlowup_openInNeighborSet_ncard hQ'
    have hV_card : Nat.card (V × Fin 3) = Nat.card V * 3 := by rw [Nat.card_prod, Nat.card_fin]
    have hcast : α * ((Nat.card V : ℝ) * 3) ≤
        βSeq k * (Q.ncard : ℝ) + ((Q.ncard : ℝ) + 3 * ((D.openInNeighborSet Q).ncard : ℝ)) := by
      have hV' : (Nat.card (V × Fin 3) : ℝ) = (Nat.card V : ℝ) * 3 := by exact_mod_cast hV_card
      have hQ'R : (Q'.ncard : ℝ) = (Q.ncard : ℝ) := by exact_mod_cast hQ_card
      have hopen'R : ((D.cycThreeBlowup.openInNeighborSet Q').ncard : ℝ) =
          (Q.ncard : ℝ) + 3 * ((D.openInNeighborSet Q).ncard : ℝ) := by exact_mod_cast hopen_card
      rwa [hV', hQ'R, hopen'R] at hcard'
    refine ⟨Q, hQ, ?_⟩
    rw [βSeq_succ]
    linarith

/-- For every `α : ℝ`, the large quasi-kernel conjecture at `α` implies the sharp large
quasi-kernel conjecture at `α`. -/
theorem largeQuasiKernelConjectureAt_imp_sharpLargeQuasiKernelConjectureAt {α : ℝ}
    (h : LargeQuasiKernelConjectureAt α) : SharpLargeQuasiKernelConjectureAt α := by
  intro n D hD
  by_contra hfail
  classical
  let S : Finset (Finset (Fin n)) := Finset.univ.filter fun Q ↦ D.IsQuasiKernel (Q : Set (Fin n))
  have hS : S.Nonempty := by
    obtain ⟨Q, hQ⟩ := hD.exists_isQuasiKernel_finset
    exact ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩⟩
  let gap : Finset (Fin n) → ℝ := fun Q ↦
    α * (Nat.card (Fin n) : ℝ) -
      (((Q : Set (Fin n)).ncard : ℝ) / 2 + ((D.openInNeighborSet (Q : Set (Fin n))).ncard : ℝ))
  have hpos : ∀ Q ∈ S, 0 < gap Q := fun Q hQS ↦ by
    have hQ : D.IsQuasiKernel (Q : Set (Fin n)) := (Finset.mem_filter.mp hQS).2
    have hnot : ¬ α * (Nat.card (Fin n) : ℝ) ≤
        ((Q : Set (Fin n)).ncard : ℝ) / 2 + ((D.openInNeighborSet (Q : Set (Fin n))).ncard : ℝ) :=
      fun hle ↦ hfail ⟨(Q : Set (Fin n)), hQ, hle⟩
    exact sub_pos.mpr (not_le.mp hnot)
  let ε : ℝ := S.inf' hS gap
  have hε : 0 < ε := (Finset.lt_inf'_iff hS).mpr hpos
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((Nat.card (Fin n) : ℝ) / (2 * ε))
    (by norm_num : (1 : ℝ) < 3)
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have hdiv_lt : (Nat.card (Fin n) : ℝ) / (2 * (3 : ℝ) ^ k) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hk' := (div_lt_iff₀ (by positivity)).mp hk
    linarith
  obtain ⟨Q₀, hQ₀, hbound⟩ := exists_isQuasiKernel_βSeq h k D hD
  obtain ⟨Q, hQ_coe⟩ := Q₀.toFinite.exists_finset_coe
  have hQS : Q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ_coe ▸ hQ₀⟩
  have hε_le : ε ≤ gap Q := Finset.inf'_le gap hQS
  have hQ₀_le : (Q₀.ncard : ℝ) ≤ (Nat.card (Fin n) : ℝ) := by
    have hnat : Q₀.ncard ≤ Nat.card (Fin n) := by
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    exact_mod_cast hnat
  have hmul : (Q₀.ncard : ℝ) / (2 * (3 : ℝ) ^ k) ≤ (Nat.card (Fin n) : ℝ) / (2 * (3 : ℝ) ^ k) :=
    div_le_div_of_nonneg_right hQ₀_le (by positivity)
  have hsplit : βSeq k * (Q₀.ncard : ℝ) =
      (Q₀.ncard : ℝ) / 2 + (Q₀.ncard : ℝ) / (2 * (3 : ℝ) ^ k) := by
    simp only [βSeq]
    ring
  rw [hsplit] at hbound
  simp only [gap, hQ_coe] at hε_le
  linarith

/-- For every `α : ℝ`, the large quasi-kernel conjecture at `α` is equivalent to the sharp large
quasi-kernel conjecture at `α`. -/
theorem largeQuasiKernelConjectureAt_iff_sharpLargeQuasiKernelConjectureAt (α : ℝ) :
    LargeQuasiKernelConjectureAt α ↔ SharpLargeQuasiKernelConjectureAt α :=
  ⟨largeQuasiKernelConjectureAt_imp_sharpLargeQuasiKernelConjectureAt,
    SharpLargeQuasiKernelConjectureAt.largeQuasiKernelConjectureAt⟩

/-- For every `α : ℝ`, the sink-free large quasi-kernel conjecture at `α` is equivalent to the
sink-free sharp large quasi-kernel conjecture at `α`. -/
theorem largeQuasiKernelSinkFreeConjectureAt_iff_sharpLargeQuasiKernelSinkFreeConjectureAt
    (α : ℝ) :
    LargeQuasiKernelSinkFreeConjectureAt α ↔ SharpLargeQuasiKernelSinkFreeConjectureAt α :=
  ⟨fun h ↦ ((largeQuasiKernelConjectureAt_iff_sharpLargeQuasiKernelConjectureAt α).mp
      (largeQuasiKernelSinkFreeConjectureAt_imp_largeQuasiKernelConjectureAt α h)).sinkFree,
    SharpLargeQuasiKernelSinkFreeConjectureAt.largeQuasiKernelSinkFreeConjectureAt⟩

/-- For every `α : ℝ`, the sharp large quasi-kernel conjecture at `α` is equivalent to its
sink-free specialization. -/
theorem sharpLargeQuasiKernelConjectureAt_iff_sinkFree (α : ℝ) :
    SharpLargeQuasiKernelConjectureAt α ↔ SharpLargeQuasiKernelSinkFreeConjectureAt α :=
  ⟨SharpLargeQuasiKernelConjectureAt.sinkFree,
    sharpLargeQuasiKernelSinkFreeConjectureAt_imp_sharpLargeQuasiKernelConjectureAt⟩

/-- Spiro's `LargeQuasiKernelConjecture` is equivalent to `SharpLargeQuasiKernelConjectureAt` at
threshold `α = 1 / 2`. -/
theorem largeQuasiKernelConjecture_iff_sharpLargeQuasiKernelConjectureAt_half :
    LargeQuasiKernelConjecture ↔ SharpLargeQuasiKernelConjectureAt (1 / 2) :=
  (largeQuasiKernelConjecture_iff).trans
    (largeQuasiKernelConjectureAt_iff_sharpLargeQuasiKernelConjectureAt (1 / 2))

end Proposition16a

/-! ### 2. Disjoint Unions and Sharpness via Eulerian Tournaments -/

section DisjointUnionAndEulerianTournaments

/-- The disjoint union of an indexed family of digraphs `D i` on `V i`, carried on `Σ i, V i`. -/
def disjointUnion {ι : Type*} (V : ι → Type*) (D : ∀ i, Digraph (V i)) :
    Digraph (Σ i, V i) where
  Adj x y := ∃ h : x.1 = y.1, (D x.1).Adj x.2 (h ▸ y.2)

/-- Definitional unfolding of `disjointUnion`. -/
lemma disjointUnion_def {ι : Type*} (V : ι → Type*) (D : ∀ i, Digraph (V i)) :
    disjointUnion V D = ⟨fun x y ↦ ∃ h : x.1 = y.1, (D x.1).Adj x.2 (h ▸ y.2)⟩ := rfl

/-- Adjacency characterization for `disjointUnion`. -/
@[simp, grind =] theorem disjointUnion_adj {ι : Type*} (V : ι → Type*)
    (D : ∀ i, Digraph (V i)) (x y : Σ i, V i) :
    (disjointUnion V D).Adj x y ↔ ∃ h : x.1 = y.1, (D x.1).Adj x.2 (h ▸ y.2) := .rfl

/-- Adjacency within a single component `i` of `disjointUnion`. -/
theorem disjointUnion_adj_mk_same {ι : Type*} {V : ι → Type*} {D : ∀ i, Digraph (V i)}
    {i : ι} {u v : V i} : (disjointUnion V D).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (D i).Adj u v := by
  simp

/-- A disjoint union of digraphs is loopless if and only if each component digraph is loopless.
-/
theorem isLoopless_disjointUnion_iff {ι : Type*} {V : ι → Type*} {D : ∀ i, Digraph (V i)} :
    (disjointUnion V D).IsLoopless ↔ ∀ i, (D i).IsLoopless := by
  refine ⟨fun h i v hv ↦ h ⟨i, v⟩ ⟨rfl, hv⟩, fun h ⟨i, v⟩ ⟨heq, hv⟩ ↦ h i v ?_⟩
  simpa using hv

/-- A disjoint union of loopless digraphs is loopless. -/
theorem IsLoopless.disjointUnion {ι : Type*} {V : ι → Type*} {D : ∀ i, Digraph (V i)}
    (h : ∀ i, (D i).IsLoopless) : (disjointUnion V D).IsLoopless :=
  isLoopless_disjointUnion_iff.mpr h

/-- A disjoint union of digraphs is sink-free if and only if each component digraph is sink-free.
-/
theorem isSinkFree_disjointUnion_iff {ι : Type*} {V : ι → Type*} {D : ∀ i, Digraph (V i)} :
    (disjointUnion V D).IsSinkFree ↔ ∀ i, (D i).IsSinkFree := by
  rw [isSinkFree_iff]
  refine ⟨fun h i ↦ isSinkFree_iff.mpr fun u ↦ ?_, fun h ⟨i, u⟩ ↦ ?_⟩
  · obtain ⟨⟨j, v⟩, hadj⟩ := h ⟨i, u⟩
    rw [disjointUnion_adj] at hadj
    obtain ⟨hj, huv⟩ := hadj
    dsimp only at hj
    subst hj
    exact ⟨v, huv⟩
  · obtain ⟨v, huv⟩ := (isSinkFree_iff.mp (h i)) u
    exact ⟨⟨i, v⟩, rfl, huv⟩

/-- A disjoint union of sink-free digraphs is sink-free. -/
theorem IsSinkFree.disjointUnion {ι : Type*} {V : ι → Type*} {D : ∀ i, Digraph (V i)}
    (h : ∀ i, (D i).IsSinkFree) : (disjointUnion V D).IsSinkFree :=
  isSinkFree_disjointUnion_iff.mpr h

/-- A set `S` is independent in `disjointUnion V D` iff each fiber `Sigma.mk i ⁻¹' S` is
independent in `D i`. -/
theorem disjointUnion_isIndepSet_iff {ι : Type*} {V : ι → Type*} {D : ∀ i, Digraph (V i)}
    {S : Set (Σ i, V i)} :
    (disjointUnion V D).IsIndepSet S ↔ ∀ i, (D i).IsIndepSet (Sigma.mk i ⁻¹' S) := by
  simp only [isIndepSet_iff, Set.mem_preimage]
  refine ⟨fun h i u hu v hv huv ↦ h hu hv ⟨rfl, huv⟩, ?_⟩
  rintro h ⟨i, u⟩ hu ⟨j, v⟩ hv ⟨hj, huv⟩
  dsimp only at hj
  subst hj
  exact h i hu hv huv

/-- The `i`-fiber of the open in-neighborhood of `S` in `disjointUnion V D` equals the open
in-neighborhood of `Sigma.mk i ⁻¹' S` in `D i`. -/
theorem disjointUnion_preimage_openInNeighborSet {ι : Type*} {V : ι → Type*}
    (D : ∀ i, Digraph (V i)) (S : Set (Σ i, V i)) (i : ι) :
    Sigma.mk i ⁻¹' ((disjointUnion V D).openInNeighborSet S) =
      (D i).openInNeighborSet (Sigma.mk i ⁻¹' S) := by
  ext u
  simp only [Set.mem_preimage, mem_openInNeighborSet_iff, disjointUnion_adj]
  refine ⟨?_, fun ⟨hu, v, hv, huv⟩ ↦ ⟨hu, ⟨i, v⟩, hv, rfl, huv⟩⟩
  rintro ⟨hu, ⟨j, v⟩, hv, hj, huv⟩
  dsimp only at hj
  subst hj
  exact ⟨hu, v, hv, huv⟩

/-- The `i`-fiber of the closed in-neighborhood of `S` in `disjointUnion V D` equals the closed
in-neighborhood of `Sigma.mk i ⁻¹' S` in `D i`. -/
theorem disjointUnion_preimage_closedInNeighborSet {ι : Type*} {V : ι → Type*}
    (D : ∀ i, Digraph (V i)) (S : Set (Σ i, V i)) (i : ι) :
    Sigma.mk i ⁻¹' ((disjointUnion V D).closedInNeighborSet S) =
      (D i).closedInNeighborSet (Sigma.mk i ⁻¹' S) := by
  rw [closedInNeighborSet_def, Set.preimage_union, disjointUnion_preimage_openInNeighborSet,
    ← closedInNeighborSet_def]

/-- A set `Q` is a quasi-kernel of `disjointUnion V D` iff each fiber `Sigma.mk i ⁻¹' Q` is a
quasi-kernel of `D i`. -/
theorem disjointUnion_isQuasiKernel_iff {ι : Type*} {V : ι → Type*} {D : ∀ i, Digraph (V i)}
    {Q : Set (Σ i, V i)} :
    (disjointUnion V D).IsQuasiKernel Q ↔ ∀ i, (D i).IsQuasiKernel (Sigma.mk i ⁻¹' Q) := by
  simp only [isQuasiKernel_iff_forall, forall_and, disjointUnion_isIndepSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i u ↦ ?_, fun h ⟨i, u⟩ ↦ ?_⟩
  · rcases h ⟨i, u⟩ with hu | ⟨⟨j, v⟩, hv, hj, huv⟩ |
        ⟨⟨j, w⟩, ⟨hj, huw⟩, ⟨k, v⟩, hv, hk, hwv⟩
    · exact .inl hu
    · dsimp only at hj; subst hj
      exact .inr (.inl ⟨v, hv, huv⟩)
    · dsimp only at hj hk; subst hj hk
      exact .inr (.inr ⟨w, huw, v, hv, hwv⟩)
  · rcases h i u with hu | ⟨v, hv, huv⟩ | ⟨w, huw, v, hv, hwv⟩
    · exact .inl hu
    · exact .inr (.inl ⟨⟨i, v⟩, hv, rfl, huv⟩)
    · exact .inr (.inr ⟨⟨i, w⟩, ⟨rfl, huw⟩, ⟨i, v⟩, hv, rfl, hwv⟩)

private lemma disjointUnion_ncard_eq_sum {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Finite (V i)] (S : Set (Σ i, V i)) :
    S.ncard = ∑ i : ι, (Sigma.mk i ⁻¹' S).ncard := by
  classical
  let _ : ∀ i, Fintype (V i) := fun i ↦ Fintype.ofFinite (V i)
  let F : Finset (Σ i, V i) := Finset.univ.filter (· ∈ S)
  let G : (i : ι) → Finset (V i) := fun i ↦ Finset.univ.filter fun v ↦ ⟨i, v⟩ ∈ S
  have hS : S.ncard = F.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [F]
  have hG : ∀ i : ι, (Sigma.mk i ⁻¹' S).ncard = (G i).card := fun i ↦ by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [G]
  have heq : F = Finset.univ.sigma G := by
    ext ⟨i, v⟩
    simp [F, G]
  rw [hS, heq, Finset.card_sigma]
  simp_rw [hG]

section BalancedTournaments
variable {W : Type*} [Fintype W]

/-- Every finite balanced tournament admits a closed directed Eulerian trail based at any vertex. -/
theorem IsTournament.exists_closed_isEulerianTrail_of_isBalanced {T : Digraph W}
    (hT : T.IsTournament) (hbal : T.IsBalanced) (w : W) :
    ∃ p : TauCeti.ArrowWalk T.AdjHom w w, T.IsEulerianTrail p := by
  rw [exists_closed_isEulerianTrail_iff]
  refine ⟨hbal, fun u _ ↦ ?_⟩
  rw [hT.isOrientationOf_top.toSimpleGraphInclusive_eq]
  by_cases hwu : w = u
  · exact hwu ▸ .refl w
  · exact SimpleGraph.Adj.reachable hwu

/-- At every vertex `v` of a finite balanced tournament `T`, `2 * T.inDegree v + 1 = Nat.card W`.
-/
theorem IsTournament.two_mul_inDegree_add_one_eq_card_of_isBalanced {T : Digraph W}
    (hT : T.IsTournament) (hbal : T.IsBalanced) (v : W) :
    2 * T.inDegree v + 1 = Nat.card W := by
  have hdeg := hT.outDegree_add_inDegree v
  have hcard_pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨v⟩
  rw [← hbal v] at hdeg
  rw [Nat.card_eq_fintype_card]
  omega

/-- Every finite nonempty balanced tournament has odd vertex cardinality. -/
theorem IsTournament.odd_card_of_isBalanced [Nonempty W] {T : Digraph W}
    (hT : T.IsTournament) (hbal : T.IsBalanced) : Odd (Nat.card W) := by
  obtain ⟨v⟩ := ‹Nonempty W›
  exact ⟨T.inDegree v, by
    rw [← IsTournament.two_mul_inDegree_add_one_eq_card_of_isBalanced hT hbal v]⟩

/-- A finite balanced tournament is sink-free if and only if `Nat.card W ≠ 1`. -/
theorem IsTournament.isSinkFree_iff_card_ne_one_of_isBalanced {T : Digraph W}
    (hT : T.IsTournament) (hbal : T.IsBalanced) : T.IsSinkFree ↔ Nat.card W ≠ 1 := by
  rw [isSinkFree_iff_forall_outDegree_pos]
  refine ⟨fun h hcard ↦ ?_, fun hne v ↦ ?_⟩
  · obtain ⟨w⟩ : Nonempty W := Nat.card_pos_iff.mp (by omega) |>.1
    have hdeg := IsTournament.two_mul_inDegree_add_one_eq_card_of_isBalanced hT hbal w
    have hpos := h w
    rw [← hbal w] at hpos
    omega
  · have hdeg := IsTournament.two_mul_inDegree_add_one_eq_card_of_isBalanced hT hbal v
    rw [← hbal v]
    omega

/-- A finite nonempty balanced tournament is sink-free if and only if it has at least two
vertices. -/
theorem IsTournament.isSinkFree_iff_nontrivial_of_isBalanced [Nonempty W] {T : Digraph W}
    (hT : T.IsTournament) (hbal : T.IsBalanced) : T.IsSinkFree ↔ Nontrivial W := by
  rw [IsTournament.isSinkFree_iff_card_ne_one_of_isBalanced hT hbal, Nat.card_eq_fintype_card,
    Fintype.one_lt_card_iff_nontrivial.symm]
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  omega

/-- Every finite balanced tournament on at least two vertices is sink-free. -/
theorem IsTournament.isSinkFree_of_isBalanced [Nontrivial W] {T : Digraph W}
    (hT : T.IsTournament) (hbal : T.IsBalanced) : T.IsSinkFree :=
  (IsTournament.isSinkFree_iff_nontrivial_of_isBalanced hT hbal).mpr ‹Nontrivial W›

/-- In any finite nonempty balanced tournament `T`, every quasi-kernel `Q` achieves exact equality
`(Q.ncard : ℝ) / 2 + ((T.openInNeighborSet Q).ncard : ℝ) = (Nat.card W : ℝ) / 2`. -/
theorem IsTournament.sharpLarge_value_eq_of_isBalanced [Nonempty W] {T : Digraph W}
    (hT : T.IsTournament) (hbal : T.IsBalanced) {Q : Set W} (hQ : T.IsQuasiKernel Q) :
    (Q.ncard : ℝ) / 2 + ((T.openInNeighborSet Q).ncard : ℝ) = (Nat.card W : ℝ) / 2 := by
  obtain ⟨q, rfl, -⟩ := hT.isQuasiKernel_iff_exists_singleton.mp hQ
  rw [hT.isLoopless.openInNeighborSet_singleton q, ← inDegree_eq_ncard, Set.ncard_singleton]
  have hdeg : (2 : ℝ) * (T.inDegree q : ℝ) + 1 = (Nat.card W : ℝ) := by
    exact_mod_cast IsTournament.two_mul_inDegree_add_one_eq_card_of_isBalanced hT hbal q
  linarith

/-- Every finite nonempty balanced tournament satisfies `HasSharpLargeQuasiKernel (1 / 2)`. -/
theorem IsTournament.hasSharpLargeQuasiKernel_half_of_isBalanced [Nonempty W] {T : Digraph W}
    (hT : T.IsTournament) (hbal : T.IsBalanced) : T.HasSharpLargeQuasiKernel (1 / 2) := by
  obtain ⟨Q, hQ⟩ := hT.isLoopless.exists_isQuasiKernel
  refine ⟨Q, hQ, ?_⟩
  rw [IsTournament.sharpLarge_value_eq_of_isBalanced hT hbal hQ]
  linarith

/-- Every finite nonempty balanced tournament fails `HasSharpLargeQuasiKernel α` for all
`1 / 2 < α`. -/
theorem IsTournament.not_hasSharpLargeQuasiKernel_of_isBalanced_of_half_lt [Nonempty W]
    {T : Digraph W} (hT : T.IsTournament) (hbal : T.IsBalanced) {α : ℝ} (hα : 1 / 2 < α) :
    ¬ T.HasSharpLargeQuasiKernel α := by
  rintro ⟨Q, hQ, hbound⟩
  rw [IsTournament.sharpLarge_value_eq_of_isBalanced hT hbal hQ] at hbound
  have hpos : (0 : ℝ) < (Nat.card W : ℝ) := by
    exact_mod_cast Nat.card_pos (α := W)
  nlinarith

end BalancedTournaments

section DisjointUnionSharpness

/-- In any finite disjoint union of finite nonempty balanced tournaments, every quasi-kernel `Q`
achieves exact equality `(Q.ncard : ℝ) / 2 + |(N⁻(Q))| = |V| / 2`. -/
theorem disjointUnion_sharpLarge_value_eq_of_isBalanced {ι : Type*} [Finite ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {D : ∀ i, Digraph (V i)}
    (hT : ∀ i, (D i).IsTournament) (hbal : ∀ i, (D i).IsBalanced)
    {Q : Set (Σ i, V i)} (hQ : (disjointUnion V D).IsQuasiKernel Q) :
    (Q.ncard : ℝ) / 2 + (((disjointUnion V D).openInNeighborSet Q).ncard : ℝ) =
      (Nat.card (Σ i, V i) : ℝ) / 2 := by
  cases nonempty_fintype ι
  have hQf := disjointUnion_isQuasiKernel_iff.mp hQ
  have hQ_card : Q.ncard = ∑ i : ι, (Sigma.mk i ⁻¹' Q).ncard := disjointUnion_ncard_eq_sum Q
  have hN_card : ((disjointUnion V D).openInNeighborSet Q).ncard =
      ∑ i : ι, ((D i).openInNeighborSet (Sigma.mk i ⁻¹' Q)).ncard := by
    rw [disjointUnion_ncard_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [disjointUnion_preimage_openInNeighborSet]
  have hV_card : Nat.card (Σ i, V i) = ∑ i : ι, Nat.card (V i) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [hQ_card, hN_card, hV_card]
  push_cast
  simp_rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [div_eq_mul_inv] using
    IsTournament.sharpLarge_value_eq_of_isBalanced (hT i) (hbal i) (hQf i)

/-- Every finite disjoint union of finite nonempty balanced (Eulerian) tournaments satisfies
`HasSharpLargeQuasiKernel (1 / 2)`. -/
theorem disjointUnion_hasSharpLargeQuasiKernel_half_of_isBalanced {ι : Type*} [Finite ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {D : ∀ i, Digraph (V i)}
    (hT : ∀ i, (D i).IsTournament) (hbal : ∀ i, (D i).IsBalanced) :
    (disjointUnion V D).HasSharpLargeQuasiKernel (1 / 2) := by
  have hloop : (disjointUnion V D).IsLoopless := IsLoopless.disjointUnion fun i ↦ (hT i).isLoopless
  obtain ⟨Q, hQ⟩ := hloop.exists_isQuasiKernel
  refine ⟨Q, hQ, ?_⟩
  rw [disjointUnion_sharpLarge_value_eq_of_isBalanced hT hbal hQ]
  linarith

/-- Every finite nonempty disjoint union of finite nonempty balanced (Eulerian) tournaments fails
`HasSharpLargeQuasiKernel α` for every `1 / 2 < α`, witnessing sharpness of the threshold
`α = 1 / 2`. -/
theorem disjointUnion_not_hasSharpLargeQuasiKernel_of_isBalanced_of_half_lt {ι : Type*}
    [Finite ι] [Nonempty ι] {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    {D : ∀ i, Digraph (V i)} (hT : ∀ i, (D i).IsTournament) (hbal : ∀ i, (D i).IsBalanced)
    {α : ℝ} (hα : 1 / 2 < α) : ¬ (disjointUnion V D).HasSharpLargeQuasiKernel α := by
  rintro ⟨Q, hQ, hbound⟩
  rw [disjointUnion_sharpLarge_value_eq_of_isBalanced hT hbal hQ] at hbound
  have _ : Nonempty (Σ i, V i) := ⟨⟨Classical.arbitrary ι, Classical.arbitrary _⟩⟩
  have hpos : (0 : ℝ) < (Nat.card (Σ i, V i) : ℝ) := by
    exact_mod_cast Nat.card_pos (α := Σ i, V i)
  nlinarith

/-- Every finite disjoint union of finite balanced tournaments on at least two vertices is
sink-free. -/
theorem disjointUnion_isSinkFree_of_isBalanced {ι : Type*} {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)] {D : ∀ i, Digraph (V i)}
    (hT : ∀ i, (D i).IsTournament) (hbal : ∀ i, (D i).IsBalanced) :
    (disjointUnion V D).IsSinkFree :=
  IsSinkFree.disjointUnion fun i ↦ IsTournament.isSinkFree_of_isBalanced (hT i) (hbal i)

/-- The regular cyclic tournament of order `2 * m + 1` on `Fin (2 * m + 1)`, with an arc `u → v`
whenever the forward cyclic step `(v - u) mod (2 * m + 1)` lies in `{1, ..., m}`. -/
def regCycTournament (m : ℕ) : Digraph (Fin (2 * m + 1)) where
  Adj u v :=
    let d := (v.val + (2 * m + 1) - u.val) % (2 * m + 1)
    1 ≤ d ∧ d ≤ m

/-- Definitional unfolding of `regCycTournament`. -/
lemma regCycTournament_def (m : ℕ) :
    regCycTournament m =
      ⟨fun u v ↦
        let d := (v.val + (2 * m + 1) - u.val) % (2 * m + 1)
        1 ≤ d ∧ d ≤ m⟩ := rfl

/-- Adjacency characterization for `regCycTournament`. -/
@[simp, grind =] theorem regCycTournament_adj (m : ℕ) (u v : Fin (2 * m + 1)) :
    (regCycTournament m).Adj u v ↔
      1 ≤ (v.val + (2 * m + 1) - u.val) % (2 * m + 1) ∧
        (v.val + (2 * m + 1) - u.val) % (2 * m + 1) ≤ m := .rfl

private lemma regCycTournament_step_add {m : ℕ} {u v : Fin (2 * m + 1)} (hne : u ≠ v) :
    (v.val + (2 * m + 1) - u.val) % (2 * m + 1) +
      (u.val + (2 * m + 1) - v.val) % (2 * m + 1) = 2 * m + 1 ∧
      1 ≤ (v.val + (2 * m + 1) - u.val) % (2 * m + 1) ∧
      1 ≤ (u.val + (2 * m + 1) - v.val) % (2 * m + 1) := by
  have hu := u.isLt
  have hv := v.isLt
  have hval : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
  rcases lt_trichotomy u.val v.val with huv | huv | hvu
  · have h1 : v.val + (2 * m + 1) - u.val = (2 * m + 1) + (v.val - u.val) := by omega
    have h2 : (v.val + (2 * m + 1) - u.val) % (2 * m + 1) = v.val - u.val := by
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have h3 : (u.val + (2 * m + 1) - v.val) % (2 * m + 1) = u.val + (2 * m + 1) - v.val :=
      Nat.mod_eq_of_lt (by omega)
    omega
  · exact (hval huv).elim
  · have h1 : u.val + (2 * m + 1) - v.val = (2 * m + 1) + (u.val - v.val) := by omega
    have h2 : (u.val + (2 * m + 1) - v.val) % (2 * m + 1) = u.val - v.val := by
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have h3 : (v.val + (2 * m + 1) - u.val) % (2 * m + 1) = v.val + (2 * m + 1) - u.val :=
      Nat.mod_eq_of_lt (by omega)
    omega

/-- `regCycTournament m` is a tournament on `Fin (2 * m + 1)`. -/
theorem isTournament_regCycTournament (m : ℕ) : (regCycTournament m).IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun u h ↦ ?_, fun u v hne ↦ ?_⟩
  · have h0 : (u.val + (2 * m + 1) - u.val) % (2 * m + 1) = 0 := by
      have : u.val + (2 * m + 1) - u.val = 2 * m + 1 := by omega
      rw [this, Nat.mod_self]
    rw [regCycTournament_adj, h0] at h
    omega
  · simp only [regCycTournament_adj]
    obtain ⟨hsum, h1, h2⟩ := regCycTournament_step_add hne
    omega

private lemma regCycTournament_outDegree_eq (m : ℕ) (u : Fin (2 * m + 1)) :
    (regCycTournament m).outDegree u = m := by
  classical
  rw [outDegree_eq_card_filter]
  trans (Finset.univ : Finset (Fin m)).card
  · refine Finset.card_bij
      (fun v hv ↦ ⟨(v.val + (2 * m + 1) - u.val) % (2 * m + 1) - 1, by
        have hv' := (Finset.mem_filter.mp hv).2
        rw [regCycTournament_adj] at hv'
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_)
      (fun k _ ↦ ?_)
    · simp only [Fin.ext_iff] at heq
      have hv₁' := (Finset.mem_filter.mp hv₁).2
      have hv₂' := (Finset.mem_filter.mp hv₂).2
      rw [regCycTournament_adj] at hv₁' hv₂'
      have hmod : (v₁.val + (2 * m + 1) - u.val) % (2 * m + 1) =
          (v₂.val + (2 * m + 1) - u.val) % (2 * m + 1) := by omega
      have hmod' : ∀ a b : Fin (2 * m + 1),
          ((a.val + (2 * m + 1) - b.val) % (2 * m + 1) + b.val) % (2 * m + 1) = a.val := by
        intro a b
        have ha := a.isLt
        have hb := b.isLt
        rcases le_or_gt b.val a.val with hba | hab
        · have hlt : a.val - b.val < 2 * m + 1 := by omega
          have h1 : a.val + (2 * m + 1) - b.val = (2 * m + 1) + (a.val - b.val) := by omega
          have h2 : a.val - b.val + b.val = a.val := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt, h2, Nat.mod_eq_of_lt ha]
        · have hlt : a.val + (2 * m + 1) - b.val < 2 * m + 1 := by omega
          have h2 : a.val + (2 * m + 1) - b.val + b.val = (2 * m + 1) + a.val := by omega
          rw [Nat.mod_eq_of_lt hlt, h2, Nat.add_mod_left, Nat.mod_eq_of_lt ha]
      have hfin := congrArg (fun x ↦ (x + u.val) % (2 * m + 1)) hmod
      rw [hmod' v₁ u, hmod' v₂ u] at hfin
      exact Fin.ext hfin
    · let v : Fin (2 * m + 1) :=
        ⟨(u.val + (k.val + 1)) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
      have hv_step : (v.val + (2 * m + 1) - u.val) % (2 * m + 1) = k.val + 1 := by
        have hk := k.isLt
        have hu := u.isLt
        have hlt_k : k.val + 1 < 2 * m + 1 := by omega
        rcases lt_or_ge (u.val + (k.val + 1)) (2 * m + 1) with hlt | hge
        · have hv_val : v.val = u.val + (k.val + 1) := Nat.mod_eq_of_lt hlt
          have h1 : v.val + (2 * m + 1) - u.val = (2 * m + 1) + (k.val + 1) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt_k]
        · have hlt_d : u.val + (k.val + 1) - (2 * m + 1) < 2 * m + 1 := by omega
          have hv_val : v.val = u.val + (k.val + 1) - (2 * m + 1) := by
            dsimp [v]
            conv_lhs =>
              rw [show u.val + (k.val + 1) =
                (2 * m + 1) + (u.val + (k.val + 1) - (2 * m + 1)) by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt_d]
          have h1 : v.val + (2 * m + 1) - u.val = k.val + 1 := by omega
          rw [h1, Nat.mod_eq_of_lt hlt_k]
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext ?_⟩
      · rw [regCycTournament_adj, hv_step]
        have hk := k.isLt
        omega
      · dsimp only
        rw [hv_step]
        omega
  · simp

/-- `regCycTournament m` is balanced on `Fin (2 * m + 1)` (`inDegree = outDegree = m`). -/
theorem isBalanced_regCycTournament (m : ℕ) : (regCycTournament m).IsBalanced := by
  intro v
  have hsum := (isTournament_regCycTournament m).outDegree_add_inDegree v
  have hout := regCycTournament_outDegree_eq m v
  rw [Fintype.card_fin, hout] at hsum
  omega

/-- For `m ≥ 1`, `regCycTournament m` is sink-free (and Eulerian of order `2 * m + 1`). -/
theorem isSinkFree_regCycTournament_succ (m : ℕ) :
    (regCycTournament (m + 1)).IsSinkFree :=
  IsTournament.isSinkFree_of_isBalanced (isTournament_regCycTournament (m + 1))
    (isBalanced_regCycTournament (m + 1))

/-- Concrete sharpness witness of arbitrary odd sizes `≥ 3`: any nonempty finite disjoint union of
`regCycTournament (s i + 1)` is loopless, sink-free, componentwise Eulerian, satisfies
`HasSharpLargeQuasiKernel (1 / 2)` with exact equality on every quasi-kernel, and fails
`HasSharpLargeQuasiKernel α` for every `1 / 2 < α`. -/
theorem disjointUnion_regCycTournament_sharpness {k : ℕ} (hk : 0 < k) (s : Fin k → ℕ) :
    let V := fun i : Fin k ↦ Fin (2 * (s i + 1) + 1)
    let D := fun i : Fin k ↦ regCycTournament (s i + 1)
    let U := disjointUnion V D
    U.IsLoopless ∧ U.IsSinkFree ∧
      (∀ i (w : V i), ∃ p : TauCeti.ArrowWalk (D i).AdjHom w w, (D i).IsEulerianTrail p) ∧
      U.HasSharpLargeQuasiKernel (1 / 2) ∧
      (∀ Q, U.IsQuasiKernel Q →
        (Q.ncard : ℝ) / 2 + ((U.openInNeighborSet Q).ncard : ℝ) = (Nat.card (Σ i, V i) : ℝ) / 2) ∧
      (∀ {α : ℝ}, 1 / 2 < α → ¬ U.HasSharpLargeQuasiKernel α) := by
  intro V D U
  have hT : ∀ i, (D i).IsTournament := fun i ↦ isTournament_regCycTournament (s i + 1)
  have hbal : ∀ i, (D i).IsBalanced := fun i ↦ isBalanced_regCycTournament (s i + 1)
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hnt : ∀ i, Nontrivial (V i) := fun i ↦
    Fin.nontrivial_iff_two_le.mpr (by omega : 2 ≤ 2 * (s i + 1) + 1)
  refine ⟨IsLoopless.disjointUnion fun i ↦ (hT i).isLoopless,
    disjointUnion_isSinkFree_of_isBalanced hT hbal,
    fun i w ↦ IsTournament.exists_closed_isEulerianTrail_of_isBalanced (hT i) (hbal i) w,
    disjointUnion_hasSharpLargeQuasiKernel_half_of_isBalanced hT hbal,
    fun Q hQ ↦ disjointUnion_sharpLarge_value_eq_of_isBalanced hT hbal hQ,
    fun hα ↦ disjointUnion_not_hasSharpLargeQuasiKernel_of_isBalanced_of_half_lt hT hbal hα⟩

end DisjointUnionSharpness

end DisjointUnionAndEulerianTournaments

/-! ### 3. Proposition 1.6(b): Independent-Set Relaxation and Tightness -/

section Proposition16b

/-- Every finite nonempty digraph contains a vertex `v` with `D.outDegree v ≤ D.inDegree v`. -/
theorem exists_outDegree_le_inDegree {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V) :
    ∃ v : V, D.outDegree v ≤ D.inDegree v := by
  by_contra hno
  push Not at hno
  have hlt : ∑ v : V, D.inDegree v < ∑ v : V, D.outDegree v :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ ↦ hno v
  exact hlt.ne D.sum_outDegree_eq_sum_inDegree.symm

private lemma exists_isMaximalIndepSet_aux :
    ∀ (n : ℕ) (V : Type*) [Finite V] (D : Digraph V),
      Nat.card V = n → D.IsLoopless →
        ∃ I : Set V, D.IsMaximalIndepSet I ∧
          (Nat.card V : ℝ) / 2 ≤ (I.ncard : ℝ) / 2 + ((D.openInNeighborSet I).ncard : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ D hn hD
    by_cases hem : IsEmpty V
    · refine ⟨∅, isMaximalIndepSet_iff_insert.mpr ⟨isIndepSet_empty D, fun v ↦ isEmptyElim v⟩, ?_⟩
      simp
    · rw [not_isEmpty_iff] at hem
      cases nonempty_fintype V
      obtain ⟨v, hv_deg⟩ := exists_outDegree_le_inDegree D
      let U : Set V := {u : V | u ≠ v ∧ ¬ D.Adj v u ∧ ¬ D.Adj u v}
      have hvU : v ∉ U := fun h ↦ h.1 rfl
      have hcard_U : Nat.card U < n := by
        rw [← hn, Nat.card_coe_set_eq, ← Set.ncard_univ]
        exact Set.ncard_lt_ncard
          (Set.ssubset_univ_iff.mpr fun hU ↦ hvU (hU ▸ Set.mem_univ v))
      obtain ⟨I', hI'_max, hbound_I'⟩ := ih (Nat.card U) hcard_U U (D.induce U) rfl (hD.induce U)
      let I : Set V := insert v (Subtype.val '' I')
      have hI_indep : D.IsIndepSet I := by
        rw [isIndepSet_insert_iff]
        refine ⟨hD v, IsIndepSet.induce_iff.mp hI'_max.isIndepSet, fun u ⟨x, _, hxu⟩ ↦ ?_⟩
        exact ⟨hxu ▸ x.2.2.1, hxu ▸ x.2.2.2⟩
      have hI_max : D.IsMaximalIndepSet I := by
        rw [isMaximalIndepSet_iff_insert]
        refine ⟨hI_indep, fun w hwI hwin ↦ ?_⟩
        have hwv : w ≠ v := fun h ↦ hwI (h ▸ .inl rfl)
        have hw_not_im : w ∉ Subtype.val '' I' := fun h ↦ hwI (.inr h)
        have hcross := (isIndepSet_insert_iff.mp hwin).2.2 v (.inl rfl)
        have hwU : w ∈ U := ⟨hwv, hcross.2, hcross.1⟩
        have hw'_not : (⟨w, hwU⟩ : U) ∉ I' := fun h ↦ hw_not_im ⟨⟨w, hwU⟩, h, rfl⟩
        have hsub : Subtype.val '' (insert (⟨w, hwU⟩ : U) I') ⊆ insert w I := by
          rintro z ⟨y, hy, rfl⟩
          rcases hy with rfl | hy
          · exact .inl rfl
          · exact .inr (.inr ⟨y, hy, rfl⟩)
        have hI'_ins : (D.induce U).IsIndepSet (insert (⟨w, hwU⟩ : U) I') :=
          IsIndepSet.induce_iff.mpr (hwin.mono hsub)
        exact (isMaximalIndepSet_iff_insert.mp hI'_max).2 ⟨w, hwU⟩ hw'_not hI'_ins
      have hv_not_im : v ∉ Subtype.val '' I' := fun ⟨x, _, hxv⟩ ↦ hvU (hxv ▸ x.2)
      have hI_card : I.ncard = I'.ncard + 1 := by
        rw [Set.ncard_insert_of_notMem hv_not_im (Set.toFinite _),
          Set.ncard_image_of_injective _ Subtype.val_injective]
      let S₁ : Set V := D.inNeighborSet v
      let S₂ : Set V := Subtype.val '' ((D.induce U).openInNeighborSet I')
      have hS₁_sub : S₁ ⊆ D.openInNeighborSet I := by
        rintro u huv
        rw [mem_openInNeighborSet_iff]
        exact ⟨fun huI ↦ hI_indep huI (.inl rfl) huv, v, .inl rfl, huv⟩
      have hS₂_sub : S₂ ⊆ D.openInNeighborSet I := by
        rintro _ ⟨x, hx, rfl⟩
        rw [mem_openInNeighborSet_iff] at hx ⊢
        obtain ⟨hxI', y, hyI', hxy⟩ := hx
        refine ⟨?_, y.1, .inr ⟨y, hyI', rfl⟩, induce_adj.mp hxy⟩
        rintro (hx_v | ⟨z, hzI', hzx⟩)
        · exact hvU (hx_v ▸ x.2)
        · exact hxI' (Subtype.ext hzx ▸ hzI')
      have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun u hu₁ ⟨x, _, hxu⟩ ↦
        (hxu ▸ x.2).2.2 hu₁
      have hopen_le : D.inDegree v + ((D.induce U).openInNeighborSet I').ncard ≤
          (D.openInNeighborSet I).ncard := by
        rw [inDegree_eq_ncard, ← Set.ncard_image_of_injective _ Subtype.val_injective]
        change S₁.ncard + S₂.ncard ≤ (D.openInNeighborSet I).ncard
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
        exact Set.ncard_le_ncard (Set.union_subset hS₁_sub hS₂_sub) (Set.toFinite _)
      have huniv_sub : (Set.univ : Set V) ⊆
          U ∪ ({v} ∪ (D.outNeighborSet v ∪ D.inNeighborSet v)) := by
        intro u _
        by_cases hu : u ∈ U
        · exact .inl hu
        · simp only [U, Set.mem_ofPred_eq, not_and, not_not] at hu
          by_cases huv : u = v
          · exact .inr (.inl huv)
          · by_cases hvu : D.Adj v u
            · exact .inr (.inr (.inl hvu))
            · exact .inr (.inr (.inr (hu huv hvu)))
      have hV_le_nat : Nat.card V ≤ U.ncard + 1 + D.outDegree v + D.inDegree v := by
        rw [← Set.ncard_univ, outDegree_eq_ncard, inDegree_eq_ncard]
        have h1 := (Set.ncard_le_ncard huniv_sub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
        have h2 := Set.ncard_union_le {v} (D.outNeighborSet v ∪ D.inNeighborSet v)
        have h3 := Set.ncard_union_le (D.outNeighborSet v) (D.inNeighborSet v)
        rw [Set.ncard_singleton] at h2
        omega
      have hV_le : (Nat.card V : ℝ) ≤ (Nat.card U : ℝ) + 1 + 2 * (D.inDegree v : ℝ) := by
        rw [Nat.card_coe_set_eq]
        exact_mod_cast (by omega : Nat.card V ≤ U.ncard + 1 + 2 * D.inDegree v)
      have hI_cardR : (I.ncard : ℝ) = (I'.ncard : ℝ) + 1 := by exact_mod_cast hI_card
      have hopen_leR : (D.inDegree v : ℝ) + (((D.induce U).openInNeighborSet I').ncard : ℝ) ≤
          ((D.openInNeighborSet I).ncard : ℝ) := by exact_mod_cast hopen_le
      exact ⟨I, hI_max, by linarith⟩

/-- Every finite loopless digraph `D` admits a maximal independent set `I` satisfying
`|V| / 2 ≤ |I| / 2 + |N⁻(I)|`. -/
theorem exists_isMaximalIndepSet_half_ncard_add_openInNeighborSet {V : Type*} [Finite V]
    {D : Digraph V} (hD : D.IsLoopless) :
    ∃ I : Set V, D.IsMaximalIndepSet I ∧
      (Nat.card V : ℝ) / 2 ≤ (I.ncard : ℝ) / 2 + ((D.openInNeighborSet I).ncard : ℝ) :=
  exists_isMaximalIndepSet_aux (Nat.card V) V D rfl hD

/-- Every finite loopless digraph `D` admits an independent set `I` satisfying
`|V| / 2 ≤ |I| / 2 + |N⁻(I)|`. -/
theorem exists_isIndepSet_half_ncard_add_openInNeighborSet {V : Type*} [Finite V]
    {D : Digraph V} (hD : D.IsLoopless) :
    ∃ I : Set V, D.IsIndepSet I ∧
      (Nat.card V : ℝ) / 2 ≤ (I.ncard : ℝ) / 2 + ((D.openInNeighborSet I).ncard : ℝ) :=
  let ⟨I, hI, hbound⟩ := exists_isMaximalIndepSet_half_ncard_add_openInNeighborSet hD
  ⟨I, hI.isIndepSet, hbound⟩

/-- Every independent set `I` of a finite balanced tournament `T` satisfies
`|I| / 2 + |N⁻(I)| ≤ |V| / 2`. -/
theorem IsTournament.indepSet_sharpLarge_value_le_of_isBalanced {V : Type*} [Fintype V]
    {T : Digraph V} (hT : T.IsTournament) (hbal : T.IsBalanced) {I : Set V}
    (hI : T.IsIndepSet I) :
    (I.ncard : ℝ) / 2 + ((T.openInNeighborSet I).ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := by
  rcases (hT.isIndepSet_iff_subsingleton.mp hI).eq_empty_or_singleton with rfl | ⟨v, rfl⟩
  · simp only [Set.ncard_empty, Nat.cast_zero, zero_div, openInNeighborSet_empty, zero_add]
    positivity
  · rw [hT.isLoopless.openInNeighborSet_singleton v, ← inDegree_eq_ncard, Set.ncard_singleton]
    have hdeg : (2 : ℝ) * (T.inDegree v : ℝ) + 1 = (Nat.card V : ℝ) := by
      exact_mod_cast IsTournament.two_mul_inDegree_add_one_eq_card_of_isBalanced hT hbal v
    linarith

/-- On a finite nonempty balanced tournament `T`, every maximal independent set `I` attains exact
equality `|I| / 2 + |N⁻(I)| = |V| / 2`. -/
theorem IsTournament.maximalIndepSet_sharpLarge_value_eq_of_isBalanced {V : Type*} [Fintype V]
    [Nonempty V] {T : Digraph V} (hT : T.IsTournament) (hbal : T.IsBalanced) {I : Set V}
    (hI : T.IsMaximalIndepSet I) :
    (I.ncard : ℝ) / 2 + ((T.openInNeighborSet I).ncard : ℝ) = (Nat.card V : ℝ) / 2 := by
  rcases (hT.isIndepSet_iff_subsingleton.mp hI.isIndepSet).eq_empty_or_singleton with
      rfl | ⟨v, rfl⟩
  · exfalso
    obtain ⟨v⟩ := ‹Nonempty V›
    exact (isMaximalIndepSet_iff_insert.mp hI).2 v (Set.notMem_empty v)
      (by simpa using hT.isLoopless.isIndepSet_singleton v)
  · rw [hT.isLoopless.openInNeighborSet_singleton v, ← inDegree_eq_ncard, Set.ncard_singleton]
    have hdeg : (2 : ℝ) * (T.inDegree v : ℝ) + 1 = (Nat.card V : ℝ) := by
      exact_mod_cast IsTournament.two_mul_inDegree_add_one_eq_card_of_isBalanced hT hbal v
    linarith

/-- In any finite disjoint union of finite balanced tournaments, every independent set `I`
satisfies `|I| / 2 + |N⁻(I)| ≤ |V| / 2`. -/
theorem disjointUnion_indepSet_sharpLarge_value_le_of_isBalanced {ι : Type*} [Finite ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] {D : ∀ i, Digraph (V i)}
    (hT : ∀ i, (D i).IsTournament) (hbal : ∀ i, (D i).IsBalanced)
    {I : Set (Σ i, V i)} (hI : (disjointUnion V D).IsIndepSet I) :
    (I.ncard : ℝ) / 2 + (((disjointUnion V D).openInNeighborSet I).ncard : ℝ) ≤
      (Nat.card (Σ i, V i) : ℝ) / 2 := by
  cases nonempty_fintype ι
  have hIf := disjointUnion_isIndepSet_iff.mp hI
  have hI_card : I.ncard = ∑ i : ι, (Sigma.mk i ⁻¹' I).ncard := disjointUnion_ncard_eq_sum I
  have hN_card : ((disjointUnion V D).openInNeighborSet I).ncard =
      ∑ i : ι, ((D i).openInNeighborSet (Sigma.mk i ⁻¹' I)).ncard := by
    rw [disjointUnion_ncard_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [disjointUnion_preimage_openInNeighborSet]
  have hV_card : Nat.card (Σ i, V i) = ∑ i : ι, Nat.card (V i) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [hI_card, hN_card, hV_card]
  push_cast
  simp_rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [div_eq_mul_inv] using
    IsTournament.indepSet_sharpLarge_value_le_of_isBalanced (hT i) (hbal i) (hIf i)

/-- The cyclic `3`-tournament `cycTournamentFinThree` is balanced (`inDegree = outDegree = 1`). -/
theorem isBalanced_cycTournamentFinThree : cycTournamentFinThree.IsBalanced := by
  intro v
  rw [inDegree_eq_card_filter, outDegree_eq_card_filter]
  fin_cases v <;> decide

/-- Every independent set `I` of `cycTournamentFinThree` satisfies `|I| / 2 + |N⁻(I)| ≤ 3 / 2`. -/
theorem cycTournamentFinThree_indepSet_sharpLarge_value_le {I : Set (Fin 3)}
    (hI : cycTournamentFinThree.IsIndepSet I) :
    (I.ncard : ℝ) / 2 + ((cycTournamentFinThree.openInNeighborSet I).ncard : ℝ) ≤ 3 / 2 := by
  have hle := IsTournament.indepSet_sharpLarge_value_le_of_isBalanced
    isTournament_cycTournamentFinThree isBalanced_cycTournamentFinThree hI
  simpa using hle

end Proposition16b

end Papers.arxiv_2406_04887
