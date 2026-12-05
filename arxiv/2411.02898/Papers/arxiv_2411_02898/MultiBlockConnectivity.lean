module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamin Jung, "The connectivity and phase
   transition in inhomogeneous random graphs of finite types", arXiv:2411.02898,
   https://arxiv.org/abs/2411.02898. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2411_02898.ConnectivityLocal
public import Papers.arxiv_2411_02898.Model

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Moments.Basic
import Papers.arxiv_2411_02898.ChangingVertexType
import Papers.arxiv_2411_02898.ConnectivitySupercritical
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Moments.Basic

/-!
# Connectivity Phase Transition for Multi-Block Random Graphs

Formalizes Section 1 and Section 4.4 of `arXiv:2411.02898`
under standard Lean axioms:

1. **Block marginal projection (`multiBlock_map_comap_block`)**: pushing `Q.measure p p' n` forward
   along `SimpleGraph.comap (Q.mkVertex n i)` recovers `(Q.blocks i).measure p n`.
2. **Subcritical isolated vertices in a block (`main_thm_connectivity_2_of_alpha_lt`)**: when
   `α * (Q.blocks i).bVec k < 1` and `p'(n) = o(α log n / n)`, second-moment Chebyshev
   concentration produces isolated vertices of type `k` in block `i` w.h.p., proving
   disconnectedness w.h.p.
3. **Sparse cross-block disconnection (`main_thm_connectivity_2_of_crossProb_small`)**: when
   `2 ≤ Q.r` and `n^2 * p'(n) → 0`, no edges cross between block `0` and its complement w.h.p.
4. **Supercritical multi-block connectivity (`main_thm_connectivity_2_supercritical`)**: when each
   block is collapsed-connected with `1 < α * b_k^(i)`, `Q.collapsedBlockGraph` is connected,
   and `n^2 * p'(n) → ∞`, `Q.measure` is connected w.h.p.
5. **Combined dichotomy (`main_thm_connectivity_2`)** and **non-vacuity witness
   (`witness_multiBlockConnectivity_sampleTwoBlockParams`)**.

## Source correspondence

Corresponds to `MultiGraph.tex` (`arXiv:2411.02898v1`):
* Section 1, `\label{main thm: connectivity 2}` (`MultiGraph.tex:289-294`) and Section 4.4
  (`MultiGraph.tex:1170-1171`): `main_thm_connectivity_2`.

## Formalization Notes

* In `\label{main thm: connectivity 2}` (i) (`MultiGraph.tex:292`), the branch
  `n^2 p'(n) = o(1) → G not connected w.h.p.` requires at least two blocks (`2 ≤ Q.r`), since
  when `r = 1` there are no distinct cross-block pairs (`i ≠ j`) and a single supercritical block
  is connected w.h.p. even with `p'(n) = 0`. We state `main_thm_connectivity_2` with
  `hr2 : 2 ≤ Q.r` (while `main_thm_connectivity_2_of_alpha_lt` and
  `main_thm_connectivity_2_supercritical` hold for all `Q.hr : 0 < Q.r`).
-/

public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset Topology

/-! ### 1. Block Marginal Projection under `SimpleGraph.comap` -/

section BlockMarginal

private lemma sym2_map_injective {V W : Type*} {f : V → W} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  change s(f a, f b) = s(f c, f d) at h
  rw [Sym2.eq_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

private lemma sym2_map_not_isDiag {V W : Type*} {f : V → W} (hf : Function.Injective f)
    {e : Sym2 V} (he : ¬ e.IsDiag) : ¬ (Sym2.map f e).IsDiag := by
  induction e using Sym2.ind with | _ a b =>
  change ¬ s(f a, f b).IsDiag
  rw [Sym2.mk_isDiag_iff] at he ⊢
  exact hf.ne he

private lemma map_comap_inhomogeneousRandomMeasure {V W : Type*} [Fintype V] [Fintype W]
    (q : Sym2 W → unitInterval) {f : V → W} (hf : Function.Injective f) :
    (SimpleGraph.inhomogeneousRandomMeasure W q).map (SimpleGraph.comap f) =
      SimpleGraph.inhomogeneousRandomMeasure V (fun e ↦ q (Sym2.map f e)) := by
  classical
  let _ : Fintype (SimpleGraph V) := Fintype.ofFinite _
  ext S _
  have hfin : S.Finite := Set.toFinite S
  rw [(Set.Finite.coe_toFinset hfin).symm, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  let E := nonDiagSym2Finset V
  let E_in := E.filter (· ∈ H.edgeSet)
  let E_out := E.filter (· ∉ H.edgeSet)
  let A := E_in.image (Sym2.map f)
  let B := E_out.image (Sym2.map f)
  have hinj := sym2_map_injective hf
  have hA : ∀ e' ∈ A, ¬ e'.IsDiag := fun e' he' ↦ by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    exact sym2_map_not_isDiag hf (mem_nonDiagSym2Finset_iff.mp (Finset.mem_filter.mp he).1)
  have hB : ∀ e' ∈ B, ¬ e'.IsDiag := fun e' he' ↦ by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    exact sym2_map_not_isDiag hf (mem_nonDiagSym2Finset_iff.mp (Finset.mem_filter.mp he).1)
  have hdisj' : Disjoint A B := Finset.disjoint_left.mpr fun e' heA heB ↦ by
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp heA
    obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp heB
    obtain rfl := hinj heq.symm
    exact (Finset.mem_filter.mp he₂).2 (Finset.mem_filter.mp he₁).2
  have hpre : (SimpleGraph.comap f) ⁻¹' {H} =
      {G : SimpleGraph W | (∀ e' ∈ A, e' ∈ G.edgeSet) ∧ (∀ e' ∈ B, e' ∉ G.edgeSet)} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, A, B, E_in, E_out,
      Finset.mem_image, Finset.mem_filter, forall_exists_index, and_imp]
    constructor
    · rintro rfl
      refine ⟨fun e' e _ heH hmap ↦ ?_, fun e' e _ heH hmap heG ↦ ?_⟩
      · subst hmap; induction e using Sym2.ind with | _ u v =>
        simpa [SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj] using heH
      · subst hmap; induction e using Sym2.ind with | _ u v =>
        exact heH (by simpa [SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj] using heG)
    · rintro ⟨hin, hout⟩
      rw [← SimpleGraph.edgeSet_inj]; ext e
      induction e using Sym2.ind with | _ u v =>
      by_cases huv : u = v
      · subst huv; simp
      · have heE : s(u, v) ∈ E := mem_nonDiagSym2Finset_iff.mpr (Sym2.mk_isDiag_iff.not.mpr huv)
        constructor
        · intro heG; by_contra heH
          exact hout s(f u, f v) s(u, v) heE heH rfl
            (by simpa [SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj] using heG)
        · intro heH
          simpa [SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj] using
            hin s(f u, f v) s(u, v) heE heH rfl
  rw [Measure.map_apply (SimpleGraph.measurable_comap f) (MeasurableSet.singleton H), hpre,
    SimpleGraph.inhomogeneousRandomMeasure_cylinder q hA hB hdisj',
    SimpleGraph.inhomogeneousRandomMeasure_singleton]
  congr 1
  rw [Finset.prod_image (fun _ _ _ _ h ↦ hinj h), Finset.prod_image (fun _ _ _ _ h ↦ hinj h),
    SimpleGraph.inhomogeneousWeight_def]
  have hsplit := Finset.prod_filter_mul_prod_filter_not E (fun e ↦ e ∈ H.edgeSet)
    (fun e ↦ if e ∈ H.edgeSet then (q (Sym2.map f e) : ℝ) else 1 - (q (Sym2.map f e) : ℝ))
  have h1 : ∏ e ∈ E_in, (q (Sym2.map f e) : ℝ) =
      ∏ e ∈ E_in, (if e ∈ H.edgeSet then (q (Sym2.map f e) : ℝ)
        else 1 - (q (Sym2.map f e) : ℝ)) :=
    Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
  have h2 : ∏ e ∈ E_out, (1 - (q (Sym2.map f e) : ℝ)) =
      ∏ e ∈ E_out, (if e ∈ H.edgeSet then (q (Sym2.map f e) : ℝ)
        else 1 - (q (Sym2.map f e) : ℝ)) :=
    Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
  dsimp only [E_in, E_out] at h1 h2
  rw [h1, h2, hsplit]

private lemma mkVertex_inj (Q : MultiBlockParams) (n : ℕ) (i : Fin Q.r) :
    Function.Injective (Q.mkVertex n i) := fun x y h ↦ by
  change (⟨i, x⟩ : Σ j, (Q.blocks j).Vertex n) = ⟨i, y⟩ at h; cases h; rfl

/-- Marginal law of a single block `i` in `MultiBlockParams`: pushing `Q.measure p p' n` forward
along `SimpleGraph.comap (Q.mkVertex n i)` recovers `(Q.blocks i).measure p n`. -/
theorem multiBlock_map_comap_block (Q : MultiBlockParams) (p p' : ℕ → ℝ) (n : ℕ)
    (i : Fin Q.r) :
    (Q.measure p p' n).map (SimpleGraph.comap (Q.mkVertex n i)) = (Q.blocks i).measure p n := by
  rw [MultiBlockParams.measure_def, (Q.blocks i).measure_def,
    map_comap_inhomogeneousRandomMeasure _ (mkVertex_inj Q n i)]
  congr 1; funext e; induction e using Sym2.ind with | _ x y =>
  simp [MultiBlockParams.edgeProb_mk_same]

end BlockMarginal

/-! ### 2. Subcritical Isolated Vertices in a Block (§4.4, Case (i) part 1) -/

section SubcriticalBlock

/-- Number of isolated vertices of type `k` in block `i` under `G : SimpleGraph (Q.Vertex n)`. -/
noncomputable def isolatedMultiBlockTypeCount (Q : MultiBlockParams) (n : ℕ) (i : Fin Q.r)
    (k : Fin (Q.blocks i).m) (G : SimpleGraph (Q.Vertex n)) : ℕ :=
  (@Finset.filter _ (fun x ↦ G.IsIsolated (Q.mkVertex n i x)) (Classical.decPred _)
    ((Q.blocks i).typeSet n k)).card

/-- Definitional unfolding of `isolatedMultiBlockTypeCount`. -/
theorem isolatedMultiBlockTypeCount_def (Q : MultiBlockParams) (n : ℕ) (i : Fin Q.r)
    (k : Fin (Q.blocks i).m) (G : SimpleGraph (Q.Vertex n)) :
    isolatedMultiBlockTypeCount Q n i k G =
      (@Finset.filter _ (fun x ↦ G.IsIsolated (Q.mkVertex n i x)) (Classical.decPred _)
        ((Q.blocks i).typeSet n k)).card := by rfl

private lemma isolatedMultiBlockTypeCount_le_typeCard (Q : MultiBlockParams) (n : ℕ)
    (i : Fin Q.r) (k : Fin (Q.blocks i).m) (G : SimpleGraph (Q.Vertex n)) :
    isolatedMultiBlockTypeCount Q n i k G ≤ (Q.blocks i).typeCard n k := by
  rw [isolatedMultiBlockTypeCount_def, ← (Q.blocks i).card_typeSet n k]
  exact @Finset.card_filter_le _ _ _ (Classical.decPred _)

private lemma isolatedMultiBlockTypeCount_eq_sum_indicator (Q : MultiBlockParams) (n : ℕ)
    (i : Fin Q.r) (k : Fin (Q.blocks i).m) (G : SimpleGraph (Q.Vertex n)) :
    (isolatedMultiBlockTypeCount Q n i k G : ℝ) = ∑ x ∈ (Q.blocks i).typeSet n k,
      ({G' : SimpleGraph (Q.Vertex n) | G'.IsIsolated (Q.mkVertex n i x)}).indicator
        (1 : SimpleGraph (Q.Vertex n) → ℝ) G := by
  classical
  rw [isolatedMultiBlockTypeCount_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    by_cases hx : G.IsIsolated (Q.mkVertex n i x) <;> simp [hx]

private lemma measurableSet_isIsolated_vtx {V : Type*} [Countable V] (x : V) :
    MeasurableSet {G : SimpleGraph V | G.IsIsolated x} := by
  rw [show {G : SimpleGraph V | G.IsIsolated x} = ⋂ y : V, {G | ¬ G.Adj x y} by
    ext; simp [SimpleGraph.IsIsolated]]
  exact MeasurableSet.iInter fun y ↦
    (measurableSet_setOfPred.mpr (measurable_iff_adj.mp measurable_id x y)).compl

private lemma measurable_isolatedMultiBlockTypeCount (Q : MultiBlockParams) (n : ℕ)
    (i : Fin Q.r) (k : Fin (Q.blocks i).m) :
    Measurable (fun G : SimpleGraph (Q.Vertex n) ↦
      (isolatedMultiBlockTypeCount Q n i k G : ℝ)) := by
  simp_rw [isolatedMultiBlockTypeCount_eq_sum_indicator]
  exact Finset.measurable_sum _ fun x _ ↦
    measurable_const.indicator (measurableSet_isIsolated_vtx (Q.mkVertex n i x))

private lemma memLp_isolatedMultiBlockTypeCount (Q : MultiBlockParams) (p p' : ℝ) (n : ℕ)
    (i : Fin Q.r) (k : Fin (Q.blocks i).m) :
    MemLp (fun G : SimpleGraph (Q.Vertex n) ↦ (isolatedMultiBlockTypeCount Q n i k G : ℝ)) 2
      (Q.measure (fun _ ↦ p) (fun _ ↦ p') n) :=
  MemLp.of_bound (measurable_isolatedMultiBlockTypeCount Q n i k).aestronglyMeasurable
    ((Q.blocks i).typeCard n k : ℝ) (Eventually.of_forall fun G ↦
      (Real.norm_of_nonneg (Nat.cast_nonneg _)).trans_le
        (Nat.cast_le.mpr (isolatedMultiBlockTypeCount_le_typeCard Q n i k G)))

/-- Exact single-vertex isolation probability for a type-`k` vertex in block `i` of `Q`. -/
noncomputable def multiBlockIsoProb (Q : MultiBlockParams) (p p' : ℝ) (n : ℕ) (i : Fin Q.r)
    (k : Fin (Q.blocks i).m) : ℝ :=
  isolatedTypeProb (Q.blocks i) p n k *
    ∏ j ∈ Finset.univ.erase i, ∏ l : Fin (Q.blocks j).m,
      (1 - (clampedProb (Q.d i j k l * p') : ℝ)) ^ ((Q.blocks j).typeCard n l)

/-- Definitional unfolding of `multiBlockIsoProb`. -/
theorem multiBlockIsoProb_def (Q : MultiBlockParams) (p p' : ℝ) (n : ℕ) (i : Fin Q.r)
    (k : Fin (Q.blocks i).m) :
    multiBlockIsoProb Q p p' n i k = isolatedTypeProb (Q.blocks i) p n k *
      ∏ j ∈ Finset.univ.erase i, ∏ l : Fin (Q.blocks j).m,
        (1 - (clampedProb (Q.d i j k l * p') : ℝ)) ^ ((Q.blocks j).typeCard n l) := by rfl

private def starEdges {V : Type*} [Fintype V] [DecidableEq V] (x : V) : Finset (Sym2 V) :=
  (Finset.univ.erase x).image (s(x, ·))

private lemma mem_starEdges {V : Type*} [Fintype V] [DecidableEq V] {x : V} {e : Sym2 V} :
    e ∈ starEdges x ↔ ∃ y, y ≠ x ∧ s(x, y) = e := by simp [starEdges, and_comm]

private lemma starEdges_nonDiag {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    ∀ e ∈ starEdges x, ¬ e.IsDiag := fun _ he ↦
  let ⟨_, hy, h⟩ := mem_starEdges.mp he; h ▸ Sym2.mk_isDiag_iff.not.mpr hy.symm

private lemma prod_starEdges {V : Type*} [Fintype V] [DecidableEq V] (x : V) (f : Sym2 V → ℝ) :
    ∏ e ∈ starEdges x, f e = ∏ y ∈ Finset.univ.erase x, f s(x, y) := Finset.prod_image
  fun _ hy _ _ heq ↦ (Sym2.eq_iff.mp heq).elim (·.2) fun h ↦ ((Finset.mem_erase.mp hy).1 h.2).elim

private lemma prob_all_notMem_star_mb (Q : MultiBlockParams) (p p' : ℝ) (n : ℕ)
    (B : Finset (Sym2 (Q.Vertex n))) (hB : ∀ e ∈ B, ¬ e.IsDiag) :
    (Q.measure (fun _ ↦ p) (fun _ ↦ p') n).real {G | ∀ e ∈ B, e ∉ G.edgeSet} =
      ∏ e ∈ B, (1 - (Q.edgeProb p p' n e : ℝ)) := by
  rw [show {G : SimpleGraph (Q.Vertex n) | ∀ e ∈ B, e ∉ G.edgeSet} =
      {G | (∀ e ∈ (∅ : Finset _), e ∈ G.edgeSet) ∧ (∀ e ∈ B, e ∉ G.edgeSet)} by ext; simp,
    MultiBlockParams.measure_def, measureReal_def,
    SimpleGraph.inhomogeneousRandomMeasure_cylinder (Q.edgeProb p p' n)
      (fun _ h ↦ (Finset.notMem_empty _ h).elim) hB (Finset.disjoint_empty_left _),
    Finset.prod_empty, one_mul,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (Q.edgeProb p p' n e).2.2)]

private lemma prod_erase_eq_multiBlockIsoProb (Q : MultiBlockParams) (p p' : ℝ) (n : ℕ)
    (i : Fin Q.r) (k : Fin (Q.blocks i).m) {x : (Q.blocks i).Vertex n} (hx : x.type = k) :
    ∏ y ∈ Finset.univ.erase (Q.mkVertex n i x),
        (1 - (Q.edgeProb p p' n s(Q.mkVertex n i x, y) : ℝ)) =
      multiBlockIsoProb Q p p' n i k := by
  classical
  let inBlock : Finset (Q.Vertex n) :=
    (Finset.univ.erase x).image (Q.mkVertex n i)
  let otherBlocks : Finset (Q.Vertex n) :=
    (Finset.univ.erase i).biUnion fun j ↦ Finset.univ.image (Q.mkVertex n j)
  have hpart : Finset.univ.erase (Q.mkVertex n i x) = inBlock ∪ otherBlocks := by
    ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_image, Finset.mem_biUnion, inBlock, otherBlocks]
    constructor
    · intro hy; obtain ⟨j, z, rfl⟩ : ∃ j z, y = Q.mkVertex n j z := ⟨y.1, y.2, rfl⟩
      by_cases hji : j = i
      · subst hji; exact Or.inl ⟨z, fun hzx ↦ hy (congrArg _ hzx), rfl⟩
      · exact Or.inr ⟨j, hji, z, trivial, rfl⟩
    · rintro (⟨z, hzx, rfl⟩ | ⟨j, hji, z, _, rfl⟩)
      · exact fun h ↦ hzx (mkVertex_inj Q n i h)
      · exact fun h ↦ hji (by
          simpa [MultiBlockParams.vertexBlock_mk] using congrArg MultiBlockParams.Vertex.block h)
  have hdisj : Disjoint inBlock otherBlocks := Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨j, hj, hw⟩ := Finset.mem_biUnion.mp hy2
    obtain ⟨w, _, heq⟩ := Finset.mem_image.mp hw
    exact (Finset.mem_erase.mp hj).1 (by
      simpa [MultiBlockParams.vertexBlock_mk] using congrArg MultiBlockParams.Vertex.block heq)
  rw [hpart, Finset.prod_union hdisj, multiBlockIsoProb_def]; congr 1
  · rw [Finset.prod_image (fun a _ b _ h ↦ mkVertex_inj Q n i h)]
    simp_rw [MultiBlockParams.edgeProb_mk_same]
    rw [show Finset.univ.erase x = Finset.univ.biUnion fun l ↦
        ((Q.blocks i).typeSet n l).erase x by
      ext y; simp [(Q.blocks i).mem_typeSet_iff],
      Finset.prod_biUnion (fun _ _ _ _ h ↦
        ((Q.blocks i).disjoint_typeSet n h).mono (Finset.erase_subset _ _)
          (Finset.erase_subset _ _)),
      isolatedTypeProb_def]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [Finset.prod_congr rfl (fun y hy ↦ by
      rw [GraphModelParams.edgeProb_mk, hx,
        ((Q.blocks i).mem_typeSet_iff n l y).mp (Finset.mem_of_mem_erase hy)]), Finset.prod_const]
    congr 1; by_cases hlk : l = k
    · subst hlk; simp [Finset.card_erase_of_mem (((Q.blocks i).mem_typeSet_iff n _ x).mpr hx),
        (Q.blocks i).card_typeSet]
    · have hxnot : x ∉ (Q.blocks i).typeSet n l := by
        rw [(Q.blocks i).mem_typeSet_iff, hx]; exact Ne.symm hlk
      simp [hlk, Finset.erase_eq_of_notMem hxnot, (Q.blocks i).card_typeSet]
  · rw [Finset.prod_biUnion fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun y h1 h2 ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (by
        simpa [MultiBlockParams.vertexBlock_mk] using
          congrArg MultiBlockParams.Vertex.block heq.symm)]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    rw [Finset.prod_image (fun a _ b _ h ↦ mkVertex_inj Q n j h),
      show (Finset.univ : Finset ((Q.blocks j).Vertex n)) =
        Finset.univ.biUnion fun l ↦ (Q.blocks j).typeSet n l by
      rw [(Q.blocks j).biUnion_typeSet n],
      Finset.prod_biUnion fun l₁ _ l₂ _ h ↦ (Q.blocks j).disjoint_typeSet n h]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [Finset.prod_congr rfl (fun y hy ↦ by
      rw [MultiBlockParams.edgeProb_mk_ne Q p p' n hji, hx,
        ((Q.blocks j).mem_typeSet_iff n l y).mp hy]),
      Finset.prod_const, (Q.blocks j).card_typeSet]

private lemma prob_isIsolated_mkVertex_eq (Q : MultiBlockParams) (p p' : ℝ) (n : ℕ)
    (i : Fin Q.r) (k : Fin (Q.blocks i).m) {x : (Q.blocks i).Vertex n} (hx : x.type = k) :
    (Q.measure (fun _ ↦ p) (fun _ ↦ p') n).real
        {G : SimpleGraph (Q.Vertex n) | G.IsIsolated (Q.mkVertex n i x)} =
      multiBlockIsoProb Q p p' n i k := by
  let vx := Q.mkVertex n i x
  rw [show {G : SimpleGraph (Q.Vertex n) | G.IsIsolated vx} =
      {G | ∀ e ∈ starEdges vx, e ∉ G.edgeSet} by
    ext G; simp only [Set.mem_ofPred_eq, SimpleGraph.IsIsolated, mem_starEdges]
    exact ⟨fun h _ ⟨_, _, he⟩ ↦ by rw [← he, SimpleGraph.mem_edgeSet]; exact h _,
      fun h y ha ↦ h _ ⟨y, (G.ne_of_adj ha).symm, rfl⟩ ((SimpleGraph.mem_edgeSet G).mpr ha)⟩,
    prob_all_notMem_star_mb Q p p' n _ (starEdges_nonDiag vx), prod_starEdges,
    prod_erase_eq_multiBlockIsoProb Q p p' n i k hx]

private lemma mul_prob_isIsolated_mkVertex_and_eq_sq (Q : MultiBlockParams) (p p' : ℝ) (n : ℕ)
    (i : Fin Q.r) (k : Fin (Q.blocks i).m) {x y : (Q.blocks i).Vertex n}
    (hx : x.type = k) (hy : y.type = k) (hne : x ≠ y) :
    (1 - (clampedProb ((Q.blocks i).c k k * p) : ℝ)) *
        (Q.measure (fun _ ↦ p) (fun _ ↦ p') n).real
          {G | G.IsIsolated (Q.mkVertex n i x) ∧ G.IsIsolated (Q.mkVertex n i y)} =
      multiBlockIsoProb Q p p' n i k ^ 2 := by
  let vx := Q.mkVertex n i x; let vy := Q.mkVertex n i y
  have hvne : vx ≠ vy := fun h ↦ hne (mkVertex_inj Q n i h)
  have hev : {G : SimpleGraph (Q.Vertex n) | G.IsIsolated vx ∧ G.IsIsolated vy} =
      {G | ∀ e ∈ starEdges vx ∪ starEdges vy, e ∉ G.edgeSet} := by
    ext G; simp only [Set.mem_ofPred_eq, SimpleGraph.IsIsolated, Finset.mem_union, mem_starEdges]
    exact ⟨fun ⟨h1, h2⟩ _ h ↦ h.elim
        (fun ⟨_, _, z⟩ ↦ by rw [← z, SimpleGraph.mem_edgeSet]; exact h1 _)
        (fun ⟨_, _, z⟩ ↦ by rw [← z, SimpleGraph.mem_edgeSet]; exact h2 _),
      fun h ↦ ⟨fun _ ha ↦ h _ (Or.inl ⟨_, (G.ne_of_adj ha).symm, rfl⟩)
          ((SimpleGraph.mem_edgeSet G).mpr ha), fun _ ha ↦
        h _ (Or.inr ⟨_, (G.ne_of_adj ha).symm, rfl⟩) ((SimpleGraph.mem_edgeSet G).mpr ha)⟩⟩
  have hdisj : Disjoint (starEdges vx) ((starEdges vy).erase s(vx, vy)) :=
    Finset.disjoint_left.mpr fun _ hex hey ↦ by
      obtain ⟨_, _, rfl⟩ := mem_starEdges.mp hex
      obtain ⟨hnee, hey'⟩ := Finset.mem_erase.mp hey; obtain ⟨_, _, heq⟩ := mem_starEdges.mp hey'
      exact (Sym2.eq_iff.mp heq).elim (fun h ↦ hvne h.1.symm)
        fun h ↦ hnee (by rw [← h.1, Sym2.eq_swap])
  rw [hev, prob_all_notMem_star_mb Q p p' n _ (fun e he ↦ (Finset.mem_union.mp he).elim
      (starEdges_nonDiag vx e) (starEdges_nonDiag vy e)),
    show starEdges vx ∪ starEdges vy = starEdges vx ∪ (starEdges vy).erase s(vx, vy) by
      ext e; by_cases he : e = s(vx, vy) <;> simp [he, mem_starEdges.mpr ⟨vy, hvne.symm, rfl⟩],
    Finset.prod_union hdisj, show (1 - (clampedProb ((Q.blocks i).c k k * p) : ℝ)) =
      1 - (Q.edgeProb p p' n s(vx, vy) : ℝ) by
        rw [MultiBlockParams.edgeProb_mk_same, GraphModelParams.edgeProb_mk, hx, hy],
    mul_left_comm, Finset.mul_prod_erase (starEdges vy) (fun e ↦ 1 - (Q.edgeProb p p' n e : ℝ))
      (mem_starEdges.mpr ⟨vx, hvne, Sym2.eq_swap⟩), prod_starEdges, prod_starEdges,
    prod_erase_eq_multiBlockIsoProb Q p p' n i k hx,
    prod_erase_eq_multiBlockIsoProb Q p p' n i k hy, sq]

private lemma integral_isolatedMultiBlockTypeCount (Q : MultiBlockParams) (p p' : ℝ) (n : ℕ)
    (i : Fin Q.r) (k : Fin (Q.blocks i).m) :
    ∫ G, (isolatedMultiBlockTypeCount Q n i k G : ℝ) ∂(Q.measure (fun _ ↦ p) (fun _ ↦ p') n) =
      ((Q.blocks i).typeCard n k : ℝ) * multiBlockIsoProb Q p p' n i k := by
  simp_rw [isolatedMultiBlockTypeCount_eq_sum_indicator]
  rw [integral_sum_indicator_one _ ((Q.blocks i).typeSet n k) _ fun x _ ↦
      measurableSet_isIsolated_vtx (Q.mkVertex n i x),
    Finset.sum_congr rfl fun x hx ↦ prob_isIsolated_mkVertex_eq Q p p' n i k
      (((Q.blocks i).mem_typeSet_iff n k x).mp hx),
    Finset.sum_const, (Q.blocks i).card_typeSet, nsmul_eq_mul]

private lemma variance_isolatedMultiBlockTypeCount_le (Q : MultiBlockParams) (p p' : ℝ) (n : ℕ)
    (i : Fin Q.r) (k : Fin (Q.blocks i).m)
    (hq : (clampedProb ((Q.blocks i).c k k * p) : ℝ) < 1) :
    Var[fun G ↦ (isolatedMultiBlockTypeCount Q n i k G : ℝ);
        Q.measure (fun _ ↦ p) (fun _ ↦ p') n] ≤
      ((Q.blocks i).typeCard n k : ℝ) * multiBlockIsoProb Q p p' n i k +
        (((Q.blocks i).typeCard n k : ℝ) * multiBlockIsoProb Q p p' n i k) ^ 2 *
          ((clampedProb ((Q.blocks i).c k k * p) : ℝ) /
            (1 - (clampedProb ((Q.blocks i).c k k * p) : ℝ))) := by
  classical
  let μ := Q.measure (fun _ ↦ p) (fun _ ↦ p') n
  let q := multiBlockIsoProb Q p p' n i k
  let qkk := (clampedProb ((Q.blocks i).c k k * p) : ℝ)
  have h1q : 0 < 1 - qkk := sub_pos.mpr hq
  have hq0 : 0 ≤ q := mul_nonneg (isolatedTypeProb_nonneg _ _ _ _)
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      pow_nonneg (sub_nonneg.mpr (clampedProb_coe_le_one _)) _)
  have hp1 : ∀ x ∈ (Q.blocks i).typeSet n k, μ.real {G | G.IsIsolated (Q.mkVertex n i x)} = q :=
    fun x hx ↦ prob_isIsolated_mkVertex_eq Q p p' n i k
      (((Q.blocks i).mem_typeSet_iff n k x).mp hx)
  have hterm : ∀ x ∈ (Q.blocks i).typeSet n k, ∀ y ∈ ((Q.blocks i).typeSet n k).filter (· ≠ x),
      μ.real ({G | G.IsIsolated (Q.mkVertex n i x)} ∩
          {G | G.IsIsolated (Q.mkVertex n i y)}) -
        μ.real {G | G.IsIsolated (Q.mkVertex n i x)} *
          μ.real {G | G.IsIsolated (Q.mkVertex n i y)} = q ^ 2 * (qkk / (1 - qkk)) := by
    intro x hx y hy; obtain ⟨hyS, hyx⟩ := Finset.mem_filter.mp hy
    have hxy : μ.real {G | G.IsIsolated (Q.mkVertex n i x) ∧ G.IsIsolated (Q.mkVertex n i y)} =
        q ^ 2 / (1 - qkk) := eq_div_of_mul_eq h1q.ne' (by
      rw [mul_comm]
      exact mul_prob_isIsolated_mkVertex_and_eq_sq Q p p' n i k
        (((Q.blocks i).mem_typeSet_iff n k x).mp hx)
        (((Q.blocks i).mem_typeSet_iff n k y).mp hyS) hyx.symm)
    change μ.real {G | G.IsIsolated (Q.mkVertex n i x) ∧ G.IsIsolated (Q.mkVertex n i y)} - _ = _
    rw [hxy, hp1 x hx, hp1 y hyS]; field_simp [h1q.ne']; ring
  simp_rw [isolatedMultiBlockTypeCount_eq_sum_indicator]
  refine (variance_sum_indicator_one_le ((Q.blocks i).typeSet n k) fun x _ ↦
    measurableSet_isIsolated_vtx (Q.mkVertex n i x)).trans ?_
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [hp1 x hx], Finset.sum_const,
    (Q.blocks i).card_typeSet, nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  have hinner : ∀ x ∈ (Q.blocks i).typeSet n k,
      ∑ y ∈ ((Q.blocks i).typeSet n k).filter (fun y ↦ y ≠ x),
        (μ.real ({G | G.IsIsolated (Q.mkVertex n i x)} ∩
            {G | G.IsIsolated (Q.mkVertex n i y)}) -
          μ.real {G | G.IsIsolated (Q.mkVertex n i x)} *
            μ.real {G | G.IsIsolated (Q.mkVertex n i y)}) =
        (((Q.blocks i).typeCard n k : ℝ) - 1) * (q ^ 2 * (qkk / (1 - qkk))) := fun x hx ↦ by
    have hflt : ((Q.blocks i).typeSet n k).filter (· ≠ x) = ((Q.blocks i).typeSet n k).erase x := by
      ext y; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
    calc ∑ y ∈ ((Q.blocks i).typeSet n k).filter (fun y ↦ y ≠ x),
          (μ.real ({G | G.IsIsolated (Q.mkVertex n i x)} ∩
              {G | G.IsIsolated (Q.mkVertex n i y)}) -
            μ.real {G | G.IsIsolated (Q.mkVertex n i x)} *
              μ.real {G | G.IsIsolated (Q.mkVertex n i y)})
        = ∑ _y ∈ ((Q.blocks i).typeSet n k).filter (· ≠ x), q ^ 2 * (qkk / (1 - qkk)) :=
          Finset.sum_congr rfl fun y hy ↦ hterm x hx y hy
      _ = ((((Q.blocks i).typeSet n k).filter (· ≠ x)).card : ℝ) * (q ^ 2 * (qkk / (1 - qkk))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (((Q.blocks i).typeCard n k : ℝ) - 1) * (q ^ 2 * (qkk / (1 - qkk))) := by
          rw [hflt, Finset.card_erase_of_mem hx, (Q.blocks i).card_typeSet,
            Nat.cast_sub ((Q.blocks i).card_typeSet n k ▸ Finset.card_pos.mpr ⟨x, hx⟩),
            Nat.cast_one]
  dsimp only [μ, q, qkk] at hinner
  calc _
      = ∑ _x ∈ (Q.blocks i).typeSet n k,
          (((Q.blocks i).typeCard n k : ℝ) - 1) * (q ^ 2 * (qkk / (1 - qkk))) :=
        Finset.sum_congr rfl fun x hx ↦
          (Finset.sum_congr (by ext y; simp) fun _ _ ↦ rfl).trans (hinner x hx)
    _ = ((Q.blocks i).typeCard n k : ℝ) * (((Q.blocks i).typeCard n k : ℝ) - 1) *
          (q ^ 2 * (qkk / (1 - qkk))) := by
        rw [Finset.sum_const, (Q.blocks i).card_typeSet, nsmul_eq_mul]; ring
    _ ≤ (((Q.blocks i).typeCard n k : ℝ) * q) ^ 2 * (qkk / (1 - qkk)) :=
        (mul_le_mul_of_nonneg_right
          (by nlinarith : ((Q.blocks i).typeCard n k : ℝ) *
            (((Q.blocks i).typeCard n k : ℝ) - 1) ≤ ((Q.blocks i).typeCard n k : ℝ) ^ 2)
          (mul_nonneg (sq_nonneg q) (div_nonneg (clampedProb_coe_nonneg _) h1q.le))).trans_eq
          (by ring)

private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1u : 0 < 1 - u := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hinv
  have hdiv : (1 - u)⁻¹ - 1 = u + u ^ 2 / (1 - u) := by field_simp [h1u.ne']; ring
  have hsq : u ^ 2 / (1 - u) ≤ u := by rw [div_le_iff₀ h1u]; nlinarith
  exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log h1u)

/-- **Theorem 1.14 (i), isolated-vertex regime**: if `α * (Q.blocks i).bVec k < 1` for some
block `i` and vertex type `k` and `p'(n) = o(α log n / n)`, then `Q.measure` is disconnected
w.h.p. -/
theorem main_thm_connectivity_2_of_alpha_lt (Q : MultiBlockParams) {α : ℝ} (hα : 0 < α)
    {i : Fin Q.r} {k : Fin (Q.blocks i).m} (hsub : α * (Q.blocks i).bVec k < 1)
    {p' : ℕ → ℝ} (hp' : Tendsto (fun n ↦ p' n / (α * Real.log n / n)) atTop (𝓝 0)) :
    Whp (Q.measure (fun n ↦ α * Real.log n / n) p') fun _ ↦ {G | ¬ G.Connected} := by
  let p : ℕ → ℝ := fun n ↦ α * Real.log n / n
  let ε : ℝ := (1 - α * (Q.blocks i).bVec k) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  let maxD : ℝ := Finset.univ.sup' Q.univ_nonempty fun j ↦
    Finset.univ.sup' (Q.blocks j).univ_nonempty fun l ↦ Q.d i j k l
  have hmaxD_nn : 0 ≤ maxD := (Q.hd_nonneg i i k k).trans
    ((Finset.le_sup' (fun l ↦ Q.d i i k l) (Finset.mem_univ k)).trans
      (Finset.le_sup' (fun j ↦ Finset.univ.sup' (Q.blocks j).univ_nonempty fun l ↦ Q.d i j k l)
        (Finset.mem_univ i)))
  have hle_maxD : ∀ j l, Q.d i j k l ≤ maxD := fun j l ↦
    (Finset.le_sup' (fun l' ↦ Q.d i j k l') (Finset.mem_univ l)).trans
      (Finset.le_sup' (fun j' ↦ Finset.univ.sup' (Q.blocks j').univ_nonempty
        fun l' ↦ Q.d i j' k l') (Finset.mem_univ j))
  let A_other : ℝ := ∑ j ∈ Finset.univ.erase i, ∑ l : Fin (Q.blocks j).m, (Q.blocks j).a l
  have hAo_nn : 0 ≤ A_other := Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun l _ ↦ ((Q.blocks j).ha l).le
  have hp0 : Tendsto p atTop (𝓝 0) := by
    simpa [p, Function.comp_def, mul_div_assoc] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop).const_mul α
  have hp'_abs0 : Tendsto (fun n : ℕ ↦ |p' n|) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ |p' n / p n| * |p n|) atTop (𝓝 (|0| * |0|)) :=
      hp'.abs.mul hp0.abs
    simp only [abs_zero, mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hpn_pos : 0 < p n := div_pos (mul_pos hα (Real.log_pos (by exact_mod_cast hn)))
      (Nat.cast_pos.mpr (by omega))
    rw [← abs_mul, div_mul_cancel₀ _ hpn_pos.ne']
  have hnp'_div_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * |p' n| / Real.log n) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ α * |p' n / p n|) atTop (𝓝 (α * |0|)) :=
      tendsto_const_nhds.mul hp'.abs
    simp only [abs_zero, mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hpn_pos : 0 < p n := div_pos (mul_pos hα hlog) hnr
    rw [abs_div, abs_of_pos hpn_pos]; dsimp only [p]
    field_simp [hα.ne', hnr.ne', hlog.ne']
  have hDlog_lim : Tendsto (fun n : ℕ ↦ 2 * A_other * maxD * ((n : ℝ) * |p' n| / Real.log n))
      atTop (𝓝 0) := by
    simpa using hnp'_div_log.const_mul (2 * A_other * maxD)
  have hE_ge : ∀ᶠ n : ℕ in atTop,
      ((Q.blocks i).a k / 4) * (n : ℝ) ^ (1 - α * (Q.blocks i).bVec k - ε) ≤
        ∫ G, (isolatedMultiBlockTypeCount Q n i k G : ℝ) ∂(Q.measure p p' n) := by
    filter_upwards [eventually_gt_atTop 1,
      ((Q.blocks i).tendsto_typeCard_div_nat k).eventually
        (Ici_mem_nhds (by linarith [(Q.blocks i).ha k] :
          (Q.blocks i).a k / 2 < (Q.blocks i).a k)),
      (tendsto_isolatedTypeProb_div_rpow (Q.blocks i) k hα).eventually
        (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      ((by simpa using hp'_abs0.const_mul maxD :
          Tendsto (fun n ↦ maxD * |p' n|) atTop (𝓝 0)).eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))),
      hDlog_lim.eventually (Iic_mem_nhds hε)] with n hn ha_tc hiso hD1 hDlog
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have htc : (Q.blocks i).a k / 2 * n ≤ ((Q.blocks i).typeCard n k : ℝ) :=
      (le_div_iff₀ hnr).mp ha_tc
    have hiso_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(α * (Q.blocks i).bVec k)) ≤
        isolatedTypeProb (Q.blocks i) (p n) n k :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hnr _)).mp hiso
    have hcross_lo : (n : ℝ) ^ (-ε) ≤
        ∏ j ∈ Finset.univ.erase i, ∏ l : Fin (Q.blocks j).m,
          (1 - (clampedProb (Q.d i j k l * p' n) : ℝ)) ^ ((Q.blocks j).typeCard n l) := by
      have hterm : ∀ j l,
          Real.exp (-2 * (maxD * |p' n|) * ((Q.blocks j).typeCard n l : ℝ)) ≤
            (1 - (clampedProb (Q.d i j k l * p' n) : ℝ)) ^ ((Q.blocks j).typeCard n l) :=
        fun j l ↦ by
          have hcl_le : (clampedProb (Q.d i j k l * p' n) : ℝ) ≤ maxD * |p' n| := by
            rw [clampedProb_def]
            refine max_le (by positivity) ((min_le_left _ _).trans ?_)
            exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Q.hd_nonneg i j k l)).trans
              (mul_le_mul_of_nonneg_right (hle_maxD j l) (abs_nonneg _))
          have hcl1 : (clampedProb (Q.d i j k l * p' n) : ℝ) ≤ 1 / 2 :=
            hcl_le.trans (Set.mem_Iic.mp hD1)
          calc Real.exp (-2 * (maxD * |p' n|) * ((Q.blocks j).typeCard n l : ℝ))
              = (Real.exp (-2 * (maxD * |p' n|))) ^ ((Q.blocks j).typeCard n l) := by
                  rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ (1 - (clampedProb (Q.d i j k l * p' n) : ℝ)) ^ ((Q.blocks j).typeCard n l) := by
                  refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
                  exact (Real.exp_le_exp.mpr (by linarith)).trans
                    (exp_neg_two_mul_le_one_sub (clampedProb_coe_nonneg _) hcl1)
      have hprod_ge : Real.exp (∑ j ∈ Finset.univ.erase i, ∑ l : Fin (Q.blocks j).m,
          (-2 * (maxD * |p' n|) * ((Q.blocks j).typeCard n l : ℝ))) ≤
          ∏ j ∈ Finset.univ.erase i, ∏ l : Fin (Q.blocks j).m,
            (1 - (clampedProb (Q.d i j k l * p' n) : ℝ)) ^ ((Q.blocks j).typeCard n l) := by
        simp_rw [Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
          fun j _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun l _ ↦ hterm j l
      refine le_trans ?_ hprod_ge
      rw [Real.rpow_def_of_pos hnr]; refine Real.exp_le_exp.mpr ?_
      have hsum_le : ∑ j ∈ Finset.univ.erase i, ∑ l : Fin (Q.blocks j).m,
          ((Q.blocks j).typeCard n l : ℝ) ≤ A_other * n := by
        dsimp only [A_other]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun l _ ↦ by
          rw [GraphModelParams.typeCard_def]
          exact Nat.floor_le (mul_nonneg ((Q.blocks j).ha l).le hnr.le)
      have hsum_eq : ∑ j ∈ Finset.univ.erase i, ∑ l : Fin (Q.blocks j).m,
          (-2 * (maxD * |p' n|) * ((Q.blocks j).typeCard n l : ℝ)) =
          -(2 * maxD * |p' n| * ∑ j ∈ Finset.univ.erase i, ∑ l : Fin (Q.blocks j).m,
            ((Q.blocks j).typeCard n l : ℝ)) := by
        simp_rw [← Finset.mul_sum]; ring
      have hbound : 2 * A_other * maxD * (n : ℝ) * |p' n| ≤ ε * Real.log n := by
        have h1 : 2 * A_other * maxD * (n : ℝ) * |p' n| / Real.log n ≤ ε := by
          simpa [mul_div_assoc, mul_assoc] using Set.mem_Iic.mp hDlog
        exact (div_le_iff₀ hlog_pos).mp h1
      rw [hsum_eq]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 * maxD * |p' n|)
      linarith
    rw [show Q.measure p p' n = Q.measure (fun _ ↦ p n) (fun _ ↦ p' n) n by rfl,
      integral_isolatedMultiBlockTypeCount]
    calc ((Q.blocks i).a k / 4) * (n : ℝ) ^ (1 - α * (Q.blocks i).bVec k - ε)
        = ((Q.blocks i).a k / 2 * n) *
            ((1 / 2 : ℝ) * (n : ℝ) ^ (-(α * (Q.blocks i).bVec k)) * (n : ℝ) ^ (-ε)) := by
            rw [show 1 - α * (Q.blocks i).bVec k - ε =
              1 + (-(α * (Q.blocks i).bVec k) + -ε) by ring, Real.rpow_add hnr,
              Real.rpow_add hnr, Real.rpow_one]; ring
      _ ≤ ((Q.blocks i).typeCard n k : ℝ) *
            (isolatedTypeProb (Q.blocks i) (p n) n k *
              ∏ j ∈ Finset.univ.erase i, ∏ l : Fin (Q.blocks j).m,
                (1 - (clampedProb (Q.d i j k l * p' n) : ℝ)) ^ ((Q.blocks j).typeCard n l)) :=
            mul_le_mul htc (mul_le_mul hiso_lo hcross_lo (Real.rpow_pos_of_pos hnr _).le
              (isolatedTypeProb_nonneg _ _ _ _)) (by positivity) (Nat.cast_nonneg _)
  have hE_top : Tendsto (fun n ↦
      ∫ G, (isolatedMultiBlockTypeCount Q n i k G : ℝ) ∂(Q.measure p p' n)) atTop atTop :=
    tendsto_atTop_mono' atTop hE_ge
      (((tendsto_rpow_atTop (show 0 < 1 - α * (Q.blocks i).bVec k - ε from by
          rw [show 1 - α * (Q.blocks i).bVec k - ε = 3 * ε by dsimp [ε]; ring]; positivity)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop (div_pos ((Q.blocks i).ha k) (by norm_num)))
  have hqkk0 : Tendsto (fun n ↦ (clampedProb ((Q.blocks i).c k k * p n) : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hp0.const_mul ((Q.blocks i).c k k))
      (Eventually.of_forall fun _ ↦ clampedProb_coe_nonneg _) (by
        filter_upwards [eventually_gt_atTop 1] with n hn
        exact clampedProb_coe_le (mul_nonneg ((Q.blocks i).hc_nonneg k k)
          (div_nonneg (mul_nonneg hα.le (Real.log_nonneg (by exact_mod_cast hn.le)))
            (Nat.cast_nonneg n))))
  have hzero_prob : Tendsto (fun n ↦
      (Q.measure p p' n).real {G | isolatedMultiBlockTypeCount Q n i k G = 0}) atTop (𝓝 0) := by
    have hub : Tendsto (fun n ↦
        (∫ G, (isolatedMultiBlockTypeCount Q n i k G : ℝ) ∂(Q.measure p p' n))⁻¹ +
          (clampedProb ((Q.blocks i).c k k * p n) : ℝ) /
            (1 - (clampedProb ((Q.blocks i).c k k * p n) : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hE_top).add
        (hqkk0.div (tendsto_const_nhds.sub hqkk0) (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hE_top.eventually_gt_atTop 0,
      hqkk0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hEn hq
    have hvar := variance_isolatedMultiBlockTypeCount_le Q (p n) (p' n) n i k hq
    have hEn' : 0 < ∫ G, (isolatedMultiBlockTypeCount Q n i k G : ℝ)
        ∂(Q.measure (fun _ ↦ p n) (fun _ ↦ p' n) n) := hEn
    have hcheb := measureReal_eq_zero_le_variance_div_sq
      (memLp_isolatedMultiBlockTypeCount Q (p n) (p' n) n i k)
      (Eventually.of_forall fun G ↦ Nat.cast_nonneg _) hEn'
    rw [show {G : SimpleGraph (Q.Vertex n) | (isolatedMultiBlockTypeCount Q n i k G : ℝ) = 0} =
        {G | isolatedMultiBlockTypeCount Q n i k G = 0} by ext; simp] at hcheb
    rw [integral_isolatedMultiBlockTypeCount] at hEn' hcheb
    refine hcheb.trans ((div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans_eq ?_)
    rw [show ∫ G, (isolatedMultiBlockTypeCount Q n i k G : ℝ) ∂(Q.measure p p' n) =
        ((Q.blocks i).typeCard n k : ℝ) * multiBlockIsoProb Q (p n) (p' n) n i k from
      integral_isolatedMultiBlockTypeCount Q (p n) (p' n) n i k]
    have htc0 : ((Q.blocks i).typeCard n k : ℝ) ≠ 0 := left_ne_zero_of_mul hEn'.ne'
    have hmb0 : multiBlockIsoProb Q (p n) (p' n) n i k ≠ 0 := right_ne_zero_of_mul hEn'.ne'
    field_simp [htc0, hmb0, (sub_pos.mpr hq).ne']
  have hpos_whp : Whp (Q.measure p p') fun n ↦
      {G : SimpleGraph (Q.Vertex n) | 0 < isolatedMultiBlockTypeCount Q n i k G} := by
    refine Whp.of_compl_le (fun _ ↦ (Set.toFinite _).measurableSet) ?_ hzero_prob
    exact Eventually.of_forall fun n ↦ measureReal_mono (fun G hG ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Nat.le_zero] at hG ⊢; exact hG)
      (measure_ne_top _ _)
  refine hpos_whp.mono ?_
  have hverts : Tendsto (fun n : ℕ ↦ ((Q.blocks i).totalVerts n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ).atTop_mul_pos (Finset.sum_pos
      (fun l _ ↦ (Q.blocks i).ha l) (Q.blocks i).univ_nonempty)
      (Q.blocks i).tendsto_totalVerts_div_nat).congr' ((eventually_gt_atTop 0).mono fun n hn ↦
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'))
  filter_upwards [hverts.eventually_ge_atTop 2] with n hn G hG hconn
  simp only [Set.mem_ofPred_eq, isolatedMultiBlockTypeCount_def, Finset.card_pos] at hG
  obtain ⟨x, hx⟩ := hG
  have hiso : G.IsIsolated (Q.mkVertex n i x) :=
    (@Finset.mem_filter _ (fun z ↦ G.IsIsolated (Q.mkVertex n i z)) (Classical.decPred _)
      ((Q.blocks i).typeSet n k) x).mp hx |>.2
  have h2le : 2 ≤ Fintype.card (Q.Vertex n) := by
    rw [Q.card_vertex, MultiBlockParams.totalVerts_def]
    exact (by exact_mod_cast hn : 2 ≤ (Q.blocks i).totalVerts n).trans
      (Finset.single_le_sum (f := fun j ↦ (Q.blocks j).totalVerts n)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card h2le (Q.mkVertex n i x)
  obtain ⟨w⟩ := hconn.preconnected (Q.mkVertex n i x) y
  cases w with
  | nil => exact hy rfl
  | @cons _ z _ hadj _ => exact hiso z hadj

end SubcriticalBlock

/-! ### 3. Sparse Cross-Block Disconnection (§4.4, Case (i) part 2) -/

section SparseCrossBlock

/-- **Theorem 1.14 (i), sparse cross-block regime**: when `2 ≤ Q.r` and `n^2 * p'(n) → 0`,
`Q.measure p p'` is disconnected w.h.p. -/
theorem main_thm_connectivity_2_of_crossProb_small (Q : MultiBlockParams) (hr2 : 2 ≤ Q.r)
    {p p' : ℕ → ℝ} (hp'2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * p' n) atTop (𝓝 0)) :
    Whp (Q.measure p p') fun _ ↦ {G | ¬ G.Connected} := by
  classical
  let i0 : Fin Q.r := ⟨0, Q.hr⟩
  let i1 : Fin Q.r := ⟨1, hr2⟩
  let maxD : ℝ := Finset.univ.sup' Q.univ_nonempty fun i ↦
    Finset.univ.sup' Q.univ_nonempty fun j ↦
      Finset.univ.sup' (Q.blocks i).univ_nonempty fun k ↦
        Finset.univ.sup' (Q.blocks j).univ_nonempty fun l ↦ Q.d i j k l
  have hle_maxD : ∀ i j k l, Q.d i j k l ≤ maxD := fun i j k l ↦ by
    have h4 : Q.d i j k l ≤
        Finset.univ.sup' (Q.blocks j).univ_nonempty fun l' ↦ Q.d i j k l' :=
      Finset.le_sup' (fun l' ↦ Q.d i j k l') (Finset.mem_univ l)
    have h3 : (Finset.univ.sup' (Q.blocks j).univ_nonempty fun l' ↦ Q.d i j k l') ≤
        Finset.univ.sup' (Q.blocks i).univ_nonempty fun k' ↦
          Finset.univ.sup' (Q.blocks j).univ_nonempty fun l' ↦ Q.d i j k' l' :=
      Finset.le_sup' (fun k' ↦ Finset.univ.sup' (Q.blocks j).univ_nonempty fun l' ↦
        Q.d i j k' l') (Finset.mem_univ k)
    have h2 : (Finset.univ.sup' (Q.blocks i).univ_nonempty fun k' ↦
          Finset.univ.sup' (Q.blocks j).univ_nonempty fun l' ↦ Q.d i j k' l') ≤
        Finset.univ.sup' Q.univ_nonempty fun j' ↦
          Finset.univ.sup' (Q.blocks i).univ_nonempty fun k' ↦
            Finset.univ.sup' (Q.blocks j').univ_nonempty fun l' ↦ Q.d i j' k' l' :=
      Finset.le_sup' (fun j' ↦ Finset.univ.sup' (Q.blocks i).univ_nonempty fun k' ↦
        Finset.univ.sup' (Q.blocks j').univ_nonempty fun l' ↦ Q.d i j' k' l') (Finset.mem_univ j)
    have h1 : (Finset.univ.sup' Q.univ_nonempty fun j' ↦
          Finset.univ.sup' (Q.blocks i).univ_nonempty fun k' ↦
            Finset.univ.sup' (Q.blocks j').univ_nonempty fun l' ↦ Q.d i j' k' l') ≤ maxD :=
      Finset.le_sup' (fun i' ↦ Finset.univ.sup' Q.univ_nonempty fun j' ↦
        Finset.univ.sup' (Q.blocks i').univ_nonempty fun k' ↦
          Finset.univ.sup' (Q.blocks j').univ_nonempty fun l' ↦ Q.d i' j' k' l')
        (Finset.mem_univ i)
    exact h4.trans (h3.trans (h2.trans h1))
  have hmaxD_nn : 0 ≤ maxD :=
    (Q.hd_nonneg i0 i0 ⟨0, (Q.blocks i0).hm⟩ ⟨0, (Q.blocks i0).hm⟩).trans
      (hle_maxD i0 i0 ⟨0, (Q.blocks i0).hm⟩ ⟨0, (Q.blocks i0).hm⟩)
  let A_tot : ℝ := ∑ i : Fin Q.r, ∑ k : Fin (Q.blocks i).m, (Q.blocks i).a k
  have hAtot_nn : 0 ≤ A_tot := Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun k _ ↦ ((Q.blocks i).ha k).le
  have hlim : Tendsto (fun n : ℕ ↦ A_tot ^ 2 * maxD * ((n : ℝ) ^ 2 * |p' n|)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ |(n : ℝ) ^ 2 * p' n|) atTop (𝓝 0) := by
      simpa using hp'2.abs
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * |p' n|) atTop (𝓝 0) :=
      h1.congr fun n ↦ by rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg n)]
    simpa using h2.const_mul (A_tot ^ 2 * maxD)
  refine Whp.of_compl_le (fun _ ↦ (Set.toFinite _).measurableSet) ?_ hlim
  filter_upwards [(Q.blocks i0).eventually_nonempty_vertex,
    (Q.blocks i1).eventually_nonempty_vertex] with n ⟨x0⟩ ⟨x1⟩
  let S : Finset (Q.Vertex n) := Finset.univ.filter fun v ↦ v.block = i0
  have hSne : S.Nonempty := ⟨Q.mkVertex n i0 x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hScne : Sᶜ.Nonempty := ⟨Q.mkVertex n i1 x1, Finset.mem_compl.mpr
    (fun h ↦ by have := congrArg Fin.val (Finset.mem_filter.mp h).2; dsimp [i1, i0] at this; omega)⟩
  have hwalk_cross : ∀ {G : SimpleGraph (Q.Vertex n)} {u v : Q.Vertex n},
      u ∈ S → v ∈ Sᶜ → G.Walk u v → ∃ a ∈ S, ∃ b ∈ Sᶜ, G.Adj a b := by
    intro G u v hu hv w
    induction w with
    | nil => exact absurd hu (Finset.mem_compl.mp hv)
    | @cons a b c hab _ ih =>
      by_cases hb : b ∈ S
      · exact ih hb hv
      · exact ⟨a, hu, b, Finset.mem_compl.mpr hb, hab⟩
  have hsub : ({G : SimpleGraph (Q.Vertex n) | ¬ G.Connected})ᶜ ⊆
      ⋃ p ∈ S ×ˢ Sᶜ, {G : SimpleGraph (Q.Vertex n) | G.Adj p.1 p.2} := fun G hG ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hG
    obtain ⟨u, hu⟩ := hSne; obtain ⟨v, hv⟩ := hScne
    obtain ⟨w⟩ := hG.preconnected u v
    obtain ⟨a, ha, b, hb, hab⟩ := hwalk_cross hu hv w
    exact Set.mem_biUnion (x := (a, b)) (Finset.mem_product.mpr ⟨ha, hb⟩) hab
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le (S ×ˢ Sᶜ) _).trans ?_)
  have hterm : ∀ uv ∈ S ×ˢ Sᶜ, (Q.measure p p' n).real {G | G.Adj uv.1 uv.2} ≤ maxD * |p' n| := by
    intro ⟨u, v⟩ huv
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    have hub : u.block = i0 := (Finset.mem_filter.mp hu).2
    have hvb : v.block ≠ i0 := fun h ↦ Finset.mem_compl.mp hv (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h⟩)
    have hne_blk : u.block ≠ v.block := fun h ↦ hvb (h.symm.trans hub)
    have hne : u ≠ v := fun h ↦ hne_blk (congrArg MultiBlockParams.Vertex.block h)
    have hadj : {G : SimpleGraph (Q.Vertex n) | G.Adj u v} = {G | s(u, v) ∈ G.edgeSet} := by
      ext; simp [SimpleGraph.mem_edgeSet]
    rw [hadj, MultiBlockParams.measure_def, SimpleGraph.inhomogeneousRandomMeasure_real_edge_mem
      _ (Sym2.mk_isDiag_iff.not.mpr hne)]
    obtain ⟨i, x, rfl⟩ : ∃ i x, u = Q.mkVertex n i x := ⟨u.1, u.2, rfl⟩
    obtain ⟨j, y, rfl⟩ : ∃ j y, v = Q.mkVertex n j y := ⟨v.1, v.2, rfl⟩
    simp only [MultiBlockParams.vertexBlock_mk] at hne_blk
    rw [MultiBlockParams.edgeProb_mk_ne Q (p n) (p' n) n hne_blk, clampedProb_def]
    exact max_le (by positivity) ((min_le_left _ _).trans
      ((mul_le_mul_of_nonneg_left (le_abs_self _) (Q.hd_nonneg _ _ _ _)).trans
        (mul_le_mul_of_nonneg_right (hle_maxD i j x.type y.type) (abs_nonneg _))))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
  have hcard : (S.card : ℝ) * (Sᶜ.card : ℝ) ≤ (A_tot * n) ^ 2 := by
    have h1 : (S.card : ℝ) ≤ Q.totalVerts n := by
      exact_mod_cast (Finset.card_le_univ S).trans_eq (Q.card_vertex n)
    have h2 : (Sᶜ.card : ℝ) ≤ Q.totalVerts n := by
      exact_mod_cast (Finset.card_le_univ Sᶜ).trans_eq (Q.card_vertex n)
    have htot : (Q.totalVerts n : ℝ) ≤ A_tot * n := by
      rw [MultiBlockParams.totalVerts_def, Nat.cast_sum]
      dsimp only [A_tot]; rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [GraphModelParams.totalVerts_def, Nat.cast_sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ ↦ by
          rw [GraphModelParams.typeCard_def]
          exact Nat.floor_le (mul_nonneg ((Q.blocks i).ha k).le (Nat.cast_nonneg n))
    nlinarith [mul_le_mul (h1.trans htot) (h2.trans htot) (Nat.cast_nonneg _)
      (mul_nonneg hAtot_nn (Nat.cast_nonneg n))]
  calc (S.card : ℝ) * (Sᶜ.card : ℝ) * (maxD * |p' n|)
      ≤ (A_tot * n) ^ 2 * (maxD * |p' n|) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hmaxD_nn (abs_nonneg _))
    _ = A_tot ^ 2 * maxD * ((n : ℝ) ^ 2 * |p' n|) := by ring

end SparseCrossBlock

/-! ### 4. Supercritical Multi-Block Connectivity (§4.4, Case (ii)) -/

section SupercriticalMultiBlock

private lemma whp_finset_all {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    {μ : ∀ n, Measure (V n)} [∀ n, IsProbabilityMeasure (μ n)] {ι : Type*}
    (s : Finset ι) (P : ι → ∀ n, Set (V n)) (hPm : ∀ a ∈ s, ∀ n, MeasurableSet (P a n))
    (hP : ∀ a ∈ s, Whp μ (P a)) :
    Whp μ (fun n ↦ ⋂ a ∈ s, P a n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Whp.of_eventually (μ := μ) (Eventually.of_forall fun _ ↦ rfl)
  | @insert a s ha ih =>
    have h1 := Whp.and (hPm a (Finset.mem_insert_self a s))
      (fun n ↦ Finset.measurableSet_biInter s fun b hb ↦ hPm b (Finset.mem_insert_of_mem hb) n)
      (hP a (Finset.mem_insert_self a s))
      (ih (fun b hb ↦ hPm b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hP b (Finset.mem_insert_of_mem hb)))
    exact h1.mono (Eventually.of_forall fun n x hx ↦ by simpa [Finset.mem_insert] using hx)

private lemma connected_of_block_connected_and_bridges (Q : MultiBlockParams)
    (hblockGraph : Q.IsConnectedBlockGraph) {n : ℕ}
    (hne : ∀ i : Fin Q.r, Nonempty ((Q.blocks i).Vertex n))
    {G : SimpleGraph (Q.Vertex n)}
    (hblk : ∀ i : Fin Q.r, (G.comap (Q.mkVertex n i)).Connected)
    (hedge : ∀ i j : Fin Q.r, Q.collapsedBlockGraph.Adj i j →
      ∃ u ∈ Finset.univ.image (Q.mkVertex n i),
        ∃ v ∈ Finset.univ.image (Q.mkVertex n j), G.Adj u v) :
    G.Connected := by
  have hneV : Nonempty (Q.Vertex n) :=
    let ⟨x0⟩ := hne ⟨0, Q.hr⟩; ⟨Q.mkVertex n ⟨0, Q.hr⟩ x0⟩
  have hreach_same : ∀ {u v : Q.Vertex n}, u.block = v.block → G.Reachable u v := by
    intro u v huv
    obtain ⟨i, x, rfl⟩ : ∃ i x, u = Q.mkVertex n i x := ⟨u.1, u.2, rfl⟩
    obtain ⟨j, y, rfl⟩ : ∃ j y, v = Q.mkVertex n j y := ⟨v.1, v.2, rfl⟩
    simp only [MultiBlockParams.vertexBlock_mk] at huv; subst huv
    exact ((hblk i).preconnected x y).map
      ⟨Q.mkVertex n i, fun h ↦ by simpa [SimpleGraph.comap_adj] using h⟩
  have hreach_block : ∀ i j : Fin Q.r, Q.collapsedBlockGraph.Walk i j →
      ∃ x : (Q.blocks i).Vertex n, ∃ y : (Q.blocks j).Vertex n,
        G.Reachable (Q.mkVertex n i x) (Q.mkVertex n j y) := by
    intro i j w; induction w with
    | nil => obtain ⟨x⟩ := hne _; exact ⟨x, x, SimpleGraph.Reachable.refl _⟩
    | @cons a b c hab wbc ih =>
      obtain ⟨u, hu, v, hv, huv⟩ := hedge a b hab
      obtain ⟨x0, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y0, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨y1, z1, hyz⟩ := ih
      exact ⟨x0, z1, huv.reachable.trans ((hreach_same (by simp :
        (Q.mkVertex n b y0).block = (Q.mkVertex n b y1).block)).trans hyz)⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨w⟩ := hblockGraph.preconnected u.block v.block
  obtain ⟨x, y, hxy⟩ := hreach_block u.block v.block w
  exact (hreach_same (by simp : u.block = (Q.mkVertex n u.block x).block)).trans
    (hxy.trans (hreach_same (by simp : (Q.mkVertex n v.block y).block = v.block)))

/-- **Theorem 1.14 (ii), supercritical multi-block connectivity**: if every block is
collapsed-connected with `1 < α * (Q.blocks i).bVec k`, `Q.collapsedBlockGraph` is connected,
and `n^2 * p'(n) → ∞`, then `Q.measure (fun n ↦ α * Real.log n / n) p'` is connected w.h.p. -/
theorem main_thm_connectivity_2_supercritical (Q : MultiBlockParams)
    (hblocks : Q.IsConnectedBlocks) (hblockGraph : Q.IsConnectedBlockGraph)
    {α : ℝ} (hsup : ∀ (i : Fin Q.r) (k : Fin (Q.blocks i).m), 1 < α * (Q.blocks i).bVec k)
    {p' : ℕ → ℝ} (hp'2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * p' n) atTop atTop) :
    Whp (Q.measure (fun n ↦ α * Real.log n / n) p') fun _ ↦ {G | G.Connected} := by
  classical
  let p : ℕ → ℝ := fun n ↦ α * Real.log n / n
  have hblk_whp : ∀ i : Fin Q.r, Whp (Q.measure p p') fun n ↦
      {G : SimpleGraph (Q.Vertex n) | (G.comap (Q.mkVertex n i)).Connected} := fun i ↦ by
    obtain ⟨k0, _, hk0⟩ := Finset.exists_mem_eq_inf' (Q.blocks i).univ_nonempty (Q.blocks i).bVec
    have hb_sup : 1 < α * (Q.blocks i).bMin := by
      rw [GraphModelParams.bMin_def, hk0]; exact hsup i k0
    have h1 := main_thm_connectivity_1_supercritical (Q.blocks i) (hblocks i) hb_sup
    refine (by
      rw [whp_def] at h1 ⊢
      refine h1.congr fun n ↦ ?_
      rw [← multiBlock_map_comap_block Q p p' n i, measureReal_def, measureReal_def,
        Measure.map_apply (SimpleGraph.measurable_comap _) (Set.toFinite _).measurableSet]
      rfl)
  let adjPairs := (Finset.univ : Finset (Fin Q.r × Fin Q.r)).filter
    fun ij ↦ Q.collapsedBlockGraph.Adj ij.1 ij.2
  have hbridge_whp : ∀ ij ∈ adjPairs, Whp (Q.measure p p') fun n ↦
      {G : SimpleGraph (Q.Vertex n) |
        ∃ u ∈ Finset.univ.image (Q.mkVertex n ij.1),
          ∃ v ∈ Finset.univ.image (Q.mkVertex n ij.2), G.Adj u v} := fun ⟨i, j⟩ hij ↦ by
    have hadj : Q.collapsedBlockGraph.Adj i j := (Finset.mem_filter.mp hij).2
    obtain ⟨hij_ne, k, l, hd_pos⟩ := (Q.collapsedBlockGraph_adj i j).mp hadj
    let c_prod : ℝ := ((Q.blocks i).a k / 2) * ((Q.blocks j).a l / 2)
    have hc_prod : 0 < c_prod :=
      mul_pos (half_pos ((Q.blocks i).ha k)) (half_pos ((Q.blocks j).ha l))
    have hlim : Tendsto (fun n : ℕ ↦
        Real.exp (-(c_prod * (n : ℝ) ^ 2 * min (Q.d i j k l * p' n) 1))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_atTop.mpr fun B ↦ ?_))
      filter_upwards [(hp'2.const_mul_atTop (mul_pos hc_prod hd_pos)).eventually_ge_atTop B,
        (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          tendsto_natCast_atTop_atTop).const_mul_atTop hc_prod).eventually_ge_atTop B]
        with n h1 h2
      rw [mul_min_of_nonneg _ _ (by positivity)]
      exact le_min (h1.trans_eq (by ring)) (h2.trans_eq (by simp only [Function.comp_apply]; ring))
    refine Whp.of_compl_le (fun _ ↦ (Set.toFinite _).measurableSet) ?_ hlim
    filter_upwards [eventually_gt_atTop 0,
      ((Q.blocks i).tendsto_typeCard_div_nat k).eventually
        (Ici_mem_nhds (by linarith [(Q.blocks i).ha k] :
          (Q.blocks i).a k / 2 < (Q.blocks i).a k)),
      ((Q.blocks j).tendsto_typeCard_div_nat l).eventually
        (Ici_mem_nhds (by linarith [(Q.blocks j).ha l] :
          (Q.blocks j).a l / 2 < (Q.blocks j).a l)),
      hp'2.eventually_ge_atTop 0] with n hn ha_i ha_j hp'2_nn
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hp'_nn : 0 ≤ p' n := nonneg_of_mul_nonneg_right hp'2_nn (sq_pos_of_pos hnr)
    let V_s := ((Q.blocks i).typeSet n k).image (Q.mkVertex n i)
    let W_s := ((Q.blocks j).typeSet n l).image (Q.mkVertex n j)
    have hdisj : Disjoint V_s W_s := Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨b, _, heq⟩ := Finset.mem_image.mp hv2
      exact hij_ne (by
        simpa [MultiBlockParams.vertexBlock_mk] using
          congrArg MultiBlockParams.Vertex.block heq.symm)
    have hsub : ({G : SimpleGraph (Q.Vertex n) |
        ∃ u ∈ Finset.univ.image (Q.mkVertex n i),
          ∃ v ∈ Finset.univ.image (Q.mkVertex n j), G.Adj u v})ᶜ ⊆
        {G : SimpleGraph (Q.Vertex n) | ∀ u ∈ V_s, ∀ v ∈ W_s, ¬ G.Adj u v} := by
      intro G hG u hu v hv hadj
      apply hG
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨_, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
        _, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩, hadj⟩
    have hprob_edge : ∀ u ∈ V_s, ∀ v ∈ W_s,
        min (Q.d i j k l * p' n) 1 ≤ (Q.edgeProb (p n) (p' n) n s(u, v) : ℝ) := by
      intro u hu v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      rw [MultiBlockParams.edgeProb_mk_ne Q (p n) (p' n) n hij_ne,
        ((Q.blocks i).mem_typeSet_iff n k a).mp ha,
        ((Q.blocks j).mem_typeSet_iff n l b).mp hb, clampedProb_def]
      exact le_max_right 0 _
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    rw [MultiBlockParams.measure_def]
    refine (inhomogeneousRandomMeasure_real_no_edge_between_const_le_exp _ hdisj hprob_edge).trans
      (Real.exp_le_exp.mpr ?_)
    have hVi : (Q.blocks i).a k / 2 * n ≤ (V_s.card : ℝ) := by
      rw [Finset.card_image_of_injective _ (mkVertex_inj Q n i), (Q.blocks i).card_typeSet]
      exact (le_div_iff₀ hnr).mp ha_i
    have hWj : (Q.blocks j).a l / 2 * n ≤ (W_s.card : ℝ) := by
      rw [Finset.card_image_of_injective _ (mkVertex_inj Q n j), (Q.blocks j).card_typeSet]
      exact (le_div_iff₀ hnr).mp ha_j
    have hmin_nn : 0 ≤ min (Q.d i j k l * p' n) 1 :=
      le_min (mul_nonneg hd_pos.le hp'_nn) zero_le_one
    have hprod_le : c_prod * (n : ℝ) ^ 2 * min (Q.d i j k l * p' n) 1 ≤
        (V_s.card : ℝ) * (W_s.card : ℝ) * min (Q.d i j k l * p' n) 1 := by
      refine mul_le_mul_of_nonneg_right ?_ hmin_nn
      calc c_prod * (n : ℝ) ^ 2 = ((Q.blocks i).a k / 2 * n) * ((Q.blocks j).a l / 2 * n) := by
            dsimp [c_prod]; ring
        _ ≤ (V_s.card : ℝ) * (W_s.card : ℝ) :=
            mul_le_mul hVi hWj (mul_nonneg (half_pos ((Q.blocks j).ha l)).le hnr.le)
              (Nat.cast_nonneg _)
    linarith
  have hall_blk := whp_finset_all (Finset.univ : Finset (Fin Q.r))
    (fun i n ↦ {G : SimpleGraph (Q.Vertex n) | (G.comap (Q.mkVertex n i)).Connected})
    (fun _ _ _ ↦ (Set.toFinite _).measurableSet) (fun i _ ↦ hblk_whp i)
  have hall_br := whp_finset_all adjPairs
    (fun ij n ↦ {G : SimpleGraph (Q.Vertex n) |
      ∃ u ∈ Finset.univ.image (Q.mkVertex n ij.1),
        ∃ v ∈ Finset.univ.image (Q.mkVertex n ij.2), G.Adj u v})
    (fun _ _ _ ↦ (Set.toFinite _).measurableSet) hbridge_whp
  have hall := Whp.and (fun _ ↦ (Set.toFinite _).measurableSet)
    (fun _ ↦ (Set.toFinite _).measurableSet) hall_blk hall_br
  refine hall.mono ?_
  have hne_all : ∀ᶠ n : ℕ in atTop, ∀ i : Fin Q.r, Nonempty ((Q.blocks i).Vertex n) :=
    eventually_all.mpr fun i ↦ (Q.blocks i).eventually_nonempty_vertex
  filter_upwards [hne_all] with n hne G ⟨hG_blk, hG_br⟩
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_univ, forall_true_left,
    Finset.mem_filter, true_and, adjPairs] at hG_blk hG_br
  exact connected_of_block_connected_and_bridges Q hblockGraph hne hG_blk fun i j hij ↦
    hG_br (i, j) hij

end SupercriticalMultiBlock

/-! ### 5. Main Multi-Block Theorem and Witness -/

section MainAndWitness

/-- **Theorem 1.14**: connectivity phase transition for the
multi-block inhomogeneous random graph `Q.measure (fun n ↦ α * Real.log n / n) p'` with
`2 ≤ Q.r`, collapsed-connected blocks, connected block graph, `0 < α`, and `p'(n) = o(p(n))`. -/
theorem main_thm_connectivity_2 (Q : MultiBlockParams) (hr2 : 2 ≤ Q.r)
    (hblocks : Q.IsConnectedBlocks) (hblockGraph : Q.IsConnectedBlockGraph)
    {α : ℝ} (hα : 0 < α) {p' : ℕ → ℝ}
    (hp' : Tendsto (fun n ↦ p' n / (α * Real.log n / n)) atTop (𝓝 0)) :
    ((∃ (i : Fin Q.r) (k : Fin (Q.blocks i).m), α * (Q.blocks i).bVec k < 1) ∨
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * p' n) atTop (𝓝 0) →
      Whp (Q.measure (fun n ↦ α * Real.log n / n) p') fun _ ↦ {G | ¬ G.Connected}) ∧
      ((∀ (i : Fin Q.r) (k : Fin (Q.blocks i).m), 1 < α * (Q.blocks i).bVec k) ∧
          Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * p' n) atTop atTop →
        Whp (Q.measure (fun n ↦ α * Real.log n / n) p') fun _ ↦ {G | G.Connected}) := by
  refine ⟨fun hdis ↦ ?_, fun ⟨hsup, hp'2⟩ ↦
    main_thm_connectivity_2_supercritical Q hblocks hblockGraph hsup hp'2⟩
  rcases hdis with ⟨i, k, hlt⟩ | hp'0
  · exact main_thm_connectivity_2_of_alpha_lt Q hα hlt hp'
  · exact main_thm_connectivity_2_of_crossProb_small Q hr2 hp'0

/-- Non-vacuity witness instantiating all branches of `main_thm_connectivity_2` on
`sampleTwoBlockParams`: disconnected w.h.p. at `α = 1 / 4`, disconnected w.h.p. at
`α = 1, p' n = n ^ (-3)`, and connected w.h.p. at `α = 1, p' n = n ^ (-3 / 2)`. -/
theorem witness_multiBlockConnectivity_sampleTwoBlockParams :
    (∀ (i : Fin sampleTwoBlockParams.r) (k : Fin (sampleTwoBlockParams.blocks i).m),
      (2 : ℝ) ≤ (sampleTwoBlockParams.blocks i).bVec k) ∧
      Whp (sampleTwoBlockParams.measure (fun n ↦ (1 / 4 : ℝ) * Real.log n / n)
        (fun n ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)))) (fun _ ↦ {G | ¬ G.Connected}) ∧
      Whp (sampleTwoBlockParams.measure (fun n ↦ (1 : ℝ) * Real.log n / n)
        (fun n ↦ (n : ℝ) ^ (-(3 : ℝ)))) (fun _ ↦ {G | ¬ G.Connected}) ∧
      Whp (sampleTwoBlockParams.measure (fun n ↦ (1 : ℝ) * Real.log n / n)
        (fun n ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)))) (fun _ ↦ {G | G.Connected}) := by
  have hb0 : sampleTwoTypeParams.bVec ⟨0, sampleTwoTypeParams.hm⟩ = 2 := by
    rw [GraphModelParams.bVec_def]; change ∑ l : Fin 2,
      (![1, 2] : Fin 2 → ℝ) l * ![![0, 1], ![1, 1]] 0 l = 2; simp [Fin.sum_univ_two]
  have hb1 : sampleTwoTypeParams.bVec ⟨1, by decide⟩ = 3 := by
    rw [GraphModelParams.bVec_def]; change ∑ l : Fin 2,
      (![1, 2] : Fin 2 → ℝ) l * ![![0, 1], ![1, 1]] 1 l = 3; simp [Fin.sum_univ_two]; norm_num
  have hb : ∀ (i : Fin sampleTwoBlockParams.r) (k : Fin (sampleTwoBlockParams.blocks i).m),
      (2 : ℝ) ≤ (sampleTwoBlockParams.blocks i).bVec k := fun _ ⟨k, hk⟩ ↦ by
    change k < 2 at hk
    interval_cases k
    · change (2 : ℝ) ≤ sampleTwoTypeParams.bVec ⟨0, sampleTwoTypeParams.hm⟩; linarith [hb0]
    · change (2 : ℝ) ≤ sampleTwoTypeParams.bVec ⟨1, by decide⟩; linarith [hb1]
  have hb0_eq : (sampleTwoBlockParams.blocks ⟨0, sampleTwoBlockParams.hr⟩).bVec
      ⟨0, sampleTwoTypeParams.hm⟩ = 2 := hb0
  have hp'_o : ∀ (α : ℝ), 0 < α → ∀ {s : ℝ}, s < -1 →
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s / (α * Real.log n / n)) atTop (𝓝 0) := fun α hα {s} hs ↦ by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (s + 1)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < -(s + 1))).comp
        tendsto_natCast_atTop_atTop).congr fun n ↦ by simp
    have hlog_inv : Tendsto (fun n : ℕ ↦ (α * Real.log n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hα)
    simpa using (h1.mul hlog_inv).congr' ((eventually_gt_atTop 1).mono fun n hn ↦ by
      have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [Real.rpow_add hnr, Real.rpow_one]; ring_nf; field_simp)
  have hp32_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ))) atTop atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
        have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        dsimp only [Function.comp_def]
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnr]; norm_num)
  have hp3_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (n : ℝ) ^ (-(3 : ℝ))) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp
      tendsto_natCast_atTop_atTop).congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
        have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        dsimp only [Function.comp_def]
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnr]; norm_num)
  have hblocks := isConnectedBlocks_sampleTwoBlockParams
  have hbg := isConnectedBlockGraph_sampleTwoBlockParams
  have hr2 : 2 ≤ sampleTwoBlockParams.r := le_rfl
  refine ⟨hb, ?_, ?_, ?_⟩
  · exact (main_thm_connectivity_2 sampleTwoBlockParams hr2 hblocks hbg
      (by norm_num : (0 : ℝ) < 1 / 4) (hp'_o _ (by norm_num) (by norm_num))).1
      (Or.inl ⟨⟨0, sampleTwoBlockParams.hr⟩, ⟨0, sampleTwoTypeParams.hm⟩, by
        rw [hb0_eq]; norm_num⟩)
  · exact (main_thm_connectivity_2 sampleTwoBlockParams hr2 hblocks hbg
      one_pos (hp'_o _ one_pos (by norm_num))).1 (Or.inr hp3_zero)
  · exact (main_thm_connectivity_2 sampleTwoBlockParams hr2 hblocks hbg
      one_pos (hp'_o _ one_pos (by norm_num))).2
      ⟨fun i k ↦ by linarith [hb i k], hp32_top⟩

end MainAndWitness

end Papers.arxiv_2411_02898
