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

public import Papers.arxiv_2411_02898.BinomialPoissonTV
public import Papers.arxiv_2411_02898.ExplorationTails

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Binomial
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Graph-Space Exploration Coupling and Step 4 Small-Cluster Probability Convergence

Formalizes Step 4 of `MultiGraph.tex` Section 3.2 (`step4_small_cluster_prob_tendsto_uniform`,
`step4_small_cluster_prob_tendsto_iSup`, and `step4_small_cluster_prob_tendsto`) across all
`lam > 0` and `β > 0` under standard Lean axioms, via exact edge-splitting induction on the upper
exploration process coupled with `binOffspring` and `poissonOffspring`.

## Source correspondence

Corresponds to `MultiGraph.tex` (`arXiv:2411.02898`) Section 3.2,
Step 4.

## Formalization Notes

None for Step 4 (`P(|C_x| ≤ β log n) → q_k` holds for all `lam > 0` and `β > 0`).
-/

public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Exact Graph-Space Step-by-Step Coupling -/

section GraphSpaceExactCoupling

private def recUpperEmpty {P : GraphModelParams} {n : ℕ}
    (G : SimpleGraph (P.Vertex n)) (st : UpperState P n) (r : ℕ) : Prop :=
  ((upperStep G)^[r] st).A = ∅

private def recUpperEmptyBd {P : GraphModelParams} {n : ℕ}
    (G : SimpleGraph (P.Vertex n)) (st : UpperState P n) (r M : ℕ) : Prop :=
  ((upperStep G)^[r] st).A = ∅ ∧
    ∀ s < r, ((upperStep G)^[s] st).R.card + ((upperStep G)^[s] st).A.card ≤ M

theorem upperExplore_eq_iterate {P : GraphModelParams} {n : ℕ}
    (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n)) (r : ℕ) :
    upperExplore G A₀ r = (upperStep G)^[r] (upperInit P n A₀) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [upperExplore_succ, ih, Function.iterate_succ_apply']

theorem partitionInv_upperInit (P : GraphModelParams) (n : ℕ) (A₀ : Finset (P.Vertex n)) :
    PartitionInv (upperInit P n A₀) :=
  partitionInv_exploreTraj (cond := upperCond) (mask := id) (fun _ ↦ le_rfl)
    (⊥ : SimpleGraph (P.Vertex n)) A₀ 0

theorem partitionInv_upperStep {P : GraphModelParams} {n : ℕ}
    (G : SimpleGraph (P.Vertex n)) {st : UpperState P n} (hinv : PartitionInv st) :
    PartitionInv (upperStep G st) := by
  classical
  by_cases hA : st.A.Nonempty
  · rw [upperStep_of_nonempty G hA]; set v := st.A.min' hA; set nbh := st.U.filter (G.Adj v ·)
    have hvU : v ∉ st.U := Finset.disjoint_left.mp hinv.disj_AU (Finset.min'_mem _ hA)
    refine ⟨Finset.disjoint_insert_left.mpr ⟨fun hv' ↦ (Finset.mem_union.mp hv').elim
        (Finset.notMem_erase _ _) (fun h' ↦ hvU (Finset.filter_subset _ _ h')),
        Finset.disjoint_union_right.mpr ⟨hinv.disj_RA.mono_right (Finset.erase_subset _ _),
          hinv.disj_RU.mono_right (Finset.filter_subset _ _)⟩⟩,
      Finset.disjoint_insert_left.mpr ⟨fun hm ↦ hvU (Finset.sdiff_subset hm),
        hinv.disj_RU.mono_right Finset.sdiff_subset⟩,
      Finset.disjoint_union_left.mpr ⟨hinv.disj_AU.mono (Finset.erase_subset _ _)
        Finset.sdiff_subset, disjoint_sdiff_self_right⟩, ?_⟩
    ext x; have hx := Finset.mem_univ x; rw [← hinv.union_univ] at hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff,
      Finset.mem_univ, iff_true] at hx ⊢
    rcases hx with (hxR | hxA) | hxU
    · exact Or.inl (Or.inl (Or.inr hxR))
    · by_cases hxv : x = v <;> tauto
    · by_cases hxnbh : x ∈ nbh <;> tauto
  · rw [upperStep_of_empty G (Finset.not_nonempty_iff_eq_empty.mp hA)]; exact hinv

private noncomputable def stepEdgeSet {P : GraphModelParams} {n : ℕ}
    (st : UpperState P n) (hA : st.A.Nonempty) : Finset (Sym2 (P.Vertex n)) :=
  st.U.image (fun y ↦ s(st.A.min' hA, y))

private lemma stepEdgeSet_nonDiag {P : GraphModelParams} {n : ℕ} {st : UpperState P n}
    (hinv : PartitionInv st) (hA : st.A.Nonempty) :
    ∀ e ∈ stepEdgeSet st hA, ¬ e.IsDiag := fun e he ↦ by
  rcases Finset.mem_image.mp he with ⟨y, hyU, rfl⟩
  exact Sym2.mk_isDiag_iff.not.mpr fun h ↦
    Finset.disjoint_left.mp hinv.disj_AU (Finset.min'_mem _ hA) (h ▸ hyU)

private noncomputable def stepGraph {P : GraphModelParams} {n : ℕ}
    (st : UpperState P n) (hA : st.A.Nonempty) (b : stepEdgeSet st hA → Bool) :
    SimpleGraph (P.Vertex n) :=
  SimpleGraph.fromEdgeSet {e | ∃ h : e ∈ stepEdgeSet st hA, b ⟨e, h⟩ = true}

private noncomputable def stepFromE {P : GraphModelParams} {n : ℕ}
    (st : UpperState P n) (hA : st.A.Nonempty) (b : stepEdgeSet st hA → Bool) :
    UpperState P n :=
  upperStep (stepGraph st hA b) st

private noncomputable def stepEdgeWeight {P : GraphModelParams} {n : ℕ} (p : ℝ)
    (st : UpperState P n) (hA : st.A.Nonempty) (b : stepEdgeSet st hA → Bool) : ℝ :=
  ∏ e : stepEdgeSet st hA,
    if b e then (P.edgeProb p n e.1 : ℝ) else 1 - (P.edgeProb p n e.1 : ℝ)

private lemma stepEdgeWeight_nonneg {P : GraphModelParams} {n : ℕ} (p : ℝ)
    {st : UpperState P n} (hA : st.A.Nonempty) (b : stepEdgeSet st hA → Bool) :
    0 ≤ stepEdgeWeight p st hA b := Finset.prod_nonneg fun e _ ↦ by
  split_ifs <;> [exact (P.edgeProb p n e.1).2.1; linarith [(P.edgeProb p n e.1).2.2]]

private lemma sum_stepEdgeWeight_eq_one {P : GraphModelParams} {n : ℕ} (p : ℝ)
    {st : UpperState P n} (hA : st.A.Nonempty) :
    ∑ b : stepEdgeSet st hA → Bool, stepEdgeWeight p st hA b = 1 := by
  let gE : stepEdgeSet st hA → Bool → ℝ :=
    fun e c ↦ if c then (P.edgeProb p n e.1 : ℝ) else 1 - (P.edgeProb p n e.1 : ℝ)
  change ∑ b : stepEdgeSet st hA → Bool, ∏ e, gE e (b e) = 1
  rw [← Fintype.prod_sum gE]; exact Finset.prod_eq_one fun e _ ↦ by simp [gE]

private lemma stepGraph_adj_iff {P : GraphModelParams} {n : ℕ} {st : UpperState P n}
    (hinv : PartitionInv st) (hA : st.A.Nonempty) (b : stepEdgeSet st hA → Bool)
    {y : P.Vertex n} (hy : y ∈ st.U) :
    (stepGraph st hA b).Adj (st.A.min' hA) y ↔
      b ⟨s(st.A.min' hA, y), Finset.mem_image_of_mem _ hy⟩ = true := by
  have hne : st.A.min' hA ≠ y := fun h ↦
    Finset.disjoint_left.mp hinv.disj_AU (Finset.min'_mem _ hA) (h ▸ hy)
  simp only [stepGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, ne_eq, hne,
    not_false_eq_true, and_true]
  exact ⟨fun ⟨_, hb⟩ ↦ hb, fun hb ↦ ⟨Finset.mem_image_of_mem _ hy, hb⟩⟩

private lemma stepFromE_eq_upperStep {P : GraphModelParams} {n : ℕ} {st : UpperState P n}
    (hinv : PartitionInv st) (hA : st.A.Nonempty) (G : SimpleGraph (P.Vertex n)) :
    stepFromE st hA (fun e ↦ @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)) =
      upperStep G st := by
  classical
  rw [stepFromE, upperStep_of_nonempty _ hA, upperStep_of_nonempty _ hA]
  have hfilt :
      st.U.filter (fun y ↦ (stepGraph st hA
          (fun e ↦ @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _))).Adj
            (st.A.min' hA) y) =
        st.U.filter (fun y ↦ G.Adj (st.A.min' hA) y) := by
    ext y; simp only [Finset.mem_filter]; refine and_congr_right fun hy ↦ ?_
    rw [stepGraph_adj_iff hinv hA _ hy]; simp [SimpleGraph.mem_edgeSet]
  rw [hfilt]

private lemma upperStep_congr_of_mem_R {P : GraphModelParams} {n : ℕ}
    {st st' : UpperState P n} (hA : st.A.Nonempty)
    {G₁ G₂ : SimpleGraph (P.Vertex n)}
    (hagree : ∀ e ∉ stepEdgeSet st hA, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)
    (hinv' : PartitionInv st') (hvR : st.A.min' hA ∈ st'.R) :
    upperStep G₁ st' = upperStep G₂ st' := by
  classical
  by_cases hA' : st'.A.Nonempty
  · rw [upperStep_of_nonempty G₁ hA', upperStep_of_nonempty G₂ hA']
    have hfilt : st'.U.filter (fun y ↦ G₁.Adj (st'.A.min' hA') y) =
        st'.U.filter (fun y ↦ G₂.Adj (st'.A.min' hA') y) := by
      ext y; simp only [Finset.mem_filter]; refine and_congr_right fun hyU ↦ ?_
      have hnotE : s(st'.A.min' hA', y) ∉ stepEdgeSet st hA := fun hmem ↦ by
        rcases Finset.mem_image.mp hmem with ⟨_, _, heq⟩; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hv, _⟩ | ⟨hv, _⟩
        · exact Finset.disjoint_left.mp hinv'.disj_RA hvR (hv ▸ Finset.min'_mem _ hA')
        · exact Finset.disjoint_left.mp hinv'.disj_RU hvR (hv ▸ hyU)
      simpa only [SimpleGraph.mem_edgeSet] using hagree _ hnotE
    rw [hfilt]
  · have hE := Finset.not_nonempty_iff_eq_empty.mp hA'
    rw [upperStep_of_empty G₁ hE, upperStep_of_empty G₂ hE]

private lemma iterate_upperStep_congr_of_mem_R {P : GraphModelParams} {n : ℕ}
    {st st' : UpperState P n} (hA : st.A.Nonempty)
    {G₁ G₂ : SimpleGraph (P.Vertex n)}
    (hagree : ∀ e ∉ stepEdgeSet st hA, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) :
    ∀ s : ℕ, PartitionInv st' → st.A.min' hA ∈ st'.R →
      (upperStep G₁)^[s] st' = (upperStep G₂)^[s] st' := by
  classical
  intro s hinv' hvR; induction s generalizing st' with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      upperStep_congr_of_mem_R hA hagree hinv' hvR]
    refine ih (partitionInv_upperStep G₂ hinv') ?_
    by_cases hA' : st'.A.Nonempty
    · rw [upperStep_of_nonempty G₂ hA']; exact Finset.mem_insert_of_mem hvR
    · rw [upperStep_of_empty G₂ (Finset.not_nonempty_iff_eq_empty.mp hA')]; exact hvR

private lemma bernoulliPi_real_singleton' {α : Type*} [Fintype α] (q : α → unitInterval)
    (b : α → Bool) :
    (Measure.pi fun i : α ↦ ProbabilityTheory.bernoulliMeasure true false (q i)).real {b} =
      ∏ i : α, if b i then (q i : ℝ) else 1 - (q i : ℝ) := by
  classical
  rw [measureReal_def, show ({b} : Set (α → Bool)) = Set.pi Set.univ fun i ↦ {b i} by
    ext f; simp [funext_iff], Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← measureReal_def]; cases h : b i <;> simp

private lemma measureReal_split_stepEdgeSet {P : GraphModelParams} {n : ℕ} (p : ℝ)
    {st : UpperState P n} (hinv : PartitionInv st) (hA : st.A.Nonempty)
    (Q : SimpleGraph (P.Vertex n) → UpperState P n → Prop)
    (hQ : ∀ G₁ G₂ st', (∀ e ∉ stepEdgeSet st hA, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) →
      PartitionInv st' → st.A.min' hA ∈ st'.R → (Q G₁ st' ↔ Q G₂ st')) :
    (P.measure (fun _ ↦ p) n).real {G | Q G (upperStep G st)} =
      ∑ b : stepEdgeSet st hA → Bool,
        stepEdgeWeight p st hA b *
          (P.measure (fun _ ↦ p) n).real {G | Q G (stepFromE st hA b)} := by
  classical
  let μ := P.measure (fun _ ↦ p) n
  let bG : SimpleGraph (P.Vertex n) → stepEdgeSet st hA → Bool :=
    fun G e ↦ @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)
  have hμ_eq : SimpleGraph.inhomogeneousRandomMeasure (P.Vertex n) (P.edgeProb p n) = μ :=
    (P.measure_def (fun _ ↦ p) n).symm
  have hterm : ∀ b₀ : stepEdgeSet st hA → Bool, μ.real {G | Q G (upperStep G st) ∧ bG G = b₀} =
      stepEdgeWeight p st hA b₀ * μ.real {G | Q G (stepFromE st hA b₀)} := fun b₀ ↦ by
    let A₀ : Set (SimpleGraph (P.Vertex n)) := {G | Q G (stepFromE st hA b₀)}
    have hA₀ : ∀ G₁ G₂, (∀ e ∉ stepEdgeSet st hA, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) →
        (G₁ ∈ A₀ ↔ G₂ ∈ A₀) := fun G₁ G₂ hag ↦ hQ G₁ G₂ _ hag (partitionInv_upperStep _ hinv)
      (by rw [stepFromE, upperStep_of_nonempty _ hA]; exact Finset.mem_insert_self _ _)
    have hsplit := integral_indicator_mul_inhomogeneousRandomMeasure_split (P.edgeProb p n)
      (stepEdgeSet st hA) (stepEdgeSet_nonDiag hinv hA) hA₀ (fun b ↦ if b = b₀ then (1 : ℝ) else 0)
    have hLHS : ∫ G in A₀, (if (fun e : stepEdgeSet st hA ↦
          @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)) = b₀ then (1 : ℝ) else 0) ∂μ =
        μ.real {G | Q G (upperStep G st) ∧ bG G = b₀} := by
      rw [← integral_indicator (Set.toFinite A₀).measurableSet,
        ← integral_indicator_one (Set.toFinite _).measurableSet]
      refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, A₀]
      by_cases hb : bG G = b₀
      · have hst : stepFromE st hA b₀ = upperStep G st := hb ▸ stepFromE_eq_upperStep hinv hA G
        by_cases hq : Q G (upperStep G st) <;> simp [bG, hb, hst, hq]
      · simp [bG, hb]
    have hRHS : ∫ b : stepEdgeSet st hA → Bool, (if b = b₀ then (1 : ℝ) else 0) ∂(Measure.pi
          fun e : stepEdgeSet st hA ↦
            ProbabilityTheory.bernoulliMeasure true false (P.edgeProb p n e.1)) =
        stepEdgeWeight p st hA b₀ := by
      rw [integral_fintype Integrable.of_finite]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, bernoulliPi_real_singleton', stepEdgeWeight]
    rw [hμ_eq, hLHS, hRHS, mul_comm] at hsplit; exact hsplit
  have hsumL : ∑ b₀ : stepEdgeSet st hA → Bool, μ.real {G | Q G (upperStep G st) ∧ bG G = b₀} =
      μ.real {G | Q G (upperStep G st)} := by
    have hdisj : ((Finset.univ : Finset (stepEdgeSet st hA → Bool)) : Set _).PairwiseDisjoint
        fun b₀ ↦ {G : SimpleGraph (P.Vertex n) | Q G (upperStep G st) ∧ bG G = b₀} :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
    rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.toFinite _).measurableSet)]
    congr 1; ext G; simp
  rw [← hsumL]; exact Finset.sum_congr rfl fun b₀ _ ↦ hterm b₀

private lemma sum_stepFromE_eq_binomial_tsum {P : GraphModelParams} {n : ℕ} (lam : ℝ)
    {st : UpperState P n} (hinv : PartitionInv st) (hA : st.A.Nonempty)
    (f : (Fin P.m → ℕ) → ℝ) :
    ∑ b : stepEdgeSet st hA → Bool,
        stepEdgeWeight (lam / n) st hA b * f (typeCounts P (stepFromE st hA b).A) =
      ∑' w : Fin P.m → ℕ,
        (∏ l : Fin P.m, (Bin((st.U ∩ P.typeSet n l).card,
          clampedProb (P.c (st.A.min' hA).type l * (lam / n)))).real {w l}) *
          f (typeCounts P st.A - Pi.single (st.A.min' hA).type 1 + w) := by
  classical
  let T : Fin P.m → Type := fun l ↦ {y : P.Vertex n // y ∈ st.U ∩ P.typeSet n l}
  let toEdge : (Σ l : Fin P.m, T l) → stepEdgeSet st hA :=
    fun ⟨_, ⟨y, hy⟩⟩ ↦ ⟨s(st.A.min' hA, y), Finset.mem_image_of_mem _ (Finset.mem_inter.mp hy).1⟩
  have hbij : Function.Bijective toEdge := by
    refine ⟨?_, ?_⟩
    · rintro ⟨l₁, ⟨y₁, hy₁⟩⟩ ⟨l₂, ⟨y₂, hy₂⟩⟩ heq
      have hsym : s(st.A.min' hA, y₁) = s(st.A.min' hA, y₂) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      have hy₁₂ : y₁ = y₂ := hsym.elim (·.2) fun ⟨hvy, _⟩ ↦ False.elim (Finset.disjoint_left.mp
        hinv.disj_AU (Finset.min'_mem _ hA) (by rw [hvy]; exact (Finset.mem_inter.mp hy₂).1))
      subst hy₁₂
      have hl₁₂ : l₁ = l₂ :=
        ((P.mem_typeSet_iff n l₁ y₁).mp (Finset.mem_inter.mp hy₁).2).symm.trans
          ((P.mem_typeSet_iff n l₂ y₁).mp (Finset.mem_inter.mp hy₂).2)
      subst hl₁₂; rfl
    · rintro ⟨e, he⟩; rcases Finset.mem_image.mp he with ⟨y, hyU, rfl⟩
      exact ⟨⟨y.type, ⟨y, Finset.mem_inter.mpr ⟨hyU, (P.mem_typeSet_iff _ _ _).mpr rfl⟩⟩⟩, rfl⟩
  let eEdge : stepEdgeSet st hA ≃ Σ l : Fin P.m, T l := (Equiv.ofBijective toEdge hbij).symm
  let eB : (stepEdgeSet st hA → Bool) ≃ (∀ l : Fin P.m, T l → Bool) :=
    { toFun := fun b l y ↦ b (toEdge ⟨l, y⟩), invFun := fun b' e ↦ b' (eEdge e).1 (eEdge e).2,
      left_inv := fun b ↦ funext fun e ↦ congrArg b (eEdge.symm_apply_apply e),
      right_inv := fun b' ↦ funext fun l ↦ funext fun y ↦
        congrArg (fun p : Σ l, T l ↦ b' p.1 p.2) (eEdge.apply_symm_apply ⟨l, y⟩) }
  have hterm : ∀ b' : (∀ l : Fin P.m, T l → Bool),
      stepEdgeWeight (lam / n) st hA (eB.symm b') *
          f (typeCounts P (stepFromE st hA (eB.symm b')).A) =
        (∏ l : Fin P.m, ∏ y : T l,
          if b' l y then (clampedProb (P.c (st.A.min' hA).type l * (lam / n)) : ℝ)
            else 1 - (clampedProb (P.c (st.A.min' hA).type l * (lam / n)) : ℝ)) *
          f (typeCounts P st.A - Pi.single (st.A.min' hA).type 1 +
            fun l ↦ (Finset.univ.filter fun y : T l ↦ b' l y = true).card) := fun b' ↦ by
    have hb_eq : ∀ l (y : T l), eB.symm b' (toEdge ⟨l, y⟩) = b' l y := fun l y ↦
      congrArg (fun p : Σ l, T l ↦ b' p.1 p.2) (eEdge.apply_symm_apply ⟨l, y⟩)
    have hprod : stepEdgeWeight (lam / n) st hA (eB.symm b') =
        ∏ l : Fin P.m, ∏ y : T l, if b' l y then
            (clampedProb (P.c (st.A.min' hA).type l * (lam / n)) : ℝ)
          else 1 - (clampedProb (P.c (st.A.min' hA).type l * (lam / n)) : ℝ) := by
      dsimp only [stepEdgeWeight]; rw [← Equiv.prod_comp eEdge.symm, Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun l _ ↦ Finset.prod_congr rfl fun ⟨y, hy⟩ _ ↦ ?_
      have he1 : (eEdge.symm ⟨l, ⟨y, hy⟩⟩).1 = s(st.A.min' hA, y) := rfl
      rw [show eB.symm b' (eEdge.symm ⟨l, ⟨y, hy⟩⟩) = b' l ⟨y, hy⟩ from hb_eq l ⟨y, hy⟩,
        he1, P.edgeProb_mk, (P.mem_typeSet_iff n l y).mp (Finset.mem_inter.mp hy).2]
    have hcnt : typeCounts P (stepFromE st hA (eB.symm b')).A = typeCounts P st.A -
        Pi.single (st.A.min' hA).type 1 +
        fun l ↦ (Finset.univ.filter fun y : T l ↦ b' l y = true).card := by
      rw [stepFromE, upperStep_of_nonempty _ hA,
        typeCounts_erase_union (Finset.min'_mem _ hA)
          (hinv.disj_AU.mono_right (Finset.filter_subset _ _))]
      congr 1; ext l; rw [typeCounts_apply]; symm
      refine Finset.card_bij (fun (y : T l) _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro ⟨y, hy⟩ hyf
        have hadj := (stepGraph_adj_iff hinv hA (eB.symm b') (Finset.mem_inter.mp hy).1).mpr
          ((hb_eq l ⟨y, hy⟩).trans (Finset.mem_filter.mp hyf).2)
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hy).1, hadj⟩,
          (Finset.mem_inter.mp hy).2⟩
      · intro y hy; rcases Finset.mem_inter.mp hy with ⟨hyf, hyl⟩
        rcases Finset.mem_filter.mp hyf with ⟨hyU, hadj⟩
        exact ⟨⟨y, Finset.mem_inter.mpr ⟨hyU, hyl⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hb_eq l ⟨y, _⟩).symm.trans ((stepGraph_adj_iff hinv hA (eB.symm b') hyU).mp hadj)⟩, rfl⟩
    rw [hprod, hcnt]
  rw [← Equiv.sum_comp eB.symm]; simp_rw [hterm]
  refine (sum_pi_bool_prod_eq_binomial_tsum (T := T)
    (fun l : Fin P.m ↦ clampedProb (P.c (st.A.min' hA).type l * (lam / n)))
    (fun w ↦ f (typeCounts P st.A - Pi.single (st.A.min' hA).type 1 + w))).trans ?_
  refine tsum_congr fun w ↦ ?_
  simp only [T, Fintype.card_coe]

private lemma upperEmpty_ge_bpDieProb {P : GraphModelParams} {n : ℕ} (lam : ℝ) :
    ∀ (r : ℕ) (st : UpperState P n), PartitionInv st →
      bpDieProb (binOffspring P lam n) r (typeCounts P st.A) ≤
        (P.measure (fun _ ↦ lam / n) n).real {G | recUpperEmpty G st r} := by
  intro r; induction r with
  | zero =>
    intro st _
    by_cases hA : st.A = ∅
    · rw [(typeCounts_eq_zero_iff P st.A).mpr hA, bpDieProb_zero_right,
        show {G : SimpleGraph (P.Vertex n) | recUpperEmpty G st 0} = Set.univ by
          ext G; simp [recUpperEmpty, hA], probReal_univ]
    · rw [bpDieProb_zero_of_ne_zero _ (fun h ↦ hA ((typeCounts_eq_zero_iff P st.A).mp h))]
      exact measureReal_nonneg
  | succ r ih =>
    intro st hinv
    by_cases hA : st.A.Nonempty
    · let v := st.A.min' hA
      have hv_pos : 0 < typeCounts P st.A v.type := by
        rw [typeCounts_apply]
        exact Finset.card_pos.mpr
          ⟨v, Finset.mem_inter.mpr ⟨Finset.min'_mem _ hA, (P.mem_typeSet_iff _ _ _).mpr rfl⟩⟩
      have hsplit := measureReal_split_stepEdgeSet (lam / n) hinv hA
        (fun G st' ↦ recUpperEmpty G st' r) fun G₁ G₂ st' hag hinv' hvR ↦ by
          simp only [recUpperEmpty]; rw [iterate_upperStep_congr_of_mem_R hA hag r hinv' hvR]
      rw [bpDieProb_congr_choice (binOffspring P lam n) r hv_pos]
      have hLHS : ∑' w : Fin P.m → ℕ, (binOffspring P lam n v.type w).toReal *
            bpDieProb (binOffspring P lam n) r (typeCounts P st.A - Pi.single v.type 1 + w) ≤
          ∑' w : Fin P.m → ℕ, (∏ l : Fin P.m, (Bin((st.U ∩ P.typeSet n l).card,
              clampedProb (P.c v.type l * (lam / n)))).real {w l}) *
            bpDieProb (binOffspring P lam n) r (typeCounts P st.A - Pi.single v.type 1 + w) := by
        simp_rw [binOffspring_toReal]
        exact tsum_pi_binomial_antitone_le (fun l ↦ (st.U ∩ P.typeSet n l).card)
          (fun l ↦ P.typeCard n l) (fun l ↦ by
            rw [← P.card_typeSet n l]; exact Finset.card_le_card Finset.inter_subset_right) _ _
          fun _ _ hw ↦ bpDieProb_antitone _ r fun l ↦ Nat.add_le_add_left (hw l) _
      rw [show {G : SimpleGraph (P.Vertex n) | recUpperEmpty G st (r + 1)} =
          {G : SimpleGraph (P.Vertex n) | recUpperEmpty G (upperStep G st) r} by
        ext G; simp [recUpperEmpty, Function.iterate_succ_apply], hsplit]
      refine hLHS.trans ?_
      rw [← sum_stepFromE_eq_binomial_tsum lam hinv hA (bpDieProb (binOffspring P lam n) r)]
      exact Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
        (ih (stepFromE st hA b) (partitionInv_upperStep _ hinv)) (stepEdgeWeight_nonneg _ hA b)
    · have hE := Finset.not_nonempty_iff_eq_empty.mp hA
      have huniv : {G : SimpleGraph (P.Vertex n) | recUpperEmpty G st (r + 1)} = Set.univ := by
        ext G; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, recUpperEmpty]
        have hconst : ∀ s, (upperStep G)^[s] st = st := fun s ↦ by
          induction s with
          | zero => rfl
          | succ s ihs => rw [Function.iterate_succ_apply', ihs, upperStep_of_empty G hE]
        rw [hconst, hE]
      rw [(typeCounts_eq_zero_iff P st.A).mpr hE, bpDieProb_zero_right, huniv, probReal_univ]

private lemma sum_typeCard_sub_inter_unexplored {P : GraphModelParams} {n : ℕ}
    {st : UpperState P n} (hinv : PartitionInv st) :
    ∑ l : Fin P.m, (P.typeCard n l - (st.U ∩ P.typeSet n l).card) =
      st.R.card + st.A.card := by
  classical
  have hpart : ∀ l : Fin P.m, P.typeCard n l - (st.U ∩ P.typeSet n l).card =
      ((st.R ∪ st.A) ∩ P.typeSet n l).card := fun l ↦ by
    have hdisj : Disjoint (st.U ∩ P.typeSet n l) ((st.R ∪ st.A) ∩ P.typeSet n l) :=
      (Finset.disjoint_union_right.mpr ⟨hinv.disj_RU.symm, hinv.disj_AU.symm⟩).mono
        Finset.inter_subset_left Finset.inter_subset_left
    have hunion : (st.U ∩ P.typeSet n l) ∪ ((st.R ∪ st.A) ∩ P.typeSet n l) = P.typeSet n l := by
      ext y; have hy : y ∈ st.R ∪ st.A ∪ st.U := by rw [hinv.union_univ]; exact Finset.mem_univ y
      simp only [Finset.mem_union, Finset.mem_inter] at hy ⊢; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, P.card_typeSet] at hc; omega
  simp_rw [hpart]
  rw [← Finset.card_biUnion fun l₁ _ l₂ _ hne ↦
      (P.disjoint_typeSet n hne).mono Finset.inter_subset_right Finset.inter_subset_right,
    show Finset.univ.biUnion (fun l ↦ (st.R ∪ st.A) ∩ P.typeSet n l) = st.R ∪ st.A by
      ext y; simp,
    Finset.card_union_of_disjoint hinv.disj_RA]

private lemma upperEmptyBd_le_bpDieProb_add {P : GraphModelParams} {n : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) (M : ℕ) :
    ∀ (r : ℕ) (st : UpperState P n), PartitionInv st →
      (P.measure (fun _ ↦ lam / n) n).real {G | recUpperEmptyBd G st r M} ≤
        bpDieProb (binOffspring P lam n) r (typeCounts P st.A) +
          (r : ℝ) * (2 * (M : ℝ) * maxC P * (lam / n)) := by
  intro r
  have hstep_nn : 0 ≤ 2 * (M : ℝ) * maxC P * (lam / n) := by
    have := maxC_nonneg P; have := div_nonneg hlam (Nat.cast_nonneg n); positivity
  induction r with
  | zero =>
    intro st _
    by_cases hA : st.A = ∅
    · rw [(typeCounts_eq_zero_iff P st.A).mpr hA, bpDieProb_zero_right]
      have hle : (P.measure (fun _ ↦ lam / n) n).real {G | recUpperEmptyBd G st 0 M} ≤ 1 :=
        (measureReal_mono (μ := P.measure (fun _ ↦ lam / n) n) (Set.subset_univ _)).trans_eq
          probReal_univ
      linarith [mul_nonneg (Nat.cast_nonneg (0 : ℕ)) hstep_nn]
    · rw [show {G : SimpleGraph (P.Vertex n) | recUpperEmptyBd G st 0 M} = ∅ by
        ext G; simp [recUpperEmptyBd, hA], measureReal_empty, bpDieProb_zero_of_ne_zero _
        (fun h ↦ hA ((typeCounts_eq_zero_iff P st.A).mp h))]; simp
  | succ r ih =>
    intro st hinv
    by_cases hA : st.A.Nonempty
    · by_cases hM0 : st.R.card + st.A.card ≤ M
      · let v := st.A.min' hA
        have hv_pos : 0 < typeCounts P st.A v.type := by
          rw [typeCounts_apply]
          exact Finset.card_pos.mpr
            ⟨v, Finset.mem_inter.mpr ⟨Finset.min'_mem _ hA, (P.mem_typeSet_iff _ _ _).mpr rfl⟩⟩
        have hstep : {G : SimpleGraph (P.Vertex n) | recUpperEmptyBd G st (r + 1) M} =
            {G : SimpleGraph (P.Vertex n) | recUpperEmptyBd G (upperStep G st) r M} := by
          ext G; simp only [Set.mem_ofPred_eq, recUpperEmptyBd, Function.iterate_succ_apply]
          refine and_congr Iff.rfl ⟨fun h s hs ↦ h (s + 1) (Nat.succ_lt_succ hs), fun h s hs ↦ ?_⟩
          cases s with | zero => exact hM0 | succ s => exact h s (Nat.lt_of_succ_lt_succ hs)
        have hsplit := measureReal_split_stepEdgeSet (lam / n) hinv hA
          (fun G st' ↦ recUpperEmptyBd G st' r M) fun G₁ G₂ st' hag hinv' hvR ↦ by
            simp only [recUpperEmptyBd]
            refine and_congr ?_ (forall₂_congr fun s _ ↦ ?_)
            · rw [iterate_upperStep_congr_of_mem_R hA hag r hinv' hvR]
            · rw [iterate_upperStep_congr_of_mem_R hA hag s hinv' hvR]
        have hsplit_le : (P.measure (fun _ ↦ lam / n) n).real
              {G | recUpperEmptyBd G st (r + 1) M} ≤
            (∑ b : stepEdgeSet st hA → Bool, stepEdgeWeight (lam / n) st hA b *
                bpDieProb (binOffspring P lam n) r (typeCounts P (stepFromE st hA b).A)) +
              (r : ℝ) * (2 * (M : ℝ) * maxC P * (lam / n)) := by
          rw [hstep, hsplit]
          refine (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
            (ih (stepFromE st hA b) (partitionInv_upperStep _ hinv))
            (stepEdgeWeight_nonneg _ hA b)).trans_eq ?_
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            sum_stepEdgeWeight_eq_one, one_mul]
        have hbin_diff :
            (∑ b : stepEdgeSet st hA → Bool, stepEdgeWeight (lam / n) st hA b *
                bpDieProb (binOffspring P lam n) r (typeCounts P (stepFromE st hA b).A)) -
              bpDieProb (binOffspring P lam n) (r + 1) (typeCounts P st.A) ≤
              2 * (M : ℝ) * maxC P * (lam / n) := by
          rw [sum_stepFromE_eq_binomial_tsum lam hinv hA (bpDieProb (binOffspring P lam n) r),
            bpDieProb_congr_choice (binOffspring P lam n) r hv_pos]
          simp_rw [binOffspring_toReal]
          let q : Fin P.m → unitInterval := fun l ↦ clampedProb (P.c v.type l * (lam / n))
          have htv := abs_tsum_pi_measureReal_mul_sub_le
            (fun l ↦ Bin((st.U ∩ P.typeSet n l).card, q l))
            (fun l ↦ Bin(P.typeCard n l, q l))
            (fun w ↦ bpDieProb (binOffspring P lam n) r
              (typeCounts P st.A - Pi.single v.type 1 + w))
            (fun w ↦ abs_le.mpr ⟨by linarith [(bpDieProb_mem_Icc (binOffspring P lam n) r
                (typeCounts P st.A - Pi.single v.type 1 + w)).1],
              (bpDieProb_mem_Icc (binOffspring P lam n) r _).2⟩)
          refine (le_abs_self _).trans (htv.trans ?_)
          calc ∑ l : Fin P.m, tvDist Bin((st.U ∩ P.typeSet n l).card, q l) Bin(P.typeCard n l, q l)
              ≤ ∑ l : Fin P.m,
                  2 * ((P.typeCard n l - (st.U ∩ P.typeSet n l).card : ℕ) : ℝ) * (q l : ℝ) :=
                Finset.sum_le_sum fun l _ ↦ tvDist_binomial_sub_binomial_le (by
                  rw [← P.card_typeSet n l]; exact Finset.card_le_card Finset.inter_subset_right) _
            _ ≤ ∑ l : Fin P.m, 2 * ((P.typeCard n l - (st.U ∩ P.typeSet n l).card : ℕ) : ℝ) *
                  (maxC P * (lam / n)) :=
                Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
                  ((clampedProb_coe_le (mul_nonneg (P.hc_nonneg v.type l)
                    (div_nonneg hlam (Nat.cast_nonneg n)))).trans
                    (mul_le_mul_of_nonneg_right (le_maxC P v.type l)
                      (div_nonneg hlam (Nat.cast_nonneg n)))) (by positivity)
            _ = 2 * ((∑ l : Fin P.m, (P.typeCard n l - (st.U ∩ P.typeSet n l).card) : ℕ) : ℝ) *
                  maxC P * (lam / n) := by
                push_cast; simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
            _ ≤ 2 * (M : ℝ) * maxC P * (lam / n) := by
                rw [sum_typeCard_sub_inter_unexplored hinv]; gcongr; exact maxC_nonneg P
        have hr1 : ((r + 1 : ℕ) : ℝ) * (2 * (M : ℝ) * maxC P * (lam / n)) =
            (r : ℝ) * (2 * (M : ℝ) * maxC P * (lam / n)) + 2 * (M : ℝ) * maxC P * (lam / n) := by
          push_cast; ring
        linarith
      · have h0 : {G : SimpleGraph (P.Vertex n) | recUpperEmptyBd G st (r + 1) M} = ∅ := by
          ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, recUpperEmptyBd]
          exact fun ⟨_, hbd⟩ ↦ hM0 (hbd 0 (Nat.zero_lt_succ r))
        rw [h0, measureReal_empty]
        exact add_nonneg (bpDieProb_mem_Icc _ _ _).1 (mul_nonneg (Nat.cast_nonneg _) hstep_nn)
    · have hE := Finset.not_nonempty_iff_eq_empty.mp hA
      rw [(typeCounts_eq_zero_iff P st.A).mpr hE, bpDieProb_zero_right]
      exact (measureReal_mono (Set.subset_univ _)).trans (by
        rw [probReal_univ]; linarith [mul_nonneg (Nat.cast_nonneg (r + 1)) hstep_nn])

private lemma prob_upperExplore_card_gt_le (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 ≤ lam) (x : P.Vertex n) (r : ℕ) :
    let B : ℝ := (r : ℝ) * (lam * P.perronRoot * (Real.exp 1 - 1) + 1)
    let M : ℕ := ⌊(B + 1) / P.uMin⌋₊
    (P.measure (fun _ ↦ lam / n) n).real
        {G | ∃ s < r, M < (upperExplore G {x} s).R.card + (upperExplore G {x} s).A.card} ≤
      Real.exp (-(r : ℝ)) := by
  intro B M
  have huMin : 0 < P.uMin := P.uMin_pos hconn
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let C : ℝ := Real.exp (lam * P.perronRoot * (Real.exp 1 - 1))
  have hC : ∀ k : Fin P.m,
      Real.exp (P.perronVec k * ((n : ℝ) * (lam / n) * P.perronRoot * (Real.exp 1 - 1))) ≤ C :=
    fun k ↦ by
      rw [mul_div_cancel₀ _ hnr.ne', Real.exp_le_exp]
      have hfac : 0 ≤ lam * P.perronRoot * (Real.exp 1 - 1) := mul_nonneg
        (mul_nonneg hlam P.perronRoot_nonneg) (sub_nonneg.mpr (Real.one_le_exp zero_le_one))
      exact (mul_le_mul_of_nonneg_right (P.perronVec_le_one k) hfac).trans_eq (one_mul _)
  have htail := prob_uDotS_add_upperITerm_ge_le P {x} (div_nonneg hlam hnr.le) zero_le_one
    (Real.exp_pos _).le hC r B
  have hsub : Prod.fst ⁻¹' {G : SimpleGraph (P.Vertex n) |
        ∃ s < r, M < (upperExplore G {x} s).R.card + (upperExplore G {x} s).A.card} ⊆
      {ω : ExploreSample P n | B ≤ uDotS P {x} ω r - uDotS P {x} ω 0 + upperITerm P {x} ω r} := by
    rintro ⟨G, ζ⟩ ⟨s, hs, hMlt⟩
    have hB1 : B + 1 < P.uMin * (((upperExplore G {x} s).R.card +
        (upperExplore G {x} s).A.card : ℕ) : ℝ) := (div_lt_iff₀' huMin).mp
      ((Nat.lt_floor_add_one ((B + 1) / P.uMin)).trans_le
        (by exact_mod_cast Nat.succ_le_of_lt hMlt))
    let s' := min s (upperStopTime G {x})
    have hexp_eq : upperExplore G {x} s' = upperExplore G {x} s := by
      by_cases hle : s ≤ upperStopTime G {x}
      · simp [s', min_eq_left hle]
      · have hgt := not_le.mp hle
        simp [s', min_eq_right hgt.le, (upperExplore_eq_of_le G {x} hgt.le).symm]
    have hIR : P.uMin * ((upperExplore G {x} s').R.card : ℝ) ≤ upperITerm P {x} (G, ζ) s' := by
      have hc : (upperExplore G {x} s').R.card = s' := by
        change (upperRemoved G {x} s').card = s'
        rw [card_upperRemoved, min_eq_left (min_le_right _ _)]
      rw [hc, upperITerm_def, stepITerm_def]
      calc P.uMin * (s' : ℝ) = ∑ _i ∈ Finset.range s', P.uMin := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ P.uMin_le_perronVec _
    have hAS : P.uMin * ((upperExplore G {x} s').A.card : ℝ) ≤ uDotS P {x} (G, ζ) s' := by
      have hpart : (upperExplore G {x} s').A.card =
          ∑ l : Fin P.m, (upperActive G {x} s' ∩ P.typeSet n l).card := by
        change (upperActive G {x} s').card = _
        rw [← Finset.card_biUnion fun l₁ _ l₂ _ hne ↦
            (P.disjoint_typeSet n hne).mono Finset.inter_subset_right Finset.inter_subset_right,
          show Finset.univ.biUnion (fun l ↦ upperActive G {x} s' ∩ P.typeSet n l) =
            upperActive G {x} s' by ext y; simp]
      rw [hpart, Nat.cast_sum, Finset.mul_sum, uDotS_def, uDotVec_def]
      exact Finset.sum_le_sum fun l _ ↦ mul_le_mul (P.uMin_le_perronVec l)
        (by exact_mod_cast upperActive_card_le_upperWalk {x} (G, ζ) (min_le_right _ _) l)
        (Nat.cast_nonneg _) (P.perronVec_nonneg l)
    have h0 : uDotS P {x} (G, ζ) 0 ≤ 1 := by
      rw [uDotS_def, upperWalk_def, uDotVec_init_eq]
      rw [Finset.sum_eq_single x.type (fun l _ hne ↦ by
          rw [Finset.singleton_inter_of_notMem (fun h ↦ hne ((P.mem_typeSet_iff n l x).mp h).symm),
            Finset.card_empty, Nat.cast_zero, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.singleton_inter_of_mem ((P.mem_typeSet_iff n x.type x).mpr rfl),
        Finset.card_singleton, Nat.cast_one, mul_one]
      exact P.perronVec_le_one x.type
    have hmono := uDotS_add_upperITerm_mono {x} (G, ζ)
      ((min_le_left s (upperStopTime G {x})).trans hs.le)
    rw [← hexp_eq] at hB1; push_cast at hB1; rw [mul_add] at hB1
    dsimp only [Set.mem_ofPred_eq]; linarith
  have hmeas : (P.measure (fun _ ↦ lam / n) n).real
        {G | ∃ s < r, M < (upperExplore G {x} s).R.card + (upperExplore G {x} s).A.card} =
      (exploreMeasure P (lam / n) n).real (Prod.fst ⁻¹' {G | ∃ s < r, M <
        (upperExplore G {x} s).R.card + (upperExplore G {x} s).A.card}) := by
    rw [← exploreMeasure_map_fst P (lam / n) n, Measure.real,
      Measure.map_apply measurable_fst (Set.toFinite _).measurableSet]; rfl
  rw [hmeas, show Real.exp (-(r : ℝ)) = Real.exp (-1 * B) * C ^ r by
    dsimp only [C]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; dsimp only [B]; ring]
  exact (measureReal_mono hsub).trans htail

end GraphSpaceExactCoupling

/-! ### 2. Step 4 small-cluster probability convergence (`P(|C_x| ≤ β log n) → q_k`) -/

section Step4ProgenyLimit

/-- **Step 4 of `MultiGraph.tex` Section 3.2 (uniform convergence across all vertices)**:
for any connected finite-type model `P`, `lam > 0`, and `β > 0`, the small-cluster probability
`P(|C_x| ≤ β log n)` converges uniformly over all `x : P.Vertex n` to
`poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam x.type` as `n → ∞`. -/
theorem step4_small_cluster_prob_tendsto_uniform (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : P.Vertex n,
      |(P.measure (fun m ↦ lam / m) n).real
          {G | (componentSize G x : ℝ) ≤ β * Real.log n} -
        poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam x.type| < ε := by
  intro ε hε
  let hM : ∀ i j, 0 ≤ (lam • P.lambdaMatrix) i j :=
    fun i j ↦ mul_nonneg hlam.le (P.lambdaMatrix_nonneg i j)
  let F := poissonOffspring (lam • P.lambdaMatrix) hM
  let K : ℝ := 2 * ∑ l : Fin P.m, (P.a l * (maxC P * lam) ^ 2 + maxC P * lam)
  let A : ℝ := lam * P.perronRoot * (Real.exp 1 - 1) + 1
  have huMin : 0 < P.uMin := P.uMin_pos hconn
  have hK0 : 0 ≤ K := mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ ↦
    add_nonneg (mul_nonneg (P.ha l).le (sq_nonneg _)) (mul_nonneg (maxC_nonneg P) hlam.le))
  have hA0 : 0 ≤ A := add_nonneg (mul_nonneg (mul_nonneg hlam.le P.perronRoot_nonneg)
    (sub_nonneg.mpr (Real.one_le_exp zero_le_one))) zero_le_one
  let C_tot : ℝ := β * K + 2 * β * ((β * A + 1) / P.uMin) * maxC P * lam
  have hr_top : Tendsto (fun n : ℕ ↦ ⌊β * Real.log n⌋₊) atTop atTop :=
    tendsto_atTop.2 fun N ↦ by
      have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop ((N : ℝ) / β))
      filter_upwards [hlog, eventually_ge_atTop 1] with n hn hn1
      exact (Nat.le_floor_iff (mul_nonneg hβ.le
        (Real.log_nonneg (by exact_mod_cast hn1)))).2 ((div_le_iff₀' hβ).mp hn)
  have hlog1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  have hexp_lim : ∀ᶠ n : ℕ in atTop, Real.exp (-((⌊β * Real.log n⌋₊ : ℕ) : ℝ)) < ε / 4 :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.comp hr_top))).eventually (gt_mem_nhds (by positivity))
  have hbp_lim : ∀ᶠ n : ℕ in atTop, ∀ k : Fin P.m,
      extinctionProb F k - ε / 4 < bpDieProb F ⌊β * Real.log n⌋₊ (Pi.single k 1) :=
    eventually_all.mpr fun k ↦ ((tendsto_bpDieProb_single F k).comp hr_top).eventually
      (lt_mem_nhds (by linarith))
  have hlog2_lim : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ)) 2
      one_pos).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).congr'
      (by filter_upwards [eventually_gt_atTop 0] with n _; simp [Real.rpow_one])
  have herr_lim : ∀ᶠ n : ℕ in atTop, C_tot * (Real.log (n : ℝ) ^ 2 / (n : ℝ)) < ε / 4 :=
    (tendsto_const_nhds.mul hlog2_lim).eventually (gt_mem_nhds (by linarith))
  have hbound_lim : ∀ᶠ n : ℕ in atTop, maxC P * lam ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (maxC P * lam))
  filter_upwards [eventually_ge_atTop 1, hlog1, hexp_lim, hbp_lim, herr_lim, hbound_lim]
    with n hn1 hnlog hexp hbp herr hbound x
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let r : ℕ := ⌊β * Real.log n⌋₊
  have hr_nn : 0 ≤ β * Real.log n := mul_nonneg hβ.le (by linarith)
  have hr_le : (r : ℝ) ≤ β * Real.log n := Nat.floor_le hr_nn
  have hevent : {G : SimpleGraph (P.Vertex n) | (componentSize G x : ℝ) ≤ β * Real.log n} =
      {G : SimpleGraph (P.Vertex n) | recUpperEmpty G (upperInit P n {x}) r} := by
    ext G; simp only [Set.mem_ofPred_eq]
    rw [← Nat.le_floor_iff hr_nn, componentSize_le_iff_upperActive_eq_empty, upperActive_def,
      upperExplore_eq_iterate]; rfl
  let M : ℕ := ⌊((r : ℝ) * A + 1) / P.uMin⌋₊
  have hM_le : (M : ℝ) ≤ ((β * A + 1) / P.uMin) * Real.log n := by
    have hnum : (r : ℝ) * A + 1 ≤ (β * A + 1) * Real.log n := by
      have hrA := mul_le_mul_of_nonneg_right hr_le hA0
      nlinarith
    exact (Nat.floor_le (div_nonneg (by positivity) huMin.le)).trans
      ((div_le_div_of_nonneg_right hnum huMin.le).trans_eq (by ring))
  have herr1 : (r : ℝ) * ((2 / (n : ℝ)) *
      ∑ l : Fin P.m, (P.a l * (maxC P * lam) ^ 2 + maxC P * lam)) ≤
      (β * K) * (Real.log (n : ℝ) ^ 2 / (n : ℝ)) := by
    have hrn : (r : ℝ) / n ≤ β * (Real.log (n : ℝ) ^ 2 / (n : ℝ)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith) hnr.le
    calc (r : ℝ) * ((2 / (n : ℝ)) * ∑ l : Fin P.m, (P.a l * (maxC P * lam) ^ 2 + maxC P * lam))
        = K * ((r : ℝ) / n) := by dsimp only [K]; ring
      _ ≤ K * (β * (Real.log (n : ℝ) ^ 2 / (n : ℝ))) := mul_le_mul_of_nonneg_left hrn hK0
      _ = (β * K) * (Real.log (n : ℝ) ^ 2 / (n : ℝ)) := by ring
  have herr2 : (r : ℝ) * (2 * (M : ℝ) * maxC P * (lam / n)) ≤
      (2 * β * ((β * A + 1) / P.uMin) * maxC P * lam) * (Real.log (n : ℝ) ^ 2 / (n : ℝ)) := by
    have hrm : (r : ℝ) * (M : ℝ) ≤ (β * ((β * A + 1) / P.uMin)) * Real.log (n : ℝ) ^ 2 :=
      (mul_le_mul hr_le hM_le (Nat.cast_nonneg M) hr_nn).trans_eq (by ring)
    calc (r : ℝ) * (2 * (M : ℝ) * maxC P * (lam / n))
        = (2 * maxC P * lam / n) * ((r : ℝ) * (M : ℝ)) := by ring
      _ ≤ (2 * maxC P * lam / n) * ((β * ((β * A + 1) / P.uMin)) * Real.log (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hrm (by have := maxC_nonneg P; positivity)
      _ = _ := by ring
  have hbp_diff := abs_bpDieProb_binOffspring_sub_poissonOffspring_le P hlam.le hn1 hbound r
    (Pi.single x.type 1)
  have hbp_upper : bpDieProb F r (Pi.single x.type 1) ≤ extinctionProb F x.type :=
    (bpDieProb_le_prod_extinctionProb F r (Pi.single x.type 1)).trans_eq
      (prod_pow_single_one (extinctionProb F) x.type)
  have hlow : bpDieProb (binOffspring P lam n) r (Pi.single x.type 1) ≤
      (P.measure (fun m ↦ lam / m) n).real
        {G | (componentSize G x : ℝ) ≤ β * Real.log n} := by
    rw [hevent, ← typeCounts_singleton P x]
    exact upperEmpty_ge_bpDieProb lam r (upperInit P n {x}) (partitionInv_upperInit P n {x})
  have hupp1 := upperEmptyBd_le_bpDieProb_add hlam.le M r (upperInit P n {x})
    (partitionInv_upperInit P n {x})
  rw [show (upperInit P n {x}).A = {x} from rfl, typeCounts_singleton P x] at hupp1
  have hupp : (P.measure (fun m ↦ lam / m) n).real
        {G | (componentSize G x : ℝ) ≤ β * Real.log n} ≤
      bpDieProb (binOffspring P lam n) r (Pi.single x.type 1) +
        (r : ℝ) * (2 * (M : ℝ) * maxC P * (lam / n)) + Real.exp (-(r : ℝ)) := by
    rw [hevent]
    refine (measureReal_mono (fun G hG ↦ ?_)).trans
      ((measureReal_union_le _ _).trans
        (add_le_add hupp1 (prob_upperExplore_card_gt_le P hconn hn1 hlam.le x r)))
    by_cases hbd : ∀ s < r, (upperExplore G {x} s).R.card + (upperExplore G {x} s).A.card ≤ M
    · exact Or.inl ⟨hG, fun s hs ↦ by simpa only [upperExplore_eq_iterate] using hbd s hs⟩
    · push Not at hbd; exact Or.inr hbd
  rw [poissonExtinctionProb_of_nonneg _ _ hlam.le x.type]
  have ⟨h1, h2⟩ := abs_le.mp hbp_diff
  have hbp_k := hbp x.type
  refine abs_sub_lt_iff.mpr ⟨?_, ?_⟩ <;> linarith [herr1, herr2, herr, hexp]

/-- Uniform supremum convergence of `|P(|C_x| ≤ β log n) - q_{type x}| → 0` as `n → ∞`. -/
theorem step4_small_cluster_prob_tendsto_iSup (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    Tendsto (fun n : ℕ ↦ ⨆ x : P.Vertex n,
        |(P.measure (fun m ↦ lam / m) n).real
            {G | (componentSize G x : ℝ) ≤ β * Real.log n} -
          poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam x.type|)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [step4_small_cluster_prob_tendsto_uniform P hconn hlam hβ (ε / 2) (half_pos hε),
    P.eventually_nonempty_vertex] with n hn _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
  exact (ciSup_le fun x ↦ (hn x).le).trans_lt (half_lt_self hε)

/-- **Step 4 of `MultiGraph.tex` Section 3.2 (per-type convergence)**: for each type `k : Fin P.m`,
`P(|C_x| ≤ β log n) → q_k` as `n → ∞` for any `x` of type `k`. -/
theorem step4_small_cluster_prob_tendsto (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (k : Fin P.m) :
    Tendsto (fun n : ℕ ↦ if h : 0 < P.typeCard n k then
        (P.measure (fun m ↦ lam / m) n).real
          {G | (componentSize G (P.mkVertex n k ⟨0, h⟩) : ℝ) ≤ β * Real.log n} else 0)
      atTop (𝓝 (poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam k)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [step4_small_cluster_prob_tendsto_uniform P hconn hlam hβ ε hε,
    P.eventually_typeCard_pos k] with n hn hk
  simp only [hk, ↓reduceDIte, Real.dist_eq]
  simpa only [GraphModelParams.vertexType_mk] using hn (P.mkVertex n k ⟨0, hk⟩)

end Step4ProgenyLimit

end Papers.arxiv_2411_02898
